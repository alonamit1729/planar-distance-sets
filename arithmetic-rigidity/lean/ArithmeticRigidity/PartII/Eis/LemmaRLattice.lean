import ArithmeticRigidity.PartII.Eis.FibreSumsProofs
import ArithmeticRigidity.PartII.Eis.HRProof
import ArithmeticRigidity.PartII.Eis.NormSet
import ArithmeticRigidity.PartII.LemmaRProof

/-!
# Part II, Section 5 for `ℤ[ω]`: Lemma R, definitions, rational approximation, lattice points

Port of the first part of `PartII/LemmaRProof.lean` to the Eisenstein integers (the changes of
`ds:sec:eis`). See `Eis/LemmaRCoset.lean` for the headline and the list of issues.
-/

open Finset MeasureTheory

namespace ArithmeticRigidity.PartII.Eis.LemmaRProof

open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.Eis.RedProof (dualTri u1 u2 ip_coord mem_dualTri_iff_coord
  mem_dualTri_iff)
open ArithmeticRigidity.PartII.LemmaRProof (primesIn primorialBelow gMul FundamentalLemma J
  BesselDecay JTrivial J_norm_le MertensProduct gQ)

open _root_.Classical Eis.FibreSums

noncomputable section

/-- `ϑ^-(y) ≤ ρ_𝒬(y) ≤ ϑ^+(y)` for `y` with `N(y) ≥ 1`, where
`ϑ^±(y) = ∑_{d ∣ gcd(N(y), P_𝒬)} λ_d^±` and `λ^±` have the sign properties of the fundamental
lemma. -/
theorem rho_sandwich (lamP lamM : ℕ → ℝ) (h1 : lamP 1 = 1 ∧ lamM 1 = 1) (Q : Finset ℕ)
    (hs : ∀ n : ℕ, 1 < n → n ∣ ∏ p ∈ Q, p →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d)
    (hQ : ∀ p ∈ Q, p.Prime) (y : ℂ) (hy : 0 < natNorm y) :
    ∑ d ∈ (Nat.gcd (natNorm y) (∏ p ∈ Q, p)).divisors, lamM d ≤ rho Q y ∧
    rho Q y ≤ ∑ d ∈ (Nat.gcd (natNorm y) (∏ p ∈ Q, p)).divisors, lamP d := by
  have hP : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp => (hQ p hp).pos
  set n := Nat.gcd (natNorm y) (∏ p ∈ Q, p) with hn
  have hnpos : 0 < n := Nat.gcd_pos_of_pos_left _ hy
  by_cases hcop : ∀ p ∈ Q, ¬ p ∣ natNorm y
  · have hn1 : n = 1 := by
      rw [hn]
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (hQ p hp)).mpr (hcop p hp))))
    have hr : rho Q y = 1 := by unfold rho; split_ifs; rfl
    rw [hr, hn1]; simp [h1.1, h1.2]
  · have hn1 : 1 < n := by
      push Not at hcop
      obtain ⟨p, hp, hdvd⟩ := hcop
      have : p ∣ n := Nat.dvd_gcd hdvd (Finset.dvd_prod_of_mem _ hp)
      exact lt_of_lt_of_le (hQ p hp).one_lt (Nat.le_of_dvd hnpos this)
    have := hs n hn1 (Nat.gcd_dvd_right _ _)
    have hr : rho Q y = 0 := by unfold rho; split_ifs; rfl
    rw [hr]; exact this

/-! ## Rational approximation -/

/-- `L = ⌊Y^{1/8}⌋`. -/
def Lpar (Y : ℝ) : ℕ := ⌊Y ^ (1 / 8 : ℝ)⌋₊

/-- `a ∈ 𝒪⋆` and `q ∈ ℤ[ω]` have only units as common divisors (`(√-3/2) a` is prime to `q`). -/
def EisCoprime (a q : ℂ) : Prop :=
  ∀ g ∈ triLattice, (∃ a' ∈ dualTri, a = g * a') → (∃ q' ∈ triLattice, q = g * q') →
    N g = 1

/-- `ds:eq:dirichlet` for `ℤ[ω]` with parameter `L`: `φ = a/q + β`, `a ∈ 𝒪⋆`, `q ∈ ℤ[ω]` coprime,
`0 < |q| ≤ √3 L`, `|β| ≤ 2/(L|q|)`. -/
def ApproxL (L : ℕ) (φ a q : ℂ) : Prop :=
  a ∈ dualTri ∧ q ∈ triLattice ∧ q ≠ 0 ∧ EisCoprime a q ∧
    ‖q‖ ≤ Real.sqrt 3 * L ∧ ‖φ - a / q‖ ≤ 2 / (L * ‖q‖)

/-- `ds:eq:dirichlet` at the scale `Y`. -/
def Approx (Y : ℝ) (φ a q : ℂ) : Prop := ApproxL (Lpar Y) φ a q

/-- Dirichlet approximation in `ℤ[i]` (`dirichlet_gauss` below). -/
def DirichletEis : Prop := ∀ (L : ℕ) (φ : ℂ), 1 ≤ L → ∃ a q : ℂ, ApproxL L φ a q


/-! ## The three steps of the paper's proof -/

/-- Part (i) of Lemma R. -/
def SieveUpperBound : Prop :=
  ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 560 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) →
      ∑ᶠ y ∈ triBall Y, rho Q y
        ≤ 2 * Real.pi / Real.sqrt 3 * (1 + C * Real.exp (-1 / (20 * γ))) * VQ Q * Y

/-- `ds:eq:caseI`: if `φ = a/q + β` as in `ds:eq:dirichlet` and `N(q) > (log Y)³`, then
`|∑_{0 < N(y) ≤ Y} ρ_𝒬(y) e(⟨φ, y⟩)| ≤ C e^{-1/(20γ)} V_𝒬 Y` (for `Y ≥ Y₀(γ)`, when
`1/log Y ≤ e^{-1/(20γ)}`). -/
def LargeDenominatorBound : Prop :=
  ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 560 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∀ φ a q : ℂ, Approx Y φ a q →
      Real.log Y ^ 3 < N q →
      ‖∑ᶠ y ∈ triBall Y, (rho Q y : ℂ) * e (ip φ y)‖
        ≤ C * Real.exp (-1 / (20 * γ)) * VQ Q * Y

/-- `ds:eq:smallq` together with `|c_𝓡(a/q)|/|𝓡| ≤ N(q)^{-1/2}`: if `φ = a/q + β` as in
`ds:eq:dirichlet` and `N(q) ≤ (log Y)³`, then
`|∑_{0 < N(y) ≤ Y} ρ_𝒬(y) e(⟨φ, y⟩)| ≤ V_𝒬 |J(β, Y)| N(q)^{-1/2} + C e^{-1/(20γ)} V_𝒬 Y`. -/
def SmallDenominatorBound : Prop :=
  ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 560 → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ z : ℝ, 2 ≤ z → z ≤ Y ^ (2 * γ) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ (p : ℝ) < z) → ∀ φ a q : ℂ, Approx Y φ a q →
      N q ≤ Real.log Y ^ 3 →
      ‖∑ᶠ y ∈ triBall Y, (rho Q y : ℂ) * e (ip φ y)‖
        ≤ 2 / Real.sqrt 3 * (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
          + C * Real.exp (-1 / (20 * γ)) * VQ Q * Y

/-! ## The conclusion of the proof -/

theorem VQ_nonneg (Q : Finset ℕ) : 0 ≤ VQ Q :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- The subsection "Conclusion" of `ds:sec:proofR`, with Dirichlet approximation and the trivial
bound for `J` as hypotheses. -/
theorem lemmaR_of_aux (hD : DirichletEis) (hJ : JTrivial) (hI : SieveUpperBound)
    (hL : LargeDenominatorBound) (hS : SmallDenominatorBound) (hB : BesselDecay) : LemmaR := by
  obtain ⟨Ci, hI⟩ := hI
  obtain ⟨Cl, hL⟩ := hL
  obtain ⟨Cs, hS⟩ := hS
  set C0 := max (max |Ci| |Cl|) (max |Cs| Real.pi) with hC0
  have hCi0 : Ci ≤ C0 := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCl0 : Cl ≤ C0 := (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCs0 : Cs ≤ C0 := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCpi : Real.pi ≤ C0 := (le_max_right _ _).trans (le_max_right _ _)
  have hC01 : 1 ≤ C0 := by have := Real.pi_gt_three; linarith
  set C := 2 * C0 with hC
  have hCC : C0 ≤ C := by rw [hC]; linarith
  have hCi : Ci ≤ C := hCi0.trans hCC
  have hCl : Cl ≤ C := hCl0.trans hCC
  have hCs : Cs ≤ C := hCs0.trans hCC
  have hC1 : 1 ≤ C := hC01.trans hCC
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs3' : 2 / Real.sqrt 3 ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨C, fun γ hγ hγ' => ?_⟩
  obtain ⟨Yi, hI⟩ := hI γ hγ hγ'
  obtain ⟨Yl, hL⟩ := hL γ hγ hγ'
  obtain ⟨Ys, hS⟩ := hS γ hγ hγ'
  refine ⟨max (max Yi Yl) (max Ys 1), fun Q₁ K₁ hQ₁ hK₁ Y hY z hz hzY Q hQ φ => ?_⟩
  have hYi : Yi ≤ Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hY
  have hYl : Yl ≤ Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hY
  have hYs : Ys ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY1 : 1 ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY
  have hY0 : 0 < Y := by linarith
  set δ := Real.exp (-1 / (20 * γ)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hV := VQ_nonneg Q
  have hVY : 0 ≤ VQ Q * Y := mul_nonneg hV hY0.le
  have hQpow : 0 < Q₁ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hKpow : 0 < K₁ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨?_, fun hφ => ?_⟩
  · -- part (i)
    refine (hI Y hYi z hz hzY Q hQ).trans ?_
    have : 2 * Real.pi / Real.sqrt 3 * (1 + Ci * δ) ≤ 2 * Real.pi / Real.sqrt 3 * (1 + C * δ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul_of_nonneg_right hCi hδ0.le
      linarith
    calc 2 * Real.pi / Real.sqrt 3 * (1 + Ci * δ) * VQ Q * Y
          = 2 * Real.pi / Real.sqrt 3 * (1 + Ci * δ) * (VQ Q * Y) := by ring
      _ ≤ 2 * Real.pi / Real.sqrt 3 * (1 + C * δ) * (VQ Q * Y) :=
          mul_le_mul_of_nonneg_right this hVY
      _ = _ := by ring
  · -- part (ii)
    have hLpos : 1 ≤ Lpar Y := by
      unfold Lpar
      rw [Nat.one_le_floor_iff]
      exact Real.one_le_rpow hY1 (by norm_num)
    obtain ⟨a, q, hap⟩ := hD (Lpar Y) φ hLpos
    have hap' : Approx Y φ a q := hap
    obtain ⟨ha, hq, hq0, -, -, -⟩ := hap
    have hNq : 1 ≤ N q := gauss_one_le_N hq hq0
    by_cases hbig : Real.log Y ^ 3 < N q
    · -- large denominators
      refine (hL Y hYl z hz hzY Q hQ φ a q hap' hbig).trans ?_
      have h1 : Cl * δ ≤ C * (δ + Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hCl hδ0.le
        nlinarith
      calc Cl * δ * VQ Q * Y = Cl * δ * (VQ Q * Y) := by ring
        _ ≤ C * (δ + Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * (VQ Q * Y) :=
          mul_le_mul_of_nonneg_right h1 hVY
        _ = _ := by ring
    · -- small denominators
      push Not at hbig
      refine (hS Y hYs z hz hzY Q hQ φ a q hap' hbig).trans ?_
      have hmain : ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
          ≤ C0 * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y := by
        by_cases hqQ : N q ≤ Q₁
        · -- `N(q) ≤ Q₁`: then `|β| > K₁/√Y`
          have hβ : K₁ / Real.sqrt Y < ‖φ - a / q‖ := by
            by_contra hcon
            push Not at hcon
            exact hφ ⟨a, ha, q, hq, by linarith, hqQ, hcon⟩
          have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
          have hβ0 : φ - a / q ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hβ
            have : 0 < K₁ / Real.sqrt Y := div_pos (by linarith) hsY
            linarith
          have ht : K₁ < ‖φ - a / q‖ * Real.sqrt Y := by
            rwa [div_lt_iff₀ hsY] at hβ
          have h1 := hB (φ - a / q) Y hβ0 hY0
          have h2 : (‖φ - a / q‖ * Real.sqrt Y) ^ (-(3 / 2 : ℝ)) ≤ K₁ ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) ht.le (by norm_num)
          have h3 : (N q) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hNq (by norm_num)
          have h4 : ‖J (φ - a / q) Y‖ ≤ Y * K₁ ^ (-(3 / 2 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hY0.le)
          have h5 : 0 ≤ (N q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
          calc ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
              ≤ (Y * K₁ ^ (-(3 / 2 : ℝ))) * 1 :=
                mul_le_mul h4 h3 h5 (mul_nonneg hY0.le hKpow.le)
            _ ≤ C0 * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y := by
                have : 0 ≤ Y * K₁ ^ (-(3 / 2 : ℝ)) := mul_nonneg hY0.le hKpow.le
                have h6 : 0 ≤ Y * Q₁ ^ (-(1 / 2 : ℝ)) := mul_nonneg hY0.le hQpow.le
                nlinarith
        · -- `Q₁ < N(q)`
          push Not at hqQ
          have h1 := hJ (φ - a / q) Y hY0.le
          have h3 : (N q) ^ (-(1 / 2 : ℝ)) ≤ Q₁ ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hqQ.le (by norm_num)
          have h5 : 0 ≤ (N q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
          calc ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))
              ≤ (Real.pi * Y) * Q₁ ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul h1 h3 h5 (mul_nonneg Real.pi_pos.le hY0.le)
            _ ≤ C0 * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y := by
                have h6 : 0 ≤ Y * Q₁ ^ (-(1 / 2 : ℝ)) := mul_nonneg hY0.le hQpow.le
                have h7 : 0 ≤ Y * K₁ ^ (-(3 / 2 : ℝ)) := mul_nonneg hY0.le hKpow.le
                nlinarith
      have h2 : Cs * δ ≤ C * δ := mul_le_mul_of_nonneg_right hCs hδ0.le
      have hm0 : 0 ≤ ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
      have hm2 : 2 / Real.sqrt 3 * (‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
          ≤ C * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y := by
        calc 2 / Real.sqrt 3 * (‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
            ≤ 2 * (‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hs3' hm0
          _ ≤ 2 * (C0 * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y) := by linarith
          _ = _ := by rw [hC]; ring
      calc 2 / Real.sqrt 3 * (VQ Q * ‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ)))
            + Cs * δ * VQ Q * Y
          = VQ Q * (2 / Real.sqrt 3 * (‖J (φ - a / q) Y‖ * (N q) ^ (-(1 / 2 : ℝ))))
            + Cs * δ * (VQ Q * Y) := by ring
        _ ≤ VQ Q * (C * (Q₁ ^ (-(1 / 2 : ℝ)) + K₁ ^ (-(3 / 2 : ℝ))) * Y)
            + C * δ * (VQ Q * Y) :=
          add_le_add (mul_le_mul_of_nonneg_left hm2 hV) (mul_le_mul_of_nonneg_right h2 hVY)
        _ = _ := by ring

/-! ## Dirichlet approximation in `ℤ[i]` and the trivial bound for `J` -/

theorem fract_close (L : ℕ) (hL : 1 ≤ L) (x y : ℝ)
    (h : ⌊(L : ℝ) * Int.fract x⌋₊ = ⌊(L : ℝ) * Int.fract y⌋₊) :
    |Int.fract x - Int.fract y| ≤ 1 / L := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hx0 : 0 ≤ (L : ℝ) * Int.fract x := mul_nonneg hLp.le (Int.fract_nonneg x)
  have hy0 : 0 ≤ (L : ℝ) * Int.fract y := mul_nonneg hLp.le (Int.fract_nonneg y)
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((L : ℝ) * Int.fract x)
  have b1 := Nat.floor_le hy0
  have b2 := Nat.lt_floor_add_one ((L : ℝ) * Int.fract y)
  rw [h] at a1 a2
  have h1 : |(L : ℝ) * Int.fract x - L * Int.fract y| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [le_div_iff₀ hLp]
  calc |Int.fract x - Int.fract y| * L = |(L : ℝ) * Int.fract x - L * Int.fract y| := by
        rw [← mul_sub, abs_mul, abs_of_pos hLp]; ring
    _ ≤ 1 := h1


theorem sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt3_pos : 0 < Real.sqrt 3 := by positivity

/-- Every `ψ` is `⟨ψ, 1⟩ u₁ + ⟨ψ, ω⟩ u₂` in the basis `u₁, u₂` of the dual lattice. -/
theorem coord_decomp (ψ : ℂ) : ψ = ((ip ψ 1 : ℝ) : ℂ) * u1 + ((ip ψ ω : ℝ) : ℂ) * u2 := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos.ne'
  apply Complex.ext
  · simp [ip, u1, u2, ω]
  · simp [ip, u1, u2, ω]
    field_simp
    nlinarith [h3]

/-- `|x u₁ + y u₂| ≤ 2δ` when `|x|, |y| ≤ δ` (the diameter of a cell of `𝒪⋆`). -/
theorem norm_coord_le {x y δ : ℝ} (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    ‖(x : ℂ) * u1 + (y : ℂ) * u2‖ ≤ 2 * δ := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos.ne'
  have hδ : 0 ≤ δ := (abs_nonneg x).trans hx
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hsq : ‖(x : ℂ) * u1 + (y : ℂ) * u2‖ ^ 2 = 4 / 3 * (x ^ 2 + x * y + y ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [u1, u2]
    field_simp
    nlinarith [h3]
  have h4 : ‖(x : ℂ) * u1 + (y : ℂ) * u2‖ ^ 2 ≤ (2 * δ) ^ 2 := by
    rw [hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) (sub_nonneg.mpr hy'.2),
      mul_nonneg (by linarith : 0 ≤ x + δ) (by linarith : 0 ≤ y + δ),
      mul_nonneg (sub_nonneg.mpr hx'.2) (by linarith : 0 ≤ x + δ),
      mul_nonneg (sub_nonneg.mpr hy'.2) (by linarith : 0 ≤ y + δ)]
  exact (abs_le_of_sq_le_sq' h4 (by linarith)).2

/-- `|m + nω| ≤ √3 L` when `|m|, |n| ≤ L`. -/
theorem norm_tri_le {m n : ℤ} {L : ℝ} (hm : |(m : ℝ)| ≤ L) (hn : |(n : ℝ)| ≤ L) :
    ‖(m : ℂ) + n * ω‖ ≤ Real.sqrt 3 * L := by
  have h3 := sqrt3_sq
  have hL : 0 ≤ L := (abs_nonneg _).trans hm
  have hm' := abs_le.mp hm
  have hn' := abs_le.mp hn
  have h4 : ‖(m : ℂ) + n * ω‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
    rw [← N_eq, N_tri, mul_pow, sq (Real.sqrt 3), h3]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm'.2) (by linarith : 0 ≤ (n : ℝ) + L),
      mul_nonneg (by linarith : 0 ≤ (m : ℝ) + L) (sub_nonneg.mpr hn'.2),
      mul_nonneg (sub_nonneg.mpr hm'.2) (by linarith : 0 ≤ (m : ℝ) + L),
      mul_nonneg (sub_nonneg.mpr hn'.2) (by linarith : 0 ≤ (n : ℝ) + L)]
  exact (abs_le_of_sq_le_sq' h4 (by positivity)).2

/-- `m + nω = 0` only for `m = n = 0`. -/
theorem tri_eq_zero {m n : ℤ} (h : (m : ℂ) + n * ω = 0) : m = 0 ∧ n = 0 := by
  have hN : N ((m : ℂ) + n * ω) = 0 := by rw [h]; simp [N]
  rw [N_tri] at hN
  have hn2 : (n : ℝ) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * (m : ℝ) - n), sq_nonneg (n : ℝ)]
  have hn : (n : ℝ) = 0 := by simpa using hn2
  have hm2 : (m : ℝ) ^ 2 = 0 := by rw [hn] at hN; nlinarith
  have hm : (m : ℝ) = 0 := by simpa using hm2
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩

/-- The pigeonhole step: `q₀ ≠ 0` with `|q₀| ≤ √3 L` and `|q₀ φ - a₀| ≤ 2/L`, `a₀ ∈ 𝒪⋆`. -/
theorem dirichlet_pigeon (L : ℕ) (φ : ℂ) (hL : 1 ≤ L) :
    ∃ a q : ℂ, a ∈ dualTri ∧ q ∈ triLattice ∧ q ≠ 0 ∧ ‖q‖ ≤ Real.sqrt 3 * L ∧
      ‖q * φ - a‖ ≤ 2 / L := by
  set w : ℕ × ℕ → ℂ := fun uv => ((uv.1 : ℂ) + (uv.2 : ℂ) * ω) * φ with hw
  set f : ℕ × ℕ → ℕ × ℕ := fun uv =>
    (⌊(L : ℝ) * Int.fract (ip (w uv) 1)⌋₊, ⌊(L : ℝ) * Int.fract (ip (w uv) ω)⌋₊) with hf
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard : (Finset.range L ×ˢ Finset.range L).card
      < (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).card := by
    simp only [Finset.card_product, Finset.card_range]; nlinarith
  have hmaps : Set.MapsTo f ↑(Finset.range (L + 1) ×ˢ Finset.range (L + 1))
      ↑(Finset.range L ×ˢ Finset.range L) := by
    intro uv _
    have key : ∀ x : ℝ, ⌊(L : ℝ) * Int.fract x⌋₊ < L := fun x => by
      rw [Nat.floor_lt (mul_nonneg hLp.le (Int.fract_nonneg x))]
      calc (L : ℝ) * Int.fract x < L * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one x) hLp
        _ = L := mul_one _
    simp only [hf, Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    exact ⟨key _, key _⟩
  obtain ⟨⟨m1, n1⟩, hp1, ⟨m2, n2⟩, hp2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
  simp only [hf, Prod.mk.injEq] at heq
  have hre := fract_close L hL _ _ heq.1
  have him := fract_close L hL _ _ heq.2
  have hu1 : (m1 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.1
  have hu2 : (m2 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.1
  have hv1 : (n1 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp1.2
  have hv2 : (n2 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hp2.2
  have hu1' : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
  have hu2' : (0 : ℝ) ≤ m2 := Nat.cast_nonneg _
  have hv1' : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have hv2' : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  set a : ℂ := ((⌊ip (w (m1, n1)) 1⌋ - ⌊ip (w (m2, n2)) 1⌋ : ℤ) : ℂ) * u1
    + ((⌊ip (w (m1, n1)) ω⌋ - ⌊ip (w (m2, n2)) ω⌋ : ℤ) : ℂ) * u2 with ha
  set q : ℂ := (((m1 : ℤ) - m2 : ℤ) : ℂ) + (((n1 : ℤ) - n2 : ℤ) : ℂ) * ω with hq
  have hqφ : q * φ = w (m1, n1) - w (m2, n2) := by
    simp only [hq, hw]; push_cast; ring
  refine ⟨a, q, mem_dualTri_iff_coord.mpr ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨e1, e2⟩ := tri_eq_zero h0
    exact hne (by
      have e1' : m1 = m2 := by omega
      have e2' : n1 = n2 := by omega
      rw [e1', e2'])
  · refine norm_tri_le ?_ ?_
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith
  · have h1 := coord_decomp (w (m1, n1))
    have h2 := coord_decomp (w (m2, n2))
    have e1 : q * φ - a
        = ((Int.fract (ip (w (m1, n1)) 1) - Int.fract (ip (w (m2, n2)) 1) : ℝ) : ℂ) * u1
          + ((Int.fract (ip (w (m1, n1)) ω) - Int.fract (ip (w (m2, n2)) ω) : ℝ) : ℂ) * u2 := by
      rw [hqφ, ha]
      unfold Int.fract
      push_cast
      linear_combination h1 - h2
    rw [e1]
    have := norm_coord_le hre him
    calc _ ≤ 2 * (1 / (L : ℝ)) := this
      _ = 2 / L := by ring

/-- **Dirichlet approximation in `ℤ[ω]`** (`ds:eq:dirichlet` with the changes of `ds:sec:eis`). -/
theorem dirichlet_eis : DirichletEis := by
  intro L φ hL
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  let P : ℂ → ℂ → Prop := fun a q => a ∈ dualTri ∧ q ∈ triLattice ∧ q ≠ 0 ∧
    ‖q‖ ≤ Real.sqrt 3 * L ∧ ‖φ - a / q‖ ≤ 2 / (L * ‖q‖)
  have hex : ∃ n : ℕ, ∃ a q, P a q ∧ natNorm q = n := by
    obtain ⟨a, q, ha, hq, hq0, hqL, h⟩ := dirichlet_pigeon L φ hL
    refine ⟨_, a, q, ⟨ha, hq, hq0, hqL, ?_⟩, rfl⟩
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have e1 : φ - a / q = (q * φ - a) / q := by field_simp
    rw [e1, norm_div, div_le_div_iff₀ hqn (mul_pos hLp hqn)]
    have h' := (le_div_iff₀ hLp).mp h
    nlinarith
  obtain ⟨a, q, ⟨ha, hq, hq0, hqL, hβ⟩, hmin⟩ := Nat.find_spec hex
  refine ⟨a, q, ha, hq, hq0, ?_, hqL, hβ⟩
  rintro g hg ⟨a', ha', rfl⟩ ⟨q', hq', rfl⟩
  by_contra hN1
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hq0
  have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
  have hNg : 2 ≤ N g := by
    have h1 := gauss_one_le_N hg hg0
    rw [← natNorm_eq hg] at h1 hN1 ⊢
    have h2 : 1 ≤ natNorm g := by exact_mod_cast h1
    have h3 : natNorm g ≠ 1 := by intro h; apply hN1; rw [h]; simp
    have h4 : 2 ≤ natNorm g := by omega
    exact_mod_cast h4
  have hNq' := gauss_one_le_N hq' hq'0
  have hlt : natNorm q' < natNorm (g * q') := by
    have : (natNorm q' : ℝ) < natNorm (g * q') := by
      rw [natNorm_eq hq', natNorm_eq (gauss_mul hg hq'), N_mul]; nlinarith
    exact_mod_cast this
  have hg1 : 1 ≤ ‖g‖ := by
    rw [N_eq] at hNg
    nlinarith [norm_nonneg g]
  have hq'n : 0 < ‖q'‖ := norm_pos_iff.mpr hq'0
  have hle : ‖q'‖ ≤ ‖g * q'‖ := by
    rw [norm_mul]; nlinarith
  refine Nat.find_min hex (by rw [← hmin]; exact hlt) ⟨a', q', ⟨ha', hq', hq'0, ?_, ?_⟩, rfl⟩
  · exact hle.trans hqL
  · rw [mul_div_mul_left _ _ hg0] at hβ
    refine hβ.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hLp hq'n)
      (mul_le_mul_of_nonneg_left hle hLp.le)

/-! ## Lattice points in a disc -/

/-- The half-open rectangle of width `1` and height `√3/2` centred at `g`; for `g ∈ ℤ[ω]` these
rectangles tile the plane (the rows of `ℤ[ω]` are at distance `√3/2`). -/
def usq (g : ℂ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico (g.re - 1 / 2) (g.re + 1 / 2) ×ˢ
      Set.Ico (g.im - Real.sqrt 3 / 4) (g.im + Real.sqrt 3 / 4))

theorem mem_usq {g u : ℂ} : u ∈ usq g ↔
    (g.re - 1 / 2 ≤ u.re ∧ u.re < g.re + 1 / 2) ∧
      (g.im - Real.sqrt 3 / 4 ≤ u.im ∧ u.im < g.im + Real.sqrt 3 / 4) := by
  simp only [usq, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
    Complex.measurableEquivRealProd_apply]

theorem usq_measurable (g : ℂ) : MeasurableSet (usq g) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem volume_usq (g : ℂ) : volume (usq g) = ENNReal.ofReal (Real.sqrt 3 / 2) := by
  rw [usq, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  rw [show g.re + 1 / 2 - (g.re - 1 / 2) = 1 by ring,
    show g.im + Real.sqrt 3 / 4 - (g.im - Real.sqrt 3 / 4) = Real.sqrt 3 / 2 by ring]
  simp

theorem sqrt3_lt_two : Real.sqrt 3 < 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem one_lt_sqrt3 : 1 < Real.sqrt 3 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem norm_le_one_of_mem_usq {g u : ℂ} (h : u ∈ usq g) : ‖u - g‖ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_usq.mp h
  have hs3 := sqrt3_lt_two
  refine (Complex.norm_le_sqrt_two_mul_max _).trans ?_
  have hm : max |(u - g).re| |(u - g).im| ≤ 1 / 2 := by
    refine max_le ?_ ?_
    · rw [Complex.sub_re, abs_le]; constructor <;> linarith
    · rw [Complex.sub_im, abs_le]; constructor <;> linarith
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc Real.sqrt 2 * max |(u - g).re| |(u - g).im| ≤ 2 * (1 / 2) :=
        mul_le_mul hs hm (le_max_of_le_left (abs_nonneg _)) (by norm_num)
    _ = 1 := by norm_num

theorem tri_re (a b : ℤ) : ((a : ℂ) + b * ω).re = a - b / 2 := by simp [ω]; ring

theorem tri_im (a b : ℤ) : ((a : ℂ) + b * ω).im = b * (Real.sqrt 3 / 2) := by simp [ω]

theorem usq_disjoint {g g' : ℂ} (hg : g ∈ triLattice) (hg' : g' ∈ triLattice) (hne : g ≠ g') :
    Disjoint (usq g) (usq g') := by
  rw [Set.disjoint_left]
  intro u hu hu'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_usq.mp hu
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := mem_usq.mp hu'
  obtain ⟨a, b, rfl⟩ := hg
  obtain ⟨a', b', rfl⟩ := hg'
  rw [tri_re] at h1 h2 h1' h2'
  rw [tri_im] at h3 h4 h3' h4'
  have hs := sqrt3_pos
  have hb : b = b' := by
    have e1 : (b : ℝ) < b' + 1 := by nlinarith
    have e2 : (b' : ℝ) < b + 1 := by nlinarith
    have e1' : b < b' + 1 := by exact_mod_cast e1
    have e2' : b' < b + 1 := by exact_mod_cast e2
    omega
  subst hb
  have ha : a = a' := by
    have e1 : (a : ℝ) < a' + 1 := by linarith
    have e2 : (a' : ℝ) < a + 1 := by linarith
    have e1' : a < a' + 1 := by exact_mod_cast e1
    have e2' : a' < a + 1 := by exact_mod_cast e2
    omega
  exact hne (by rw [ha])

/-- Every point lies in the rectangle of an Eisenstein integer. -/
theorem exists_usq (u : ℂ) : ∃ g ∈ triLattice, u ∈ usq g := by
  have hs := sqrt3_pos
  set b : ℤ := ⌊2 * u.im / Real.sqrt 3 + 1 / 2⌋ with hb
  set a : ℤ := ⌊u.re + (b : ℝ) / 2 + 1 / 2⌋ with ha
  refine ⟨(a : ℂ) + (b : ℂ) * ω, ⟨_, _, rfl⟩, ?_⟩
  rw [mem_usq, tri_re, tri_im]
  have h1 := Int.floor_le (u.re + (b : ℝ) / 2 + 1 / 2)
  have h2 := Int.lt_floor_add_one (u.re + (b : ℝ) / 2 + 1 / 2)
  have h3 := Int.floor_le (2 * u.im / Real.sqrt 3 + 1 / 2)
  have h4 := Int.lt_floor_add_one (2 * u.im / Real.sqrt 3 + 1 / 2)
  rw [← ha] at h1 h2
  rw [← hb] at h3 h4
  have e : 2 * u.im / Real.sqrt 3 * Real.sqrt 3 = 2 * u.im := by field_simp
  refine ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

/-- **Lattice points in a disc**: `|(√3/2) #{g ∈ ℤ[ω] : |g - w| ≤ ρ} - π ρ²| ≤ π (2ρ + 1)`, for
every centre `w`. -/
theorem gauss_circle (w : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (T : Finset ℂ)
    (hT : ∀ g, g ∈ T ↔ g ∈ triLattice ∧ ‖g - w‖ ≤ ρ) :
    |Real.sqrt 3 / 2 * (T.card : ℝ) - Real.pi * ρ ^ 2| ≤ Real.pi * (2 * ρ + 1) := by
  have hs3 := sqrt3_pos
  have hvol : volume (⋃ g ∈ T, usq g) = ENNReal.ofReal (Real.sqrt 3 / 2 * (T.card : ℝ)) := by
    rw [measure_biUnion_finset (fun g hg g' hg' hne =>
      usq_disjoint ((hT g).mp hg).1 ((hT g').mp hg').1 hne) (fun g _ => usq_measurable g)]
    simp only [volume_usq, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
  have hup : (⋃ g ∈ T, usq g) ⊆ Metric.closedBall w (ρ + 1) := by
    intro u hu
    simp only [Set.mem_iUnion] at hu
    obtain ⟨g, hg, hug⟩ := hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := norm_le_one_of_mem_usq hug
    have h2 := ((hT g).mp hg).2
    calc ‖u - w‖ = ‖(u - g) + (g - w)‖ := by ring_nf
      _ ≤ ‖u - g‖ + ‖g - w‖ := norm_add_le _ _
      _ ≤ ρ + 1 := by linarith
  have hlow : Metric.closedBall w (ρ - 1) ⊆ ⋃ g ∈ T, usq g := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    obtain ⟨g, hg, hug⟩ := exists_usq u
    simp only [Set.mem_iUnion]
    refine ⟨g, (hT g).mpr ⟨hg, ?_⟩, hug⟩
    have h1 := norm_le_one_of_mem_usq hug
    calc ‖g - w‖ = ‖(u - w) - (u - g)‖ := by ring_nf
      _ ≤ ‖u - w‖ + ‖u - g‖ := norm_sub_le _ _
      _ ≤ ρ := by linarith
  have h1 : Real.sqrt 3 / 2 * (T.card : ℝ) ≤ Real.pi * (ρ + 1) ^ 2 := by
    have := measure_mono (μ := volume) hup
    rw [hvol, Complex.volume_closedBall] at this
    have h := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) this
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith)] at h
    simpa [mul_comm] using h
  have h2 : Real.pi * (ρ - 1) ^ 2 ≤ Real.sqrt 3 / 2 * (T.card : ℝ) ∨ ρ < 1 := by
    by_cases hρ1 : ρ < 1
    · exact Or.inr hρ1
    · left
      push Not at hρ1
      have := measure_mono (μ := volume) hlow
      rw [hvol, Complex.volume_closedBall] at this
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by linarith)] at h
      simpa [mul_comm] using h
  have hpi := Real.pi_pos
  rw [abs_le]
  constructor
  · rcases h2 with h2 | h2
    · nlinarith
    · have : (0 : ℝ) ≤ Real.sqrt 3 / 2 * T.card := by positivity
      nlinarith
  · nlinarith

/-! ## Lattice points with `d ∣ N(y)` -/

/-- The Gaussian integers `y` with `0 < N(y) ≤ Y`, as a finite set. -/
def ballFin (Y : ℝ) : Finset ℂ := (triBall_fin Y).toFinset

/-- The coordinates of `y = co1 y + co2 y · ω`. -/
def co1 (y : ℂ) : ℝ := y.re + y.im / Real.sqrt 3

/-- The coordinates of `y = co1 y + co2 y · ω`. -/
def co2 (y : ℂ) : ℝ := 2 * y.im / Real.sqrt 3

theorem co1_tri (a b : ℤ) : co1 ((a : ℂ) + b * ω) = a := by
  have h3 := sqrt3_sq
  have h0 := sqrt3_pos.ne'
  rw [co1, tri_re, tri_im]; field_simp; nlinarith

theorem co2_tri (a b : ℤ) : co2 ((a : ℂ) + b * ω) = b := by
  have h0 := sqrt3_pos.ne'
  rw [co2, tri_im]; field_simp

/-- The norm form `r² - rs + s²` on pairs of natural numbers. -/
def nf (rs : ℕ × ℕ) : ℤ := (rs.1 : ℤ) ^ 2 - rs.1 * rs.2 + (rs.2 : ℤ) ^ 2

/-- The residue class of an Eisenstein integer `a + bω` modulo `d`, as a pair in
`{0, …, d-1}²`. -/
def cls (d : ℕ) (y : ℂ) : ℕ × ℕ := ((⌊co1 y⌋ % (d : ℤ)).toNat, (⌊co2 y⌋ % (d : ℤ)).toNat)

theorem cls_mem {d : ℕ} (hd : 1 ≤ d) (y : ℂ) : cls d y ∈ Finset.range d ×ˢ Finset.range d := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdp : (0 : ℤ) < d := by exact_mod_cast hd
  have h1 := Int.emod_nonneg ⌊co1 y⌋ hd0
  have h2 := Int.emod_lt_of_pos ⌊co1 y⌋ hdp
  have h3 := Int.emod_nonneg ⌊co2 y⌋ hd0
  have h4 := Int.emod_lt_of_pos ⌊co2 y⌋ hdp
  simp only [cls, Finset.mem_product, Finset.mem_range]
  omega

theorem natNorm_tri (a b : ℤ) : (natNorm ((a : ℂ) + b * ω) : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  have h := natNorm_eq (y := (a : ℂ) + b * ω) ⟨a, b, rfl⟩
  rw [N_tri] at h
  exact_mod_cast h

theorem cls_tri (d : ℕ) (a b : ℤ) :
    cls d ((a : ℂ) + b * ω) = ((a % (d : ℤ)).toNat, (b % (d : ℤ)).toNat) := by
  simp [cls, co1_tri, co2_tri]

theorem dvd_natNorm_iff {d : ℕ} (hd : 1 ≤ d) {y : ℂ} (hy : y ∈ triLattice) :
    d ∣ natNorm y ↔ (d : ℤ) ∣ nf (cls d y) := by
  obtain ⟨a, b, rfl⟩ := hy
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn := natNorm_tri a b
  have hr : (((a % (d : ℤ)).toNat : ℕ) : ℤ) = a % d := Int.toNat_of_nonneg (Int.emod_nonneg a hd0)
  have hs : (((b % (d : ℤ)).toNat : ℕ) : ℤ) = b % d := Int.toNat_of_nonneg (Int.emod_nonneg b hd0)
  rw [cls_tri]
  have hmod : (a % d) ^ 2 - (a % d) * (b % d) + (b % d) ^ 2 ≡ a ^ 2 - a * b + b ^ 2 [ZMOD d] :=
    (((Int.mod_modEq a d).pow 2).sub ((Int.mod_modEq a d).mul (Int.mod_modEq b d))).add
      ((Int.mod_modEq b d).pow 2)
  rw [← Int.natCast_dvd_natCast, hn]
  simp only [nf]
  rw [hr, hs, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h => hmod.trans h, fun h => hmod.symm.trans h⟩

/-- The points of the disc in one residue class modulo `d`:
`(2π/√3) Y/d² + O(√Y/d + 1)`. -/
theorem class_count {d : ℕ} (hd : 1 ≤ d) {Y : ℝ} (hY : 0 ≤ Y) (r s : ℕ) (hr : r < d)
    (hs : s < d) :
    |(((ballFin Y).filter fun y => cls d y = (r, s)).card : ℝ)
        - 2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2|
      ≤ 2 * Real.pi * (2 * (Real.sqrt Y / d) + 1) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  set c0 : ℂ := (r : ℂ) + (s : ℂ) * ω with hc0
  set w : ℂ := -c0 / d with hw
  set ρ : ℝ := Real.sqrt Y / d with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Real.sqrt_nonneg _) hdR.le
  let φ : ℂ → ℂ := fun g => c0 + d * g
  have hφ : ∀ g, φ g = d * (g - w) := fun g => by simp only [φ, hw]; field_simp; ring
  have hφn : ∀ g, ‖φ g‖ = d * ‖g - w‖ := fun g => by
    rw [hφ, norm_mul]; simp
  have hφinj : Function.Injective φ := fun g g' h => by
    have : (d : ℂ) * g = d * g' := add_left_cancel h
    exact mul_left_cancel₀ hdC this
  have hfin : {g : ℂ | g ∈ triLattice ∧ ‖g - w‖ ≤ ρ}.Finite := by
    refine (latticeDisc_tri_finite (ρ + ‖w‖)).subset ?_
    rintro g ⟨hg, h⟩
    refine ⟨hg, ?_⟩
    calc ‖g‖ = ‖(g - w) + w‖ := by ring_nf
      _ ≤ ‖g - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ρ + ‖w‖ := by linarith
  set T := hfin.toFinset with hTdef
  have hT : ∀ g, g ∈ T ↔ g ∈ triLattice ∧ ‖g - w‖ ≤ ρ := fun g => Set.Finite.mem_toFinset _
  have hcirc := gauss_circle w hρ0 T hT
  have hρ2 : ρ ^ 2 = Y / (d : ℝ) ^ 2 := by rw [hρ, div_pow, Real.sq_sqrt hY]
  have himage : ((ballFin Y).filter fun y => cls d y = (r, s))
      = (T.filter fun g => φ g ≠ 0).image φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hyB, hcls⟩
      obtain ⟨hyL, hy0, hyY⟩ := (Set.Finite.mem_toFinset _).mp hyB
      obtain ⟨a, b, rfl⟩ := hyL
      have hcls' : ((a % (d : ℤ)).toNat, (b % (d : ℤ)).toNat) = (r, s) := by
        rw [← hcls, cls_tri]
      rw [Prod.mk.injEq] at hcls'
      have hra : a % (d : ℤ) = r := by
        have := Int.toNat_of_nonneg (Int.emod_nonneg a hdZ)
        rw [hcls'.1] at this; exact this.symm
      have hsb : b % (d : ℤ) = s := by
        have := Int.toNat_of_nonneg (Int.emod_nonneg b hdZ)
        rw [hcls'.2] at this; exact this.symm
      have ha' : (a : ℂ) = (r : ℂ) + (d : ℂ) * ((a / (d : ℤ) : ℤ) : ℂ) := by
        have h := Int.mul_ediv_add_emod a d
        rw [hra] at h
        have h2 := congrArg (Int.cast : ℤ → ℂ) h
        push_cast at h2
        linear_combination (-1 : ℂ) * h2
      have hb' : (b : ℂ) = (s : ℂ) + (d : ℂ) * ((b / (d : ℤ) : ℤ) : ℂ) := by
        have h := Int.mul_ediv_add_emod b d
        rw [hsb] at h
        have h2 := congrArg (Int.cast : ℤ → ℂ) h
        push_cast at h2
        linear_combination (-1 : ℂ) * h2
      set g : ℂ := ((a / (d : ℤ) : ℤ) : ℂ) + ((b / (d : ℤ) : ℤ) : ℂ) * ω with hg
      have hφg : φ g = (a : ℂ) + b * ω := by
        simp only [φ, hg, hc0]
        linear_combination (-1 : ℂ) * ha' - ω * hb'
      have hyne : (a : ℂ) + b * ω ≠ 0 := fun h0 => by
        rw [h0] at hy0; simp [N] at hy0
      refine ⟨g, ⟨(hT g).mpr ⟨⟨_, _, rfl⟩, ?_⟩, by rw [hφg]; exact hyne⟩, hφg⟩
      have h1 : (d : ℝ) * ‖g - w‖ ≤ Real.sqrt Y := by
        rw [← hφn, hφg]
        rw [N_eq] at hyY
        exact Real.le_sqrt_of_sq_le hyY
      rw [hρ, le_div_iff₀ hdR]; linarith
    · rintro ⟨g, ⟨hgT, hg0⟩, rfl⟩
      obtain ⟨⟨m, n, rfl⟩, hgw⟩ := (hT g).mp hgT
      have hφtri : φ ((m : ℂ) + n * ω)
          = (((r : ℤ) + d * m : ℤ) : ℂ) + (((s : ℤ) + d * n : ℤ) : ℂ) * ω := by
        simp only [φ, hc0]; push_cast; ring
      refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨(r : ℤ) + d * m, (s : ℤ) + d * n, by
        simp only [φ, hc0]; push_cast; ring⟩, ?_, ?_⟩, ?_⟩
      · exact lt_of_le_of_ne (by rw [N_eq]; positivity) (fun h => hg0 (N_eq_zero.mp h.symm))
      · rw [N_eq, hφn]
        have : (d : ℝ) * ‖(m : ℂ) + n * ω - w‖ ≤ d * ρ :=
          mul_le_mul_of_nonneg_left hgw hdR.le
        have h2 : (d * ρ) ^ 2 = Y := by rw [mul_pow, hρ2]; field_simp
        rw [← h2]
        exact pow_le_pow_left₀ (by positivity) this 2
      · rw [hφtri, cls_tri]
        rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hs)]
        simp
  rw [himage, Finset.card_image_of_injective _ hφinj]
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun g => φ g ≠ 0)
  have hle1 : (T.filter fun g => ¬ φ g ≠ 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro g hg g' hg'
    have h1 := (Finset.mem_filter.mp hg).2
    have h2 := (Finset.mem_filter.mp hg').2
    push Not at h1 h2
    exact hφinj (h1.trans h2.symm)
  have hA : ((T.filter fun g => φ g ≠ 0).card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hB : (T.card : ℝ) - 1 ≤ ((T.filter fun g => φ g ≠ 0).card : ℝ) := by
    have h1 : T.card ≤ (T.filter fun g => φ g ≠ 0).card + 1 := by omega
    have h2 : (T.card : ℝ) ≤ ((T.filter fun g => φ g ≠ 0).card : ℝ) + 1 := by exact_mod_cast h1
    linarith
  rw [hρ2] at hcirc
  have hs3 := sqrt3_pos
  have hs3' := one_lt_sqrt3
  have key : |(T.card : ℝ) - 2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2|
      ≤ 2 * Real.pi * (2 * ρ + 1) := by
    have e : (T.card : ℝ) - 2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2
        = 2 / Real.sqrt 3 * (Real.sqrt 3 / 2 * T.card - Real.pi * (Y / (d : ℝ) ^ 2)) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt 3)]
    have h23 : 2 / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ hs3]; linarith
    have hpos : 0 ≤ Real.pi * (2 * ρ + 1) := by have := Real.pi_pos; positivity
    calc 2 / Real.sqrt 3 * |Real.sqrt 3 / 2 * T.card - Real.pi * (Y / (d : ℝ) ^ 2)|
        ≤ 2 / Real.sqrt 3 * (Real.pi * (2 * ρ + 1)) :=
          mul_le_mul_of_nonneg_left hcirc (by positivity)
      _ ≤ 2 * (Real.pi * (2 * ρ + 1)) := mul_le_mul_of_nonneg_right h23 hpos
      _ = _ := by ring
  have hc := abs_le.mp key
  rw [abs_le]
  constructor <;> linarith [hc.1, hc.2]

/-! ## The count of the residue classes with `d ∣ r² + s²` -/

/-- `#{(r, s) ∈ {0, …, d-1}² : d ∣ r² - rs + s²}`. -/
def Zc (d : ℕ) : ℕ :=
  ((Finset.range d ×ˢ Finset.range d).filter fun rs : ℕ × ℕ => (d : ℤ) ∣ nf rs).card

/-- `#{(x, y) ∈ (ℤ/d)² : x² - xy + y² = 0}`. -/
def Zm (d : ℕ) [NeZero d] : ℕ :=
  (Finset.univ.filter fun xy : ZMod d × ZMod d => xy.1 ^ 2 - xy.1 * xy.2 + xy.2 ^ 2 = 0).card

theorem Zc_eq_Zm (d : ℕ) [NeZero d] : Zc d = Zm d := by
  unfold Zc Zm
  refine Finset.card_bij' (fun rs _ => ((rs.1 : ZMod d), (rs.2 : ZMod d)))
    (fun xy _ => (xy.1.val, xy.2.val)) ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (nf (r, s)) d).mpr h.2
    simp only [nf] at this
    push_cast at this
    exact this
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt x, ZMod.val_lt y⟩, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [nf]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact h
  · rintro ⟨r, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt h.1.1, Nat.mod_eq_of_lt h.1.2]
  · rintro ⟨x, y⟩ _
    simp

theorem Zm_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)] (h : m.Coprime n) :
    Zm (m * n) = Zm m * Zm n := by
  unfold Zm
  rw [← Finset.card_product]
  refine Finset.card_equiv (((ZMod.chineseRemainder h).toEquiv.prodCongr
    (ZMod.chineseRemainder h).toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)) ?_
  rintro ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply, Prod.map, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  have h0 : x ^ 2 - x * y + y ^ 2 = 0 ↔ (ZMod.chineseRemainder h) (x ^ 2 - x * y + y ^ 2) = 0 :=
    (map_eq_zero_iff _ (RingEquiv.injective _)).symm
  rw [h0, map_add, map_sub, map_mul, map_pow, map_pow, Prod.ext_iff]
  simp

theorem Zm_prime {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) : Zm p = 2 * p - 1 := by
  obtain ⟨w, hw⟩ := Eis.exists_root_mod p hp
  have hpp : p.Prime := Fact.out
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    have := hpp.two_le
    interval_cases p <;> omega
  have hs : w - w ^ 2 ≠ 0 := by
    intro h
    have : (w - w ^ 2) ^ 2 = -3 := by linear_combination (w ^ 2 - 3 * w + 3) * hw
    rw [h] at this
    apply h3
    linear_combination this
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, (w - w ^ 2) * c = 1 := ⟨(w - w ^ 2)⁻¹, mul_inv_cancel₀ hs⟩
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun xy => (xy.1 + w * xy.2, xy.1 + w ^ 2 * xy.2)
      invFun := fun uv => (uv.1 - w * ((uv.1 - uv.2) * c), (uv.1 - uv.2) * c)
      left_inv := by
        rintro ⟨x, y⟩
        ext
        · simp only; linear_combination (-(w * y)) * hc
        · simp only; linear_combination y * hc
      right_inv := by
        rintro ⟨u, v⟩
        ext
        · simp only; ring
        · simp only; linear_combination (-(u - v)) * hc }
  unfold Zm
  have hcard : (Finset.univ.filter fun xy : ZMod p × ZMod p =>
      xy.1 ^ 2 - xy.1 * xy.2 + xy.2 ^ 2 = 0).card
      = (Finset.univ.filter fun uv : ZMod p × ZMod p => uv.1 = 0 ∨ uv.2 = 0).card := by
    refine Finset.card_equiv e ?_
    rintro ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
    rw [← mul_eq_zero]
    have : (x + w * y) * (x + w ^ 2 * y) = x ^ 2 - x * y + y ^ 2 := by
      linear_combination (x * y + (w - 1) * y ^ 2) * hw
    rw [this]
  rw [hcard]
  have hset : (Finset.univ.filter fun uv : ZMod p × ZMod p => uv.1 = 0 ∨ uv.2 = 0)
      = (({0} : Finset (ZMod p)) ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ ({0} : Finset (ZMod p))) := by
    ext ⟨u, v⟩; simp [eq_comm]
  have hinter : ((({0} : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)))
      ∩ (Finset.univ ×ˢ ({0} : Finset (ZMod p)))) = {(0, 0)} := by
    ext ⟨u, v⟩; simp [eq_comm]
  have := Finset.card_union_add_card_inter (({0} : Finset (ZMod p)) ×ˢ
    (Finset.univ : Finset (ZMod p))) (Finset.univ ×ˢ ({0} : Finset (ZMod p)))
  rw [hinter, ← hset] at this
  simp [ZMod.card] at this
  omega

theorem Zc_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    Zc (m * n) = Zc m * Zc n := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [Zc_eq_Zm, Zc_eq_Zm, Zc_eq_Zm, Zm_mul h]

theorem Zc_prime {p : ℕ} (hp : p.Prime) (h4 : p % 3 = 1) : Zc p = 2 * p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Zc_eq_Zm, Zm_prime h4]

theorem Zc_one : Zc 1 = 1 := by simp [Zc, nf]

theorem Zc_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 3 = 1) :
    (Zc (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, (2 * (p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [Zc_one]
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ q % 3 = 1 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      Zc_mul hp.1.ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hS' q hq).1.ne_zero)
        (Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp.1 (hS' q hq).1).mpr (fun h => hpS (h ▸ hq))),
      Nat.cast_mul, ih hS', Zc_prime hp.1 hp.2]
    congr 1
    have := hp.1.two_le
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

/-- The number of residue classes `(r, s)` modulo `d` with `d ∣ r² - rs + s²` is
`∏_{p ∣ d} (2p - 1)`, for `d` a squarefree product of primes `≡ 1 (mod 3)`. -/
def LocalNormCount : Prop :=
  ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 3 = 1) →
    (((Finset.range d ×ˢ Finset.range d).filter
        fun rs : ℕ × ℕ => (d : ℤ) ∣ nf rs).card : ℝ)
      = ∏ p ∈ d.primeFactors, (2 * (p : ℝ) - 1)

/-- For a prime `p ≡ 1 (3)`, with `w² + w + 1 = 0` in `ℤ/p`: `x² - xy + y² = (x + wy)(x + w²y)`,
so there are `2p - 1` solutions; then the Chinese remainder theorem. -/
theorem localNormCount : LocalNormCount := by
  intro d hsq hsplit
  have h := Zc_prod d.primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      hsplit p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h
  exact h

/-- Lattice points with `d ∣ N(y)`: for `d` a squarefree product of split primes,
`#{0 < N(y) ≤ Y : d ∣ N(y)} = (2π/√3) Y g(d) + O(√Y d + d²)`, `g(d) = ∏_{p ∣ d} (2/p - 1/p²)`. -/
def NormDivisorCount : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ d : ℕ, Squarefree d → (∀ p : ℕ, p.Prime → p ∣ d → p % 3 = 1) →
    |(((ballFin Y).filter fun y => d ∣ natNorm y).card : ℝ)
        - 2 * Real.pi / Real.sqrt 3 * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)|
      ≤ C * (Real.sqrt Y * d + (d : ℝ) ^ 2)

/-- `NormDivisorCount` from the count of the residue classes, by `class_count`. -/
theorem normDivisorCount_of (h : LocalNormCount) : NormDivisorCount := by
  refine ⟨4 * Real.pi + 1, fun Y hY d hsq hsplit => ?_⟩
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Z := (Finset.range d ×ˢ Finset.range d).filter
    fun rs : ℕ × ℕ => (d : ℤ) ∣ nf rs with hZ
  set F := (ballFin Y).filter fun y => d ∣ natNorm y with hF
  have hball : ∀ y ∈ ballFin Y, y ∈ triLattice := fun y hy =>
    ((Set.Finite.mem_toFinset _).mp hy).1
  have hmaps : ∀ y ∈ F, cls d y ∈ Z := by
    intro y hy
    obtain ⟨hyB, hdvd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨cls_mem hd y, (dvd_natNorm_iff hd (hball y hyB)).mp hdvd⟩
  have hcard : F.card = ∑ c ∈ Z, ((ballFin Y).filter fun y => cls d y = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun c hc => ?_
    congr 1
    rw [hF, Finset.filter_filter]
    refine Finset.filter_congr fun y hy => ?_
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [dvd_natNorm_iff hd (hball y hy), h]
      exact (Finset.mem_filter.mp hc).2
  have hY0 : 0 ≤ Y := by linarith
  set e := 2 * Real.pi * (2 * (Real.sqrt Y / d) + 1) + 1 with he
  have hclass : ∀ c ∈ Z,
      |(((ballFin Y).filter fun y => cls d y = c).card : ℝ) - 2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2| ≤ e := by
    intro c hc
    obtain ⟨hc1, -⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc1
    exact class_count hd hY0 c.1 c.2 hc1.1 hc1.2
  have hsumabs : |(F.card : ℝ) - Z.card * (2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2)| ≤ Z.card * e := by
    have e1 : (Z.card : ℝ) * (2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2)
        = ∑ _c ∈ Z, 2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : (Z.card : ℝ) * e = ∑ _c ∈ Z, e := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, e1, e2]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hclass)
  have hZcard : (Z.card : ℝ) = ∏ p ∈ d.primeFactors, (2 * (p : ℝ) - 1) := h d hsq hsplit
  have hZle : (Z.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have := Finset.card_filter_le (Finset.range d ×ˢ Finset.range d)
      (fun rs : ℕ × ℕ => (d : ℤ) ∣ nf rs)
    rw [Finset.card_product, Finset.card_range] at this
    have h' : (Z.card : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast this
    rw [sq]; push_cast at h'; exact h'
  have hmain : (Z.card : ℝ) * (2 * Real.pi / Real.sqrt 3 * Y / (d : ℝ) ^ 2)
      = 2 * Real.pi / Real.sqrt 3 * Y * ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) := by
    have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      have := Nat.prod_primeFactors_of_squarefree hsq
      calc (d : ℝ) = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by rw [this]
        _ = _ := Nat.cast_prod _ _
    have hg : ∏ p ∈ d.primeFactors, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2)
        = (∏ p ∈ d.primeFactors, (2 * (p : ℝ) - 1)) / (d : ℝ) ^ 2 := by
      rw [hdprod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
    rw [hg, hZcard]; ring
  rw [← hmain]
  refine hsumabs.trans ?_
  have hsY := Real.sqrt_nonneg Y
  have he0 : 0 ≤ e := by positivity
  have hpi := Real.pi_pos
  calc (Z.card : ℝ) * e ≤ (d : ℝ) ^ 2 * e := mul_le_mul_of_nonneg_right hZle he0
    _ = 4 * Real.pi * (Real.sqrt Y * d) + (2 * Real.pi + 1) * (d : ℝ) ^ 2 := by
        rw [he]; field_simp; ring
    _ ≤ (4 * Real.pi + 1) * (Real.sqrt Y * d + (d : ℝ) ^ 2) := by
        have h1 : 0 ≤ Real.sqrt Y * d := mul_nonneg hsY (by linarith)
        have h2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
        nlinarith


end

end ArithmeticRigidity.PartII.Eis.LemmaRProof
