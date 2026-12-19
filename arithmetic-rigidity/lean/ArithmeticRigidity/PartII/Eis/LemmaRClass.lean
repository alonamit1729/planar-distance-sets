import ArithmeticRigidity.PartII.Eis.LemmaRComplete

/-!
# Part II, Section 5 for `ℤ[ω]`: `ds:eq:classmain` from the sum over one coset

Port of the last part of `PartII/LemmaRTypeI.lean` to the Eisenstein integers.
-/

open Finset

namespace ArithmeticRigidity.PartII.Eis.LemmaRTypeI

open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.Eis.RedProof (dualTri u1 u2 ip_coord mem_dualTri_iff_coord
  mem_dualTri_iff two_div_mul)
open ArithmeticRigidity.PartII.LemmaRTypeI (e_int e_eq_one e_nat_mul orth1 cellSum)
open ArithmeticRigidity.PartII.LemmaRProof (primesIn primorialBelow gMul FundamentalLemma J
  BesselDecay JTrivial J_norm_le MertensProduct gQ)

open _root_.Classical Eis.FibreSums Eis.LemmaRProof

noncomputable section

/-! ## `ds:eq:classmain` from the sum over one coset -/

/-- The factorization with its weights: as `NormFactor`, and in addition `N(α) ∣ d²` and
`∑_{α ∈ A(d)} ε_α/N(α) = g(d)`. -/
def NormFactorW : Prop :=
  ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∃ (A : ℕ → Finset ℂ) (ε : ℕ → ℂ → ℝ),
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ α ∈ A d,
      α ∈ triLattice ∧ 0 < N α ∧ N α ≤ (d : ℝ) ^ 2 ∧ |ε d α| ≤ 1 ∧ natNorm α ∣ d ^ 2) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ d' ∈ (∏ p ∈ Q, p).divisors, d ≠ d' →
      Disjoint (A d) (A d')) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ y ∈ triLattice,
      (if d ∣ natNorm y then (1 : ℝ) else 0) = ∑ α ∈ A d, ε d α * (if Dv α y then 1 else 0)) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∑ α ∈ A d, ε d α / N α = gMul (gQ Q) d)

theorem normFactorW : NormFactorW := by
  intro Q hQ
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hPF : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
  have hsqP : Squarefree (∏ p ∈ Q, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q, p)
    rwa [hPF] at this
  have hdiv : ∀ d ∈ (∏ p ∈ Q, p).divisors,
      Squarefree d ∧ (∀ p ∈ d.primeFactors, IsSplit p) ∧ 0 < d ∧ d.primeFactors ⊆ Q := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hsub : d.primeFactors ⊆ Q := by
      rw [← hPF]; exact Nat.primeFactors_mono hdvd (Nat.mem_divisors.mp hd).2
    exact ⟨Squarefree.squarefree_of_dvd hdvd hsqP, fun p hp => hQ p (hsub hp),
      Nat.pos_of_mem_divisors hd, hsub⟩
  choose! A ε hAε using factor_set
  refine ⟨fun d => A d.primeFactors, fun d => ε d.primeFactors, ?_, ?_, ?_, ?_⟩
  · intro d hd α hα
    obtain ⟨hsq, hsp, hd0, -⟩ := hdiv d hd
    obtain ⟨h1, -⟩ := hAε _ hsp
    rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
    obtain ⟨hl, -, h3, h4⟩ := h1 α hα
    have hpos : 0 < natNorm α := Nat.pos_of_dvd_of_pos h3 (pow_pos hd0 2)
    have hle : natNorm α ≤ d ^ 2 := Nat.le_of_dvd (pow_pos hd0 2) h3
    refine ⟨hl, ?_, ?_, h4, h3⟩
    · rw [← natNorm_eq hl]; exact_mod_cast hpos
    · rw [← natNorm_eq hl]; exact_mod_cast hle
  · intro d hd d' hd' hne
    obtain ⟨hsq, hsp, hd0, -⟩ := hdiv d hd
    obtain ⟨hsq', hsp', hd0', -⟩ := hdiv d' hd'
    obtain ⟨h1, -⟩ := hAε _ hsp
    obtain ⟨h1', -⟩ := hAε _ hsp'
    rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
    rw [Nat.prod_primeFactors_of_squarefree hsq'] at h1'
    refine Finset.disjoint_left.mpr fun α hα hα' => hne ?_
    obtain ⟨-, a2, a3, -⟩ := h1 α hα
    obtain ⟨-, b2, b3, -⟩ := h1' α hα'
    exact Nat.dvd_antisymm ((hsq.dvd_pow_iff_dvd two_ne_zero).mp (a2.trans b3))
      ((hsq'.dvd_pow_iff_dvd two_ne_zero).mp (b2.trans a3))
  · intro d hd y hy
    obtain ⟨hsq, hsp, hd0, -⟩ := hdiv d hd
    obtain ⟨-, h2, -⟩ := hAε _ hsp
    rw [← h2 y hy]
    refine if_congr ⟨fun h p hp => (Nat.dvd_of_mem_primeFactors hp).trans h, fun h => ?_⟩ rfl rfl
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h
  · intro d hd
    obtain ⟨hsq, hsp, hd0, hsub⟩ := hdiv d hd
    obtain ⟨h1, -, h3⟩ := hAε _ hsp
    have e1 : ∑ α ∈ A d.primeFactors, ε d.primeFactors α / N α
        = ∑ α ∈ A d.primeFactors, ε d.primeFactors α / (natNorm α : ℝ) :=
      Finset.sum_congr rfl fun α hα => by rw [natNorm_eq (h1 α hα).1]
    rw [e1, h3]
    unfold gMul
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold gQ
    rw [if_pos (hsub hp)]

/-- The sum over one coset `{y ≡ ξ (ℓ), α ∣ y}` of the lattice `αℓ ℤ[i]` (before
`ds:eq:classmain`): `∑_{0 < N(y) ≤ Y, y ≡ ξ (ℓ), α ∣ y} e(⟨β, y⟩)
= J(β, Y)/(N(α) ℓ²) + O((√Y + Y|β|)/(|α| ℓ) + 1)`, when `N(α)` is prime to `ℓ` and
`|α| ℓ ≤ √Y`. -/
def CosetSum : Prop :=
  ∃ C : ℝ, ∀ (Y : ℝ) (β α : ℂ) (ℓ : ℕ) (x : ℕ × ℕ), 1 ≤ ℓ →
    x ∈ Finset.range ℓ ×ˢ Finset.range ℓ →
    α ∈ triLattice → α ≠ 0 → Nat.Coprime (natNorm α) ℓ → ‖α‖ * ℓ ≤ Real.sqrt Y →
    ‖∑ y ∈ ((ballFin Y).filter (fun y => cls ℓ y = x)).filter (fun y => Dv α y), e (ip β y)
        - JE β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2)‖
      ≤ C * (Real.sqrt Y + Y * ‖β‖) / (‖α‖ * ℓ) + 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem classMain_of (hCo : CosetSum) : ClassMain := by
  obtain ⟨C₀, hCo⟩ := hCo
  refine ⟨1000000 * |C₀| + 1600000000, 2 ^ 400, fun Y hY lam hlam hsupp Q' hQ' ℓ hℓ1 hℓle hQ'd
    β hβ x hx => ?_⟩
  have hY0 : (0 : ℝ) < Y := lt_of_lt_of_le (by positivity) hY
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Y ^ (1 / 400 : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ Real.rpow_pos_of_pos hY0 _
  have hYD : Y = D ^ 400 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD2 : 2 ≤ D := by
    by_contra hc
    push Not at hc
    have : D ^ 400 < 2 ^ 400 := pow_lt_pow_left₀ hc hD0.le (by norm_num)
    linarith
  have hD1 : 1 ≤ D := by linarith
  have hY10 : Y ^ (1 / 10 : ℝ) = D ^ 40 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hY8 : Y ^ (-(1 / 8 : ℝ)) = 1 / D ^ 50 := by
    rw [Real.rpow_neg hY0.le, one_div]
    congr 1
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hY391 : Y ^ (391 / 400 : ℝ) = D ^ 391 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hsqY : Real.sqrt Y = D ^ 200 := by
    rw [hYD, show D ^ 400 = (D ^ 200) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlogY : Real.log Y = 400 * Real.log D := by
    rw [hYD, Real.log_pow]; norm_num
  have hlogD0 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hlogD : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hD26 : (64000000 : ℝ) ≤ D ^ 26 := by
    calc (64000000 : ℝ) ≤ 2 ^ 26 := by norm_num
      _ ≤ D ^ 26 := pow_le_pow_left₀ (by norm_num) hD2 26
  have hℓD : (ℓ : ℝ) ≤ D ^ 29 := by
    have h1 : Real.log Y ^ 3 ≤ (400 * D) ^ 3 := by
      rw [hlogY]; exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (400 * D) ^ 3 = 64000000 * D ^ 3 := by ring
    have h3 : 64000000 * D ^ 3 ≤ D ^ 26 * D ^ 3 :=
      mul_le_mul_of_nonneg_right hD26 (by positivity)
    have h4 : D ^ 26 * D ^ 3 = D ^ 29 := by ring
    linarith
  have hβD : Y * ‖β‖ ≤ 3 * D ^ 350 := by
    rw [hY8] at hβ
    have h1 : Y * ‖β‖ ≤ Y * (3 * (1 / D ^ 50)) := mul_le_mul_of_nonneg_left hβ hY0.le
    have h2 : Y * (3 * (1 / D ^ 50)) = 3 * D ^ 350 := by
      rw [hYD]; field_simp
    linarith
  obtain ⟨A, ε, hA1, hA2, hA3, hA4⟩ := normFactorW Q' hQ'
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ p ∈ Q', p := ⟨_, rfl⟩
  rw [← hP] at hA1 hA2 hA3 hA4 ⊢
  have hind : ∀ d ∈ P.divisors, ∀ y ∈ triLattice, (if d ∣ natNorm y then (1 : ℂ) else 0)
      = ∑ α ∈ A d, (ε d α : ℂ) * (if Dv α y then (1 : ℂ) else 0) := by
    intro d hd y hy
    have h := congrArg (fun r : ℝ => (r : ℂ)) (hA3 d hd y hy)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
    convert h using 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs <;> simp
  obtain ⟨Bx, hBx⟩ : ∃ Bx : Finset ℂ, Bx = (ballFin Y).filter (fun y => cls ℓ y = x) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℂ → ℂ, U = fun α =>
      ∑ y ∈ Bx.filter (fun y => Dv α y), e (ip β y) := ⟨_, rfl⟩
  rw [← hBx]
  have hS : ∑ y ∈ Bx, ((theta lam Q' y : ℝ) : ℂ) * e (ip β y)
      = ∑ d ∈ P.divisors, (lam d : ℂ) * ∑ α ∈ A d, (ε d α : ℂ) * U α := by
    have h1 : ∀ y ∈ Bx, ((theta lam Q' y : ℝ) : ℂ) * e (ip β y)
        = ∑ d ∈ P.divisors, ∑ α ∈ A d,
            (lam d : ℂ) * (ε d α : ℂ) * (if Dv α y then e (ip β y) else 0) := by
      intro y hy
      rw [hBx] at hy
      have hyl : y ∈ triLattice := (mem_ballFin.mp (Finset.mem_filter.mp hy).1).1
      rw [theta, ← hP, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have e1 : ((if d ∣ natNorm y then lam d else 0 : ℝ) : ℂ)
          = (lam d : ℂ) * (if d ∣ natNorm y then (1 : ℂ) else 0) := by split_ifs <;> simp
      rw [e1, hind d hd y hyl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hU, ← Finset.mul_sum, ← Finset.sum_filter, mul_assoc]
  have hG : ((∑ d ∈ P.divisors, lam d * gMul (gQ Q') d : ℝ) : ℂ)
      = ∑ d ∈ P.divisors, (lam d : ℂ) * ∑ α ∈ A d, (ε d α : ℂ) / (N α : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Complex.ofReal_mul, ← hA4 d hd, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun α _ => by rw [Complex.ofReal_div]
  have hdiff : ∑ y ∈ Bx, ((theta lam Q' y : ℝ) : ℂ) * e (ip β y)
        - JE β Y / (ℓ : ℂ) ^ 2 * ((∑ d ∈ P.divisors, lam d * gMul (gQ Q') d : ℝ) : ℂ)
      = ∑ d ∈ P.divisors, (lam d : ℂ) * ∑ α ∈ A d,
          (ε d α : ℂ) * (U α - JE β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2)) := by
    rw [hS, hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, mul_comm (JE β Y / (ℓ : ℂ) ^ 2) (lam d : ℂ), mul_assoc, ← mul_sub,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hdiff]
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℝ, E = fun α =>
      |C₀| * (4 * D ^ 350) / ℓ * (1 / ‖α‖) + 1 := ⟨_, rfl⟩
  -- facts about the `α`
  have hαf : ∀ d ∈ P.divisors, (d : ℝ) < Y ^ (1 / 10 : ℝ) → ∀ α ∈ A d,
      α ∈ triLattice ∧ α ≠ 0 ∧ 1 ≤ ‖α‖ ∧ ‖α‖ ≤ D ^ 40 ∧
        ‖U α - JE β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2)‖ ≤ E α := by
    intro d hd hdlt α hα
    obtain ⟨hl, hNpos, hNle, -, hdvd⟩ := hA1 d hd α hα
    have hne : α ≠ 0 := fun h => by rw [h] at hNpos; simp [N] at hNpos
    have hN1 := gauss_one_le_N hl hne
    have hα1 : 1 ≤ ‖α‖ := by rw [N_eq] at hN1; nlinarith [norm_nonneg α]
    have hαD : ‖α‖ ≤ D ^ 40 := by
      rw [hY10] at hdlt
      rw [N_eq] at hNle
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : ‖α‖ ^ 2 ≤ (D ^ 40) ^ 2 := hNle.trans (pow_le_pow_left₀ hd0 hdlt.le 2)
      exact (pow_le_pow_iff_left₀ (norm_nonneg α) (by positivity) (by norm_num)).mp this
    have hcop : Nat.Coprime (natNorm α) ℓ := by
      have hdP : d ∣ P := (Nat.mem_divisors.mp hd).1
      have h1 : Nat.Coprime P ℓ := by
        rw [hP]
        exact Nat.Coprime.prod_left fun q hq =>
          (Nat.Prime.coprime_iff_not_dvd (hQ' q hq).1).mpr (hQ'd q hq)
      have h2 : Nat.Coprime d ℓ := Nat.Coprime.coprime_dvd_left hdP h1
      exact Nat.Coprime.coprime_dvd_left hdvd (Nat.Coprime.pow_left 2 h2)
    have hsize : ‖α‖ * ℓ ≤ Real.sqrt Y := by
      rw [hsqY]
      calc ‖α‖ * ℓ ≤ D ^ 40 * D ^ 29 := mul_le_mul hαD hℓD hℓpos.le (by positivity)
        _ = D ^ 69 := by ring
        _ ≤ D ^ 200 := pow_le_pow_right₀ hD1 (by norm_num)
    have h := hCo Y β α ℓ x hℓ1 hx hl hne hcop hsize
    rw [← hBx] at h
    refine ⟨hl, hne, hα1, hαD, ?_⟩
    rw [hU, hE]
    refine h.trans ?_
    have h200 : D ^ 200 ≤ D ^ 350 := pow_le_pow_right₀ hD1 (by norm_num)
    have h1 : C₀ * (Real.sqrt Y + Y * ‖β‖) ≤ |C₀| * (4 * D ^ 350) := by
      have a1 : C₀ * (Real.sqrt Y + Y * ‖β‖) ≤ |C₀| * (Real.sqrt Y + Y * ‖β‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self C₀)
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hY0.le (norm_nonneg _)))
      have a2 : Real.sqrt Y + Y * ‖β‖ ≤ 4 * D ^ 350 := by rw [hsqY]; linarith
      exact a1.trans (mul_le_mul_of_nonneg_left a2 (abs_nonneg _))
    have h2 : C₀ * (Real.sqrt Y + Y * ‖β‖) / (‖α‖ * ℓ) ≤ |C₀| * (4 * D ^ 350) / (‖α‖ * ℓ) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have e3 : |C₀| * (4 * D ^ 350) / (‖α‖ * ℓ) = |C₀| * (4 * D ^ 350) / ℓ * (1 / ‖α‖) := by
      field_simp
    linarith
  obtain ⟨Dd, hDd⟩ : ∃ Dd : Finset ℕ, Dd = P.divisors.filter
      (fun d : ℕ => (d : ℝ) < Y ^ (1 / 10 : ℝ)) := ⟨_, rfl⟩
  have hterm : ∀ d ∈ P.divisors,
      ‖(lam d : ℂ) * ∑ α ∈ A d, (ε d α : ℂ) * (U α - JE β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2))‖
        ≤ if (d : ℝ) < Y ^ (1 / 10 : ℝ) then ∑ α ∈ A d, E α else 0 := by
    intro d hd
    split_ifs with hlt
    · rw [norm_mul]
      have hl : ‖(lam d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hlam d
      have h2 : ‖∑ α ∈ A d, (ε d α : ℂ) * (U α - JE β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2))‖
          ≤ ∑ α ∈ A d, E α := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h3 := (hA1 d hd α hα).2.2.2.1
        have h4 := (hαf d hd hlt α hα).2.2.2.2
        calc |ε d α| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ ≤ E α := by rw [one_mul]; exact h4
      calc ‖(lam d : ℂ)‖ * _ ≤ 1 * ∑ α ∈ A d, E α :=
            mul_le_mul hl h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [hsupp d (not_lt.mp hlt)]; simp
  have hdisj : (Dd : Set ℕ).PairwiseDisjoint A := by
    intro d hd d' hd' hne
    rw [hDd] at hd hd'
    exact hA2 d (Finset.mem_filter.mp hd).1 d' (Finset.mem_filter.mp hd').1 hne
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℂ, S = Dd.biUnion A := ⟨_, rfl⟩
  have hSα : ∀ α ∈ S, α ∈ triLattice ∧ α ≠ 0 ∧ 1 ≤ ‖α‖ ∧ ‖α‖ ≤ D ^ 40 := by
    intro α hα
    rw [hSdef] at hα
    obtain ⟨d, hd, hαd⟩ := Finset.mem_biUnion.mp hα
    rw [hDd] at hd
    obtain ⟨hdP, hdlt⟩ := Finset.mem_filter.mp hd
    obtain ⟨a1, a2, a3, a4, -⟩ := hαf d hdP hdlt α hαd
    exact ⟨a1, a2, a3, a4⟩
  have hD40 : (1 : ℝ) ≤ D ^ 40 := one_le_pow₀ hD1
  have hcardS : (S.card : ℝ) ≤ 25 * D ^ 80 := by
    have hsub : ((S : Finset ℂ) : Set ℂ) ⊆ latticeDisc triLattice (D ^ 40) := fun α hα =>
      ⟨(hSα α hα).1, (hSα α hα).2.2.2⟩
    have h := card_le_of_subset_latticeDisc boxCoords_tri (by positivity) hsub
    nlinarith
  have hinvN : ∑ α ∈ S, 1 / N α ≤ 481200 * D := by
    have h := cellSum (1 / 5) (D ^ 40) S (by norm_num) (by positivity)
      (fun α hα => ⟨by have := (hSα α hα).2.2.1; linarith, (hSα α hα).2.2.2⟩)
      (fun α hα α' hα' hne => by
        have hl := sub_mem_triLattice α (hSα α hα).1 α' (hSα α' hα').1
        have h1 := gauss_one_le_N hl (sub_ne_zero.mpr hne)
        rw [N_eq] at h1
        nlinarith [norm_nonneg (α - α')])
    have h1 : D ^ 40 / (1 / 5) + 1 ≤ Y := by
      have e1 : D ^ 40 / (1 / 5) = 5 * D ^ 40 := by ring
      have h5 : (8 : ℝ) ≤ D ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ D ^ 3 := pow_le_pow_left₀ (by norm_num) hD2 3
      have h6 : D ^ 43 ≤ D ^ 400 := pow_le_pow_right₀ hD1 (by norm_num)
      have h7 : 6 * D ^ 40 ≤ D ^ 3 * D ^ 40 := by nlinarith [pow_pos hD0 40]
      have e7 : D ^ 3 * D ^ 40 = D ^ 43 := (pow_add D 3 40).symm
      rw [e1, hYD]
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = D ^ 40 := ⟨_, rfl⟩
      obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = D ^ 400 := ⟨_, rfl⟩
      obtain ⟨W, hW⟩ : ∃ W : ℝ, W = D ^ 43 := ⟨_, rfl⟩
      rw [← hX] at hD40 h7 e7 ⊢
      rw [e7] at h7
      rw [← hZ] at h6 ⊢
      rw [← hW] at h6 h7
      linarith only [h7, h6, hD40]
    have h2 : Real.log (D ^ 40 / (1 / 5) + 1) ≤ 400 * D := by
      have := Real.log_le_log (by positivity) h1
      rw [hlogY] at this
      linarith
    have e3 : 48 * (1 + Real.log (D ^ 40 / (1 / 5) + 1)) / (1 / 5 : ℝ) ^ 2
        = 1200 * (1 + Real.log (D ^ 40 / (1 / 5) + 1)) := by ring
    rw [e3] at h
    nlinarith
  have hinv : ∑ α ∈ S, 1 / ‖α‖ ≤ 250000 * D ^ 41 := by
    have hpt : ∀ α ∈ S, 1 / ‖α‖ ≤ (1 / D ^ 40 + D ^ 40 * (1 / N α)) / 2 := by
      intro α hα
      have ha : 0 < ‖α‖ := lt_of_lt_of_le one_pos (hSα α hα).2.2.1
      have hR : 0 < D ^ 40 := by positivity
      rw [N_eq, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have e1 : 1 / D ^ 40 + D ^ 40 * (1 / ‖α‖ ^ 2) - 1 / ‖α‖ * 2
          = (‖α‖ - D ^ 40) ^ 2 / (D ^ 40 * ‖α‖ ^ 2) := by
        field_simp; ring
      have h2 : 0 ≤ (‖α‖ - D ^ 40) ^ 2 / (D ^ 40 * ‖α‖ ^ 2) := by positivity
      linarith
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    have h2 : (S.card : ℝ) * (1 / D ^ 40) ≤ 25 * D ^ 40 := by
      have e : (25 : ℝ) * D ^ 40 = 25 * D ^ 80 * (1 / D ^ 40) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hcardS (by positivity)
    have h3 : D ^ 40 * ∑ α ∈ S, 1 / N α ≤ D ^ 40 * (481200 * D) :=
      mul_le_mul_of_nonneg_left hinvN (by positivity)
    have h4 : D ^ 40 ≤ D ^ 41 := pow_le_pow_right₀ hD1 (by norm_num)
    have e5 : D ^ 40 * (481200 * D) = 481200 * D ^ 41 := by ring
    linarith
  have hsumE : ∑ α ∈ S, E α ≤ (1000000 * |C₀| + 1600000000) * D ^ 391 / ℓ := by
    rw [hE, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : 0 ≤ |C₀| * (4 * D ^ 350) / ℓ := by positivity
    have h1 : |C₀| * (4 * D ^ 350) / ℓ * ∑ α ∈ S, 1 / ‖α‖
        ≤ |C₀| * (4 * D ^ 350) / ℓ * (250000 * D ^ 41) := mul_le_mul_of_nonneg_left hinv hc
    have e1 : |C₀| * (4 * D ^ 350) / ℓ * (250000 * D ^ 41) = 1000000 * |C₀| * D ^ 391 / ℓ := by
      field_simp; ring
    have h2 : (S.card : ℝ) ≤ 1600000000 * D ^ 391 / ℓ := by
      rw [le_div_iff₀ hℓpos]
      have h3 : (S.card : ℝ) * ℓ ≤ 25 * D ^ 80 * D ^ 29 :=
        mul_le_mul hcardS hℓD hℓpos.le (by positivity)
      have h4 : D ^ 109 ≤ D ^ 391 := pow_le_pow_right₀ hD1 (by norm_num)
      have e : 25 * D ^ 80 * D ^ 29 = 25 * D ^ 109 := by ring
      nlinarith [pow_pos hD0 391]
    have e2 : (1000000 * |C₀| + 1600000000) * D ^ 391 / ℓ
        = 1000000 * |C₀| * D ^ 391 / ℓ + 1600000000 * D ^ 391 / ℓ := by ring
    rw [e2]
    linarith
  rw [hY391]
  calc ‖∑ d ∈ P.divisors, (lam d : ℂ) * ∑ α ∈ A d,
          (ε d α : ℂ) * (U α - JE β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2))‖
      ≤ ∑ d ∈ P.divisors, (if (d : ℝ) < Y ^ (1 / 10 : ℝ) then ∑ α ∈ A d, E α else 0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ∑ d ∈ Dd, ∑ α ∈ A d, E α := by rw [hDd, Finset.sum_filter]
    _ = ∑ α ∈ S, E α := by rw [hSdef]; exact (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := hsumE

/-- `SmallTypeI` from the sum over one coset. -/
theorem smallTypeI_of_cosetSum (hCo : CosetSum) : SmallTypeI :=
  smallTypeI_of (classMain_of hCo) completeSum

/-- Lemma R from the classical inputs and the sum over one coset. -/
theorem lemmaR_of_cosetSum (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModThree) (hCo : CosetSum) (hB : BesselDecay) : FibreSums.LemmaR :=
  lemmaR_of_classMain hF hM hM4 (classMain_of hCo) completeSum hB

end

end ArithmeticRigidity.PartII.Eis.LemmaRTypeI
