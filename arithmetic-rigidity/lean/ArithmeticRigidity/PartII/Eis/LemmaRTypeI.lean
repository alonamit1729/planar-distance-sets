import ArithmeticRigidity.PartII.Eis.LemmaRProof
import ArithmeticRigidity.PartII.LemmaRTypeI

/-!
# Part II, Section 5 for `ℤ[ω]`: the sums of type I in the proof of Lemma R

Port of `PartII/LemmaRTypeI.lean` to the Eisenstein integers.
-/

open Finset

namespace ArithmeticRigidity.PartII.Eis.LemmaRTypeI

open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.Eis.RedProof (dualTri u1 u2 ip_coord mem_dualTri_iff_coord
  mem_dualTri_iff)
open ArithmeticRigidity.PartII.LemmaRProof (primesIn primorialBelow gMul FundamentalLemma J
  BesselDecay JTrivial J_norm_le MertensProduct gQ)
open ArithmeticRigidity.PartII.LemmaRTypeI (CellSum cellSum)

open _root_.Classical Eis.FibreSums Eis.LemmaRProof

noncomputable section

/-! ## Statements -/

/-- `α ∣ y` in `ℤ[i]`, for complex numbers. -/
def Dv (α y : ℂ) : Prop := ∃ t ∈ triLattice, y = α * t

/-- `T_α(φ) = ∑_{0 < N(y) ≤ Y, α ∣ y} e(⟨φ, y⟩)`. -/
def Tsum (Y : ℝ) (φ α : ℂ) : ℂ := ∑ y ∈ (ballFin Y).filter (fun y => Dv α y), e (ip φ y)

/-- The factorization `1_{d ∣ N(y)} = ∑_{α ∈ A(d)} ε_α 1_{α ∣ y}` of the paper (before `ds:eq:Vpm`),
with `N(α) ≤ d²` and "`α` determines `d`". -/
def NormFactor : Prop :=
  ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∃ (A : ℕ → Finset ℂ) (ε : ℕ → ℂ → ℝ),
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ α ∈ A d,
      α ∈ triLattice ∧ 0 < N α ∧ N α ≤ (d : ℝ) ^ 2 ∧ |ε d α| ≤ 1) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ d' ∈ (∏ p ∈ Q, p).divisors, d ≠ d' →
      Disjoint (A d) (A d')) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ y ∈ triLattice,
      (if d ∣ natNorm y then (1 : ℝ) else 0) = ∑ α ∈ A d, ε d α * (if Dv α y then 1 else 0))

/-- `ds:eq:typeI` with `N(q) > (log Y)³`: `∑_{0 < N(α) < Δ²} |T_α(φ)| ≤ C Y/(log Y)²`. -/
def GaussTypeI : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ φ a q : ℂ, Approx Y φ a q → Real.log Y ^ 3 < N q →
    ∀ S : Finset ℂ, (∀ α ∈ S, α ∈ triLattice ∧ 0 < N α ∧ N α < Y ^ (1 / 5 : ℝ)) →
      ∑ α ∈ S, ‖Tsum Y φ α‖ ≤ C * (Y / Real.log Y ^ 2)

/-- `ds:eq:rows` for `ℤ[ω]`, in the form used: if `ψ` is at distance at least `δ` from the dual
lattice `𝒪⋆`, then `|∑_{0 < N(y) ≤ R} e(⟨ψ, y⟩)| ≤ 1 + 4√R/δ`. -/
def RowsBound : Prop :=
  ∀ (ψ : ℂ) (R δ : ℝ), 1 ≤ R → 0 < δ → (∀ g ∈ dualTri, δ ≤ ‖ψ - g‖) →
    ‖∑ y ∈ ballFin R, e (ip ψ y)‖ ≤ 1 + 4 * Real.sqrt R / δ

/-- `T_α(φ) = ∑_{0 < N(y') ≤ Y/N(α)} e(⟨ᾱφ, y'⟩)` (after `ds:eq:rhoT`). -/
def ChangeVar : Prop :=
  ∀ (Y : ℝ) (φ α : ℂ), α ∈ triLattice → α ≠ 0 →
    Tsum Y φ α = ∑ t ∈ ballFin (Y / N α), e (ip ((starRingEnd ℂ) α * φ) t)

/-- The spacing step: `dist(γ̄φ, 𝒪⋆) ≥ 1/(2|q|)` for `γ ∈ ℤ[ω]`, `0 < |γ| ≤ |q|/8`. -/
def Spacing : Prop :=
  ∀ (Y : ℝ) (φ a q γ : ℂ), Approx Y φ a q → γ ∈ triLattice → γ ≠ 0 → ‖γ‖ ≤ ‖q‖ / 8 →
    ∀ g ∈ dualTri, 1 / (2 * ‖q‖) ≤ ‖(starRingEnd ℂ) γ * φ - g‖

/-! ## The reduction of `TypeIBound` to the factorization and the sum over Gaussian integers -/

theorem mem_ballFin {Y : ℝ} {y : ℂ} : y ∈ ballFin Y ↔ y ∈ triLattice ∧ 0 < N y ∧ N y ≤ Y := by
  unfold ballFin
  rw [Set.Finite.mem_toFinset]
  rfl

theorem typeIBound_of (hA : NormFactor) (hG : GaussTypeI) : TypeIBound := by
  obtain ⟨C, Y₀, hG⟩ := hG
  refine ⟨C, max Y₀ 1, fun Y hY lam hlam hsupp Q hQ φ a q hap hq => ?_⟩
  have hY0 : Y₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
  obtain ⟨A, ε, hA1, hA2, hA3⟩ := hA Q hQ
  set P := ∏ p ∈ Q, p with hP
  have hinner : ∀ d ∈ P.divisors,
      ∑ y ∈ (ballFin Y).filter (fun y => d ∣ natNorm y), e (ip φ y)
        = ∑ α ∈ A d, (ε d α : ℂ) * Tsum Y φ α := by
    intro d hd
    rw [Finset.sum_filter]
    have h1 : ∀ y ∈ ballFin Y, (if d ∣ natNorm y then e (ip φ y) else 0)
        = ∑ α ∈ A d, (ε d α : ℂ) * (if Dv α y then e (ip φ y) else 0) := by
      intro y hy
      have hyl : y ∈ triLattice := (mem_ballFin.mp hy).1
      have h := hA3 d hd y hyl
      have e1 : (if d ∣ natNorm y then e (ip φ y) else 0)
          = (((if d ∣ natNorm y then (1 : ℝ) else 0 : ℝ)) : ℂ) * e (ip φ y) := by
        split_ifs <;> simp
      rw [e1, h]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Tsum, Finset.sum_filter, Finset.mul_sum]
  set Dd := P.divisors.filter (fun d : ℕ => (d : ℝ) < Y ^ (1 / 10 : ℝ)) with hDd
  have hterm : ∀ d ∈ P.divisors,
      ‖(lam d : ℂ) * ∑ y ∈ (ballFin Y).filter (fun y => d ∣ natNorm y), e (ip φ y)‖
        ≤ if (d : ℝ) < Y ^ (1 / 10 : ℝ) then ∑ α ∈ A d, ‖Tsum Y φ α‖ else 0 := by
    intro d hd
    split_ifs with hlt
    · rw [norm_mul, hinner d hd]
      have hl : ‖(lam d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hlam d
      have h2 : ‖∑ α ∈ A d, (ε d α : ℂ) * Tsum Y φ α‖ ≤ ∑ α ∈ A d, ‖Tsum Y φ α‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := (hA1 d hd α hα).2.2.2
        calc |ε d α| * ‖Tsum Y φ α‖ ≤ 1 * ‖Tsum Y φ α‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = _ := one_mul _
      calc ‖(lam d : ℂ)‖ * ‖∑ α ∈ A d, (ε d α : ℂ) * Tsum Y φ α‖
          ≤ 1 * ∑ α ∈ A d, ‖Tsum Y φ α‖ :=
            mul_le_mul hl h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [hsupp d (not_lt.mp hlt)]; simp
  have hdisj : (Dd : Set ℕ).PairwiseDisjoint A := by
    intro d hd d' hd' hne
    exact hA2 d (Finset.mem_filter.mp hd).1 d' (Finset.mem_filter.mp hd').1 hne
  calc ‖∑ d ∈ P.divisors, (lam d : ℂ) *
          ∑ y ∈ (ballFin Y).filter (fun y => d ∣ natNorm y), e (ip φ y)‖
      ≤ ∑ d ∈ P.divisors,
          (if (d : ℝ) < Y ^ (1 / 10 : ℝ) then ∑ α ∈ A d, ‖Tsum Y φ α‖ else 0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ∑ d ∈ Dd, ∑ α ∈ A d, ‖Tsum Y φ α‖ := by rw [hDd, Finset.sum_filter]
    _ = ∑ α ∈ Dd.biUnion A, ‖Tsum Y φ α‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ C * (Y / Real.log Y ^ 2) := by
        refine hG Y hY0 φ a q hap hq _ fun α hα => ?_
        obtain ⟨d, hd, hαd⟩ := Finset.mem_biUnion.mp hα
        obtain ⟨hdP, hdlt⟩ := Finset.mem_filter.mp hd
        obtain ⟨h1, h2, h3, -⟩ := hA1 d hdP α hαd
        refine ⟨h1, h2, lt_of_le_of_lt h3 ?_⟩
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have : (Y ^ (1 / 10 : ℝ)) ^ 2 = Y ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        rw [← this]
        exact pow_lt_pow_left₀ hdlt hd0 (by norm_num)

/-! ## The dual lattice as a module over `ℤ[ω]` -/

theorem sub_mem_dualTri {x y : ℂ} (hx : x ∈ dualTri) (hy : y ∈ dualTri) : x - y ∈ dualTri := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨z', hz', rfl⟩ := hy
  exact ⟨z - z', sub_mem_triLattice z hz z' hz', by ring⟩

theorem mul_mem_dualTri {x θ : ℂ} (hx : x ∈ triLattice) (hθ : θ ∈ dualTri) : x * θ ∈ dualTri := by
  obtain ⟨z, hz, rfl⟩ := hθ
  exact ⟨x * z, gauss_mul hx hz, by ring⟩

theorem norm_two_div : ‖(2 / (Real.sqrt 3 * Complex.I) : ℂ)‖ = 2 / Real.sqrt 3 := by
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos sqrt3_pos]
  simp

/-- A nonzero point of the dual lattice has absolute value at least `2/√3 ≥ 1`. -/
theorem one_le_norm_dual {θ : ℂ} (hθ : θ ∈ dualTri) (h0 : θ ≠ 0) : 1 ≤ ‖θ‖ := by
  obtain ⟨z, hz, rfl⟩ := hθ
  have hz0 : z ≠ 0 := right_ne_zero_of_mul h0
  have h1 := gauss_one_le_N hz hz0
  rw [N_eq] at h1
  have h2 : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have h3 : 1 ≤ 2 / Real.sqrt 3 := by
    rw [le_div_iff₀ sqrt3_pos]; linarith [sqrt3_lt_two]
  rw [norm_mul, norm_two_div]
  nlinarith

/-! ## The sum over Gaussian integers from its four steps -/

theorem gaussTypeI_of (hR : RowsBound) (hCV : ChangeVar) (hSP : Spacing) (hCS : CellSum) :
    GaussTypeI := by
  refine ⟨4000000, 2 ^ 40, fun Y hY φ a q hap hq S hS => ?_⟩
  have hY0 : (0 : ℝ) < Y := lt_of_lt_of_le (by positivity) hY
  set D : ℝ := Y ^ (1 / 40 : ℝ) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hY0 _
  have hYD : Y = D ^ 40 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hD2 : 2 ≤ D := by
    by_contra hc
    push Not at hc
    have : D ^ 40 < 2 ^ 40 := pow_lt_pow_left₀ hc hD0.le (by norm_num)
    linarith
  have hY5 : Y ^ (1 / 5 : ℝ) = D ^ 8 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hY8 : Y ^ (1 / 8 : ℝ) = D ^ 5 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hsqY : Real.sqrt Y = D ^ 20 := by
    rw [hYD, show D ^ 40 = (D ^ 20) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlogY : Real.log Y = 40 * Real.log D := by
    rw [hYD, Real.log_pow]; norm_num
  have hlogD : Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD0).trans (by linarith)
  have hlog1 : 1 ≤ Real.log Y := by
    have h2 : Real.log 2 ≤ Real.log D := Real.log_le_log (by norm_num) hD2
    have := Real.log_two_gt_d9
    rw [hlogY]; linarith
  -- the approximation
  have hap' := hap
  obtain ⟨-, hql, hq0, -, hqL, -⟩ := hap
  have hq1 : 1 ≤ ‖q‖ := by
    have h := gauss_one_le_N hql hq0
    rw [N_eq] at h
    nlinarith [norm_nonneg q]
  have hqD : ‖q‖ ≤ 2 * D ^ 5 := by
    have h1 : ((Lpar Y : ℕ) : ℝ) ≤ D ^ 5 := by
      rw [← hY8]; exact Nat.floor_le (Real.rpow_nonneg hY0.le _)
    have h2 : Real.sqrt 3 ≤ 2 := sqrt3_lt_two.le
    calc ‖q‖ ≤ Real.sqrt 3 * (Lpar Y : ℝ) := hqL
      _ ≤ 2 * D ^ 5 := mul_le_mul h2 h1 (Nat.cast_nonneg _) (by norm_num)
  have hqpos : 0 < ‖q‖ := lt_of_lt_of_le one_pos hq1
  -- facts about `α ∈ S`
  have hSα : ∀ α ∈ S, α ∈ triLattice ∧ α ≠ 0 ∧ 1 ≤ N α ∧ ‖α‖ ≤ D ^ 4 ∧ 1 ≤ Y / N α ∧
      Real.sqrt (Y / N α) ≤ D ^ 20 := by
    intro α hα
    obtain ⟨h1, h2, h3⟩ := hS α hα
    have hne : α ≠ 0 := fun h => by rw [h] at h2; simp [N] at h2
    have hN1 := gauss_one_le_N h1 hne
    refine ⟨h1, hne, hN1, ?_, ?_, ?_⟩
    · rw [hY5, N_eq] at h3
      by_contra hc
      push Not at hc
      have : (D ^ 4) ^ 2 < ‖α‖ ^ 2 := pow_lt_pow_left₀ hc (by positivity) (by norm_num)
      nlinarith
    · rw [le_div_iff₀ h2]
      rw [hY5] at h3
      have : D ^ 8 ≤ D ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [hYD]; linarith
    · rw [← hsqY]
      exact Real.sqrt_le_sqrt (div_le_self hY0.le hN1)
  set bad := S.filter (fun α => ∃ g ∈ dualTri,
    ‖(starRingEnd ℂ) α * φ - g‖ < 1 / (4 * ‖q‖)) with hbad
  -- pointwise bounds
  have hpt : ∀ α ∈ S, ‖Tsum Y φ α‖ ≤ 33 * D ^ 25 + (if α ∈ bad then 25 * Y * (1 / N α) else 0) := by
    intro α hα
    obtain ⟨hαl, hα0, hN1, -, hR1, hsq⟩ := hSα α hα
    rw [hCV Y φ α hαl hα0]
    split_ifs with hb
    · have hcard : ((ballFin (Y / N α)).card : ℝ) ≤ 25 * (Y / N α) := by
        have hsub : ((ballFin (Y / N α) : Finset ℂ) : Set ℂ)
            ⊆ latticeDisc triLattice (Real.sqrt (Y / N α)) := by
          intro y hy
          obtain ⟨hy1, -, hy3⟩ := mem_ballFin.mp hy
          refine ⟨hy1, ?_⟩
          rw [N_eq] at hy3
          rw [← Real.sqrt_sq (norm_nonneg y)]
          exact Real.sqrt_le_sqrt hy3
        have h := card_le_of_subset_latticeDisc boxCoords_tri (Real.sqrt_nonneg _) hsub
        have hs1 : 1 ≤ Real.sqrt (Y / N α) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR1
        have hs2 : Real.sqrt (Y / N α) ^ 2 = Y / N α := Real.sq_sqrt (by linarith)
        nlinarith
      have h1 : ‖∑ t ∈ ballFin (Y / N α), e (ip ((starRingEnd ℂ) α * φ) t)‖
          ≤ ((ballFin (Y / N α)).card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        simp [norm_e]
      have h25 : (0 : ℝ) ≤ 33 * D ^ 25 := by positivity
      have e1 : 25 * Y * (1 / N α) = 25 * (Y / N α) := by ring
      linarith
    · have hgood : ∀ g ∈ dualTri, 1 / (4 * ‖q‖) ≤ ‖(starRingEnd ℂ) α * φ - g‖ := by
        intro g hg
        by_contra hc
        push Not at hc
        exact hb (Finset.mem_filter.mpr ⟨hα, g, hg, hc⟩)
      have h := hR _ (Y / N α) (1 / (4 * ‖q‖)) hR1 (by positivity) hgood
      have e1 : 4 * Real.sqrt (Y / N α) / (1 / (4 * ‖q‖)) = 16 * Real.sqrt (Y / N α) * ‖q‖ := by
        field_simp; ring
      rw [e1] at h
      have h2 : 16 * Real.sqrt (Y / N α) * ‖q‖ ≤ 16 * D ^ 20 * (2 * D ^ 5) :=
        mul_le_mul (by linarith) hqD (norm_nonneg _) (by positivity)
      have h3 : (1 : ℝ) ≤ D ^ 25 := one_le_pow₀ (by linarith)
      have e2 : 16 * D ^ 20 * (2 * D ^ 5) = 32 * D ^ 25 := by ring
      linarith
  -- the bad points
  have hbadS : ∑ α ∈ bad, 1 / N α
      ≤ 48 * (1 + Real.log (D ^ 4 / (‖q‖ / 32) + 1)) / (‖q‖ / 32) ^ 2 := by
    refine hCS (‖q‖ / 32) (D ^ 4) bad (by positivity) (by positivity) ?_ ?_
    · intro α hα
      obtain ⟨hαS, g, hg, hlt⟩ := Finset.mem_filter.mp hα
      obtain ⟨hαl, hα0, -, hαD, -, -⟩ := hSα α hαS
      refine ⟨?_, hαD⟩
      by_contra hc
      push Not at hc
      have := hSP Y φ a q α hap' hαl hα0 (by linarith) g hg
      have h2 : 1 / (4 * ‖q‖) ≤ 1 / (2 * ‖q‖) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · intro α hα α' hα' hne
      obtain ⟨hαS, g, hg, hlt⟩ := Finset.mem_filter.mp hα
      obtain ⟨hαS', g', hg', hlt'⟩ := Finset.mem_filter.mp hα'
      by_contra hc
      push Not at hc
      have hγl : α - α' ∈ triLattice :=
        sub_mem_triLattice α (hSα α hαS).1 α' (hSα α' hαS').1
      have := hSP Y φ a q (α - α') hap' hγl (sub_ne_zero.mpr hne)
        (by linarith) (g - g') (sub_mem_dualTri hg hg')
      have e1 : (starRingEnd ℂ) (α - α') * φ - (g - g')
          = ((starRingEnd ℂ) α * φ - g) - ((starRingEnd ℂ) α' * φ - g') := by
        rw [map_sub]; ring
      rw [e1] at this
      have h3 := norm_sub_le ((starRingEnd ℂ) α * φ - g) ((starRingEnd ℂ) α' * φ - g')
      have e2 : 1 / (2 * ‖q‖) = 1 / (4 * ‖q‖) + 1 / (4 * ‖q‖) := by field_simp; ring
      linarith
  -- arithmetic
  have hcardS : (S.card : ℝ) ≤ 25 * D ^ 8 := by
    have hsub : ((S : Finset ℂ) : Set ℂ) ⊆ latticeDisc triLattice (D ^ 4) := fun α hα =>
      ⟨(hSα α hα).1, (hSα α hα).2.2.2.1⟩
    have h := card_le_of_subset_latticeDisc boxCoords_tri (by positivity) hsub
    have h1 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hlogY0 : 0 < Real.log Y := by linarith
  have hfirst : (S.card : ℝ) * (33 * D ^ 25) ≤ 1320000 * (Y / Real.log Y ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h1 : Real.log Y ^ 2 ≤ 1600 * D ^ 2 := by
      rw [hlogY]
      have : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
      nlinarith
    have h2 : (S.card : ℝ) * (33 * D ^ 25) ≤ 825 * D ^ 33 := by
      calc (S.card : ℝ) * (33 * D ^ 25) ≤ 25 * D ^ 8 * (33 * D ^ 25) :=
            mul_le_mul_of_nonneg_right hcardS (by positivity)
        _ = 825 * D ^ 33 := by ring
    have h3 : D ^ 35 ≤ D ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (S.card : ℝ) * (33 * D ^ 25) * Real.log Y ^ 2
        ≤ 825 * D ^ 33 * (1600 * D ^ 2) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 1320000 * D ^ 35 := by ring
      _ ≤ 1320000 * Y := by rw [hYD]; linarith
  have hsecond : 25 * Y * ∑ α ∈ bad, 1 / N α ≤ 2457600 * (Y / Real.log Y ^ 2) := by
    have hNq : N q = ‖q‖ ^ 2 := N_eq q
    have h1 : D ^ 4 / (‖q‖ / 32) + 1 ≤ Y := by
      have e1 : D ^ 4 / (‖q‖ / 32) = 32 * D ^ 4 / ‖q‖ := by field_simp
      have h2 : 32 * D ^ 4 / ‖q‖ ≤ 32 * D ^ 4 := div_le_self (by positivity) hq1
      have h3 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ (by linarith)
      have h4 : (64 : ℝ) ≤ D ^ 6 := by
        calc (64 : ℝ) = 2 ^ 6 := by norm_num
          _ ≤ D ^ 6 := pow_le_pow_left₀ (by norm_num) hD2 6
      have h5 : D ^ 10 ≤ D ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 : 33 * D ^ 4 ≤ D ^ 6 * D ^ 4 := by nlinarith [pow_pos hD0 4]
      have h7 : D ^ 6 * D ^ 4 = D ^ 10 := by ring
      rw [e1, hYD]
      linarith
    have h2 : Real.log (D ^ 4 / (‖q‖ / 32) + 1) ≤ Real.log Y :=
      Real.log_le_log (by positivity) h1
    have h3 : 48 * (1 + Real.log (D ^ 4 / (‖q‖ / 32) + 1)) / (‖q‖ / 32) ^ 2
        ≤ 98304 * Real.log Y / N q := by
      rw [hNq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 48 * (1 + Real.log (D ^ 4 / (‖q‖ / 32) + 1)) ≤ 96 * Real.log Y := by linarith
      have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖q‖)
      nlinarith [sq_nonneg ‖q‖]
    have h4 : 98304 * Real.log Y / N q ≤ 98304 * Real.log Y / Real.log Y ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hq.le
    have e5 : 98304 * Real.log Y / Real.log Y ^ 3 = 98304 / Real.log Y ^ 2 := by
      field_simp
    calc 25 * Y * ∑ α ∈ bad, 1 / N α ≤ 25 * Y * (98304 / Real.log Y ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = 2457600 * (Y / Real.log Y ^ 2) := by ring
  calc ∑ α ∈ S, ‖Tsum Y φ α‖
      ≤ ∑ α ∈ S, (33 * D ^ 25 + (if α ∈ bad then 25 * Y * (1 / N α) else 0)) :=
        Finset.sum_le_sum hpt
    _ = (S.card : ℝ) * (33 * D ^ 25) + 25 * Y * ∑ α ∈ bad, 1 / N α := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        rw [hbad, Finset.sum_filter]
        refine Finset.sum_congr rfl fun α hα => ?_
        simp only [Finset.mem_filter, hα, true_and]
    _ ≤ 1320000 * (Y / Real.log Y ^ 2) + 2457600 * (Y / Real.log Y ^ 2) :=
        add_le_add hfirst hsecond
    _ ≤ 4000000 * (Y / Real.log Y ^ 2) := by
        have : 0 ≤ Y / Real.log Y ^ 2 := by positivity
        linarith

/-! ## The spacing step -/

/-- Euclid's lemma in `ℤ[ω]`, for complex numbers: if `a ∈ 𝒪⋆` and `q` are coprime and
`c a = g q` with `g ∈ 𝒪⋆`, then `q ∣ c`. -/
theorem gauss_euclid {a q c g : ℂ} (ha : a ∈ dualTri) (hq : q ∈ triLattice)
    (hc : c ∈ triLattice) (hg : g ∈ dualTri) (hcop : EisCoprime a q)
    (h : c * a = g * q) : ∃ t ∈ triLattice, c = q * t := by
  obtain ⟨a0, ha0, rfl⟩ := ha
  obtain ⟨g0, hg0, rfl⟩ := hg
  have hk : (2 / (Real.sqrt 3 * Complex.I) : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, norm_two_div]; have := sqrt3_pos; positivity
  have h0 : c * a0 = g0 * q := by
    apply mul_left_cancel₀ hk
    linear_combination h
  obtain ⟨a', rfl⟩ := mem_gauss_iff.mp ha0
  obtain ⟨q', rfl⟩ := mem_gauss_iff.mp hq
  obtain ⟨c', rfl⟩ := mem_gauss_iff.mp hc
  obtain ⟨g', rfl⟩ := mem_gauss_iff.mp hg0
  have h' : c' * a' = g' * q' := by
    apply EisInt.toComplex_injective
    rw [map_mul, map_mul]; exact h0
  have hrel : IsRelPrime a' q' := by
    intro d hda hdq
    obtain ⟨k, hk'⟩ := hda
    obtain ⟨l, hl⟩ := hdq
    have hN := hcop (EisInt.toComplex d) (mem_gauss_iff.mpr ⟨d, rfl⟩)
      ⟨2 / (Real.sqrt 3 * Complex.I) * EisInt.toComplex k,
        ⟨EisInt.toComplex k, mem_gauss_iff.mpr ⟨k, rfl⟩, rfl⟩, by rw [hk', map_mul]; ring⟩
      ⟨EisInt.toComplex l, mem_gauss_iff.mpr ⟨l, rfl⟩, by rw [hl, map_mul]⟩
    rw [N_toComplex] at hN
    have h1 : d.norm = 1 := by exact_mod_cast hN
    exact EisInt.norm_eq_one_iff.mp h1
  have hco : IsCoprime q' a' := hrel.isCoprime.symm
  obtain ⟨t, ht⟩ := hco.dvd_of_dvd_mul_right ⟨g', by rw [h']; ring⟩
  exact ⟨EisInt.toComplex t, mem_gauss_iff.mpr ⟨t, rfl⟩, by rw [ht, map_mul]⟩

theorem spacing : Spacing := by
  intro Y φ a q γ hap hγ hγ0 hγq g hg
  obtain ⟨hal, hql, hq0, hcop, hqL, hβ⟩ := hap
  obtain ⟨c, hc⟩ : ∃ c, c = (starRingEnd ℂ) γ := ⟨_, rfl⟩
  rw [← hc]
  have hcl : c ∈ triLattice := hc ▸ gauss_conj hγ
  have hcn : ‖c‖ = ‖γ‖ := by rw [hc]; exact Complex.norm_conj γ
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    exact hγ0 (norm_eq_zero.mp hcn.symm)
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hs3 := sqrt3_lt_two
  have hLpos : 0 < (Lpar Y : ℝ) := by
    by_contra hc0
    push Not at hc0
    have h0 : (Lpar Y : ℝ) = 0 := le_antisymm hc0 (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hqL
    linarith
  have hq2L : ‖q‖ ≤ 2 * (Lpar Y : ℝ) := hqL.trans (by nlinarith)
  have hne : c * a - g * q ≠ 0 := by
    intro h0
    obtain ⟨t, ht, hct⟩ := gauss_euclid hal hql hcl hg hcop (sub_eq_zero.mp h0)
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hct
      exact hc0 hct
    have h1 := gauss_one_le_N ht ht0
    rw [N_eq] at h1
    have h2 : 1 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
    have h3 : ‖c‖ = ‖q‖ * ‖t‖ := by rw [hct, norm_mul]
    nlinarith
  have h1 : 1 ≤ ‖c * a - g * q‖ := by
    have hl : c * a - g * q ∈ dualTri := by
      have := sub_mem_dualTri (mul_mem_dualTri hcl hal) (mul_mem_dualTri hql hg)
      rwa [mul_comm q g] at this
    exact one_le_norm_dual hl hne
  have e1 : c * φ - g = (c * a - g * q) / q + c * (φ - a / q) := by field_simp; ring
  have h2 : 1 / ‖q‖ ≤ ‖(c * a - g * q) / q‖ := by
    rw [norm_div]; exact div_le_div_of_nonneg_right h1 hqpos.le
  have h3 : ‖c * (φ - a / q)‖ ≤ 1 / (2 * ‖q‖) := by
    rw [norm_mul, hcn]
    calc ‖γ‖ * ‖φ - a / q‖ ≤ (‖q‖ / 8) * (2 / ((Lpar Y : ℝ) * ‖q‖)) :=
          mul_le_mul hγq hβ (norm_nonneg _) (by positivity)
      _ = 1 / (2 * (2 * (Lpar Y : ℝ))) := by field_simp; ring
      _ ≤ 1 / (2 * ‖q‖) := one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [e1]
  have h4 := norm_sub_le ((c * a - g * q) / q + c * (φ - a / q)) (c * (φ - a / q))
  rw [add_sub_cancel_right] at h4
  have e5 : 1 / ‖q‖ = 1 / (2 * ‖q‖) + 1 / (2 * ‖q‖) := by field_simp; ring
  linarith

/-! ## The change of variables -/

theorem changeVar : ChangeVar := by
  intro Y φ α hα hα0
  have hNα : 0 < N α := by
    rw [N_eq]; have := norm_pos_iff.mpr hα0; positivity
  unfold Tsum
  symm
  refine Finset.sum_nbij' (fun t => α * t) (fun y => y / α) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_ballFin.mp ht
    refine Finset.mem_filter.mpr ⟨mem_ballFin.mpr ⟨gauss_mul hα h1, ?_, ?_⟩, t, h1, rfl⟩
    · rw [N_mul]; positivity
    · rw [N_mul]; rw [le_div_iff₀ hNα] at h3; linarith
  · intro y hy
    obtain ⟨hy1, t, ht, rfl⟩ := Finset.mem_filter.mp hy
    obtain ⟨-, h2, h3⟩ := mem_ballFin.mp hy1
    rw [N_mul] at h2 h3
    have e1 : α * t / α = t := mul_div_cancel_left₀ _ hα0
    simp only [e1]
    refine mem_ballFin.mpr ⟨ht, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      nlinarith
    · rw [le_div_iff₀ hNα]; linarith
  · intro t _
    exact mul_div_cancel_left₀ _ hα0
  · intro y _
    show α * (y / α) = y
    field_simp
  · intro t _
    congr 1
    simp only [ip, map_mul]
    congr 1
    ring

/-! ## Sums along rows (`ds:eq:rows`) -/

theorem four_mul_le_norm_e_sub_one (x : ℝ) : 4 * |x - round x| ≤ ‖e x - 1‖ := by
  have h1 : e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold e; congr 1; push_cast; ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x - round x := ⟨_, rfl⟩
  rw [← ht]
  have habs : |t| ≤ 1 / 2 := ht ▸ abs_sub_round x
  have hs : |Real.sin (2 * Real.pi * x / 2)| = |Real.sin (Real.pi * t)| := by
    have e1 : Real.pi * t = Real.pi * x - (round x : ℤ) * Real.pi := by rw [ht]; ring
    have e2 : |((-1 : ℝ)) ^ (round x : ℤ)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [e1, Real.sin_sub_int_mul_pi, abs_mul, e2, one_mul]
    congr 2; ring
  rw [hs]
  have key : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at habs ⊢
      have h := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
      have e2 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
      rw [e2] at h
      exact h.trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at habs ⊢
      have h := Real.mul_le_sin (x := Real.pi * (-t)) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have e2 : 2 / Real.pi * (Real.pi * (-t)) = 2 * (-t) := by field_simp
      rw [e2, show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg] at h
      exact h.trans (neg_le_abs _)
  linarith

theorem geom_sum_Icc (x : ℝ) (a b : ℤ) :
    ‖∑ u ∈ Finset.Icc a b, e (x * u)‖ * (4 * |x - round x|) ≤ 2 := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega)]; simp
  push Not at hab
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = b - a + 1 :=
    ⟨(b - a + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hconv : ∑ u ∈ Finset.Icc a b, e (x * u)
      = ∑ k ∈ Finset.range n, e (x * ((k : ℝ) + a)) := by
    symm
    refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ) + a) (fun u : ℤ => (u - a).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      simp only [Finset.mem_range]
      omega
    · intro k _
      simp
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      have h0 : 0 ≤ u - a := by omega
      simp only [Int.toNat_of_nonneg h0]
      ring
    · intro k _
      push_cast
      rfl
  have key : (e x - 1) * ∑ k ∈ Finset.range n, e (x * ((k : ℝ) + a))
      = e (x * (((n : ℕ) : ℝ) + a)) - e (x * (((0 : ℕ) : ℝ) + a)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun k : ℕ => e (x * ((k : ℝ) + a)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : x * (((k + 1 : ℕ) : ℝ) + a) = x + x * ((k : ℝ) + a) := by push_cast; ring
    rw [e1, e_add]; ring
  have h2 : ‖e x - 1‖ * ‖∑ k ∈ Finset.range n, e (x * ((k : ℝ) + a))‖ ≤ 2 := by
    rw [← norm_mul, key]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_e, norm_e]; norm_num
  rw [hconv]
  have h3 := four_mul_le_norm_e_sub_one x
  have hn' := norm_nonneg (∑ k ∈ Finset.range n, e (x * ((k : ℝ) + a)))
  nlinarith

theorem sq_le_iff_floor (u : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    (u : ℝ) ^ 2 ≤ c ↔ -(⌊Real.sqrt c⌋₊ : ℤ) ≤ u ∧ u ≤ ⌊Real.sqrt c⌋₊ := by
  have h1 : (u : ℝ) ^ 2 ≤ c ↔ |(u : ℝ)| ≤ Real.sqrt c := by
    constructor
    · intro h; exact Real.abs_le_sqrt h
    · intro h
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, Real.sq_sqrt hc] at h'
  have h2 : |(u : ℝ)| ≤ Real.sqrt c ↔ u.natAbs ≤ ⌊Real.sqrt c⌋₊ := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Nat.cast_natAbs, Int.cast_abs]
  rw [h1, h2]
  omega

/-- The integer points `(u, v)` with `u² - uv + v² ≤ R`. -/
def discZ (R : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(⌊Real.sqrt (4 * R / 3)⌋₊ : ℤ)) ⌊Real.sqrt (4 * R / 3)⌋₊) ×ˢ
    (Finset.Icc (-(⌊Real.sqrt (4 * R / 3)⌋₊ : ℤ)) ⌊Real.sqrt (4 * R / 3)⌋₊)).filter
    (fun p => (p.1 : ℝ) ^ 2 - p.1 * p.2 + (p.2 : ℝ) ^ 2 ≤ R)

theorem rowsZ (x w R : ℝ) (hR : 0 ≤ R) :
    ‖∑ p ∈ discZ R, e (x * p.1 + w * p.2)‖ * (4 * |x - round x|)
      ≤ 2 * (2 * (⌊Real.sqrt (4 * R / 3)⌋₊ : ℝ) + 1) := by
  unfold discZ
  have hR43 : 0 ≤ 4 * R / 3 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊Real.sqrt (4 * R / 3)⌋₊ := ⟨_, rfl⟩
  rw [← hm, Finset.sum_filter, Finset.sum_product_right]
  have hrow : ∀ v ∈ Finset.Icc (-(m : ℤ)) m,
      ‖∑ u ∈ Finset.Icc (-(m : ℤ)) m,
        (if (u : ℝ) ^ 2 - u * v + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖
        * (4 * |x - round x|) ≤ 2 := by
    intro v hv
    have hvR : (v : ℝ) ^ 2 ≤ 4 * R / 3 := by
      rw [sq_le_iff_floor v hR43, ← hm]; exact Finset.mem_Icc.mp hv
    have hc : 0 ≤ 4 * R - 3 * (v : ℝ) ^ 2 := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (4 * R - 3 * (v : ℝ) ^ 2) := ⟨_, rfl⟩
    have hs2 : s ^ 2 = 4 * R - 3 * (v : ℝ) ^ 2 := by rw [hs, Real.sq_sqrt hc]
    have hiff : ∀ u : ℤ, (u : ℝ) ^ 2 - u * v + (v : ℝ) ^ 2 ≤ R ↔ |2 * (u : ℝ) - v| ≤ s := by
      intro u
      constructor
      · intro h; rw [hs]; exact Real.abs_le_sqrt (by nlinarith)
      · intro h
        have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, hs2] at h'
        nlinarith
    have hset : (Finset.Icc (-(m : ℤ)) m).filter
          (fun u : ℤ => (u : ℝ) ^ 2 - u * v + (v : ℝ) ^ 2 ≤ R)
        = Finset.Icc ⌈((v : ℝ) - s) / 2⌉ ⌊((v : ℝ) + s) / 2⌋ := by
      ext u
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, hm, ← sq_le_iff_floor u hR43,
        Int.ceil_le, Int.le_floor, hiff u, abs_le]
      constructor
      · rintro ⟨-, h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have h3 : -s ≤ 2 * (u : ℝ) - v ∧ 2 * (u : ℝ) - v ≤ s := ⟨by linarith, by linarith⟩
        refine ⟨?_, h3⟩
        have := (hiff u).mpr (abs_le.mpr h3)
        nlinarith [sq_nonneg ((u : ℝ) - 2 * v)]
    rw [← Finset.sum_filter, hset]
    have e1 : ∑ u ∈ Finset.Icc ⌈((v : ℝ) - s) / 2⌉ ⌊((v : ℝ) + s) / 2⌋, e (x * u + w * v)
        = e (w * v) * ∑ u ∈ Finset.Icc ⌈((v : ℝ) - s) / 2⌉ ⌊((v : ℝ) + s) / 2⌋, e (x * u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [e_add, mul_comm]
    rw [e1, norm_mul, norm_e, one_mul]
    exact geom_sum_Icc x _ _
  have hcard : ((Finset.Icc (-(m : ℤ)) m).card : ℝ) = 2 * (m : ℝ) + 1 := by
    have : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
    rw [this]; push_cast; ring
  calc ‖∑ v ∈ Finset.Icc (-(m : ℤ)) m, ∑ u ∈ Finset.Icc (-(m : ℤ)) m,
          (if (u : ℝ) ^ 2 - u * v + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖
        * (4 * |x - round x|)
      ≤ (∑ v ∈ Finset.Icc (-(m : ℤ)) m, ‖∑ u ∈ Finset.Icc (-(m : ℤ)) m,
          (if (u : ℝ) ^ 2 - u * v + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖)
        * (4 * |x - round x|) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ v ∈ Finset.Icc (-(m : ℤ)) m, ‖∑ u ∈ Finset.Icc (-(m : ℤ)) m,
          (if (u : ℝ) ^ 2 - u * v + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖
        * (4 * |x - round x|) := Finset.sum_mul _ _ _
    _ ≤ ∑ _v ∈ Finset.Icc (-(m : ℤ)) m, (2 : ℝ) := Finset.sum_le_sum hrow
    _ = 2 * (2 * (m : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-- `⟨ψ, a + bω⟩ = a ⟨ψ, 1⟩ + b ⟨ψ, ω⟩`. -/
theorem ip_tri (ψ : ℂ) (a b : ℤ) :
    ip ψ ((a : ℂ) + b * ω) = ip ψ 1 * a + ip ψ ω * b := by
  simp [ip, ω]; ring

theorem sum_ballFin_eq (ψ : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ∑ y ∈ ballFin R, e (ip ψ y) + 1 = ∑ p ∈ discZ R, e (ip ψ 1 * p.1 + ip ψ ω * p.2) := by
  have hR43 : 0 ≤ 4 * R / 3 := by positivity
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ discZ R := by simp [discZ, hR]
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [Int.cast_zero, mul_zero, add_zero, e_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_nbij' (fun y => (⌊co1 y⌋, ⌊co2 y⌋))
    (fun p : ℤ × ℤ => (p.1 : ℂ) + p.2 * ω) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨⟨a, b, rfl⟩, h2, h3⟩ := mem_ballFin.mp hy
    rw [N_tri] at h2 h3
    have e1 : (⌊co1 ((a : ℂ) + b * ω)⌋, ⌊co2 ((a : ℂ) + b * ω)⌋) = (a, b) := by
      simp [co1_tri, co2_tri]
    simp only [e1]
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro h
      rw [Prod.mk.injEq] at h
      rw [h.1, h.2] at h2
      simp at h2
    · unfold discZ
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h3⟩
      · rw [Finset.mem_Icc, ← sq_le_iff_floor a hR43]; nlinarith [sq_nonneg ((a : ℝ) - 2 * b)]
      · rw [Finset.mem_Icc, ← sq_le_iff_floor b hR43]; nlinarith [sq_nonneg ((b : ℝ) - 2 * a)]
  · intro p hp
    obtain ⟨hp0, hp1⟩ := Finset.mem_erase.mp hp
    have hp2 := (Finset.mem_filter.mp hp1).2
    refine mem_ballFin.mpr ⟨⟨p.1, p.2, rfl⟩, ?_, ?_⟩
    · rw [N_tri]
      by_contra hc
      push Not at hc
      have hb : (p.2 : ℝ) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * (p.1 : ℝ) - p.2), sq_nonneg (p.2 : ℝ)]
      have hb'' : (p.2 : ℝ) = 0 := by simpa using hb
      have ha : (p.1 : ℝ) ^ 2 = 0 := by
        rw [hb''] at hc; nlinarith [sq_nonneg (p.1 : ℝ)]
      have ha'' : (p.1 : ℝ) = 0 := by simpa using ha
      have ha' : p.1 = 0 := by exact_mod_cast ha''
      have hb' : p.2 = 0 := by exact_mod_cast hb''
      exact hp0 (Prod.ext ha' hb')
    · rw [N_tri]; exact hp2
  · intro y hy
    obtain ⟨⟨a, b, rfl⟩, -, -⟩ := mem_ballFin.mp hy
    simp [co1_tri, co2_tri]
  · intro p _
    simp [co1_tri, co2_tri]
  · intro y hy
    obtain ⟨⟨a, b, rfl⟩, -, -⟩ := mem_ballFin.mp hy
    congr 1
    simp only [co1_tri, co2_tri, Int.floor_intCast]
    exact ip_tri ψ a b

theorem rowsBound : RowsBound := by
  intro ψ R δ hR hδ hfar
  have hR0 : 0 ≤ R := by linarith
  have h1 := rowsZ (ip ψ 1) (ip ψ ω) R hR0
  have h2 := rowsZ (ip ψ ω) (ip ψ 1) R hR0
  have hswap : ∑ p ∈ discZ R, e (ip ψ ω * p.1 + ip ψ 1 * p.2)
      = ∑ p ∈ discZ R, e (ip ψ 1 * p.1 + ip ψ ω * p.2) := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp
      simp only [discZ, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by linarith [hp.2]⟩
    · intro p hp
      simp only [discZ, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by linarith [hp.2]⟩
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [add_comm]
  rw [hswap] at h2
  rw [← sum_ballFin_eq ψ R hR0] at h1 h2
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ y ∈ ballFin R, e (ip ψ y) := ⟨_, rfl⟩
  rw [← hT] at h1 h2 ⊢
  obtain ⟨d1, hd1⟩ : ∃ d : ℝ, d = |ip ψ 1 - round (ip ψ 1)| := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d : ℝ, d = |ip ψ ω - round (ip ψ ω)| := ⟨_, rfl⟩
  rw [← hd1] at h1
  rw [← hd2] at h2
  have hd1n : 0 ≤ d1 := hd1 ▸ abs_nonneg _
  have hd2n : 0 ≤ d2 := hd2 ▸ abs_nonneg _
  have hg := hfar (((round (ip ψ 1) : ℤ) : ℂ) * u1 + ((round (ip ψ ω) : ℤ) : ℂ) * u2)
    (mem_dualTri_iff_coord.mpr ⟨_, _, rfl⟩)
  have hdec : ψ - (((round (ip ψ 1) : ℤ) : ℂ) * u1 + ((round (ip ψ ω) : ℤ) : ℂ) * u2)
      = ((ip ψ 1 - round (ip ψ 1) : ℝ) : ℂ) * u1 + ((ip ψ ω - round (ip ψ ω) : ℝ) : ℂ) * u2 := by
    have := coord_decomp ψ
    push_cast
    linear_combination this
  have hnorm : ‖ψ - (((round (ip ψ 1) : ℤ) : ℂ) * u1 + ((round (ip ψ ω) : ℤ) : ℂ) * u2)‖
      ≤ 2 * max d1 d2 := by
    rw [hdec]
    exact norm_coord_le (hd1 ▸ le_max_left _ _) (hd2 ▸ le_max_right _ _)
  have hδ2 : δ ≤ 2 * max d1 d2 := hg.trans hnorm
  have hm1 : (⌊Real.sqrt (4 * R / 3)⌋₊ : ℝ) ≤ 3 / 2 * Real.sqrt R := by
    refine (Nat.floor_le (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hR0]; linarith
  have hs1 : 1 ≤ Real.sqrt R := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR
  have hT1 : 0 ≤ ‖T + 1‖ := norm_nonneg _
  have hmain : ‖T + 1‖ * δ ≤ 4 * Real.sqrt R := by
    have h3 := mul_le_mul_of_nonneg_left hδ2 hT1
    rcases le_total d2 d1 with h | h
    · rw [max_eq_left h] at h3; nlinarith
    · rw [max_eq_right h] at h3; nlinarith
  have hT2 : ‖T + 1‖ ≤ 4 * Real.sqrt R / δ := by
    rw [le_div_iff₀ hδ]; exact hmain
  have h5 := norm_sub_le (T + 1) 1
  rw [add_sub_cancel_right, norm_one] at h5
  linarith

/-! ## The sum over a separated set (in place of the dyadic summation) -/

/-- `ds:eq:typeI` (with `N(q) > (log Y)³`), proved. -/
theorem gaussTypeI : GaussTypeI := gaussTypeI_of rowsBound changeVar spacing cellSum

/-! ## The factorization `1_{d ∣ N(y)} = ∑_{α ∈ A(d)} ε_α 1_{α ∣ y}` -/

theorem gauss_add {x y : ℂ} (hx : x ∈ triLattice) (hy : y ∈ triLattice) :
    x + y ∈ triLattice := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem natNorm_mul {x y : ℂ} (hx : x ∈ triLattice) (hy : y ∈ triLattice) :
    natNorm (x * y) = natNorm x * natNorm y := by
  have h : ((natNorm (x * y) : ℕ) : ℝ) = ((natNorm x * natNorm y : ℕ) : ℝ) := by
    rw [natNorm_eq (gauss_mul hx hy), N_mul]; push_cast; rw [natNorm_eq hx, natNorm_eq hy]
  exact_mod_cast h

theorem Dv.dvd_natNorm {α y : ℂ} (h : Dv α y) (hα : α ∈ triLattice) :
    natNorm α ∣ natNorm y := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [natNorm_mul hα ht]
  exact dvd_mul_right _ _

theorem Dv_mul_left {α β y : ℂ} (hβ : β ∈ triLattice) (h : Dv (α * β) y) : Dv α y := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨β * t, gauss_mul hβ ht, by ring⟩

theorem Dv_mul_right {α β y : ℂ} (hα : α ∈ triLattice) (h : Dv (α * β) y) : Dv β y := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨α * t, gauss_mul hα ht, by ring⟩

theorem natNorm_cast_eq {α : ℂ} (hα : α ∈ triLattice) :
    ((natNorm α : ℤ) : ℂ) = α * (starRingEnd ℂ) α := by
  have h := natNorm_eq hα
  rw [Complex.mul_conj, show Complex.normSq α = N α from rfl, ← h]
  norm_cast

/-- If `α ∣ y`, `β ∣ y` and the norms of `α, β` are coprime, then `αβ ∣ y`. -/
theorem Dv_mul_of_coprime {α β y : ℂ} (hα : α ∈ triLattice) (hβ : β ∈ triLattice)
    (hcop : Nat.Coprime (natNorm α) (natNorm β)) (h1 : Dv α y) (h2 : Dv β y) :
    Dv (α * β) y := by
  obtain ⟨s, hs, hys⟩ := h1
  obtain ⟨t, ht, hyt⟩ := h2
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1' : (u : ℂ) * (α * (starRingEnd ℂ) α) + v * (β * (starRingEnd ℂ) β) = 1 := by
    rw [← natNorm_cast_eq hα, ← natNorm_cast_eq hβ]
    exact_mod_cast huv
  refine ⟨t * u * (starRingEnd ℂ) α + s * v * (starRingEnd ℂ) β,
    gauss_add (gauss_mul (gauss_mul ht ⟨u, 0, by simp⟩) (gauss_conj hα))
      (gauss_mul (gauss_mul hs ⟨v, 0, by simp⟩) (gauss_conj hβ)), ?_⟩
  calc y = y * ((u : ℂ) * (α * (starRingEnd ℂ) α) + v * (β * (starRingEnd ℂ) β)) := by
        rw [h1', mul_one]
    _ = (β * t) * ((u : ℂ) * (α * (starRingEnd ℂ) α))
          + (α * s) * (v * (β * (starRingEnd ℂ) β)) := by
        rw [← hyt, ← hys]; ring
    _ = α * β * (t * u * (starRingEnd ℂ) α + s * v * (starRingEnd ℂ) β) := by ring

/-- The coordinates of an Eisenstein integer are unique. -/
theorem tri_inj {u v m n : ℤ} (h : (u : ℂ) + v * ω = (m : ℂ) + n * ω) : u = m ∧ v = n := by
  have h0 : ((u - m : ℤ) : ℂ) + ((v - n : ℤ) : ℂ) * ω = 0 := by
    push_cast; linear_combination h
  obtain ⟨h1, h2⟩ := tri_eq_zero h0
  exact ⟨by omega, by omega⟩

/-- `(a + bω)(s + rω) = (as - br) + (ar + bs - br)ω`. -/
theorem tri_mul (a b s r : ℤ) :
    ((a : ℂ) + b * ω) * ((s : ℂ) + r * ω)
      = ((a * s - b * r : ℤ) : ℂ) + ((a * r + b * s - b * r : ℤ) : ℂ) * ω := by
  push_cast
  linear_combination ((b : ℂ) * r) * ω_sq

theorem dv_gauss_iff {a b P : ℤ} (hP : Prime P) (hab : a ^ 2 - a * b + b ^ 2 = P) (ha : ¬ P ∣ a)
    (u v : ℤ) :
    Dv ((a : ℂ) + b * ω) ((u : ℂ) + v * ω) ↔ P ∣ v * a - u * b := by
  constructor
  · rintro ⟨t, ⟨s, r, rfl⟩, h⟩
    rw [tri_mul] at h
    obtain ⟨hu, hv⟩ := tri_inj h
    exact ⟨r, by rw [hu, hv, ← hab]; ring⟩
  · rintro ⟨r, hr⟩
    have h1 : P ∣ a * (u * (a - b) + v * b) :=
      ⟨u + b * r, by linear_combination u * hab + b * hr⟩
    obtain ⟨s, hs⟩ := (hP.dvd_or_dvd h1).resolve_left ha
    have hu : u = a * s - b * r := by
      have h : P * u = P * (a * s - b * r) := by
        linear_combination a * hs - b * hr - u * hab
      exact mul_left_cancel₀ hP.ne_zero h
    have hv : v = a * r + b * s - b * r := by
      have h : P * v = P * (a * r + b * s - b * r) := by
        linear_combination a * hr + b * hs - b * hr - v * hab
      exact mul_left_cancel₀ hP.ne_zero h
    refine ⟨(s : ℂ) + r * ω, ⟨s, r, rfl⟩, ?_⟩
    rw [tri_mul, ← hu, ← hv]

theorem dv_int_iff (P u v : ℤ) :
    Dv ((P : ℂ) + ((0 : ℤ) : ℂ) * ω) ((u : ℂ) + v * ω) ↔ P ∣ u ∧ P ∣ v := by
  constructor
  · rintro ⟨t, ⟨s, r, rfl⟩, h⟩
    rw [tri_mul] at h
    obtain ⟨hu, hv⟩ := tri_inj h
    exact ⟨⟨s, by rw [hu]; ring⟩, ⟨r, by rw [hv]; ring⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
    refine ⟨(s : ℂ) + r * ω, ⟨s, r, rfl⟩, ?_⟩
    rw [tri_mul, hs, hr]
    push_cast
    ring

/-- A representation `p = a² - ab + b²` of a split prime, with `p ∤ a, b, a - b, 3`. -/
theorem split_rep {p : ℕ} (hp : IsSplit p) : ∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = (p : ℤ) ∧
    ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ a - b ∧ ¬ (p : ℤ) ∣ 3 ∧ ¬ (p : ℤ) ∣ 2 * a - b := by
  obtain ⟨a, b, hab, hpa⟩ := exists_primitive_rep hp 1 le_rfl
  rw [pow_one] at hab
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have hp7 := two_le_split hp
  have hpb : ¬ (p : ℤ) ∣ b := by
    intro h
    have h1 : (p : ℤ) ∣ a ^ 2 := by
      have e : a ^ 2 = (p : ℤ) - b * (b - a) := by linarith
      rw [e]; exact dvd_sub dvd_rfl (dvd_mul_of_dvd_left h _)
    exact hpa (hP.dvd_of_dvd_pow h1)
  have hpab : ¬ (p : ℤ) ∣ a - b := by
    intro h
    have h1 : (p : ℤ) ∣ a ^ 2 := by
      have e : a ^ 2 = (p : ℤ) + (a - b) * b := by linarith
      rw [e]; exact dvd_add dvd_rfl (dvd_mul_of_dvd_left h _)
    exact hpa (hP.dvd_of_dvd_pow h1)
  have hp3 : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have h1 := Int.le_of_dvd (by norm_num) h
    omega
  refine ⟨a, b, hab, hpa, hpb, hpab, hp3, ?_⟩
  intro h
  have h1 : (p : ℤ) ∣ 3 * b ^ 2 := by
    have e : 3 * b ^ 2 = 4 * (p : ℤ) - (2 * a - b) * (2 * a - b) := by linarith
    rw [e]; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left h _)
  rcases hP.dvd_or_dvd h1 with h2 | h2
  · exact hp3 h2
  · exact hpb (hP.dvd_of_dvd_pow h2)

/-- A split prime `p = ϖ ϖ̄`: `1_{p ∣ N(y)} = 1_{ϖ ∣ y} + 1_{ϖ̄ ∣ y} - 1_{p ∣ y}`. -/
theorem single_prime {p : ℕ} (hp : IsSplit p) : ∃ c : Fin 3 → ℂ,
    (∀ k, c k ∈ triLattice) ∧ natNorm (c 0) = p ∧ natNorm (c 1) = p ∧ natNorm (c 2) = p ^ 2 ∧
    ∀ y ∈ triLattice, (if p ∣ natNorm y then (1 : ℝ) else 0)
      = (if Dv (c 0) y then 1 else 0) + (if Dv (c 1) y then 1 else 0)
        - (if Dv (c 2) y then 1 else 0) := by
  obtain ⟨a, b, hab, hpa, hpb, hpab, hp3, hp2ab⟩ := split_rep hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have hab' : (a - b) ^ 2 - (a - b) * (-b) + (-b) ^ 2 = (p : ℤ) := by rw [← hab]; ring
  refine ⟨![(a : ℂ) + b * ω, ((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω,
    ((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω], ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨a, b, rfl⟩
    · exact ⟨a - b, -b, rfl⟩
    · exact ⟨p, 0, rfl⟩
  · show natNorm ((a : ℂ) + b * ω) = p
    have h := natNorm_tri a b
    rw [hab] at h
    exact_mod_cast h
  · show natNorm (((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω) = p
    have h := natNorm_tri (a - b) (-b)
    rw [hab'] at h
    exact_mod_cast h
  · show natNorm (((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω) = p ^ 2
    have h := natNorm_tri p 0
    have e : ((p : ℤ)) ^ 2 - (p : ℤ) * 0 + 0 ^ 2 = ((p ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    exact_mod_cast h
  · rintro y ⟨u, v, rfl⟩
    show (if p ∣ natNorm ((u : ℂ) + v * ω) then (1 : ℝ) else 0)
      = (if Dv ((a : ℂ) + b * ω) ((u : ℂ) + v * ω) then 1 else 0)
        + (if Dv (((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω) ((u : ℂ) + v * ω) then 1 else 0)
        - (if Dv (((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω) ((u : ℂ) + v * ω)
            then 1 else 0)
    have hF3 : p ∣ natNorm ((u : ℂ) + v * ω) ↔ (p : ℤ) ∣ u ^ 2 - u * v + v ^ 2 := by
      rw [← natNorm_tri, Int.natCast_dvd_natCast]
    have hF1 := dv_gauss_iff hP hab hpa u v
    have hF1' := dv_gauss_iff hP hab' hpab u v
    have hF2 := dv_int_iff (p : ℤ) u v
    have hprod : (v * a - u * b) * (v * (a - b) - u * -b)
        = v ^ 2 * p - b ^ 2 * (u ^ 2 - u * v + v ^ 2) := by
      rw [← hab]; ring
    have hA : (p : ℤ) ∣ u ^ 2 - u * v + v ^ 2 ↔
        ((p : ℤ) ∣ v * a - u * b ∨ (p : ℤ) ∣ v * (a - b) - u * -b) := by
      constructor
      · intro h
        have h1 : (p : ℤ) ∣ (v * a - u * b) * (v * (a - b) - u * -b) := by
          rw [hprod]; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
        exact hP.dvd_or_dvd h1
      · intro h
        have h1 : (p : ℤ) ∣ (v * a - u * b) * (v * (a - b) - u * -b) := by
          rcases h with h | h
          · exact dvd_mul_of_dvd_left h _
          · exact dvd_mul_of_dvd_right h _
        have h2 : (p : ℤ) ∣ b ^ 2 * (u ^ 2 - u * v + v ^ 2) := by
          have e : b ^ 2 * (u ^ 2 - u * v + v ^ 2)
              = v ^ 2 * p - (v * a - u * b) * (v * (a - b) - u * -b) := by rw [hprod]; ring
          rw [e]; exact dvd_sub (dvd_mul_left _ _) h1
        rcases hP.dvd_or_dvd h2 with h3 | h3
        · exact absurd (hP.dvd_of_dvd_pow h3) hpb
        · exact h3
    have hB : ((p : ℤ) ∣ v * a - u * b ∧ (p : ℤ) ∣ v * (a - b) - u * -b) ↔
        ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hs : (p : ℤ) ∣ u * (b * (2 * a - b)) := by
          have e : u * (b * (2 * a - b))
              = a * (v * (a - b) - u * -b) - (a - b) * (v * a - u * b) := by ring
          rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
        have hu : (p : ℤ) ∣ u := by
          rcases hP.dvd_or_dvd hs with h | h
          · exact h
          · rcases hP.dvd_or_dvd h with h | h
            · exact absurd h hpb
            · exact absurd h hp2ab
        have hv : (p : ℤ) ∣ v * a := by
          have e : v * a = (v * a - u * b) + u * b := by ring
          rw [e]; exact dvd_add h1 (dvd_mul_of_dvd_left hu _)
        exact ⟨hu, (hP.dvd_or_dvd hv).resolve_right hpa⟩
      · rintro ⟨h1, h2⟩
        exact ⟨dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _),
          dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)⟩
    have e1 : (if p ∣ natNorm ((u : ℂ) + v * ω) then (1 : ℝ) else 0)
        = if ((p : ℤ) ∣ v * a - u * b ∨ (p : ℤ) ∣ v * (a - b) - u * -b) then 1 else 0 :=
      if_congr (hF3.trans hA) rfl rfl
    have e2 : (if Dv (((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω) ((u : ℂ) + v * ω)
          then (1 : ℝ) else 0)
        = if ((p : ℤ) ∣ v * a - u * b ∧ (p : ℤ) ∣ v * (a - b) - u * -b) then 1 else 0 :=
      if_congr (hF2.trans hB.symm) rfl rfl
    rw [e1, e2, if_congr hF1 rfl rfl, if_congr hF1' rfl rfl]
    by_cases hX : (p : ℤ) ∣ v * a - u * b <;> by_cases hZ : (p : ℤ) ∣ v * (a - b) - u * -b <;>
      simp [hX, hZ]

def sgn3 (k : Fin 3) : ℝ := if k = 2 then -1 else 1

theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

set_option maxHeartbeats 1000000 in
theorem factor_set : ∀ S : Finset ℕ, (∀ p ∈ S, IsSplit p) → ∃ (A : Finset ℂ) (ε : ℂ → ℝ),
    (∀ α ∈ A, α ∈ triLattice ∧ (∏ p ∈ S, p) ∣ natNorm α ∧ natNorm α ∣ (∏ p ∈ S, p) ^ 2
      ∧ |ε α| ≤ 1) ∧
    (∀ y ∈ triLattice, (if ∀ p ∈ S, p ∣ natNorm y then (1 : ℝ) else 0)
      = ∑ α ∈ A, ε α * (if Dv α y then 1 else 0)) ∧
    ∑ α ∈ A, ε α / (natNorm α : ℝ) = ∏ p ∈ S, (2 / (p : ℝ) - 1 / (p : ℝ) ^ 2) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨{1}, fun _ => 1, ?_, ?_, ?_⟩
    rotate_left 2
    · have h1 : natNorm (1 : ℂ) = 1 := by simp [natNorm, N]
      simp [h1]
    · intro α hα
      rw [Finset.mem_singleton] at hα
      subst hα
      have h1 : natNorm (1 : ℂ) = 1 := by simp [natNorm, N]
      exact ⟨⟨1, 0, by simp⟩, by simp [h1], by simp [h1], by simp⟩
    · intro y hy
      have h : Dv 1 y := ⟨y, hy, (one_mul y).symm⟩
      rw [Finset.sum_singleton, if_pos h, if_pos (fun p hp => by simp at hp)]
      norm_num
  | insert p S hpS ih =>
    intro hS
    have hp : IsSplit p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, IsSplit q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨A, ε, hA, hid, hW⟩ := ih hS'
    obtain ⟨c, hcl, hc0, hc1, hc2, hcid⟩ := single_prime hp
    have s0 : sgn3 0 = 1 := by unfold sgn3; rw [if_neg (by decide)]
    have s1 : sgn3 1 = 1 := by unfold sgn3; rw [if_neg (by decide)]
    have s2 : sgn3 2 = -1 := by unfold sgn3; rw [if_pos rfl]
    obtain ⟨P, hPdef⟩ : ∃ P : ℕ, P = ∏ q ∈ S, q := ⟨_, rfl⟩
    rw [← hPdef] at hA
    have hprod : ∏ q ∈ insert p S, q = p * P := by rw [Finset.prod_insert hpS, hPdef]
    have hcopP : Nat.Coprime P p := by
      rw [hPdef]
      exact Nat.Coprime.prod_left fun q hq =>
        (Nat.coprime_primes (hS' q hq).1 hp.1).mpr (fun h => hpS (h ▸ hq))
    have hcN : ∀ k, p ∣ natNorm (c k) ∧ natNorm (c k) ∣ p ^ 2 := by
      intro k
      rcases fin3_cases k with rfl | rfl | rfl
      · rw [hc0]; exact ⟨dvd_rfl, dvd_pow_self p two_ne_zero⟩
      · rw [hc1]; exact ⟨dvd_rfl, dvd_pow_self p two_ne_zero⟩
      · rw [hc2]; exact ⟨dvd_pow_self p two_ne_zero, dvd_rfl⟩
    have hcopα : ∀ α ∈ A, ∀ k, Nat.Coprime (natNorm α) (natNorm (c k)) := by
      intro α hα k
      have h1 : Nat.Coprime (P ^ 2) (p ^ 2) := Nat.Coprime.pow 2 2 hcopP
      exact Nat.Coprime.coprime_dvd_left (hA α hα).2.2.1
        (Nat.Coprime.coprime_dvd_right (hcN k).2 h1)
    have hcopαp : ∀ α ∈ A, ¬ p ∣ natNorm α := by
      intro α hα hdiv
      have h1 : Nat.Coprime (natNorm α) p :=
        Nat.Coprime.coprime_dvd_left (hA α hα).2.2.1 (Nat.Coprime.pow_left 2 hcopP)
      exact hp.1.one_lt.ne' (h1.symm.eq_one_of_dvd hdiv)
    have hc_ne : ∀ k, c k ≠ 0 := by
      intro k h0
      have h := (hcN k).2
      rw [h0] at h
      have hz : natNorm (0 : ℂ) = 0 := by simp [natNorm, N]
      rw [hz] at h
      have := Nat.eq_zero_of_zero_dvd h
      have := hp.1.pos
      have : 0 < p ^ 2 := by positivity
      omega
    have key2 : ∀ α ∈ A, ∀ α' ∈ A, ∀ k : Fin 3, k ≠ 2 → α * c k ≠ α' * c 2 := by
      intro α hα α' hα' k hk heq
      have hn := congrArg natNorm heq
      have hck : natNorm (c k) = p := by
        rcases fin3_cases k with rfl | rfl | rfl
        · exact hc0
        · exact hc1
        · exact absurd rfl hk
      rw [natNorm_mul (hA α hα).1 (hcl k), natNorm_mul (hA α' hα').1 (hcl 2), hc2, hck] at hn
      have h2 : natNorm α = natNorm α' * p :=
        Nat.eq_of_mul_eq_mul_right hp.1.pos (by rw [hn]; ring)
      exact hcopαp α hα ⟨natNorm α', by rw [h2]; ring⟩
    have key01 : ∀ α ∈ A, ∀ α' ∈ A, α * c 0 ≠ α' * c 1 := by
      intro α hα α' hα' heq
      have hβl : α * c 0 ∈ triLattice := gauss_mul (hA α hα).1 (hcl 0)
      have d0 : Dv (c 0) (α * c 0) := ⟨α, (hA α hα).1, mul_comm _ _⟩
      have d1 : Dv (c 1) (α * c 0) := ⟨α', (hA α' hα').1, by rw [heq]; ring⟩
      have hi := hcid _ hβl
      rw [if_pos d0, if_pos d1] at hi
      have d2 : Dv (c 2) (α * c 0) := by
        by_contra hnot
        rw [if_neg hnot] at hi
        split_ifs at hi <;> linarith
      have h2 := d2.dvd_natNorm (hcl 2)
      rw [hc2, natNorm_mul (hA α hα).1 (hcl 0), hc0, sq] at h2
      exact hcopαp α hα ((Nat.mul_dvd_mul_iff_right hp.1.pos).mp h2)
    have hinj : ∀ x ∈ A ×ˢ (Finset.univ : Finset (Fin 3)),
        ∀ x' ∈ A ×ˢ (Finset.univ : Finset (Fin 3)), x.1 * c x.2 = x'.1 * c x'.2 → x = x' := by
      rintro ⟨α, k⟩ hx ⟨α', k'⟩ hx' heq
      have hα := (Finset.mem_product.mp hx).1
      have hα' := (Finset.mem_product.mp hx').1
      simp only at heq hα hα'
      have hk : k = k' := by
        rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases k' with rfl | rfl | rfl
        · rfl
        · exact absurd heq (key01 α hα α' hα')
        · exact absurd heq (key2 α hα α' hα' 0 (by decide))
        · exact absurd heq.symm (key01 α' hα' α hα)
        · rfl
        · exact absurd heq (key2 α hα α' hα' 1 (by decide))
        · exact absurd heq.symm (key2 α' hα' α hα 0 (by decide))
        · exact absurd heq.symm (key2 α' hα' α hα 1 (by decide))
        · rfl
      subst hk
      have h : α = α' := mul_right_cancel₀ (hc_ne k) heq
      rw [h]
    refine ⟨(A ×ˢ (Finset.univ : Finset (Fin 3))).image (fun x : ℂ × Fin 3 => x.1 * c x.2),
      fun β => ∑ x ∈ (A ×ˢ (Finset.univ : Finset (Fin 3))).filter
        (fun x : ℂ × Fin 3 => x.1 * c x.2 = β), ε x.1 * sgn3 x.2, ?_, ?_, ?_⟩
    rotate_left 2
    · have hRW : ∑ β ∈ (A ×ˢ (Finset.univ : Finset (Fin 3))).image
            (fun x : ℂ × Fin 3 => x.1 * c x.2),
            (∑ x ∈ (A ×ˢ (Finset.univ : Finset (Fin 3))).filter
              (fun x : ℂ × Fin 3 => x.1 * c x.2 = β), ε x.1 * sgn3 x.2) / (natNorm β : ℝ)
          = ∑ x ∈ A ×ˢ (Finset.univ : Finset (Fin 3)),
              ε x.1 * sgn3 x.2 / (natNorm (x.1 * c x.2) : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℂ × Fin 3 => x.1 * c x.2)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      have hk : ∀ k : Fin 3, ∑ α ∈ A, ε α * sgn3 k / (natNorm (α * c k) : ℝ)
          = sgn3 k / (natNorm (c k) : ℝ) * ∑ α ∈ A, ε α / (natNorm α : ℝ) := by
        intro k
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [natNorm_mul (hA α hα).1 (hcl k)]
        push_cast
        ring
      rw [hRW, Finset.sum_product_right, Finset.sum_congr rfl (fun k _ => hk k), ← Finset.sum_mul,
        Fin.sum_univ_three, s0, s1, s2, hc0, hc1, hc2, hW, Finset.prod_insert hpS]
      push_cast
      ring
    · intro β hβ
      obtain ⟨⟨α, k⟩, hx, rfl⟩ := Finset.mem_image.mp hβ
      have hα := (Finset.mem_product.mp hx).1
      obtain ⟨hαl, hα1, hα2, hα3⟩ := hA α hα
      refine ⟨gauss_mul hαl (hcl k), ?_, ?_, ?_⟩
      · rw [hprod, natNorm_mul hαl (hcl k), mul_comm p P]
        exact mul_dvd_mul hα1 (hcN k).1
      · rw [hprod, natNorm_mul hαl (hcl k), mul_pow, mul_comm (p ^ 2)]
        exact mul_dvd_mul hα2 (hcN k).2
      · show |∑ x ∈ (A ×ˢ (Finset.univ : Finset (Fin 3))).filter
            (fun x : ℂ × Fin 3 => x.1 * c x.2 = α * c k), ε x.1 * sgn3 x.2| ≤ 1
        have hmem : (α, k) ∈ (A ×ˢ (Finset.univ : Finset (Fin 3))).filter
            (fun x : ℂ × Fin 3 => x.1 * c x.2 = α * c k) := Finset.mem_filter.mpr ⟨hx, rfl⟩
        rw [Finset.sum_eq_single_of_mem (α, k) hmem]
        · rw [abs_mul]
          have hs : |sgn3 k| ≤ 1 := by unfold sgn3; split_ifs <;> simp
          calc |ε α| * |sgn3 k| ≤ 1 * 1 := mul_le_mul hα3 hs (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · intro x hx' hne
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx'
          exact absurd (hinj x hx1 (α, k) hx hx2) hne
    · intro y hy
      have hL : (if ∀ q ∈ insert p S, q ∣ natNorm y then (1 : ℝ) else 0)
          = (if p ∣ natNorm y then 1 else 0) * (if ∀ q ∈ S, q ∣ natNorm y then 1 else 0) := by
        simp only [Finset.forall_mem_insert]
        by_cases h1 : p ∣ natNorm y <;> by_cases h2 : ∀ q ∈ S, q ∣ natNorm y <;> simp [h1, h2]
      have hc3 : (if p ∣ natNorm y then (1 : ℝ) else 0)
          = ∑ k : Fin 3, sgn3 k * (if Dv (c k) y then 1 else 0) := by
        have s0 : sgn3 0 = 1 := by unfold sgn3; rw [if_neg (by decide)]
        have s1 : sgn3 1 = 1 := by unfold sgn3; rw [if_neg (by decide)]
        have s2 : sgn3 2 = -1 := by unfold sgn3; rw [if_pos rfl]
        rw [hcid y hy, Fin.sum_univ_three, s0, s1, s2]
        ring
      have hR : ∑ β ∈ (A ×ˢ (Finset.univ : Finset (Fin 3))).image
            (fun x : ℂ × Fin 3 => x.1 * c x.2),
            (∑ x ∈ (A ×ˢ (Finset.univ : Finset (Fin 3))).filter
              (fun x : ℂ × Fin 3 => x.1 * c x.2 = β), ε x.1 * sgn3 x.2)
              * (if Dv β y then 1 else 0)
          = ∑ x ∈ A ×ˢ (Finset.univ : Finset (Fin 3)),
              ε x.1 * sgn3 x.2 * (if Dv (x.1 * c x.2) y then 1 else 0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℂ × Fin 3 => x.1 * c x.2)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hL, hc3, hid y hy, Finset.sum_mul_sum, hR, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α hα => ?_
      have hiff : Dv (α * c k) y ↔ Dv α y ∧ Dv (c k) y :=
        ⟨fun h => ⟨Dv_mul_left (hcl k) h, Dv_mul_right (hA α hα).1 h⟩,
          fun h => Dv_mul_of_coprime (hA α hα).1 (hcl k) (hcopα α hα k) h.1 h.2⟩
      rw [if_congr hiff rfl rfl]
      by_cases h1 : Dv α y <;> by_cases h2 : Dv (c k) y <;> simp [h1, h2]
      ring

theorem normFactor : NormFactor := by
  intro Q hQ
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hPF : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
  have hsqP : Squarefree (∏ p ∈ Q, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ Q, p)
    rwa [hPF] at this
  have hdiv : ∀ d ∈ (∏ p ∈ Q, p).divisors,
      Squarefree d ∧ (∀ p ∈ d.primeFactors, IsSplit p) ∧ 0 < d := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    refine ⟨Squarefree.squarefree_of_dvd hdvd hsqP, fun p hp => hQ p ?_,
      Nat.pos_of_mem_divisors hd⟩
    rw [← hPF]
    exact Nat.primeFactors_mono hdvd (Nat.mem_divisors.mp hd).2 hp
  choose! A ε hAε using factor_set
  refine ⟨fun d => A d.primeFactors, fun d => ε d.primeFactors, ?_, ?_, ?_⟩
  · intro d hd α hα
    obtain ⟨hsq, hsp, hd0⟩ := hdiv d hd
    obtain ⟨h1, -⟩ := hAε _ hsp
    rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
    obtain ⟨hl, -, h3, h4⟩ := h1 α hα
    have hpos : 0 < natNorm α := Nat.pos_of_dvd_of_pos h3 (pow_pos hd0 2)
    have hle : natNorm α ≤ d ^ 2 := Nat.le_of_dvd (pow_pos hd0 2) h3
    refine ⟨hl, ?_, ?_, h4⟩
    · rw [← natNorm_eq hl]; exact_mod_cast hpos
    · rw [← natNorm_eq hl]; exact_mod_cast hle
  · intro d hd d' hd' hne
    obtain ⟨hsq, hsp, hd0⟩ := hdiv d hd
    obtain ⟨hsq', hsp', hd0'⟩ := hdiv d' hd'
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
    obtain ⟨hsq, hsp, hd0⟩ := hdiv d hd
    obtain ⟨-, h2, -⟩ := hAε _ hsp
    rw [← h2 y hy]
    refine if_congr ⟨fun h p hp => (Nat.dvd_of_mem_primeFactors hp).trans h, fun h => ?_⟩ rfl rfl
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h

/-- **The sums of type I** (`TypeIBound` of `LemmaRProof.lean`), proved. -/
theorem typeIBound : TypeIBound := typeIBound_of normFactor gaussTypeI


end

end ArithmeticRigidity.PartII.Eis.LemmaRTypeI
