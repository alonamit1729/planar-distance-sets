import ArithmeticRigidity.PartII.LemmaRProof

/-!
# Part II, Section 5: the sums of type I in the proof of Lemma R (`ds:eq:typeI`)

Proved here: `typeIBound : TypeIBound` (large denominators), `completeSum : CompleteSum` (the
complete sum `c_R`), and the reductions `classMain_of : CosetSum → ClassMain` and
`smallTypeI_of : ClassMain → CompleteSum → SmallTypeI`.  `CosetSum` is proved in `LemmaRCoset.lean`,
which also contains `smallTypeI : SmallTypeI` and `lemmaR_of_sieve`.
-/

open Finset

namespace ArithmeticRigidity.PartII.LemmaRTypeI

open _root_.Classical FibreSums LemmaRProof

noncomputable section

/-! ## Statements -/

/-- `α ∣ y` in `ℤ[i]`, for complex numbers. -/
def Dv (α y : ℂ) : Prop := ∃ t ∈ gaussLattice, y = α * t

/-- `T_α(φ) = ∑_{0 < N(y) ≤ Y, α ∣ y} e(⟨φ, y⟩)`. -/
def Tsum (Y : ℝ) (φ α : ℂ) : ℂ := ∑ y ∈ (ballFin Y).filter (fun y => Dv α y), e (ip φ y)

/-- The factorization `1_{d ∣ N(y)} = ∑_{α ∈ A(d)} ε_α 1_{α ∣ y}` of the paper (before `ds:eq:Vpm`),
with `N(α) ≤ d²` and "`α` determines `d`". -/
def NormFactor : Prop :=
  ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∃ (A : ℕ → Finset ℂ) (ε : ℕ → ℂ → ℝ),
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ α ∈ A d,
      α ∈ gaussLattice ∧ 0 < N α ∧ N α ≤ (d : ℝ) ^ 2 ∧ |ε d α| ≤ 1) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ d' ∈ (∏ p ∈ Q, p).divisors, d ≠ d' →
      Disjoint (A d) (A d')) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ y ∈ gaussLattice,
      (if d ∣ natNorm y then (1 : ℝ) else 0) = ∑ α ∈ A d, ε d α * (if Dv α y then 1 else 0))

/-- `ds:eq:typeI` with `N(q) > (log Y)³`: `∑_{0 < N(α) < Δ²} |T_α(φ)| ≤ C Y/(log Y)²`. -/
def GaussTypeI : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ φ a q : ℂ, Approx Y φ a q → Real.log Y ^ 3 < N q →
    ∀ S : Finset ℂ, (∀ α ∈ S, α ∈ gaussLattice ∧ 0 < N α ∧ N α < Y ^ (1 / 5 : ℝ)) →
      ∑ α ∈ S, ‖Tsum Y φ α‖ ≤ C * (Y / Real.log Y ^ 2)

/-- `ds:eq:rows`, in the form used: if `ψ` is at distance at least `δ` from `ℤ[i]`, then
`|∑_{0 < N(y) ≤ R} e(⟨ψ, y⟩)| ≤ 1 + 3√R/δ`. -/
def RowsBound : Prop :=
  ∀ (ψ : ℂ) (R δ : ℝ), 1 ≤ R → 0 < δ → (∀ g ∈ gaussLattice, δ ≤ ‖ψ - g‖) →
    ‖∑ y ∈ ballFin R, e (ip ψ y)‖ ≤ 1 + 3 * Real.sqrt R / δ

/-- `T_α(φ) = ∑_{0 < N(y') ≤ Y/N(α)} e(⟨ᾱφ, y'⟩)` (after `ds:eq:rhoT`). -/
def ChangeVar : Prop :=
  ∀ (Y : ℝ) (φ α : ℂ), α ∈ gaussLattice → α ≠ 0 →
    Tsum Y φ α = ∑ t ∈ ballFin (Y / N α), e (ip ((starRingEnd ℂ) α * φ) t)

/-- The spacing step: `‖γ̄φ‖ ≥ 1/(2|q|)` for `γ ∈ ℤ[i]`, `0 < |γ| ≤ |q|/4`. -/
def Spacing : Prop :=
  ∀ (Y : ℝ) (φ a q γ : ℂ), Approx Y φ a q → γ ∈ gaussLattice → γ ≠ 0 → ‖γ‖ ≤ ‖q‖ / 4 →
    ∀ g ∈ gaussLattice, 1 / (2 * ‖q‖) ≤ ‖(starRingEnd ℂ) γ * φ - g‖

/-- The summation over a `4h`-separated set of points outside the disc of radius `4h`
(replaces the dyadic summation of the paper). -/
def CellSum : Prop :=
  ∀ (h D : ℝ) (S : Finset ℂ), 0 < h → 0 ≤ D → (∀ α ∈ S, 4 * h < ‖α‖ ∧ ‖α‖ ≤ D) →
    (∀ α ∈ S, ∀ α' ∈ S, α ≠ α' → 4 * h < ‖α - α'‖) →
    ∑ α ∈ S, 1 / N α ≤ 48 * (1 + Real.log (D / h + 1)) / h ^ 2

/-! ## The reduction of `TypeIBound` to the factorization and the sum over Gaussian integers -/

theorem mem_ballFin {Y : ℝ} {y : ℂ} : y ∈ ballFin Y ↔ y ∈ gaussLattice ∧ 0 < N y ∧ N y ≤ Y := by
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
      have hyl : y ∈ gaussLattice := (mem_ballFin.mp hy).1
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

/-! ## The sum over Gaussian integers from its four steps -/

theorem gaussTypeI_of (hR : RowsBound) (hCV : ChangeVar) (hSP : Spacing) (hCS : CellSum) :
    GaussTypeI := by
  refine ⟨2000000, 2 ^ 40, fun Y hY φ a q hap hq S hS => ?_⟩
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
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc ‖q‖ ≤ Real.sqrt 2 * (Lpar Y : ℝ) := hqL
      _ ≤ 2 * D ^ 5 := mul_le_mul h2 h1 (Nat.cast_nonneg _) (by norm_num)
  have hqpos : 0 < ‖q‖ := lt_of_lt_of_le one_pos hq1
  -- facts about `α ∈ S`
  have hSα : ∀ α ∈ S, α ∈ gaussLattice ∧ α ≠ 0 ∧ 1 ≤ N α ∧ ‖α‖ ≤ D ^ 4 ∧ 1 ≤ Y / N α ∧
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
  set bad := S.filter (fun α => ∃ g ∈ gaussLattice,
    ‖(starRingEnd ℂ) α * φ - g‖ < 1 / (4 * ‖q‖)) with hbad
  -- pointwise bounds
  have hpt : ∀ α ∈ S, ‖Tsum Y φ α‖ ≤ 25 * D ^ 25 + (if α ∈ bad then 25 * Y * (1 / N α) else 0) := by
    intro α hα
    obtain ⟨hαl, hα0, hN1, -, hR1, hsq⟩ := hSα α hα
    rw [hCV Y φ α hαl hα0]
    split_ifs with hb
    · have hcard : ((ballFin (Y / N α)).card : ℝ) ≤ 25 * (Y / N α) := by
        have hsub : ((ballFin (Y / N α) : Finset ℂ) : Set ℂ)
            ⊆ latticeDisc gaussLattice (Real.sqrt (Y / N α)) := by
          intro y hy
          obtain ⟨hy1, -, hy3⟩ := mem_ballFin.mp hy
          refine ⟨hy1, ?_⟩
          rw [N_eq] at hy3
          rw [← Real.sqrt_sq (norm_nonneg y)]
          exact Real.sqrt_le_sqrt hy3
        have h := card_le_of_subset_latticeDisc boxCoords_gauss (Real.sqrt_nonneg _) hsub
        have hs1 : 1 ≤ Real.sqrt (Y / N α) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR1
        have hs2 : Real.sqrt (Y / N α) ^ 2 = Y / N α := Real.sq_sqrt (by linarith)
        nlinarith
      have h1 : ‖∑ t ∈ ballFin (Y / N α), e (ip ((starRingEnd ℂ) α * φ) t)‖
          ≤ ((ballFin (Y / N α)).card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        simp [norm_e]
      have h25 : (0 : ℝ) ≤ 25 * D ^ 25 := by positivity
      have e1 : 25 * Y * (1 / N α) = 25 * (Y / N α) := by ring
      linarith
    · have hgood : ∀ g ∈ gaussLattice, 1 / (4 * ‖q‖) ≤ ‖(starRingEnd ℂ) α * φ - g‖ := by
        intro g hg
        by_contra hc
        push Not at hc
        exact hb (Finset.mem_filter.mpr ⟨hα, g, hg, hc⟩)
      have h := hR _ (Y / N α) (1 / (4 * ‖q‖)) hR1 (by positivity) hgood
      have e1 : 3 * Real.sqrt (Y / N α) / (1 / (4 * ‖q‖)) = 12 * Real.sqrt (Y / N α) * ‖q‖ := by
        field_simp; ring
      rw [e1] at h
      have h2 : 12 * Real.sqrt (Y / N α) * ‖q‖ ≤ 12 * D ^ 20 * (2 * D ^ 5) :=
        mul_le_mul (by linarith) hqD (norm_nonneg _) (by positivity)
      have h3 : (1 : ℝ) ≤ D ^ 25 := one_le_pow₀ (by linarith)
      have e2 : 12 * D ^ 20 * (2 * D ^ 5) = 24 * D ^ 25 := by ring
      linarith
  -- the bad points
  have hbadS : ∑ α ∈ bad, 1 / N α
      ≤ 48 * (1 + Real.log (D ^ 4 / (‖q‖ / 16) + 1)) / (‖q‖ / 16) ^ 2 := by
    refine hCS (‖q‖ / 16) (D ^ 4) bad (by positivity) (by positivity) ?_ ?_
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
      have hγl : α - α' ∈ gaussLattice :=
        sub_mem_gaussLattice α (hSα α hαS).1 α' (hSα α' hαS').1
      have := hSP Y φ a q (α - α') hap' hγl (sub_ne_zero.mpr hne)
        (by linarith) (g - g') (sub_mem_gaussLattice g hg g' hg')
      have e1 : (starRingEnd ℂ) (α - α') * φ - (g - g')
          = ((starRingEnd ℂ) α * φ - g) - ((starRingEnd ℂ) α' * φ - g') := by
        rw [map_sub]; ring
      rw [e1] at this
      have h3 := norm_sub_le ((starRingEnd ℂ) α * φ - g) ((starRingEnd ℂ) α' * φ - g')
      have e2 : 1 / (2 * ‖q‖) = 1 / (4 * ‖q‖) + 1 / (4 * ‖q‖) := by field_simp; ring
      linarith
  -- arithmetic
  have hcardS : (S.card : ℝ) ≤ 25 * D ^ 8 := by
    have hsub : ((S : Finset ℂ) : Set ℂ) ⊆ latticeDisc gaussLattice (D ^ 4) := fun α hα =>
      ⟨(hSα α hα).1, (hSα α hα).2.2.2.1⟩
    have h := card_le_of_subset_latticeDisc boxCoords_gauss (by positivity) hsub
    have h1 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hlogY0 : 0 < Real.log Y := by linarith
  have hfirst : (S.card : ℝ) * (25 * D ^ 25) ≤ 1000000 * (Y / Real.log Y ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h1 : Real.log Y ^ 2 ≤ 1600 * D ^ 2 := by
      rw [hlogY]
      have : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
      nlinarith
    have h2 : (S.card : ℝ) * (25 * D ^ 25) ≤ 625 * D ^ 33 := by
      calc (S.card : ℝ) * (25 * D ^ 25) ≤ 25 * D ^ 8 * (25 * D ^ 25) :=
            mul_le_mul_of_nonneg_right hcardS (by positivity)
        _ = 625 * D ^ 33 := by ring
    have h3 : D ^ 35 ≤ D ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (S.card : ℝ) * (25 * D ^ 25) * Real.log Y ^ 2
        ≤ 625 * D ^ 33 * (1600 * D ^ 2) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 1000000 * D ^ 35 := by ring
      _ ≤ 1000000 * Y := by rw [hYD]; linarith
  have hsecond : 25 * Y * ∑ α ∈ bad, 1 / N α ≤ 614400 * (Y / Real.log Y ^ 2) := by
    have hNq : N q = ‖q‖ ^ 2 := N_eq q
    have h1 : D ^ 4 / (‖q‖ / 16) + 1 ≤ Y := by
      have e1 : D ^ 4 / (‖q‖ / 16) = 16 * D ^ 4 / ‖q‖ := by field_simp
      have h2 : 16 * D ^ 4 / ‖q‖ ≤ 16 * D ^ 4 := div_le_self (by positivity) hq1
      have h3 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ (by linarith)
      have h4 : (32 : ℝ) ≤ D ^ 5 := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ D ^ 5 := pow_le_pow_left₀ (by norm_num) hD2 5
      have h5 : D ^ 9 ≤ D ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 : 17 * D ^ 4 ≤ D ^ 5 * D ^ 4 := by nlinarith [pow_pos hD0 4]
      rw [e1, hYD]
      nlinarith
    have h2 : Real.log (D ^ 4 / (‖q‖ / 16) + 1) ≤ Real.log Y :=
      Real.log_le_log (by positivity) h1
    have h3 : 48 * (1 + Real.log (D ^ 4 / (‖q‖ / 16) + 1)) / (‖q‖ / 16) ^ 2
        ≤ 24576 * Real.log Y / N q := by
      rw [hNq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 48 * (1 + Real.log (D ^ 4 / (‖q‖ / 16) + 1)) ≤ 96 * Real.log Y := by linarith
      nlinarith [sq_nonneg ‖q‖]
    have h4 : 24576 * Real.log Y / N q ≤ 24576 * Real.log Y / Real.log Y ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hq.le
    have e5 : 24576 * Real.log Y / Real.log Y ^ 3 = 24576 / Real.log Y ^ 2 := by
      field_simp
    calc 25 * Y * ∑ α ∈ bad, 1 / N α ≤ 25 * Y * (24576 / Real.log Y ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = 614400 * (Y / Real.log Y ^ 2) := by ring
  calc ∑ α ∈ S, ‖Tsum Y φ α‖
      ≤ ∑ α ∈ S, (25 * D ^ 25 + (if α ∈ bad then 25 * Y * (1 / N α) else 0)) :=
        Finset.sum_le_sum hpt
    _ = (S.card : ℝ) * (25 * D ^ 25) + 25 * Y * ∑ α ∈ bad, 1 / N α := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        rw [hbad, Finset.sum_filter]
        refine Finset.sum_congr rfl fun α hα => ?_
        simp only [Finset.mem_filter, hα, true_and]
    _ ≤ 1000000 * (Y / Real.log Y ^ 2) + 614400 * (Y / Real.log Y ^ 2) := add_le_add hfirst hsecond
    _ ≤ 2000000 * (Y / Real.log Y ^ 2) := by
        have : 0 ≤ Y / Real.log Y ^ 2 := by positivity
        linarith

/-! ## The spacing step -/

/-- Euclid's lemma in `ℤ[i]`, for complex numbers: if `a, q` are coprime and `q ∣ c a` then
`q ∣ c`. -/
theorem gauss_euclid {a q c g : ℂ} (ha : a ∈ gaussLattice) (hq : q ∈ gaussLattice)
    (hc : c ∈ gaussLattice) (hg : g ∈ gaussLattice) (hcop : GaussCoprime a q)
    (h : c * a = g * q) : ∃ t ∈ gaussLattice, c = q * t := by
  obtain ⟨a', rfl⟩ := mem_gauss_iff.mp ha
  obtain ⟨q', rfl⟩ := mem_gauss_iff.mp hq
  obtain ⟨c', rfl⟩ := mem_gauss_iff.mp hc
  obtain ⟨g', rfl⟩ := mem_gauss_iff.mp hg
  have h' : c' * a' = g' * q' := by
    apply GaussianInt.toComplex_inj.mp
    rw [map_mul, map_mul]; exact h
  have hrel : IsRelPrime a' q' := by
    intro d hda hdq
    obtain ⟨k, hk⟩ := hda
    obtain ⟨l, hl⟩ := hdq
    have hN := hcop (GaussianInt.toComplex d) (mem_gauss_iff.mpr ⟨d, rfl⟩)
      ⟨GaussianInt.toComplex k, mem_gauss_iff.mpr ⟨k, rfl⟩, by rw [hk, map_mul]⟩
      ⟨GaussianInt.toComplex l, mem_gauss_iff.mpr ⟨l, rfl⟩, by rw [hl, map_mul]⟩
    rw [N_toComplex] at hN
    have h1 : d.norm = 1 := by exact_mod_cast hN
    exact (Zsqrtd.norm_eq_one_iff' (by norm_num) d).mp h1
  have hco : IsCoprime q' a' := hrel.isCoprime.symm
  obtain ⟨t, ht⟩ := hco.dvd_of_dvd_mul_right ⟨g', by rw [h']; ring⟩
  exact ⟨GaussianInt.toComplex t, mem_gauss_iff.mpr ⟨t, rfl⟩, by rw [ht, map_mul]⟩

theorem spacing : Spacing := by
  intro Y φ a q γ hap hγ hγ0 hγq g hg
  obtain ⟨hal, hql, hq0, hcop, hqL, hβ⟩ := hap
  obtain ⟨c, hc⟩ : ∃ c, c = (starRingEnd ℂ) γ := ⟨_, rfl⟩
  rw [← hc]
  have hcl : c ∈ gaussLattice := hc ▸ gauss_conj hγ
  have hcn : ‖c‖ = ‖γ‖ := by rw [hc]; exact Complex.norm_conj γ
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcn
    exact hγ0 (norm_eq_zero.mp hcn.symm)
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.sqrt 2 * (Lpar Y : ℝ) := ⟨_, rfl⟩
  rw [← hM] at hqL
  have hMpos : 0 < M := lt_of_lt_of_le hqpos hqL
  have hLpos : 0 < (Lpar Y : ℝ) := by
    by_contra hc0
    push Not at hc0
    have h0 : (Lpar Y : ℝ) = 0 := le_antisymm hc0 (Nat.cast_nonneg _)
    rw [hM, h0] at hMpos
    simp at hMpos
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
    have hl : c * a - g * q ∈ gaussLattice :=
      sub_mem_gaussLattice _ (gauss_mul hcl hal) _ (gauss_mul hg hql)
    have h := gauss_one_le_N hl hne
    rw [N_eq] at h
    nlinarith [norm_nonneg (c * a - g * q)]
  have e1 : c * φ - g = (c * a - g * q) / q + c * (φ - a / q) := by field_simp; ring
  have h2 : 1 / ‖q‖ ≤ ‖(c * a - g * q) / q‖ := by
    rw [norm_div]; exact div_le_div_of_nonneg_right h1 hqpos.le
  have h3 : ‖c * (φ - a / q)‖ ≤ 1 / (2 * ‖q‖) := by
    rw [norm_mul, hcn]
    have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : Real.sqrt 2 / ((Lpar Y : ℝ) * ‖q‖) = 2 / (M * ‖q‖) := by
      rw [div_eq_div_iff (by positivity) (by positivity), hM]
      linear_combination ((Lpar Y : ℝ) * ‖q‖) * h22
    rw [hs] at hβ
    calc ‖γ‖ * ‖φ - a / q‖ ≤ (‖q‖ / 4) * (2 / (M * ‖q‖)) :=
          mul_le_mul hγq hβ (norm_nonneg _) (by positivity)
      _ = 1 / (2 * M) := by field_simp; ring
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

theorem geom_sum_bound (x : ℝ) (k : ℕ) :
    ‖∑ u ∈ Finset.Icc (-(k : ℤ)) k, e (x * u)‖ * (4 * |x - round x|) ≤ 2 := by
  have hconv : ∑ u ∈ Finset.Icc (-(k : ℤ)) k, e (x * u)
      = ∑ n ∈ Finset.range (2 * k + 1), e (x * ((n : ℝ) - k)) := by
    symm
    refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ) - k) (fun u : ℤ => (u + k).toNat) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [Finset.mem_Icc]
      omega
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      simp only [Finset.mem_range]
      omega
    · intro n _
      simp
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      have h0 : 0 ≤ u + k := by omega
      simp only [Int.toNat_of_nonneg h0]
      ring
    · intro n _
      push_cast
      rfl
  have key : (e x - 1) * ∑ n ∈ Finset.range (2 * k + 1), e (x * ((n : ℝ) - k))
      = e (x * (((2 * k + 1 : ℕ) : ℝ) - k)) - e (x * (((0 : ℕ) : ℝ) - k)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun n : ℕ => e (x * ((n : ℝ) - k)))]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e1 : x * (((n + 1 : ℕ) : ℝ) - k) = x + x * ((n : ℝ) - k) := by push_cast; ring
    rw [e1, e_add]; ring
  have h2 : ‖e x - 1‖ * ‖∑ n ∈ Finset.range (2 * k + 1), e (x * ((n : ℝ) - k))‖ ≤ 2 := by
    rw [← norm_mul, key]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_e, norm_e]; norm_num
  rw [hconv]
  have h3 := four_mul_le_norm_e_sub_one x
  have hn := norm_nonneg (∑ n ∈ Finset.range (2 * k + 1), e (x * ((n : ℝ) - k)))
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

/-- The integer points of the disc `u² + v² ≤ R`. -/
def discZ (R : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(⌊Real.sqrt R⌋₊ : ℤ)) ⌊Real.sqrt R⌋₊) ×ˢ
    (Finset.Icc (-(⌊Real.sqrt R⌋₊ : ℤ)) ⌊Real.sqrt R⌋₊)).filter
    (fun p => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R)

theorem rowsZ (x w R : ℝ) (hR : 0 ≤ R) :
    ‖∑ p ∈ discZ R, e (x * p.1 + w * p.2)‖ * (4 * |x - round x|)
      ≤ 2 * (2 * (⌊Real.sqrt R⌋₊ : ℝ) + 1) := by
  unfold discZ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊Real.sqrt R⌋₊ := ⟨_, rfl⟩
  rw [← hm, Finset.sum_filter, Finset.sum_product_right]
  have hrow : ∀ v ∈ Finset.Icc (-(m : ℤ)) m,
      ‖∑ u ∈ Finset.Icc (-(m : ℤ)) m,
        (if (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖
        * (4 * |x - round x|) ≤ 2 := by
    intro v hv
    have hvR : (v : ℝ) ^ 2 ≤ R := by
      rw [sq_le_iff_floor v hR, ← hm]; exact Finset.mem_Icc.mp hv
    have hc : 0 ≤ R - (v : ℝ) ^ 2 := by linarith
    have hset : (Finset.Icc (-(m : ℤ)) m).filter (fun u : ℤ => (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ R)
        = Finset.Icc (-(⌊Real.sqrt (R - (v : ℝ) ^ 2)⌋₊ : ℤ)) ⌊Real.sqrt (R - (v : ℝ) ^ 2)⌋₊ := by
      ext u
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, ← sq_le_iff_floor u hc, hm,
        ← sq_le_iff_floor u hR]
      constructor
      · rintro ⟨-, h⟩; linarith
      · intro h; exact ⟨by nlinarith [sq_nonneg (v : ℝ)], by linarith⟩
    rw [← Finset.sum_filter, hset]
    have e1 : ∑ u ∈ Finset.Icc (-(⌊Real.sqrt (R - (v : ℝ) ^ 2)⌋₊ : ℤ))
          ⌊Real.sqrt (R - (v : ℝ) ^ 2)⌋₊, e (x * u + w * v)
        = e (w * v) * ∑ u ∈ Finset.Icc (-(⌊Real.sqrt (R - (v : ℝ) ^ 2)⌋₊ : ℤ))
          ⌊Real.sqrt (R - (v : ℝ) ^ 2)⌋₊, e (x * u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [e_add, mul_comm]
    rw [e1, norm_mul, norm_e, one_mul]
    exact geom_sum_bound x _
  have hcard : ((Finset.Icc (-(m : ℤ)) m).card : ℝ) = 2 * (m : ℝ) + 1 := by
    have : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by rw [Int.card_Icc]; omega
    rw [this]; push_cast; ring
  calc ‖∑ v ∈ Finset.Icc (-(m : ℤ)) m, ∑ u ∈ Finset.Icc (-(m : ℤ)) m,
          (if (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖
        * (4 * |x - round x|)
      ≤ (∑ v ∈ Finset.Icc (-(m : ℤ)) m, ‖∑ u ∈ Finset.Icc (-(m : ℤ)) m,
          (if (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖)
        * (4 * |x - round x|) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ v ∈ Finset.Icc (-(m : ℤ)) m, ‖∑ u ∈ Finset.Icc (-(m : ℤ)) m,
          (if (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ R then e (x * u + w * v) else 0)‖
        * (4 * |x - round x|) := Finset.sum_mul _ _ _
    _ ≤ ∑ _v ∈ Finset.Icc (-(m : ℤ)) m, (2 : ℝ) := Finset.sum_le_sum hrow
    _ = 2 * (2 * (m : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

theorem sum_ballFin_eq (ψ : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ∑ y ∈ ballFin R, e (ip ψ y) + 1 = ∑ p ∈ discZ R, e (ψ.re * p.1 + ψ.im * p.2) := by
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ discZ R := by simp [discZ, hR]
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [Int.cast_zero, mul_zero, add_zero, e_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_nbij' (fun y => (⌊y.re⌋, ⌊y.im⌋))
    (fun p : ℤ × ℤ => (p.1 : ℂ) + p.2 * Complex.I) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨⟨a, b, rfl⟩, h2, h3⟩ := mem_ballFin.mp hy
    rw [N_gauss] at h2 h3
    have e1 : (⌊((a : ℂ) + b * Complex.I).re⌋, ⌊((a : ℂ) + b * Complex.I).im⌋) = (a, b) := by
      simp
    simp only [e1]
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro h
      rw [Prod.mk.injEq] at h
      rw [h.1, h.2] at h2
      simp at h2
    · unfold discZ
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h3⟩
      · rw [Finset.mem_Icc, ← sq_le_iff_floor a hR]; nlinarith [sq_nonneg (b : ℝ)]
      · rw [Finset.mem_Icc, ← sq_le_iff_floor b hR]; nlinarith [sq_nonneg (a : ℝ)]
  · intro p hp
    obtain ⟨hp0, hp1⟩ := Finset.mem_erase.mp hp
    have hp2 := (Finset.mem_filter.mp hp1).2
    refine mem_ballFin.mpr ⟨⟨p.1, p.2, rfl⟩, ?_, ?_⟩
    · rw [N_gauss]
      by_contra hc
      push Not at hc
      have ha : (p.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      have hb : (p.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
      have ha' : p.1 = 0 := by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.mp ha
      have hb' : p.2 = 0 := by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.mp hb
      exact hp0 (Prod.ext ha' hb')
    · rw [N_gauss]; exact hp2
  · intro y hy
    obtain ⟨⟨a, b, rfl⟩, -, -⟩ := mem_ballFin.mp hy
    simp
  · intro p _
    simp
  · intro y hy
    obtain ⟨⟨a, b, rfl⟩, -, -⟩ := mem_ballFin.mp hy
    congr 1
    simp [ip]

theorem rowsBound : RowsBound := by
  intro ψ R δ hR hδ hfar
  have hR0 : 0 ≤ R := by linarith
  have h1 := rowsZ ψ.re ψ.im R hR0
  have h2 := rowsZ ψ.im ψ.re R hR0
  have hswap : ∑ p ∈ discZ R, e (ψ.im * p.1 + ψ.re * p.2)
      = ∑ p ∈ discZ R, e (ψ.re * p.1 + ψ.im * p.2) := by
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
  obtain ⟨d1, hd1⟩ : ∃ d : ℝ, d = |ψ.re - round ψ.re| := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d : ℝ, d = |ψ.im - round ψ.im| := ⟨_, rfl⟩
  rw [← hd1] at h1
  rw [← hd2] at h2
  have hd1n : 0 ≤ d1 := hd1 ▸ abs_nonneg _
  have hd2n : 0 ≤ d2 := hd2 ▸ abs_nonneg _
  have hg := hfar ((round ψ.re : ℤ) + (round ψ.im : ℤ) * Complex.I) ⟨_, _, rfl⟩
  have hnorm : ‖ψ - ((round ψ.re : ℤ) + (round ψ.im : ℤ) * Complex.I)‖ ^ 2 = d1 ^ 2 + d2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hd1, hd2, sq_abs, sq_abs]
    simp
    ring
  have hδ2 : δ ^ 2 ≤ d1 ^ 2 + d2 ^ 2 := by
    rw [← hnorm]; exact pow_le_pow_left₀ hδ.le hg 2
  have hm1 : (⌊Real.sqrt R⌋₊ : ℝ) ≤ Real.sqrt R := Nat.floor_le (Real.sqrt_nonneg _)
  have hs1 : 1 ≤ Real.sqrt R := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR
  have hT1 : 0 ≤ ‖T + 1‖ := norm_nonneg _
  have hmain : ‖T + 1‖ * δ ≤ 3 * Real.sqrt R * (3 / 4) := by
    rcases le_total d2 d1 with h | h
    · have hδd : δ ≤ 3 / 2 * d1 := by
        by_contra hc
        push Not at hc
        nlinarith
      have := mul_le_mul_of_nonneg_left hδd hT1
      nlinarith
    · have hδd : δ ≤ 3 / 2 * d2 := by
        by_contra hc
        push Not at hc
        nlinarith
      have := mul_le_mul_of_nonneg_left hδd hT1
      nlinarith
  have hT2 : ‖T + 1‖ ≤ 3 * Real.sqrt R / δ := by
    rw [le_div_iff₀ hδ]; nlinarith
  have h5 := norm_sub_le (T + 1) 1
  rw [add_sub_cancel_right, norm_one] at h5
  linarith

/-! ## The sum over a separated set (in place of the dyadic summation) -/

def cellG (p : ℤ × ℤ) : ℝ :=
  if 1 ≤ max p.1.natAbs p.2.natAbs then 1 / ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ 2 else 0

def cellF (i : ℤ) : ℝ := if i = 0 then 0 else 1 / (i.natAbs : ℝ) ^ 2

def cellH (n : ℕ) : ℝ := if n = 0 then 0 else 3 / (n : ℝ)

theorem cellF_nonneg (i : ℤ) : 0 ≤ cellF i := by unfold cellF; split_ifs <;> positivity

theorem cellH_nonneg (n : ℕ) : 0 ≤ cellH n := by unfold cellH; split_ifs <;> positivity

theorem sum_cellH (K : ℕ) : ∑ n ∈ Finset.range (K + 1), cellH n ≤ 3 * (1 + Real.log K) := by
  rw [Finset.sum_range_succ']
  have h0 : cellH 0 = 0 := by simp [cellH]
  have h1 : ∑ n ∈ Finset.range K, cellH (n + 1) = 3 * ((harmonic K : ℚ) : ℝ) := by
    unfold harmonic
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cellH, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    push_cast
    rw [div_eq_mul_inv]
  rw [h0, h1, add_zero]
  have := harmonic_le_one_add_log K
  linarith

theorem sum_symm (K : ℕ) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    ∑ i ∈ Finset.Icc (-(K : ℤ)) K, F i.natAbs ≤ 2 * ∑ n ∈ Finset.range (K + 1), F n := by
  have hsub : Finset.Icc (-(K : ℤ)) K ⊆ (Finset.range (K + 1)).image (fun n : ℕ => (n : ℤ))
      ∪ (Finset.range (K + 1)).image (fun n : ℕ => -(n : ℤ)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_union]
    rcases le_total 0 i with h | h
    · left
      exact Finset.mem_image.mpr ⟨i.toNat, by rw [Finset.mem_range]; omega, Int.toNat_of_nonneg h⟩
    · right
      refine Finset.mem_image.mpr ⟨(-i).toNat, by rw [Finset.mem_range]; omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]; ring
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i : ℤ => F i.natAbs) (fun _ _ _ => hF _)
  have h2 := Finset.sum_union_inter
    (s₁ := (Finset.range (K + 1)).image (fun n : ℕ => (n : ℤ)))
    (s₂ := (Finset.range (K + 1)).image (fun n : ℕ => -(n : ℤ))) (f := fun i : ℤ => F i.natAbs)
  have h3 : 0 ≤ ∑ i ∈ (Finset.range (K + 1)).image (fun n : ℕ => (n : ℤ))
      ∩ (Finset.range (K + 1)).image (fun n : ℕ => -(n : ℤ)), F i.natAbs :=
    Finset.sum_nonneg fun _ _ => hF _
  have h4 : ∑ i ∈ (Finset.range (K + 1)).image (fun n : ℕ => (n : ℤ)), F i.natAbs
      = ∑ n ∈ Finset.range (K + 1), F n := by
    rw [Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    simp
  have h5 : ∑ i ∈ (Finset.range (K + 1)).image (fun n : ℕ => -(n : ℤ)), F i.natAbs
      = ∑ n ∈ Finset.range (K + 1), F n := by
    rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
    simp
  linarith

theorem half_sum (K : ℕ) :
    ∑ i ∈ Finset.Icc (-(K : ℤ)) K, ∑ j ∈ Finset.Icc (-(K : ℤ)) K,
      (if j.natAbs ≤ i.natAbs then cellF i else 0) ≤ 6 * (1 + Real.log K) := by
  have hin : ∀ i ∈ Finset.Icc (-(K : ℤ)) K, ∑ j ∈ Finset.Icc (-(K : ℤ)) K,
      (if j.natAbs ≤ i.natAbs then cellF i else 0) ≤ cellH i.natAbs := by
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.Icc (-(K : ℤ)) K).filter fun j : ℤ => j.natAbs ≤ i.natAbs).card : ℝ)
        ≤ 2 * (i.natAbs : ℝ) + 1 := by
      have hs : ((Finset.Icc (-(K : ℤ)) K).filter fun j : ℤ => j.natAbs ≤ i.natAbs)
          ⊆ Finset.Icc (-(i.natAbs : ℤ)) i.natAbs := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_Icc]
        omega
      have h1 := Finset.card_le_card hs
      have h2 : (Finset.Icc (-(i.natAbs : ℤ)) i.natAbs).card = 2 * i.natAbs + 1 := by
        rw [Int.card_Icc]; omega
      rw [h2] at h1
      exact_mod_cast h1
    by_cases hi : i = 0
    · simp [cellF, cellH, hi]
    · have hn : 1 ≤ i.natAbs := by omega
      have hn' : (1 : ℝ) ≤ (i.natAbs : ℝ) := by exact_mod_cast hn
      have hH : cellH i.natAbs = 3 / (i.natAbs : ℝ) := by
        unfold cellH; rw [if_neg (by omega)]
      have hFv : cellF i = 1 / (i.natAbs : ℝ) ^ 2 := by unfold cellF; rw [if_neg hi]
      rw [hH, hFv]
      calc _ ≤ (2 * (i.natAbs : ℝ) + 1) * (1 / (i.natAbs : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ 3 / (i.natAbs : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  have h1 := Finset.sum_le_sum hin
  have h2 := sum_symm K cellH cellH_nonneg
  have h3 := sum_cellH K
  linarith

theorem box_sum (K : ℕ) :
    ∑ p ∈ (Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K), cellG p
      ≤ 12 * (1 + Real.log K) := by
  have hterm : ∀ p ∈ (Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K),
      cellG p ≤ (if p.2.natAbs ≤ p.1.natAbs then cellF p.1 else 0)
        + (if p.1.natAbs ≤ p.2.natAbs then cellF p.2 else 0) := by
    intro p _
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (if p.2.natAbs ≤ p.1.natAbs then cellF p.1 else 0) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (if p.1.natAbs ≤ p.2.natAbs then cellF p.2 else 0) := ⟨_, rfl⟩
    rw [← hA, ← hB]
    have ha : 0 ≤ A := by
      rw [hA]; split_ifs
      · exact cellF_nonneg _
      · exact le_rfl
    have hb : 0 ≤ B := by
      rw [hB]; split_ifs
      · exact cellF_nonneg _
      · exact le_rfl
    by_cases h1 : 1 ≤ max p.1.natAbs p.2.natAbs
    · have hG : cellG p = 1 / ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ 2 := by
        unfold cellG; rw [if_pos h1]
      rcases le_total p.2.natAbs p.1.natAbs with h | h
      · have e1 : max p.1.natAbs p.2.natAbs = p.1.natAbs := max_eq_left h
        rw [e1] at h1 hG
        have e2 : A = 1 / (p.1.natAbs : ℝ) ^ 2 := by
          rw [hA, if_pos h]; unfold cellF; rw [if_neg (by omega)]
        linarith
      · have e1 : max p.1.natAbs p.2.natAbs = p.2.natAbs := max_eq_right h
        rw [e1] at h1 hG
        have e2 : B = 1 / (p.2.natAbs : ℝ) ^ 2 := by
          rw [hB, if_pos h]; unfold cellF; rw [if_neg (by omega)]
        linarith
    · have hG : cellG p = 0 := by unfold cellG; rw [if_neg h1]
      linarith
  have h1 := Finset.sum_le_sum hterm
  have e1 : ∑ p ∈ (Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K),
      (if p.2.natAbs ≤ p.1.natAbs then cellF p.1 else 0)
      = ∑ i ∈ Finset.Icc (-(K : ℤ)) K, ∑ j ∈ Finset.Icc (-(K : ℤ)) K,
        (if j.natAbs ≤ i.natAbs then cellF i else 0) := Finset.sum_product _ _ _
  have e2 : ∑ p ∈ (Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K),
      (if p.1.natAbs ≤ p.2.natAbs then cellF p.2 else 0)
      = ∑ i ∈ Finset.Icc (-(K : ℤ)) K, ∑ j ∈ Finset.Icc (-(K : ℤ)) K,
        (if j.natAbs ≤ i.natAbs then cellF i else 0) := Finset.sum_product_right _ _ _
  rw [Finset.sum_add_distrib, e1, e2] at h1
  have h2 := half_sum K
  linarith

theorem cellSum : CellSum := by
  intro h D S hh hD0 hS hsep
  have hfl : ∀ x : ℝ, h * ((⌊x / h⌋.natAbs : ℝ) - 1) ≤ |x|
      ∧ (⌊x / h⌋.natAbs : ℝ) ≤ |x| / h + 1 ∧ |x| ≤ h * ((⌊x / h⌋.natAbs : ℝ) + 1) := by
    intro x
    have h1 := Int.floor_le (x / h)
    have h2 := Int.lt_floor_add_one (x / h)
    rw [Nat.cast_natAbs, Int.cast_abs]
    have habs : |x| / h = |x / h| := by rw [abs_div, abs_of_pos hh]
    have hxe : |x| = h * |x / h| := by rw [← habs]; field_simp
    have a1 : |((⌊x / h⌋ : ℤ) : ℝ)| - 1 ≤ |x / h| := by
      rcases abs_cases ((⌊x / h⌋ : ℤ) : ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases abs_cases (x / h) with ⟨e', _⟩ | ⟨e', _⟩ <;> linarith
    have a2 : |((⌊x / h⌋ : ℤ) : ℝ)| ≤ |x / h| + 1 := by linarith
    have a3 : |x / h| ≤ |((⌊x / h⌋ : ℤ) : ℝ)| + 1 := by
      rcases abs_cases ((⌊x / h⌋ : ℤ) : ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases abs_cases (x / h) with ⟨e', _⟩ | ⟨e', _⟩ <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hxe]; exact mul_le_mul_of_nonneg_left a1 hh.le
    · rw [habs]; exact a2
    · rw [hxe]; exact mul_le_mul_of_nonneg_left a3 hh.le
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊D / h⌋₊ + 1 := ⟨_, rfl⟩
  have hinj : ∀ α ∈ S, ∀ α' ∈ S,
      ((⌊α.re / h⌋, ⌊α.im / h⌋) : ℤ × ℤ) = (⌊α'.re / h⌋, ⌊α'.im / h⌋) → α = α' := by
    intro α hα α' hα' heq
    by_contra hne
    have h1 := hsep α hα α' hα' hne
    rw [Prod.mk.injEq] at heq
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor heq.1
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor heq.2
    have h4 := Complex.norm_le_abs_re_add_abs_im (α - α')
    have e1 : |(α - α').re| = h * |α.re / h - α'.re / h| := by
      rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, Complex.sub_re]; congr 1; field_simp
    have e2 : |(α - α').im| = h * |α.im / h - α'.im / h| := by
      rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, Complex.sub_im]; congr 1; field_simp
    nlinarith
  have hpt : ∀ α ∈ S, 1 / N α ≤ 4 / h ^ 2 * cellG (⌊α.re / h⌋, ⌊α.im / h⌋)
      ∧ ((⌊α.re / h⌋, ⌊α.im / h⌋) : ℤ × ℤ) ∈
        (Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K) := by
    intro α hα
    obtain ⟨hα1, hα2⟩ := hS α hα
    obtain ⟨r1, r2, r3⟩ := hfl α.re
    obtain ⟨i1, i2, i3⟩ := hfl α.im
    have hre := Complex.abs_re_le_norm α
    have him := Complex.abs_im_le_norm α
    have hsum := Complex.norm_le_abs_re_add_abs_im α
    have hDh : D / h < (⌊D / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hKb : ∀ n : ℕ, (n : ℝ) ≤ D / h + 1 → n ≤ K := by
      intro n hn
      rw [hK]
      have : (n : ℝ) < ((⌊D / h⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.mp this
      omega
    have hdiv : ∀ x : ℝ, x ≤ D → x / h ≤ D / h := fun x hx =>
      div_le_div_of_nonneg_right hx hh.le
    have hk1 : ⌊α.re / h⌋.natAbs ≤ K := hKb _ (by have := hdiv _ (hre.trans hα2); linarith)
    have hk2 : ⌊α.im / h⌋.natAbs ≤ K := hKb _ (by have := hdiv _ (him.trans hα2); linarith)
    refine ⟨?_, ?_⟩
    swap
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max ⌊α.re / h⌋.natAbs ⌊α.im / h⌋.natAbs := ⟨_, rfl⟩
    have hMge : h * ((M : ℝ) - 1) ≤ ‖α‖ ∧ ‖α‖ ≤ 2 * h * ((M : ℝ) + 1) := by
      rcases le_total ⌊α.im / h⌋.natAbs ⌊α.re / h⌋.natAbs with hle | hle
      · rw [max_eq_left hle] at hM
        have hle' : (⌊α.im / h⌋.natAbs : ℝ) ≤ (⌊α.re / h⌋.natAbs : ℝ) := by exact_mod_cast hle
        rw [hM]
        refine ⟨by linarith, ?_⟩
        have := mul_le_mul_of_nonneg_left hle' hh.le
        linarith
      · rw [max_eq_right hle] at hM
        have hle' : (⌊α.re / h⌋.natAbs : ℝ) ≤ (⌊α.im / h⌋.natAbs : ℝ) := by exact_mod_cast hle
        rw [hM]
        refine ⟨by linarith, ?_⟩
        have := mul_le_mul_of_nonneg_left hle' hh.le
        linarith
    have hM2 : 2 ≤ M := by
      by_contra hc
      have hM1 : (M : ℝ) ≤ 1 := by
        have : M ≤ 1 := by omega
        exact_mod_cast this
      nlinarith
    have hM2' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hG : cellG (⌊α.re / h⌋, ⌊α.im / h⌋) = 1 / (M : ℝ) ^ 2 := by
      unfold cellG
      simp only
      rw [← hM, if_pos (by omega)]
    rw [hG]
    have hαn : h * (M : ℝ) / 2 ≤ ‖α‖ := by nlinarith
    have hN : (h * (M : ℝ) / 2) ^ 2 ≤ N α := by
      rw [N_eq]; exact pow_le_pow_left₀ (by positivity) hαn 2
    have hNpos : 0 < N α := lt_of_lt_of_le (by positivity) hN
    rw [div_mul_div_comm, div_le_div_iff₀ hNpos (by positivity)]
    nlinarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by rw [hK]; positivity
  have hKle : (K : ℝ) ≤ D / h + 1 := by
    rw [hK]; push_cast
    have := Nat.floor_le (div_nonneg hD0 hh.le)
    linarith
  have hlog : Real.log K ≤ Real.log (D / h + 1) := Real.log_le_log hKpos hKle
  have hG0 : ∀ p : ℤ × ℤ, 0 ≤ cellG p := by
    intro p; unfold cellG; split_ifs <;> positivity
  calc ∑ α ∈ S, 1 / N α
      ≤ ∑ α ∈ S, 4 / h ^ 2 * cellG (⌊α.re / h⌋, ⌊α.im / h⌋) :=
        Finset.sum_le_sum fun α hα => (hpt α hα).1
    _ = 4 / h ^ 2 * ∑ p ∈ S.image (fun α : ℂ => ((⌊α.re / h⌋, ⌊α.im / h⌋) : ℤ × ℤ)), cellG p := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 4 / h ^ 2 * ∑ p ∈ (Finset.Icc (-(K : ℤ)) K) ×ˢ (Finset.Icc (-(K : ℤ)) K), cellG p := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hG0 p)
        intro p hp
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
        exact (hpt α hα).2
    _ ≤ 4 / h ^ 2 * (12 * (1 + Real.log (D / h + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := box_sum K
        linarith
    _ = 48 * (1 + Real.log (D / h + 1)) / h ^ 2 := by ring

/-- `ds:eq:typeI` (with `N(q) > (log Y)³`), proved. -/
theorem gaussTypeI : GaussTypeI := gaussTypeI_of rowsBound changeVar spacing cellSum

/-! ## The factorization `1_{d ∣ N(y)} = ∑_{α ∈ A(d)} ε_α 1_{α ∣ y}` -/

theorem gauss_add {x y : ℂ} (hx : x ∈ gaussLattice) (hy : y ∈ gaussLattice) :
    x + y ∈ gaussLattice := by
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem natNorm_mul {x y : ℂ} (hx : x ∈ gaussLattice) (hy : y ∈ gaussLattice) :
    natNorm (x * y) = natNorm x * natNorm y := by
  have h : ((natNorm (x * y) : ℕ) : ℝ) = ((natNorm x * natNorm y : ℕ) : ℝ) := by
    rw [natNorm_eq (gauss_mul hx hy), N_mul]; push_cast; rw [natNorm_eq hx, natNorm_eq hy]
  exact_mod_cast h

theorem natNorm_gauss (u v : ℤ) : (natNorm ((u : ℂ) + v * Complex.I) : ℤ) = u ^ 2 + v ^ 2 := by
  have h := natNorm_eq (y := (u : ℂ) + v * Complex.I) ⟨u, v, rfl⟩
  rw [N_gauss] at h
  exact_mod_cast h

theorem Dv.dvd_natNorm {α y : ℂ} (h : Dv α y) (hα : α ∈ gaussLattice) :
    natNorm α ∣ natNorm y := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [natNorm_mul hα ht]
  exact dvd_mul_right _ _

theorem Dv_mul_left {α β y : ℂ} (hβ : β ∈ gaussLattice) (h : Dv (α * β) y) : Dv α y := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨β * t, gauss_mul hβ ht, by ring⟩

theorem Dv_mul_right {α β y : ℂ} (hα : α ∈ gaussLattice) (h : Dv (α * β) y) : Dv β y := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨α * t, gauss_mul hα ht, by ring⟩

theorem natNorm_cast_eq {α : ℂ} (hα : α ∈ gaussLattice) :
    ((natNorm α : ℤ) : ℂ) = α * (starRingEnd ℂ) α := by
  have h := natNorm_eq hα
  rw [Complex.mul_conj, show Complex.normSq α = N α from rfl, ← h]
  norm_cast

/-- If `α ∣ y`, `β ∣ y` and the norms of `α, β` are coprime, then `αβ ∣ y`. -/
theorem Dv_mul_of_coprime {α β y : ℂ} (hα : α ∈ gaussLattice) (hβ : β ∈ gaussLattice)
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

theorem dv_gauss_iff {a b P : ℤ} (hP : Prime P) (hab : a ^ 2 + b ^ 2 = P) (ha : ¬ P ∣ a)
    (u v : ℤ) :
    Dv ((a : ℂ) + b * Complex.I) ((u : ℂ) + v * Complex.I) ↔ P ∣ u * a + v * b := by
  constructor
  · rintro ⟨t, ⟨s, r, rfl⟩, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    have hu : u = a * s - b * r := by exact_mod_cast hre
    have hv : v = a * r + b * s := by exact_mod_cast him
    exact ⟨s, by rw [hu, hv, ← hab]; ring⟩
  · rintro ⟨s, hs⟩
    have h1 : P ∣ a * (v * a - u * b) :=
      ⟨v - b * s, by linear_combination (-b) * hs + v * hab⟩
    obtain ⟨r, hr⟩ := (hP.dvd_or_dvd h1).resolve_left ha
    have hu : u = a * s - b * r := by
      have h : P * u = P * (a * s - b * r) := by
        linear_combination a * hs - b * hr - u * hab
      exact mul_left_cancel₀ hP.ne_zero h
    have hv : v = a * r + b * s := by
      have h : P * v = P * (a * r + b * s) := by
        linear_combination a * hr + b * hs - v * hab
      exact mul_left_cancel₀ hP.ne_zero h
    refine ⟨(s : ℂ) + r * Complex.I, ⟨s, r, rfl⟩, ?_⟩
    rw [hu, hv]
    push_cast
    linear_combination (-(b : ℂ) * r) * Complex.I_sq

theorem dv_int_iff (P u v : ℤ) :
    Dv ((P : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) ((u : ℂ) + v * Complex.I) ↔ P ∣ u ∧ P ∣ v := by
  constructor
  · rintro ⟨t, ⟨s, r, rfl⟩, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨⟨s, by exact_mod_cast hre⟩, ⟨r, by exact_mod_cast him⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
    refine ⟨(s : ℂ) + r * Complex.I, ⟨s, r, rfl⟩, ?_⟩
    rw [hs, hr]
    push_cast
    ring

/-- A split prime `p = ϖ ϖ̄`: `1_{p ∣ N(y)} = 1_{ϖ ∣ y} + 1_{ϖ̄ ∣ y} - 1_{p ∣ y}`. -/
theorem single_prime {p : ℕ} (hp : IsSplit p) : ∃ c : Fin 3 → ℂ,
    (∀ k, c k ∈ gaussLattice) ∧ natNorm (c 0) = p ∧ natNorm (c 1) = p ∧ natNorm (c 2) = p ^ 2 ∧
    ∀ y ∈ gaussLattice, (if p ∣ natNorm y then (1 : ℝ) else 0)
      = (if Dv (c 0) y then 1 else 0) + (if Dv (c 1) y then 1 else 0)
        - (if Dv (c 2) y then 1 else 0) := by
  obtain ⟨a, b, hab, hpa⟩ := exists_primitive_rep hp 1 le_rfl
  rw [pow_one] at hab
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have hab' : a ^ 2 + (-b) ^ 2 = (p : ℤ) := by rw [neg_sq]; exact hab
  have hpb : ¬ (p : ℤ) ∣ b := by
    intro h
    have h1 : (p : ℤ) ∣ a ^ 2 := by
      have e : a ^ 2 = (p : ℤ) - b ^ 2 := by linarith
      rw [e]; exact dvd_sub dvd_rfl (dvd_pow h two_ne_zero)
    exact hpa (hP.dvd_of_dvd_pow h1)
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h1 := Int.le_of_dvd (by norm_num) h
    have h2 := two_le_split hp
    omega
  refine ⟨![(a : ℂ) + b * Complex.I, (a : ℂ) + ((-b : ℤ) : ℂ) * Complex.I,
    ((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I], ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨a, b, rfl⟩
    · exact ⟨a, -b, rfl⟩
    · exact ⟨p, 0, rfl⟩
  · show natNorm ((a : ℂ) + b * Complex.I) = p
    have h := natNorm_gauss a b
    rw [hab] at h
    exact_mod_cast h
  · show natNorm ((a : ℂ) + ((-b : ℤ) : ℂ) * Complex.I) = p
    have h := natNorm_gauss a (-b)
    rw [hab'] at h
    exact_mod_cast h
  · show natNorm (((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) = p ^ 2
    have h := natNorm_gauss p 0
    have e : ((p : ℤ)) ^ 2 + 0 ^ 2 = ((p ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    exact_mod_cast h
  · rintro y ⟨u, v, rfl⟩
    show (if p ∣ natNorm ((u : ℂ) + v * Complex.I) then (1 : ℝ) else 0)
      = (if Dv ((a : ℂ) + b * Complex.I) ((u : ℂ) + v * Complex.I) then 1 else 0)
        + (if Dv ((a : ℂ) + ((-b : ℤ) : ℂ) * Complex.I) ((u : ℂ) + v * Complex.I) then 1 else 0)
        - (if Dv (((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) ((u : ℂ) + v * Complex.I)
            then 1 else 0)
    have hF3 : p ∣ natNorm ((u : ℂ) + v * Complex.I) ↔ (p : ℤ) ∣ u ^ 2 + v ^ 2 := by
      rw [← natNorm_gauss, Int.natCast_dvd_natCast]
    have hF1 := dv_gauss_iff hP hab hpa u v
    have hF1' := dv_gauss_iff hP hab' hpa u v
    have hF2 := dv_int_iff (p : ℤ) u v
    have hprod : (u * a + v * b) * (u * a + v * -b) = a ^ 2 * (u ^ 2 + v ^ 2) - v ^ 2 * p := by
      rw [← hab]; ring
    have hA : (p : ℤ) ∣ u ^ 2 + v ^ 2 ↔ ((p : ℤ) ∣ u * a + v * b ∨ (p : ℤ) ∣ u * a + v * -b) := by
      constructor
      · intro h
        have h1 : (p : ℤ) ∣ (u * a + v * b) * (u * a + v * -b) := by
          rw [hprod]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_left _ _)
        exact hP.dvd_or_dvd h1
      · intro h
        have h1 : (p : ℤ) ∣ (u * a + v * b) * (u * a + v * -b) := by
          rcases h with h | h
          · exact dvd_mul_of_dvd_left h _
          · exact dvd_mul_of_dvd_right h _
        have h2 : (p : ℤ) ∣ a ^ 2 * (u ^ 2 + v ^ 2) := by
          have e : a ^ 2 * (u ^ 2 + v ^ 2)
              = (u * a + v * b) * (u * a + v * -b) + v ^ 2 * p := by rw [hprod]; ring
          rw [e]; exact dvd_add h1 (dvd_mul_left _ _)
        rcases hP.dvd_or_dvd h2 with h3 | h3
        · exact absurd (hP.dvd_of_dvd_pow h3) hpa
        · exact h3
    have hB : ((p : ℤ) ∣ u * a + v * b ∧ (p : ℤ) ∣ u * a + v * -b) ↔ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hs : (p : ℤ) ∣ 2 * (u * a) := by
          have e : 2 * (u * a) = (u * a + v * b) + (u * a + v * -b) := by ring
          rw [e]; exact dvd_add h1 h2
        have hd : (p : ℤ) ∣ 2 * (v * b) := by
          have e : 2 * (v * b) = (u * a + v * b) - (u * a + v * -b) := by ring
          rw [e]; exact dvd_sub h1 h2
        exact ⟨((hP.dvd_or_dvd ((hP.dvd_or_dvd hs).resolve_left hp2))).resolve_right hpa,
          ((hP.dvd_or_dvd ((hP.dvd_or_dvd hd).resolve_left hp2))).resolve_right hpb⟩
      · rintro ⟨h1, h2⟩
        exact ⟨dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _),
          dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)⟩
    have e1 : (if p ∣ natNorm ((u : ℂ) + v * Complex.I) then (1 : ℝ) else 0)
        = if ((p : ℤ) ∣ u * a + v * b ∨ (p : ℤ) ∣ u * a + v * -b) then 1 else 0 :=
      if_congr (hF3.trans hA) rfl rfl
    have e2 : (if Dv (((p : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) ((u : ℂ) + v * Complex.I)
          then (1 : ℝ) else 0)
        = if ((p : ℤ) ∣ u * a + v * b ∧ (p : ℤ) ∣ u * a + v * -b) then 1 else 0 :=
      if_congr (hF2.trans hB.symm) rfl rfl
    rw [e1, e2, if_congr hF1 rfl rfl, if_congr hF1' rfl rfl]
    by_cases hX : (p : ℤ) ∣ u * a + v * b <;> by_cases hZ : (p : ℤ) ∣ u * a + v * -b <;>
      simp [hX, hZ]

def sgn3 (k : Fin 3) : ℝ := if k = 2 then -1 else 1

theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

set_option maxHeartbeats 1000000 in
theorem factor_set : ∀ S : Finset ℕ, (∀ p ∈ S, IsSplit p) → ∃ (A : Finset ℂ) (ε : ℂ → ℝ),
    (∀ α ∈ A, α ∈ gaussLattice ∧ (∏ p ∈ S, p) ∣ natNorm α ∧ natNorm α ∣ (∏ p ∈ S, p) ^ 2
      ∧ |ε α| ≤ 1) ∧
    (∀ y ∈ gaussLattice, (if ∀ p ∈ S, p ∣ natNorm y then (1 : ℝ) else 0)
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
      have hβl : α * c 0 ∈ gaussLattice := gauss_mul (hA α hα).1 (hcl 0)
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

/-! ## Small denominators: the reduction of `SmallTypeI` to `ds:eq:classmain` and the complete sum -/

/-- The representative `r + s i` of a residue class. -/
def xi (x : ℕ × ℕ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- `ds:eq:classmain`: for `ℓ ≤ (log Y)³`, a set `𝒬'` of split primes not dividing `ℓ`,
`|β| ≤ 3 Y^{-1/8}` and every class `ξ` modulo `ℓ`,
`∑_{0 < N(y) ≤ Y, y ≡ ξ (ℓ)} ϑ_{λ,𝒬'}(y) e(⟨β, y⟩) = J(β, Y) ℓ⁻² ∑_d λ_d g(d) + O(Y^{391/400}/ℓ)`
(the paper's error term is `Δ(√Y + Y|β|)/ℓ + Δ²`). -/
def ClassMain : Prop :=
  ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ lam : ℕ → ℝ, (∀ d, |lam d| ≤ 1) →
    (∀ d : ℕ, Y ^ (1 / 10 : ℝ) ≤ d → lam d = 0) →
    ∀ Q' : Finset ℕ, (∀ p ∈ Q', IsSplit p) → ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ Real.log Y ^ 3 →
    (∀ p ∈ Q', ¬ p ∣ ℓ) → ∀ β : ℂ, ‖β‖ ≤ 3 * Y ^ (-(1 / 8 : ℝ)) →
    ∀ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ,
      ‖∑ y ∈ (ballFin Y).filter (fun y => cls ℓ y = x), ((theta lam Q' y : ℝ) : ℂ) * e (ip β y)
          - J β Y / (ℓ : ℂ) ^ 2
            * ((∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d : ℝ) : ℂ)‖
        ≤ C * Y ^ (391 / 400 : ℝ) / ℓ

/-- The complete sum: `|c_𝓡(a/q)| ≤ ℓ² V_{𝒬₁} N(q)^{-1/2}`, `ℓ = N(q)`, for `a, q` coprime and a
set `𝒬₁` of split primes dividing `ℓ`; `𝓡` is the set of classes `ξ` modulo `ℓ` with
`ρ_{𝒬₁}(ξ) = 1`, so that `|𝓡| = ℓ² V_{𝒬₁}`. -/
def CompleteSum : Prop :=
  ∀ (a q : ℂ) (Q₁ : Finset ℕ), a ∈ gaussLattice → q ∈ gaussLattice → q ≠ 0 → GaussCoprime a q →
    (∀ p ∈ Q₁, IsSplit p ∧ p ∣ natNorm q) →
    ‖∑ x ∈ Finset.range (natNorm q) ×ˢ Finset.range (natNorm q),
        ((rho Q₁ (xi x) : ℝ) : ℂ) * e (ip (a / q) (xi x))‖
      ≤ (natNorm q : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ))

theorem natNorm_xi (x : ℕ × ℕ) : (natNorm (xi x) : ℤ) = (x.1 : ℤ) ^ 2 + (x.2 : ℤ) ^ 2 := by
  have h := natNorm_gauss (x.1 : ℤ) (x.2 : ℤ)
  simpa [xi] using h

theorem e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  have h : (2 * Real.pi * ((m : ℝ)) * Complex.I : ℂ) = m * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem xi_cls {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u v : ℤ) :
    xi (cls ℓ ((u : ℂ) + v * Complex.I))
      = ((u % (ℓ : ℤ) : ℤ) : ℂ) + ((v % (ℓ : ℤ) : ℤ) : ℂ) * Complex.I := by
  have hd0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hcls : cls ℓ ((u : ℂ) + v * Complex.I) = ((u % (ℓ : ℤ)).toNat, (v % (ℓ : ℤ)).toNat) := by
    simp [cls]
  rw [hcls]
  unfold xi
  have h1 : (((u % (ℓ : ℤ)).toNat : ℕ) : ℤ) = u % ℓ := Int.toNat_of_nonneg (Int.emod_nonneg u hd0)
  have h2 : (((v % (ℓ : ℤ)).toNat : ℕ) : ℤ) = v % ℓ := Int.toNat_of_nonneg (Int.emod_nonneg v hd0)
  have h1' : (((u % (ℓ : ℤ)).toNat : ℕ) : ℂ) = ((u % (ℓ : ℤ) : ℤ) : ℂ) := by
    rw [← h1]; norm_cast
  have h2' : (((v % (ℓ : ℤ)).toNat : ℕ) : ℂ) = ((v % (ℓ : ℤ) : ℤ) : ℂ) := by
    rw [← h2]; norm_cast
  simp only [h1', h2']

theorem dvd_natNorm_cls {p ℓ : ℕ} (hp : p ∣ ℓ) (hℓ : 1 ≤ ℓ) {y : ℂ} (hy : y ∈ gaussLattice) :
    p ∣ natNorm y ↔ p ∣ natNorm (xi (cls ℓ y)) := by
  obtain ⟨u, v, rfl⟩ := hy
  rw [xi_cls hℓ, ← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast (m := p), natNorm_gauss,
    natNorm_gauss]
  have hmod : (u % (ℓ : ℤ)) ^ 2 + (v % (ℓ : ℤ)) ^ 2 ≡ u ^ 2 + v ^ 2 [ZMOD (p : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hp)
      (((Int.mod_modEq u ℓ).pow 2).add ((Int.mod_modEq v ℓ).pow 2))
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h => hmod.trans h, fun h => hmod.symm.trans h⟩

theorem e_cls {a q : ℂ} (ha : a ∈ gaussLattice) (hq : q ∈ gaussLattice) (hq0 : q ≠ 0)
    {y : ℂ} (hy : y ∈ gaussLattice) (hℓ : 1 ≤ natNorm q) :
    e (ip (a / q) y) = e (ip (a / q) (xi (cls (natNorm q) y))) := by
  obtain ⟨u, v, rfl⟩ := hy
  rw [xi_cls hℓ]
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = ((u / (natNorm q : ℤ) : ℤ) : ℂ)
      + ((v / (natNorm q : ℤ) : ℤ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have htl : t ∈ gaussLattice := ⟨_, _, ht⟩
  have hdecomp : (u : ℂ) + v * Complex.I
      = (((u % (natNorm q : ℤ) : ℤ) : ℂ) + ((v % (natNorm q : ℤ) : ℤ) : ℂ) * Complex.I)
        + ((natNorm q : ℤ) : ℂ) * t := by
    have hu := Int.emod_add_mul_ediv u (natNorm q : ℤ)
    have hv := Int.emod_add_mul_ediv v (natNorm q : ℤ)
    have hu' : (u : ℂ) = ((u % (natNorm q : ℤ) : ℤ) : ℂ)
        + ((natNorm q : ℤ) : ℂ) * ((u / (natNorm q : ℤ) : ℤ) : ℂ) := by exact_mod_cast hu.symm
    have hv' : (v : ℂ) = ((v % (natNorm q : ℤ) : ℤ) : ℂ)
        + ((natNorm q : ℤ) : ℂ) * ((v / (natNorm q : ℤ) : ℤ) : ℂ) := by exact_mod_cast hv.symm
    rw [ht]
    conv_lhs => rw [hu', hv']
    ring
  obtain ⟨m, n, hmn⟩ := gauss_mul (gauss_mul ha (gauss_conj hq)) (gauss_conj htl)
  have hint : ip (a / q) (((natNorm q : ℤ) : ℂ) * t) = (m : ℝ) := by
    unfold ip
    have e1 : a / q * (starRingEnd ℂ) (((natNorm q : ℤ) : ℂ) * t)
        = a * (starRingEnd ℂ) q * (starRingEnd ℂ) t := by
      rw [natNorm_cast_eq hq, map_mul, map_mul, Complex.conj_conj]
      field_simp
    rw [e1, hmn]
    simp
  rw [hdecomp, RedProof.ip_add_right, hint, e_add, e_int, mul_one]

theorem rho_cls {Q₁ : Finset ℕ} {ℓ : ℕ} (hQ₁ : ∀ p ∈ Q₁, p ∣ ℓ) (hℓ : 1 ≤ ℓ) {y : ℂ}
    (hy : y ∈ gaussLattice) : rho Q₁ y = rho Q₁ (xi (cls ℓ y)) := by
  unfold rho
  refine if_congr ⟨fun h p hp hd => h p hp ((dvd_natNorm_cls (hQ₁ p hp) hℓ hy).mpr hd),
    fun h p hp hd => h p hp ((dvd_natNorm_cls (hQ₁ p hp) hℓ hy).mp hd)⟩ rfl rfl

theorem rho_abs_le (Q : Finset ℕ) (y : ℂ) : |rho Q y| ≤ 1 := by
  unfold rho; split_ifs <;> simp

set_option maxHeartbeats 1000000 in
/-- `SmallTypeI` from `ds:eq:classmain` and the bound for the complete sum (`ds:eq:classes`,
`ds:eq:smallq`). -/
theorem smallTypeI_of (hCM : ClassMain) (hCS : CompleteSum) : SmallTypeI := by
  obtain ⟨C, Y₀, hCM⟩ := hCM
  refine ⟨|C| * 1200 ^ 3, max Y₀ 256, fun Y hY lam hlam hsupp Q hQ φ a q hap hq => ?_⟩
  have hY0 : Y₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hY256 : 256 ≤ Y := le_trans (le_max_right _ _) hY
  have hYpos : 0 < Y := by linarith
  obtain ⟨hal, hql, hq0, hcop, hqL, hβ⟩ := hap
  have hNq1 : 1 ≤ N q := gauss_one_le_N hql hq0
  have hℓN : (natNorm q : ℝ) = N q := natNorm_eq hql
  have hℓ1 : 1 ≤ natNorm q := by
    have : (1 : ℝ) ≤ (natNorm q : ℝ) := by rw [hℓN]; exact hNq1
    exact_mod_cast this
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = natNorm q := ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : Finset ℕ, Q₁ = Q.filter fun p => p ∣ natNorm q := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Finset ℕ, Q' = Q.filter fun p => ¬ p ∣ natNorm q := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℂ, β = φ - a / q := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ d ∈ (∏ p ∈ Q', p).divisors, lam d * gMul (gQ Q') d := ⟨_, rfl⟩
  rw [← hQ₁, ← hQ', ← hβdef, ← hG]
  rw [← hℓ] at hℓ1 hℓN
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hQ₁s : ∀ p ∈ Q₁, IsSplit p ∧ p ∣ natNorm q := by
    intro p hp
    rw [hQ₁] at hp
    exact ⟨hQ p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hQ₁d : ∀ p ∈ Q₁, p ∣ ℓ := fun p hp => by rw [hℓ]; exact (hQ₁s p hp).2
  have hQ's : ∀ p ∈ Q', IsSplit p := by
    intro p hp
    rw [hQ'] at hp
    exact hQ p (Finset.mem_filter.mp hp).1
  have hQ'd : ∀ p ∈ Q', ¬ p ∣ ℓ := by
    intro p hp
    rw [hQ'] at hp
    rw [hℓ]
    exact (Finset.mem_filter.mp hp).2
  -- `β` is small
  have hβs : ‖β‖ ≤ 3 * Y ^ (-(1 / 8 : ℝ)) := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Y ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
    have hX0 : 0 < X := hX ▸ Real.rpow_pos_of_pos hYpos _
    have hX8 : X ^ 8 = Y := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
    have hX2 : 2 ≤ X := by
      by_contra hc
      push Not at hc
      have : X ^ 8 < 2 ^ 8 := pow_lt_pow_left₀ hc hX0.le (by norm_num)
      norm_num at this
      linarith
    have hL : X - 1 < (Lpar Y : ℝ) := by
      unfold Lpar; rw [← hX]
      have := Nat.lt_floor_add_one X
      linarith
    have hLpos : 0 < (Lpar Y : ℝ) := by linarith
    have hq1 : 1 ≤ ‖q‖ := by
      rw [N_eq] at hNq1
      nlinarith [norm_nonneg q]
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [Real.rpow_neg hYpos.le, ← hX, hβdef]
    calc ‖φ - a / q‖ ≤ Real.sqrt 2 / ((Lpar Y : ℝ) * ‖q‖) := hβ
      _ ≤ (3 / 2) / (X / 2) := by
          refine div_le_div₀ (by norm_num) hs2 (by positivity) ?_
          nlinarith
      _ = 3 * X⁻¹ := by field_simp
  -- the pointwise identity
  have hpt : ∀ y ∈ ballFin Y, ((rho Q₁ y * theta lam Q' y : ℝ) : ℂ) * e (ip φ y)
      = (((rho Q₁ (xi (cls ℓ y)) : ℝ) : ℂ) * e (ip (a / q) (xi (cls ℓ y))))
        * (((theta lam Q' y : ℝ) : ℂ) * e (ip β y)) := by
    intro y hy
    have hyl : y ∈ gaussLattice := (mem_ballFin.mp hy).1
    have h1 : rho Q₁ y = rho Q₁ (xi (cls ℓ y)) := rho_cls hQ₁d hℓ1 hyl
    have h2 : e (ip φ y) = e (ip (a / q) (xi (cls ℓ y))) * e (ip β y) := by
      have e1 : ip φ y = ip (a / q) y + ip β y := by
        rw [hβdef]; unfold ip
        rw [← Complex.add_re, ← add_mul]; congr 2; ring
      rw [e1, e_add, hℓ, ← e_cls hal hql hq0 hyl (hℓ ▸ hℓ1)]
    rw [h2, ← h1]
    push_cast
    ring
  obtain ⟨w, hw⟩ : ∃ w : ℕ × ℕ → ℂ, w = fun x =>
      ((rho Q₁ (xi x) : ℝ) : ℂ) * e (ip (a / q) (xi x)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = J β Y / (ℓ : ℂ) ^ 2 * ((G : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨Sx, hSx⟩ : ∃ Sx : ℕ × ℕ → ℂ, Sx = fun x =>
      ∑ y ∈ (ballFin Y).filter (fun y => cls ℓ y = x),
        ((theta lam Q' y : ℝ) : ℂ) * e (ip β y) := ⟨_, rfl⟩
  have hsum : ∑ y ∈ ballFin Y, ((rho Q₁ y * theta lam Q' y : ℝ) : ℂ) * e (ip φ y)
      = M * ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x
        + ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x * (Sx x - M) := by
    rw [Finset.sum_congr rfl hpt,
      ← Finset.sum_fiberwise_of_maps_to (g := fun y => cls ℓ y) (fun y _ => cls_mem hℓ1 y),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : ∑ y ∈ (ballFin Y).filter (fun y => cls ℓ y = x),
        (((rho Q₁ (xi (cls ℓ y)) : ℝ) : ℂ) * e (ip (a / q) (xi (cls ℓ y))))
          * (((theta lam Q' y : ℝ) : ℂ) * e (ip β y)) = w x * Sx x := by
      rw [hw, hSx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    rw [e1]; ring
  have hwn : ∀ x, ‖w x‖ ≤ 1 := by
    intro x
    rw [hw]
    simp only [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact rho_abs_le _ _
  have hE : ∀ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, ‖w x * (Sx x - M)‖
      ≤ C * Y ^ (391 / 400 : ℝ) / ℓ := by
    intro x hx
    have h := hCM Y hY0 lam hlam hsupp Q' hQ's ℓ hℓ1 (by rw [hℓN]; exact hq) hQ'd β hβs x hx
    rw [← hG, ← hM] at h
    rw [norm_mul, hSx]
    calc ‖w x‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hwn x) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h
  have hc := hCS a q Q₁ hal hql hq0 hcop hQ₁s
  rw [← hℓ] at hc
  have hc' : ‖∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x‖
      ≤ (ℓ : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) := by rw [hw]; exact hc
  have hMn : ‖M‖ = ‖J β Y‖ / (ℓ : ℝ) ^ 2 * |G| := by
    rw [hM, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
  have hlogY : Real.log Y ^ 3 ≤ 1200 ^ 3 * Y ^ (1 / 400 : ℝ) := by
    have h1 := Real.log_le_rpow_div hYpos.le (show (0 : ℝ) < 1 / 1200 by norm_num)
    have h0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have h2 : Real.log Y ≤ 1200 * Y ^ (1 / 1200 : ℝ) := by
      calc Real.log Y ≤ Y ^ (1 / 1200 : ℝ) / (1 / 1200) := h1
        _ = 1200 * Y ^ (1 / 1200 : ℝ) := by ring
    have h3 := pow_le_pow_left₀ h0 h2 3
    have e3 : (1200 * Y ^ (1 / 1200 : ℝ)) ^ 3 = 1200 ^ 3 * Y ^ (1 / 400 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 1200 : ℝ)), ← Real.rpow_mul hYpos.le]
      norm_num
    rw [e3] at h3
    exact h3
  have hC0 : C ≤ |C| := le_abs_self C
  have hY39 : 0 ≤ Y ^ (391 / 400 : ℝ) := Real.rpow_nonneg hYpos.le _
  have herr : ((Finset.range ℓ ×ˢ Finset.range ℓ).card : ℝ) * (C * Y ^ (391 / 400 : ℝ) / ℓ)
      ≤ |C| * 1200 ^ 3 * Y ^ (49 / 50 : ℝ) := by
    have hcard : ((Finset.range ℓ ×ˢ Finset.range ℓ).card : ℝ) = (ℓ : ℝ) * ℓ := by
      rw [Finset.card_product, Finset.card_range]; push_cast; ring
    have e1 : (ℓ : ℝ) * ℓ * (C * Y ^ (391 / 400 : ℝ) / ℓ) = ℓ * (C * Y ^ (391 / 400 : ℝ)) := by
      field_simp
    have hℓle : (ℓ : ℝ) ≤ 1200 ^ 3 * Y ^ (1 / 400 : ℝ) := by
      rw [hℓN]; exact hq.trans hlogY
    have e2 : Y ^ (1 / 400 : ℝ) * Y ^ (391 / 400 : ℝ) = Y ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_add hYpos]; norm_num
    rw [hcard, e1]
    calc (ℓ : ℝ) * (C * Y ^ (391 / 400 : ℝ)) ≤ (ℓ : ℝ) * (|C| * Y ^ (391 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC0 hY39) hℓpos.le
      _ ≤ (1200 ^ 3 * Y ^ (1 / 400 : ℝ)) * (|C| * Y ^ (391 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_right hℓle (by positivity)
      _ = |C| * 1200 ^ 3 * (Y ^ (1 / 400 : ℝ) * Y ^ (391 / 400 : ℝ)) := by ring
      _ = |C| * 1200 ^ 3 * Y ^ (49 / 50 : ℝ) := by rw [e2]
  have hmain : ‖M‖ * ((ℓ : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)))
      = VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)) * ‖J β Y‖ * |G| := by
    rw [hMn]; field_simp
  rw [hsum]
  calc ‖M * ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x
        + ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x * (Sx x - M)‖
      ≤ ‖M‖ * ‖∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, w x‖
        + ∑ x ∈ Finset.range ℓ ×ˢ Finset.range ℓ, ‖w x * (Sx x - M)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
        rw [norm_mul]
    _ ≤ ‖M‖ * ((ℓ : ℝ) ^ 2 * VQ Q₁ * (N q) ^ (-(1 / 2 : ℝ)))
        + ((Finset.range ℓ ×ˢ Finset.range ℓ).card : ℝ) * (C * Y ^ (391 / 400 : ℝ) / ℓ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)) ?_
        have := Finset.sum_le_sum hE
        rwa [Finset.sum_const, nsmul_eq_mul] at this
    _ ≤ _ := by rw [hmain]; linarith

/-- Lemma R from the classical statements and the two remaining steps for small denominators;
the sums of type I for large denominators (`TypeIBound`) are proved. -/
theorem lemmaR_of_classical' (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModFour) (hSm : SmallTypeI) (hB : BesselDecay) : FibreSums.LemmaR :=
  lemmaR_of_classical hF hM hM4 typeIBound hSm hB

theorem lemmaR_of_classMain (hF : FundamentalLemma) (hM : MertensProduct)
    (hM4 : HRProof.MertensOneModFour) (hCM : ClassMain) (hCS : CompleteSum) (hB : BesselDecay) :
    FibreSums.LemmaR :=
  lemmaR_of_classical hF hM hM4 typeIBound (smallTypeI_of hCM hCS) hB

/-! ## The complete sum `c_𝓡(a/q)` -/

theorem e_eq_one {t : ℝ} (h : e t = 1) : ∃ n : ℤ, t = n := by
  unfold e at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 : ((t : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hn]; ring
  have h4 := mul_right_cancel₀ h2 h3
  exact_mod_cast h4

theorem e_nat_mul (x : ℝ) (k : ℕ) : e (x * k) = e x ^ k := by
  induction k with
  | zero => simp [e_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring

/-- Orthogonality modulo `m`. -/
theorem orth1 {m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    ∑ k ∈ Finset.range m, e ((n : ℝ) / m * k) = if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have h1 : ∀ k ∈ Finset.range m, e ((((m : ℤ) * c : ℤ) : ℝ) / m * k) = 1 := by
      intro k _
      have e1 : (((m : ℤ) * c : ℤ) : ℝ) / m * k = ((c * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [e1, e_int]
    rw [Finset.sum_congr rfl h1]; simp
  · have hz : e ((n : ℝ) / m) ≠ 1 := by
      intro h1
      obtain ⟨c, hc⟩ := e_eq_one h1
      apply h
      refine ⟨c, ?_⟩
      have h2 : (n : ℝ) = (m : ℝ) * c := by
        rw [div_eq_iff hm0] at hc; linarith
      exact_mod_cast h2
    have hzm : e ((n : ℝ) / m) ^ m = 1 := by
      rw [← e_nat_mul]
      have e1 : (n : ℝ) / m * m = (n : ℝ) := by field_simp
      rw [e1, e_int]
    have h2 := mul_geom_sum (e ((n : ℝ) / m)) m
    rw [hzm, sub_self] at h2
    have h3 : ∑ i ∈ Finset.range m, e ((n : ℝ) / m) ^ i = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact absurd (sub_eq_zero.mp h4) hz
      · exact h4
    rw [← h3]
    exact Finset.sum_congr rfl fun k _ => e_nat_mul _ _

theorem xi_mem (x : ℕ × ℕ) : xi x ∈ gaussLattice := ⟨x.1, x.2, by simp [xi]⟩

theorem nat_mem (n : ℕ) : (n : ℂ) ∈ gaussLattice := ⟨n, 0, by simp⟩

theorem ip_xi (θ : ℂ) (x : ℕ × ℕ) : ip θ (xi x) = x.1 * θ.re + x.2 * θ.im := by
  have h := RedProof.ip_coord θ.re θ.im (x.1 : ℤ) (x.2 : ℤ)
  rw [Complex.re_add_im] at h
  unfold xi
  simpa using h

/-- Orthogonality on the box modulo `m`. -/
theorem box_sum_e {m : ℕ} (hm : 1 ≤ m) (s t : ℤ) (θ : ℂ)
    (hθ : (m : ℂ) * θ = s + t * Complex.I) :
    ∑ x ∈ Finset.range m ×ˢ Finset.range m, e (ip θ (xi x))
      = (if (m : ℤ) ∣ s then (m : ℂ) else 0) * (if (m : ℤ) ∣ t then (m : ℂ) else 0) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hre : θ.re = (s : ℝ) / m := by
    have h := congrArg Complex.re hθ
    simp at h
    rw [eq_div_iff hm0]; linarith
  have him : θ.im = (t : ℝ) / m := by
    have h := congrArg Complex.im hθ
    simp at h
    rw [eq_div_iff hm0]; linarith
  rw [← orth1 hm s, ← orth1 hm t, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [ip_xi, hre, him, e_add]
  congr 2 <;> ring

/-- `c_Q(θ) = ∑_{ξ mod m} ρ_Q(ξ) e(⟨θ, ξ⟩)`. -/
def cQ (m : ℕ) (Q : Finset ℕ) (θ : ℂ) : ℂ :=
  ∑ x ∈ Finset.range m ×ˢ Finset.range m, ((rho Q (xi x) : ℝ) : ℂ) * e (ip θ (xi x))

theorem split_dvd_iff {p : ℕ} {a b : ℤ} (hP : Prime (p : ℤ)) (hab : a ^ 2 + b ^ 2 = p)
    (hpa : ¬ (p : ℤ) ∣ a) (u v : ℤ) :
    (p : ℤ) ∣ u ^ 2 + v ^ 2 ↔ ((p : ℤ) ∣ u * a + v * b ∨ (p : ℤ) ∣ u * a + v * -b) := by
  have hprod : (u * a + v * b) * (u * a + v * -b) = a ^ 2 * (u ^ 2 + v ^ 2) - v ^ 2 * p := by
    rw [← hab]; ring
  constructor
  · intro h
    have h1 : (p : ℤ) ∣ (u * a + v * b) * (u * a + v * -b) := by
      rw [hprod]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_left _ _)
    exact hP.dvd_or_dvd h1
  · intro h
    have h1 : (p : ℤ) ∣ (u * a + v * b) * (u * a + v * -b) := by
      rcases h with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    have h2 : (p : ℤ) ∣ a ^ 2 * (u ^ 2 + v ^ 2) := by
      have e : a ^ 2 * (u ^ 2 + v ^ 2)
          = (u * a + v * b) * (u * a + v * -b) + v ^ 2 * p := by rw [hprod]; ring
      rw [e]; exact dvd_add h1 (dvd_mul_left _ _)
    rcases hP.dvd_or_dvd h2 with h3 | h3
    · exact absurd (hP.dvd_of_dvd_pow h3) hpa
    · exact h3

theorem split_dvd_both {p : ℕ} {a b : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a)
    (hpb : ¬ (p : ℤ) ∣ b) (hp2 : ¬ (p : ℤ) ∣ 2) (u v : ℤ) :
    ((p : ℤ) ∣ u * a + v * b ∧ (p : ℤ) ∣ u * a + v * -b) ↔ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hs : (p : ℤ) ∣ 2 * (u * a) := by
      have e : 2 * (u * a) = (u * a + v * b) + (u * a + v * -b) := by ring
      rw [e]; exact dvd_add h1 h2
    have hd : (p : ℤ) ∣ 2 * (v * b) := by
      have e : 2 * (v * b) = (u * a + v * b) - (u * a + v * -b) := by ring
      rw [e]; exact dvd_sub h1 h2
    exact ⟨((hP.dvd_or_dvd ((hP.dvd_or_dvd hs).resolve_left hp2))).resolve_right hpa,
      ((hP.dvd_or_dvd ((hP.dvd_or_dvd hd).resolve_left hp2))).resolve_right hpb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _),
      dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)⟩

/-- Reduction of a pair of integers modulo `p`. -/
def red (p : ℕ) (c1 c2 : ℤ) : ℕ × ℕ := ((c1 % (p : ℤ)).toNat, (c2 % (p : ℤ)).toNat)

theorem red_mem {p : ℕ} (hp : 1 ≤ p) (c1 c2 : ℤ) :
    red p c1 c2 ∈ Finset.range p ×ˢ Finset.range p := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdp : (0 : ℤ) < p := by exact_mod_cast hp
  have h1 := Int.emod_nonneg c1 hd0
  have h2 := Int.emod_lt_of_pos c1 hdp
  have h3 := Int.emod_nonneg c2 hd0
  have h4 := Int.emod_lt_of_pos c2 hdp
  simp only [red, Finset.mem_product, Finset.mem_range]
  omega

theorem ip_xi_div (κ : ℕ × ℕ) (p : ℕ) (u v : ℤ) :
    ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I) = ((κ.1 : ℝ) * u + κ.2 * v) / p := by
  have e1 : xi κ / (p : ℂ) = (((κ.1 : ℝ) / p : ℝ) : ℂ) + (((κ.2 : ℝ) / p : ℝ) : ℂ) * Complex.I := by
    unfold xi; push_cast; ring
  rw [e1, RedProof.ip_coord]; ring

theorem chi_red {p : ℕ} (hp : 1 ≤ p) (c1 c2 u v : ℤ) :
    e (ip (xi (red p c1 c2) / (p : ℂ)) ((u : ℂ) + v * Complex.I))
      = e (((c1 * u + c2 * v : ℤ) : ℝ) / p) := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [ip_xi_div]
  have h1 : (((c1 % (p : ℤ)).toNat : ℕ) : ℝ) = ((c1 % (p : ℤ) : ℤ) : ℝ) := by
    have := Int.toNat_of_nonneg (Int.emod_nonneg c1 hd0)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have h2 : (((c2 % (p : ℤ)).toNat : ℕ) : ℝ) = ((c2 % (p : ℤ) : ℤ) : ℝ) := by
    have := Int.toNat_of_nonneg (Int.emod_nonneg c2 hd0)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have g1 : ((c1 : ℤ) : ℝ) = ((c1 % (p : ℤ) : ℤ) : ℝ) + (p : ℝ) * ((c1 / (p : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv c1 p).symm
  have g2 : ((c2 : ℤ) : ℝ) = ((c2 % (p : ℤ) : ℤ) : ℝ) + (p : ℝ) * ((c2 / (p : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv c2 p).symm
  have e1 : (((c1 * u + c2 * v : ℤ) : ℝ)) / p
      = (((red p c1 c2).1 : ℝ) * u + (red p c1 c2).2 * v) / p
        + (((c1 / (p : ℤ)) * u + (c2 / (p : ℤ)) * v : ℤ) : ℝ) := by
    simp only [red, h1, h2]
    push_cast
    rw [g1, g2]
    field_simp
    ring
  rw [e1, e_add, e_int, mul_one]

theorem red_inj {p : ℕ} (hp : 1 ≤ p) {c1 c2 d1 d2 : ℤ} (h : red p c1 c2 = red p d1 d2) :
    c1 % (p : ℤ) = d1 % (p : ℤ) ∧ c2 % (p : ℤ) = d2 % (p : ℤ) := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 := Int.emod_nonneg c1 hd0
  have h2 := Int.emod_nonneg c2 hd0
  have h3 := Int.emod_nonneg d1 hd0
  have h4 := Int.emod_nonneg d2 hd0
  simp only [red, Prod.mk.injEq] at h
  omega

theorem toNat_emod_cast {p : ℕ} (hp : 1 ≤ p) (c : ℤ) :
    (((c % (p : ℤ)).toNat : ℕ) : ℂ) = (c : ℂ) - (p : ℂ) * ((c / (p : ℤ) : ℤ) : ℂ) := by
  have hd0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : (((c % (p : ℤ)).toNat : ℕ) : ℤ) = c % p := Int.toNat_of_nonneg (Int.emod_nonneg c hd0)
  have h2 : (((c % (p : ℤ)).toNat : ℕ) : ℤ) = c - p * (c / p) := by
    rw [h1]; have := Int.emod_add_mul_ediv c p; linarith
  exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) h2

/-- The number of `k < p` with `k (a, b) ≡ κ (mod p)`. -/
def lineCount (p : ℕ) (a b : ℤ) (κ : ℕ × ℕ) : ℕ :=
  ((Finset.range p).filter (fun k : ℕ => red p ((k : ℤ) * a) ((k : ℤ) * b) = κ)).card

theorem line_inj {p : ℕ} {a : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a) {k k' : ℕ}
    (hk : k < p) (hk' : k' < p) (h : ((k : ℤ) * a) % (p : ℤ) = ((k' : ℤ) * a) % (p : ℤ)) :
    k = k' := by
  have h1 : (p : ℤ) ∣ (k : ℤ) * a - k' * a :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  rw [← sub_mul] at h1
  have h2 := (hP.dvd_or_dvd h1).resolve_right hpa
  have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
  omega

theorem lineCount_le_one {p : ℕ} {a : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a) (hp : 1 ≤ p)
    (b : ℤ) (κ : ℕ × ℕ) : lineCount p a b κ ≤ 1 := by
  unfold lineCount
  rw [Finset.card_le_one]
  intro k hk k' hk'
  rw [Finset.mem_filter, Finset.mem_range] at hk hk'
  exact line_inj hP hpa hk.1 hk'.1 (red_inj hp (hk.2.trans hk'.2.symm)).1

theorem lineCount_zero {p : ℕ} {a : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a) (hp : 1 ≤ p)
    (b : ℤ) : lineCount p a b (0, 0) = 1 := by
  refine le_antisymm (lineCount_le_one hP hpa hp b _) ?_
  unfold lineCount
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, by simp [red]⟩

theorem lineCount_pos {p : ℕ} {a b : ℤ} {κ : ℕ × ℕ} (h : lineCount p a b κ ≠ 0) :
    ∃ k : ℕ, k < p ∧ red p ((k : ℤ) * a) ((k : ℤ) * b) = κ := by
  unfold lineCount at h
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact ⟨k, hk⟩

theorem line_sum {p : ℕ} (hp : 1 ≤ p) (a b : ℤ) (F : ℕ × ℕ → ℂ) :
    ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (lineCount p a b κ : ℂ) * F κ
      = ∑ k ∈ Finset.range p, F (red p ((k : ℤ) * a) ((k : ℤ) * b)) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun k : ℕ => red p ((k : ℤ) * a) ((k : ℤ) * b)) (fun k _ => red_mem hp _ _)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h1 : ∀ k ∈ (Finset.range p).filter
      (fun k : ℕ => red p ((k : ℤ) * a) ((k : ℤ) * b) = κ),
      F (red p ((k : ℤ) * a) ((k : ℤ) * b)) = F κ := by
    intro k hk
    rw [(Finset.mem_filter.mp hk).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem line_mem {p : ℕ} (hp : 1 ≤ p) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = (p : ℤ)) {κ : ℕ × ℕ}
    (h : lineCount p a b κ ≠ 0) :
    ((a : ℂ) - (b : ℂ) * Complex.I) * (xi κ / (p : ℂ)) ∈ gaussLattice := by
  obtain ⟨k, -, hk⟩ := lineCount_pos h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ, τ = ((((k : ℤ) * a) / (p : ℤ) : ℤ) : ℂ)
      + ((((k : ℤ) * b) / (p : ℤ) : ℤ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have hτl : τ ∈ gaussLattice := ⟨_, _, hτ⟩
  have hx : xi κ = (k : ℂ) * ((a : ℂ) + b * Complex.I) - (p : ℂ) * τ := by
    rw [← hk, hτ]
    unfold xi red
    simp only [toNat_emod_cast hp]
    push_cast
    ring
  have hc : ((a : ℂ) - b * Complex.I) * ((a : ℂ) + b * Complex.I) = (p : ℂ) := by
    have h1 := congrArg (fun z : ℤ => (z : ℂ)) hab
    push_cast at h1
    linear_combination h1 + (-(b : ℂ) ^ 2) * Complex.I_sq
  have key : ((a : ℂ) - (b : ℂ) * Complex.I) * (xi κ / (p : ℂ))
      = (k : ℂ) - ((a : ℂ) - b * Complex.I) * τ := by
    rw [hx, mul_div_assoc', div_eq_iff hp0]
    linear_combination (k : ℂ) * hc
  rw [key]
  exact sub_mem_gaussLattice _ (nat_mem k) _
    (gauss_mul (sub_mem_gaussLattice _ ⟨a, 0, by simp⟩ _ ⟨0, b, by simp⟩) hτl)

theorem line_excl {p : ℕ} {a b : ℤ} (hP : Prime (p : ℤ)) (hpa : ¬ (p : ℤ) ∣ a)
    (hpb : ¬ (p : ℤ) ∣ b) (hp2 : ¬ (p : ℤ) ∣ 2) (hp : 1 ≤ p) {κ : ℕ × ℕ} (hκ : κ ≠ (0, 0))
    (h1 : lineCount p a b κ ≠ 0) (h2 : lineCount p a (-b) κ ≠ 0) : False := by
  obtain ⟨k, hk, hkκ⟩ := lineCount_pos h1
  obtain ⟨k', hk', hkκ'⟩ := lineCount_pos h2
  obtain ⟨e1, e2⟩ := red_inj hp (hkκ.trans hkκ'.symm)
  have hkk := line_inj hP hpa hk hk' e1
  subst hkk
  have h3 : (p : ℤ) ∣ (k : ℤ) * b - (k : ℤ) * -b :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e2)
  have e3 : (k : ℤ) * b - (k : ℤ) * -b = 2 * ((k : ℤ) * b) := by ring
  rw [e3] at h3
  have h4 := (hP.dvd_or_dvd ((hP.dvd_or_dvd h3).resolve_left hp2)).resolve_right hpb
  have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; omega)
  have h6 : k = 0 := by exact_mod_cast h5
  apply hκ
  rw [← hkκ, h6]
  simp [red]

set_option maxHeartbeats 2000000 in
/-- The Fourier expansion modulo `p` of `1 - 1_{p ∣ N(ξ)}`, for a split prime `p = ϖ ϖ̄`, with
the size of its coefficients: `(1 - 1/p)²` at `0`, at most `(1 - 1/p)²/√p` on the two lines
(where the frequency has denominator `ϖ` or `ϖ̄`), at most `(1 - 1/p)²/p` elsewhere. -/
theorem local_expand {p : ℕ} (hp : IsSplit p) : ∃ (w : ℕ × ℕ → ℝ) (Dp : ℕ × ℕ → ℂ),
    (∀ κ ∈ Finset.range p ×ˢ Finset.range p, Dp κ ∈ gaussLattice ∧ Dp κ ≠ 0 ∧
      Dp κ * (xi κ / (p : ℂ)) ∈ gaussLattice ∧ |w κ| * ‖Dp κ‖ ≤ (1 - 1 / (p : ℝ)) ^ 2) ∧
    ∀ ξ ∈ gaussLattice, (((if p ∣ natNorm ξ then 0 else 1 : ℝ)) : ℂ)
      = ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (w κ : ℂ) * e (ip (xi κ / (p : ℂ)) ξ) := by
  obtain ⟨a, b, hab, hpa⟩ := exists_primitive_rep hp 1 le_rfl
  rw [pow_one] at hab
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have hab' : a ^ 2 + (-b) ^ 2 = (p : ℤ) := by rw [neg_sq]; exact hab
  have hpb : ¬ (p : ℤ) ∣ b := by
    intro h
    have h1 : (p : ℤ) ∣ a ^ 2 := by
      have e : a ^ 2 = (p : ℤ) - b ^ 2 := by linarith
      rw [e]; exact dvd_sub dvd_rfl (dvd_pow h two_ne_zero)
    exact hpa (hP.dvd_of_dvd_pow h1)
  have hp5 := two_le_split hp
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h1 := Int.le_of_dvd (by norm_num) h
    omega
  have hp1 : 1 ≤ p := by omega
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp0c : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have habR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (p : ℝ) := by exact_mod_cast hab
  have hnorm1 : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = (p : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hnorm2 : ‖(a : ℂ) - ((-b : ℤ) : ℂ) * Complex.I‖ ^ 2 = (p : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hnle : ∀ n : ℝ, 0 ≤ n → n ^ 2 = (p : ℝ) → n ≤ (p : ℝ) - 1 := by
    intro n hn hn2
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨fun κ => (if κ = (0, 0) then 1 else 0) - (lineCount p a b κ : ℝ) / p
      - (lineCount p a (-b) κ : ℝ) / p + 1 / (p : ℝ) ^ 2,
    fun κ => if κ = (0, 0) then 1 else if lineCount p a b κ ≠ 0 then (a : ℂ) - (b : ℂ) * Complex.I
      else if lineCount p a (-b) κ ≠ 0 then (a : ℂ) - ((-b : ℤ) : ℂ) * Complex.I else (p : ℂ),
    ?_, ?_⟩
  · intro κ _
    by_cases h0 : κ = (0, 0)
    · simp only [h0, if_true, lineCount_zero hP hpa hp1]
      refine ⟨⟨1, 0, by simp⟩, one_ne_zero, ?_, ?_⟩
      · have : xi (0, 0) = 0 := by simp [xi]
        rw [this, zero_div, mul_zero]; exact ⟨0, 0, by simp⟩
      · rw [norm_one, mul_one]
        have e1 : (1 : ℝ) - ((1 : ℕ) : ℝ) / p - ((1 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
            = (1 - 1 / (p : ℝ)) ^ 2 := by push_cast; field_simp; ring
        rw [e1, abs_of_nonneg (sq_nonneg _)]
    · by_cases h1 : lineCount p a b κ ≠ 0
      · have hn1 : lineCount p a b κ = 1 := by
          have := lineCount_le_one hP hpa hp1 b κ; omega
        have hn2 : lineCount p a (-b) κ = 0 := by
          by_contra h2; exact line_excl hP hpa hpb hp2 hp1 h0 h1 h2
        simp only [h0, if_false, h1, if_true, hn1, hn2]
        have hD0 : (a : ℂ) - (b : ℂ) * Complex.I ≠ 0 := by
          intro h; rw [h, norm_zero] at hnorm1; nlinarith
        refine ⟨sub_mem_gaussLattice _ ⟨a, 0, by simp⟩ _ ⟨0, b, by simp⟩, hD0,
          line_mem hp1 hab h1, ?_⟩
        have hn := hnle _ (norm_nonneg _) hnorm1
        have e1 : (0 : ℝ) - ((1 : ℕ) : ℝ) / p - ((0 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
            = -(((p : ℝ) - 1) / (p : ℝ) ^ 2) := by push_cast; field_simp; ring
        rw [e1, abs_neg, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
        have e2 : (1 - 1 / (p : ℝ)) ^ 2 = ((p : ℝ) - 1) / (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
          field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_left hn (by apply div_nonneg <;> nlinarith)
      · by_cases h2 : lineCount p a (-b) κ ≠ 0
        · have hn1 : lineCount p a b κ = 0 := by omega
          have hn2 : lineCount p a (-b) κ = 1 := by
            have := lineCount_le_one hP hpa hp1 (-b) κ; omega
          simp only [h0, if_false, h1, h2, if_true, hn1, hn2]
          have hD0 : (a : ℂ) - ((-b : ℤ) : ℂ) * Complex.I ≠ 0 := by
            intro h; rw [h, norm_zero] at hnorm2; nlinarith
          refine ⟨sub_mem_gaussLattice _ ⟨a, 0, by simp⟩ _ ⟨0, -b, by simp⟩, hD0,
            line_mem hp1 hab' h2, ?_⟩
          have hn := hnle _ (norm_nonneg _) hnorm2
          have e1 : (0 : ℝ) - ((0 : ℕ) : ℝ) / p - ((1 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
              = -(((p : ℝ) - 1) / (p : ℝ) ^ 2) := by push_cast; field_simp; ring
          rw [e1, abs_neg, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
          have e2 : (1 - 1 / (p : ℝ)) ^ 2 = ((p : ℝ) - 1) / (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
            field_simp
          rw [e2]
          exact mul_le_mul_of_nonneg_left hn (by apply div_nonneg <;> nlinarith)
        · have hn1 : lineCount p a b κ = 0 := by omega
          have hn2 : lineCount p a (-b) κ = 0 := by omega
          have hDv : (if κ = (0, 0) then (1 : ℂ) else if lineCount p a b κ ≠ 0 then
              (a : ℂ) - (b : ℂ) * Complex.I else if lineCount p a (-b) κ ≠ 0 then
              (a : ℂ) - ((-b : ℤ) : ℂ) * Complex.I else (p : ℂ)) = (p : ℂ) := by
            rw [if_neg h0, if_neg h1, if_neg h2]
          simp only [hDv]
          simp only [h0, if_false, hn1, hn2]
          refine ⟨nat_mem p, hp0c, ?_, ?_⟩
          · have : (p : ℂ) * (xi κ / (p : ℂ)) = xi κ := by field_simp
            rw [this]; exact xi_mem κ
          · have e1 : (0 : ℝ) - ((0 : ℕ) : ℝ) / p - ((0 : ℕ) : ℝ) / p + 1 / (p : ℝ) ^ 2
                = 1 / (p : ℝ) ^ 2 := by push_cast; ring
            rw [e1, abs_of_nonneg (by positivity), Complex.norm_natCast]
            have e2 : 1 / (p : ℝ) ^ 2 * (p : ℝ) = (p : ℝ) / (p : ℝ) ^ 2 := by ring
            have e3 : (1 - 1 / (p : ℝ)) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by field_simp
            rw [e2, e3]
            exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · rintro ξ ⟨u, v, rfl⟩
    have hsplit : ∀ κ : ℕ × ℕ,
        ((((if κ = (0, 0) then 1 else 0) - (lineCount p a b κ : ℝ) / p
          - (lineCount p a (-b) κ : ℝ) / p + 1 / (p : ℝ) ^ 2 : ℝ)) : ℂ)
          * e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I))
        = (if κ = (0, 0) then e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I)) else 0)
          - (1 / (p : ℂ)) * ((lineCount p a b κ : ℂ)
              * e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I)))
          - (1 / (p : ℂ)) * ((lineCount p a (-b) κ : ℂ)
              * e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I)))
          + (1 / (p : ℂ) ^ 2) * e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I)) := by
      intro κ
      generalize e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I)) = E
      split_ifs <;> push_cast <;> ring
    have hA0 : ∑ κ ∈ Finset.range p ×ˢ Finset.range p,
        (if κ = (0, 0) then e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I)) else 0) = 1 := by
      rw [Finset.sum_ite_eq', if_pos (by simp; omega)]
      have : xi (0, 0) = 0 := by simp [xi]
      rw [this, zero_div, ip_zero, e_zero]
    have hA1 : ∀ b' : ℤ, ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (lineCount p a b' κ : ℂ)
          * e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I))
        = if (p : ℤ) ∣ u * a + v * b' then (p : ℂ) else 0 := by
      intro b'
      rw [line_sum hp1 a b' (fun κ => e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I))),
        ← orth1 hp1]
      refine Finset.sum_congr rfl fun k _ => ?_
      beta_reduce
      rw [chi_red hp1]
      congr 1
      push_cast
      ring
    have hA3 : ∑ κ ∈ Finset.range p ×ˢ Finset.range p,
          e (ip (xi κ / (p : ℂ)) ((u : ℂ) + v * Complex.I))
        = (if (p : ℤ) ∣ u then (p : ℂ) else 0) * (if (p : ℤ) ∣ v then (p : ℂ) else 0) := by
      rw [← orth1 hp1 u, ← orth1 hp1 v, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
      rw [ip_xi_div, ← e_add]
      congr 1
      ring
    have hF3 : p ∣ natNorm ((u : ℂ) + v * Complex.I) ↔ (p : ℤ) ∣ u ^ 2 + v ^ 2 := by
      rw [← natNorm_gauss, Int.natCast_dvd_natCast]
    have hA := split_dvd_iff hP hab hpa u v
    have hB := split_dvd_both hP hpa hpb hp2 u v
    have hT : (if (p : ℤ) ∣ u then (p : ℂ) else 0) * (if (p : ℤ) ∣ v then (p : ℂ) else 0)
        = if ((p : ℤ) ∣ u * a + v * b ∧ (p : ℤ) ∣ u * a + v * -b) then (p : ℂ) ^ 2 else 0 := by
      rw [if_congr hB rfl rfl]
      by_cases hu : (p : ℤ) ∣ u <;> by_cases hv : (p : ℤ) ∣ v <;> simp [hu, hv, sq]
    rw [Finset.sum_congr rfl (fun κ _ => hsplit κ), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hA0, hA1 b, hA1 (-b), hA3, hT, if_congr (hF3.trans hA) rfl rfl]
    by_cases hX : (p : ℤ) ∣ u * a + v * b <;> by_cases hZ : (p : ℤ) ∣ u * a + v * -b <;>
      simp only [hX, hZ, true_or, or_true, or_self, true_and, and_true, and_self, false_and,
        and_false, if_true, if_false, false_or, or_false] <;>
      simp [hp0c]

theorem rho_insert {p : ℕ} {Q : Finset ℕ} (y : ℂ) :
    rho (insert p Q) y = rho Q y * (if p ∣ natNorm y then 0 else 1) := by
  unfold rho
  simp only [Finset.forall_mem_insert]
  by_cases h1 : p ∣ natNorm y <;> by_cases h2 : ∀ q ∈ Q, ¬ q ∣ natNorm y <;> simp [h1, h2]

theorem ip_add_left (θ θ' z : ℂ) : ip (θ + θ') z = ip θ z + ip θ' z := by
  unfold ip; rw [add_mul, Complex.add_re]

theorem box_uniq {p P : ℕ} (hcop : Nat.Coprime P p) {θ : ℂ} {κ κ' : ℕ × ℕ}
    (hκ : κ ∈ Finset.range p ×ˢ Finset.range p) (hκ' : κ' ∈ Finset.range p ×ˢ Finset.range p)
    (h1 : (P : ℂ) * (θ + xi κ / (p : ℂ)) ∈ gaussLattice)
    (h2 : (P : ℂ) * (θ + xi κ' / (p : ℂ)) ∈ gaussLattice) (hp : 1 ≤ p) : κ' = κ := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨s, t, hst⟩ := sub_mem_gaussLattice _ h2 _ h1
  have h3 : (P : ℂ) * (xi κ' - xi κ) = (p : ℂ) * ((s : ℂ) + t * Complex.I) := by
    rw [← hst]; field_simp; ring
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp [xi] at hre him
  have hre' : (P : ℤ) * ((κ'.1 : ℤ) - κ.1) = p * s := by exact_mod_cast hre
  have him' : (P : ℤ) * ((κ'.2 : ℤ) - κ.2) = p * t := by exact_mod_cast him
  have hco : IsCoprime (p : ℤ) (P : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have d1 : (p : ℤ) ∣ (κ'.1 : ℤ) - κ.1 := hco.dvd_of_dvd_mul_left ⟨s, hre'⟩
  have d2 : (p : ℤ) ∣ (κ'.2 : ℤ) - κ.2 := hco.dvd_of_dvd_mul_left ⟨t, him'⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hκ hκ'
  have z1 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; omega)
  have z2 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; omega)
  exact Prod.ext (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- If `c_Q(θ) ≠ 0` then `P_Q θ ∈ ℤ[i]`, and there is `D ∈ ℤ[i]` with `D θ ∈ ℤ[i]` and
`|c_Q(θ)| |D| ≤ m² V_Q`. Induction on `Q`, one prime at a time, by the local Fourier expansion:
of the `p²` frequencies `θ + κ/p` at most one contributes. -/
theorem cQ_claim {m : ℕ} (hm : 1 ≤ m) : ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p ∧ p ∣ m) →
    ∀ θ : ℂ, (m : ℂ) * θ ∈ gaussLattice → cQ m Q θ ≠ 0 →
      ((∏ p ∈ Q, p : ℕ) : ℂ) * θ ∈ gaussLattice ∧
      ∃ D ∈ gaussLattice, D ≠ 0 ∧ D * θ ∈ gaussLattice ∧
        ‖cQ m Q θ‖ * ‖D‖ ≤ (m : ℝ) ^ 2 * VQ Q := by
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _ θ hθ hne
    obtain ⟨s, t, hst⟩ := hθ
    have hc : cQ m ∅ θ = ∑ x ∈ Finset.range m ×ˢ Finset.range m, e (ip θ (xi x)) := by
      unfold cQ
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : rho ∅ (xi x) = 1 := by simp [rho]
      rw [h1]; simp
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hne' := hne
    rw [hc, box_sum_e hm s t θ hst] at hne'
    have hs : (m : ℤ) ∣ s := by
      by_contra h; rw [if_neg h, zero_mul] at hne'; exact hne' rfl
    have ht : (m : ℤ) ∣ t := by
      by_contra h; rw [if_neg h, mul_zero] at hne'; exact hne' rfl
    have hθl : θ ∈ gaussLattice := by
      obtain ⟨s', rfl⟩ := hs
      obtain ⟨t', rfl⟩ := ht
      refine ⟨s', t', ?_⟩
      apply mul_left_cancel₀ hm0
      rw [hst]; push_cast; ring
    refine ⟨by simpa using hθl, 1, ⟨1, 0, by simp⟩, one_ne_zero, by simpa using hθl, ?_⟩
    rw [norm_one, mul_one, hc]
    have hV : VQ ∅ = 1 := by simp [VQ]
    rw [hV, mul_one]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
      mul_one]
    push_cast
    nlinarith
  | insert p Q hpS ih =>
    intro hQ θ hθ hne
    obtain ⟨hp, hpm⟩ := hQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, IsSplit q ∧ q ∣ m := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hp1 : 1 ≤ p := hp.1.pos
    have hp0c : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    obtain ⟨w, Dp, hw, hexp⟩ := local_expand hp
    have hcop : Nat.Coprime (∏ q ∈ Q, q) p :=
      Nat.Coprime.prod_left fun q hq =>
        (Nat.coprime_primes (hQ' q hq).1.1 hp.1).mpr (fun h => hpS (h ▸ hq))
    have hrec : cQ m (insert p Q) θ = ∑ κ ∈ Finset.range p ×ˢ Finset.range p,
        (w κ : ℂ) * cQ m Q (θ + xi κ / (p : ℂ)) := by
      unfold cQ
      have h1 : ∀ x ∈ Finset.range m ×ˢ Finset.range m,
          ((rho (insert p Q) (xi x) : ℝ) : ℂ) * e (ip θ (xi x))
          = ∑ κ ∈ Finset.range p ×ˢ Finset.range p, (w κ : ℂ) *
              (((rho Q (xi x) : ℝ) : ℂ) * e (ip (θ + xi κ / (p : ℂ)) (xi x))) := by
        intro x _
        rw [rho_insert, Complex.ofReal_mul, hexp (xi x) (xi_mem x), mul_assoc, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [ip_add_left, e_add]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.mul_sum]
    have hmθ' : ∀ κ' : ℕ × ℕ, (m : ℂ) * (θ + xi κ' / (p : ℂ)) ∈ gaussLattice := by
      intro κ'
      obtain ⟨m', rfl⟩ := hpm
      have e1 : ((p * m' : ℕ) : ℂ) * (θ + xi κ' / (p : ℂ))
          = ((p * m' : ℕ) : ℂ) * θ + (m' : ℂ) * xi κ' := by
        push_cast; field_simp
      rw [e1]
      exact gauss_add hθ (gauss_mul (nat_mem m') (xi_mem κ'))
    rw [hrec] at hne
    obtain ⟨κ, hκ, hκne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hcne : cQ m Q (θ + xi κ / (p : ℂ)) ≠ 0 := right_ne_zero_of_mul hκne
    obtain ⟨hP, D', hD'l, hD'0, hD'θ, hbd⟩ := ih hQ' _ (hmθ' κ) hcne
    have huniq : ∀ κ' ∈ Finset.range p ×ˢ Finset.range p, κ' ≠ κ →
        (w κ' : ℂ) * cQ m Q (θ + xi κ' / (p : ℂ)) = 0 := by
      intro κ' hκ' hne'
      by_contra h0
      obtain ⟨hP', -⟩ := ih hQ' _ (hmθ' κ') (right_ne_zero_of_mul h0)
      exact hne' (box_uniq hcop hκ hκ' hP hP' hp1)
    rw [hrec, Finset.sum_eq_single κ huniq (fun h => absurd hκ h)]
    obtain ⟨hDl, hD0, hDx, hwb⟩ := hw κ hκ
    refine ⟨?_, D' * Dp κ, gauss_mul hD'l hDl, mul_ne_zero hD'0 hD0, ?_, ?_⟩
    · rw [Finset.prod_insert hpS]
      have e1 : ((p * ∏ q ∈ Q, q : ℕ) : ℂ) * θ
          = (p : ℂ) * (((∏ q ∈ Q, q : ℕ) : ℂ) * (θ + xi κ / (p : ℂ)))
            - ((∏ q ∈ Q, q : ℕ) : ℂ) * xi κ := by
        push_cast; field_simp; ring
      rw [e1]
      exact sub_mem_gaussLattice _ (gauss_mul (nat_mem p) hP) _
        (gauss_mul (nat_mem _) (xi_mem κ))
    · have e1 : D' * Dp κ * θ
          = Dp κ * (D' * (θ + xi κ / (p : ℂ))) - D' * (Dp κ * (xi κ / (p : ℂ))) := by ring
      rw [e1]
      exact sub_mem_gaussLattice _ (gauss_mul hDl hD'θ) _ (gauss_mul hD'l hDx)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hV : VQ (insert p Q) = (1 - 1 / (p : ℝ)) ^ 2 * VQ Q := by
        unfold VQ; rw [Finset.prod_insert hpS]
      rw [hV]
      calc |w κ| * ‖cQ m Q (θ + xi κ / (p : ℂ))‖ * (‖D'‖ * ‖Dp κ‖)
          = (|w κ| * ‖Dp κ‖) * (‖cQ m Q (θ + xi κ / (p : ℂ))‖ * ‖D'‖) := by ring
        _ ≤ (1 - 1 / (p : ℝ)) ^ 2 * ((m : ℝ) ^ 2 * VQ Q) :=
            mul_le_mul hwb hbd (by positivity) (by positivity)
        _ = _ := by ring

/-- **The complete sum** (`CompleteSum`), proved: `|c_𝓡(a/q)| ≤ ℓ² V_{𝒬₁} N(q)^{-1/2}`. -/
theorem completeSum : CompleteSum := by
  intro a q Q₁ hal hql hq0 hcop hQ₁
  have hNq1 : 1 ≤ N q := gauss_one_le_N hql hq0
  have hℓN : (natNorm q : ℝ) = N q := natNorm_eq hql
  have hℓ1 : 1 ≤ natNorm q := by
    have : (1 : ℝ) ≤ (natNorm q : ℝ) := by rw [hℓN]; exact hNq1
    exact_mod_cast this
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hrpow : (N q) ^ (-(1 / 2 : ℝ)) = 1 / ‖q‖ := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, N_eq, Real.sqrt_sq hqpos.le, one_div]
  show ‖cQ (natNorm q) Q₁ (a / q)‖ ≤ _
  rw [hrpow]
  have hV0 : 0 ≤ VQ Q₁ := FibreSums.VQ_nonneg Q₁
  by_cases hc0 : cQ (natNorm q) Q₁ (a / q) = 0
  · rw [hc0, norm_zero]; positivity
  have hmθ : ((natNorm q : ℕ) : ℂ) * (a / q) ∈ gaussLattice := by
    have e1 : ((natNorm q : ℕ) : ℂ) * (a / q) = a * (starRingEnd ℂ) q := by
      have h := natNorm_cast_eq hql
      push_cast at h
      rw [h]; field_simp
    rw [e1]; exact gauss_mul hal (gauss_conj hql)
  obtain ⟨-, D, hDl, hD0, hDθ, hbd⟩ := cQ_claim hℓ1 Q₁ hQ₁ (a / q) hmθ hc0
  have hDa : D * a = D * (a / q) * q := by field_simp
  obtain ⟨t, ht, hDt⟩ := gauss_euclid hal hql hDl hDθ hcop hDa
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hDt
    exact hD0 hDt
  have h1 := gauss_one_le_N ht ht0
  rw [N_eq] at h1
  have ht1 : 1 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
  have hDq : ‖q‖ ≤ ‖D‖ := by
    rw [hDt, norm_mul]; nlinarith
  have hcn := norm_nonneg (cQ (natNorm q) Q₁ (a / q))
  rw [mul_one_div, le_div_iff₀ hqpos]
  calc ‖cQ (natNorm q) Q₁ (a / q)‖ * ‖q‖ ≤ ‖cQ (natNorm q) Q₁ (a / q)‖ * ‖D‖ :=
        mul_le_mul_of_nonneg_left hDq hcn
    _ ≤ _ := hbd

/-- `SmallTypeI` from `ds:eq:classmain` alone. -/
theorem smallTypeI_of_classMain (hCM : ClassMain) : SmallTypeI := smallTypeI_of hCM completeSum

/-! ## `ds:eq:classmain` from the sum over one coset -/

/-- The factorization with its weights: as `NormFactor`, and in addition `N(α) ∣ d²` and
`∑_{α ∈ A(d)} ε_α/N(α) = g(d)`. -/
def NormFactorW : Prop :=
  ∀ Q : Finset ℕ, (∀ p ∈ Q, IsSplit p) → ∃ (A : ℕ → Finset ℂ) (ε : ℕ → ℂ → ℝ),
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ α ∈ A d,
      α ∈ gaussLattice ∧ 0 < N α ∧ N α ≤ (d : ℝ) ^ 2 ∧ |ε d α| ≤ 1 ∧ natNorm α ∣ d ^ 2) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ d' ∈ (∏ p ∈ Q, p).divisors, d ≠ d' →
      Disjoint (A d) (A d')) ∧
    (∀ d ∈ (∏ p ∈ Q, p).divisors, ∀ y ∈ gaussLattice,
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
    α ∈ gaussLattice → α ≠ 0 → Nat.Coprime (natNorm α) ℓ → ‖α‖ * ℓ ≤ Real.sqrt Y →
    ‖∑ y ∈ ((ballFin Y).filter (fun y => cls ℓ y = x)).filter (fun y => Dv α y), e (ip β y)
        - J β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2)‖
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
  have hind : ∀ d ∈ P.divisors, ∀ y ∈ gaussLattice, (if d ∣ natNorm y then (1 : ℂ) else 0)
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
      have hyl : y ∈ gaussLattice := (mem_ballFin.mp (Finset.mem_filter.mp hy).1).1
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
        - J β Y / (ℓ : ℂ) ^ 2 * ((∑ d ∈ P.divisors, lam d * gMul (gQ Q') d : ℝ) : ℂ)
      = ∑ d ∈ P.divisors, (lam d : ℂ) * ∑ α ∈ A d,
          (ε d α : ℂ) * (U α - J β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2)) := by
    rw [hS, hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, mul_comm (J β Y / (ℓ : ℂ) ^ 2) (lam d : ℂ), mul_assoc, ← mul_sub,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hdiff]
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℝ, E = fun α =>
      |C₀| * (4 * D ^ 350) / ℓ * (1 / ‖α‖) + 1 := ⟨_, rfl⟩
  -- facts about the `α`
  have hαf : ∀ d ∈ P.divisors, (d : ℝ) < Y ^ (1 / 10 : ℝ) → ∀ α ∈ A d,
      α ∈ gaussLattice ∧ α ≠ 0 ∧ 1 ≤ ‖α‖ ∧ ‖α‖ ≤ D ^ 40 ∧
        ‖U α - J β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2)‖ ≤ E α := by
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
      ‖(lam d : ℂ) * ∑ α ∈ A d, (ε d α : ℂ) * (U α - J β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2))‖
        ≤ if (d : ℝ) < Y ^ (1 / 10 : ℝ) then ∑ α ∈ A d, E α else 0 := by
    intro d hd
    split_ifs with hlt
    · rw [norm_mul]
      have hl : ‖(lam d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hlam d
      have h2 : ‖∑ α ∈ A d, (ε d α : ℂ) * (U α - J β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2))‖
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
  have hSα : ∀ α ∈ S, α ∈ gaussLattice ∧ α ≠ 0 ∧ 1 ≤ ‖α‖ ∧ ‖α‖ ≤ D ^ 40 := by
    intro α hα
    rw [hSdef] at hα
    obtain ⟨d, hd, hαd⟩ := Finset.mem_biUnion.mp hα
    rw [hDd] at hd
    obtain ⟨hdP, hdlt⟩ := Finset.mem_filter.mp hd
    obtain ⟨a1, a2, a3, a4, -⟩ := hαf d hdP hdlt α hαd
    exact ⟨a1, a2, a3, a4⟩
  have hD40 : (1 : ℝ) ≤ D ^ 40 := one_le_pow₀ hD1
  have hcardS : (S.card : ℝ) ≤ 25 * D ^ 80 := by
    have hsub : ((S : Finset ℂ) : Set ℂ) ⊆ latticeDisc gaussLattice (D ^ 40) := fun α hα =>
      ⟨(hSα α hα).1, (hSα α hα).2.2.2⟩
    have h := card_le_of_subset_latticeDisc boxCoords_gauss (by positivity) hsub
    nlinarith
  have hinvN : ∑ α ∈ S, 1 / N α ≤ 481200 * D := by
    have h := cellSum (1 / 5) (D ^ 40) S (by norm_num) (by positivity)
      (fun α hα => ⟨by have := (hSα α hα).2.2.1; linarith, (hSα α hα).2.2.2⟩)
      (fun α hα α' hα' hne => by
        have hl := sub_mem_gaussLattice α (hSα α hα).1 α' (hSα α' hα').1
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
          (ε d α : ℂ) * (U α - J β Y / ((N α : ℂ) * (ℓ : ℂ) ^ 2))‖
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
    (hM4 : HRProof.MertensOneModFour) (hCo : CosetSum) (hB : BesselDecay) : FibreSums.LemmaR :=
  lemmaR_of_classMain hF hM hM4 (classMain_of hCo) completeSum hB

end

end ArithmeticRigidity.PartII.LemmaRTypeI
