import ArithmeticRigidity.PartII.Eis.PracharAnalytic

/-!
# Prachar's theorem for `ℤ[ω]` from Delange's theorem, 5: the two applications of the theorem

`loeC M c` is the indicator of the norms `≡ c (mod M)`. By the orthogonality of the Dirichlet
characters its Dirichlet series is `φ(M)⁻¹ ∑_χ χ(c)⁻¹ Fser χ`, and `exists_decomp` writes it as
`(s - 1)^{-1/2} g(s) + h(s)` with `g = φ(M)⁻¹ (∑_χ χ(c)⁻¹ exc χ) · g₁ · Pfun M`. Delange's theorem
then gives the number of norms `≤ x` in the class (`tendsto_class`), and for `M = 1` the number of
all norms `≤ x` (`tendsto_all`).
-/

namespace ArithmeticRigidity.PartII.Eis.Prachar

open Complex Filter Topology DirichletCharacter

open _root_.Classical in
/-- The indicator of the norms of `ℤ[ω]` that are `≡ c (mod M)`. -/
noncomputable def loeC (M : ℕ) (c : ℤ) (n : ℕ) : ℝ :=
  if n ∈ normSet triLattice ∧ ((n : ℤ) : ZMod M) = (c : ZMod M) then 1 else 0

theorem loeC_nonneg (M : ℕ) (c : ℤ) (n : ℕ) : 0 ≤ loeC M c n := by
  unfold loeC; split_ifs <;> norm_num

theorem loeC_le_one (M : ℕ) (c : ℤ) (n : ℕ) : loeC M c n ≤ 1 := by
  unfold loeC; split_ifs <;> norm_num

/-- The sum of the exceptional characters at `c⁻¹`. -/
noncomputable def excSum (M : ℕ) (c : ℤ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ M, χ ((c : ZMod M)⁻¹) * exc χ

/-- Orthogonality of the characters. -/
theorem loeC_eq_sum {M : ℕ} [NeZero M] {c : ℤ} (hc : IsUnit (c : ZMod M)) (n : ℕ) :
    (loeC M c n : ℂ) = (M.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ M, χ ((c : ZMod M)⁻¹) * (loe n * χ (n : ZMod M)) := by
  have h := sum_char_inv_mul_char_eq ℂ hc (n : ZMod M)
  have hφ : (M.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have e : ∑ χ : DirichletCharacter ℂ M, χ ((c : ZMod M)⁻¹) * (loe n * χ (n : ZMod M)) =
      loe n * ∑ χ : DirichletCharacter ℂ M, χ ((c : ZMod M)⁻¹) * χ (n : ZMod M) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [e, h]
  unfold loeC loe
  by_cases h1 : n ∈ normSet triLattice <;> by_cases h2 : (c : ZMod M) = (n : ZMod M)
  · simp [h1, h2, hφ]
  · simp only [h1, h2, true_and, Int.cast_natCast, ite_false, ite_true, mul_zero]
    rw [ite_eq_right (fun h' => h2 h'.symm)]
    simp
  · simp [h1]
  · simp [h1]

/-- **Delange's theorem for the norms in a residue class.** -/
theorem tendsto_class (hD : ArithmeticRigidity.PartII.Classical.DelangeTauberianHalf)
    {g1 : ℂ → ℂ} (hg1a : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g1 s)
    (hg1 : ∀ s : ℂ, 1 < s.re → Floe s = (s - 1) ^ (-(1 / 2) : ℂ) * g1 s)
    {M : ℕ} [NeZero M] {c : ℤ} (hc : IsUnit (c : ZMod M))
    (hK : (M.totient : ℂ)⁻¹ * excSum M c * (g1 1 * Pfun M 1) ≠ 0) :
    Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, loeC M c n) * Real.sqrt (Real.log x) / x) atTop
      (𝓝 (((M.totient : ℂ)⁻¹ * excSum M c * (g1 1 * Pfun M 1)).re / Real.sqrt Real.pi)) := by
  choose H hHa hH using exists_decomp g1 hg1 (M := M)
  refine hD (loeC M c) (fun s => (M.totient : ℂ)⁻¹ * excSum M c * (g1 s * Pfun M s))
    (fun s => (M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, χ ((c : ZMod M)⁻¹) * H χ s)
    (loeC_nonneg M c) ?_ ?_ ?_ hK ?_
  · intro s hs
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (loeC_nonneg M c n)]
    exact loeC_le_one M c n
  · intro s hs
    exact analyticAt_const.mul ((hg1a s hs).mul (Pfun_analyticAt M s))
  · intro s hs
    refine analyticAt_const.mul ?_
    have e : (fun s : ℂ => ∑ χ : DirichletCharacter ℂ M, χ ((c : ZMod M)⁻¹) * H χ s) =
        ∑ χ : DirichletCharacter ℂ M, fun s : ℂ => χ ((c : ZMod M)⁻¹) * H χ s := by
      ext z; rw [Finset.sum_apply]
    rw [e]
    exact Finset.analyticAt_sum _ fun χ _ => analyticAt_const.mul (hHa χ s hs)
  · intro s hs
    have e1 : (fun n : ℕ => (loeC M c n : ℂ)) = (M.totient : ℂ)⁻¹ •
        ∑ χ : DirichletCharacter ℂ M,
          χ ((c : ZMod M)⁻¹) • (fun n : ℕ => loe n * χ (n : ZMod M)) := by
      ext n
      rw [loeC_eq_sum hc n]
      simp [Finset.sum_apply]
    rw [e1, LSeries_smul, LSeries_sum (fun χ _ => (Fser_summable χ hs).smul _)]
    simp only [LSeries_smul]
    have e2 : ∀ χ : DirichletCharacter ℂ M, LSeries (fun n : ℕ => loe n * χ (n : ZMod M)) s =
        (s - 1) ^ (-(1 / 2) : ℂ) * (exc χ * (g1 s * Pfun M s)) + H χ s := fun χ => hH χ s hs
    simp only [e2, mul_add, Finset.sum_add_distrib]
    congr 1
    unfold excSum
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring

/-- **Delange's theorem for all norms.** -/
theorem tendsto_all (hD : ArithmeticRigidity.PartII.Classical.DelangeTauberianHalf)
    {g1 : ℂ → ℂ} (hg1a : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g1 s)
    (hg1 : ∀ s : ℂ, 1 < s.re → Floe s = (s - 1) ^ (-(1 / 2) : ℂ) * g1 s) (h0 : g1 1 ≠ 0) :
    Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, loeR n) * Real.sqrt (Real.log x) / x) atTop
      (𝓝 ((g1 1).re / Real.sqrt Real.pi)) := by
  refine hD loeR g1 (fun _ => 0) loeR_nonneg ?_ hg1a (fun _ _ => analyticAt_const) h0 ?_
  · intro s hs
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    rw [← loe_eq_ofReal]
    exact norm_loe_le n
  · intro s hs
    rw [add_zero, ← hg1 s hs]
    unfold Floe
    exact LSeries_congr (fun {n} _ => (loe_eq_ofReal n).symm) s

end ArithmeticRigidity.PartII.Eis.Prachar
