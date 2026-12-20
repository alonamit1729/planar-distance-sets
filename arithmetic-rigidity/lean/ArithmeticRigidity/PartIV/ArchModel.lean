/-
# Part IV, Theorem `nc:thm:NKinf` on a model of `𝔞̂_M × K_ℝ`

* A `PartII.NormKneser.NormFactor` `L` (finite group `Λ`, map `N : Λ → T`, weights) is made a
  measure space: discrete topology and `σ`-algebra, `haarM L` (Haar probability measure of
  `Λ`), `nuM L` (the measure with weights `w` on `T`). Its property `OneSet` (Theorem
  `cm:thm:NK` at one level) is `KneserOne (haarM L) (nuM L) L.N 1` (`kneserOne_of_oneSet`).
* `kneserOne_model`: **Theorem `nc:thm:NKinf`** for the model
  `Λ × (ℝ²)^{ιL} × ℂ^{ιE} × (ℂ²)^{ιS}` with the norm
  `(a, (x, y), z, (z₁, z₂)) ↦ (N a, x y, |z|², z₁ z₂)` and arbitrary finite index types:
  constant `(4/π)^{|ιE|} (6/π)^{|ιS|}`. The proof is the paper's induction
  (`Arch.KneserOne.prod_pi_fintype`, three times) from the three two-set inequalities.

The identification of `K_ℝ` (Mathlib's `mixedSpace K`) with `(ℝ²)^l × ℂ^e × (ℂ²)^s` is in
`ArchMixed.lean`.

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.ArchTwoSet

open MeasureTheory Set

open scoped Pointwise ENNReal NNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Arch

open PartII.NormKneser

/-! ## The finite factor as a measure space -/

section Finite

variable (L : NormFactor)

/-- The discrete topology and the discrete `σ`-algebra on the finite sets `Λ`, `T` of a
`NormFactor`. -/
instance instTopΛ : TopologicalSpace L.Λ := ⊥
instance instDiscΛ : DiscreteTopology L.Λ := ⟨rfl⟩
instance instMeasΛ : MeasurableSpace L.Λ := ⊤
instance instTopT : TopologicalSpace L.T := ⊥
instance instDiscT : DiscreteTopology L.T := ⟨rfl⟩
instance instMeasT : MeasurableSpace L.T := ⊤
instance : OpensMeasurableSpace L.Λ := ⟨fun _ _ => trivial⟩
instance : OpensMeasurableSpace L.T := ⟨fun _ _ => trivial⟩
instance : BorelSpace L.Λ := ⟨borel_eq_top_of_countable.symm⟩
instance : BorelSpace L.T := ⟨borel_eq_top_of_countable.symm⟩


/-- The Haar probability measure of `Λ`. -/
noncomputable def haarM : Measure L.Λ := (Fintype.card L.Λ : ℝ≥0∞)⁻¹ • Measure.count

/-- The measure `ν` on `T` with weights `w`. -/
noncomputable def nuM : Measure L.T :=
  Measure.sum fun s : L.T => ENNReal.ofReal (L.w s) • Measure.dirac s

instance : IsFiniteMeasure (haarM L) := by
  unfold haarM
  have : IsFiniteMeasure (Measure.count : Measure L.Λ) := inferInstance
  have h : (Fintype.card L.Λ : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    simp [Fintype.card_ne_zero]
  exact Measure.smul_finite _ h

open Classical in
theorem haarM_apply (X : Set L.Λ) :
    haarM L X = ENNReal.ofReal (L.haar X.toFinset) := by
  unfold haarM NormFactor.haar
  rw [FunLike.coe_smul, Pi.smul_apply, Measure.count_apply (MeasurableSet.of_discrete), smul_eq_mul,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), div_eq_mul_inv, mul_comm]
  simp [Set.encard_eq_coe_toFinset_card]

open Classical in
theorem nuM_apply (B : Set L.T) :
    nuM L B = ENNReal.ofReal (L.nu B.toFinset) := by
  unfold nuM NormFactor.nu
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun s _ => L.w_nonneg s]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  rw [← Finset.sum_subset (Finset.subset_univ B.toFinset)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    simp [Set.mem_toFinset.1 hs]
  · intro s _ hs
    simp [Set.mem_toFinset.not.1 hs]

instance : IsFiniteMeasure (nuM L) := ⟨by rw [nuM_apply]; exact ENNReal.ofReal_lt_top⟩

/-- The one-set property `OneSet` of Part II is `KneserOne` with constant `1`. -/
theorem kneserOne_of_oneSet (hL : L.OneSet) : KneserOne (haarM L) (nuM L) L.N 1 := by
  classical
  intro X _ hne
  rw [haarM_apply, nuM_apply]
  simp only [ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hL X.toFinset (by simpa using hne)
  refine le_trans h (le_of_eq ?_)
  congr 1
  ext t
  simp only [NormFactor.mem_normDiff, Set.mem_toFinset, Set.mem_image, Set.mem_sub]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

end Finite

/-! ## The model: `Λ × (ℝ²)^l × ℂ^e × (ℂ²)^s` -/

section Model

variable (L : NormFactor) (ιL ιE ιS : Type) [Fintype ιL] [Fintype ιE] [Fintype ιS]

/-- The model of `𝔞̂_M × K_ℝ` (finite factor, Lorentzian, Euclidean, complex places) and of
`𝔫̂_{0,M} × F_ℝ`. -/
abbrev ModelK : Type := ((L.Λ × (ιL → ℝ × ℝ)) × (ιE → ℂ)) × (ιS → ℂ × ℂ)

abbrev ModelF : Type := ((L.T × (ιL → ℝ)) × (ιE → ℝ)) × (ιS → ℂ)

/-- The norm on the model. -/
noncomputable def modelNorm : ModelK L ιL ιE ιS → ModelF L ιL ιE ιS :=
  Prod.map (Prod.map (Prod.map L.N fun (w : ιL → ℝ × ℝ) i => (w i).1 * (w i).2)
    fun (w : ιE → ℂ) i => ‖w i‖ ^ 2) fun (w : ιS → ℂ × ℂ) i => (w i).1 * (w i).2

noncomputable def modelMeasureK : Measure (ModelK L ιL ιE ιS) :=
  (((haarM L).prod (volume : Measure (ιL → ℝ × ℝ))).prod (volume : Measure (ιE → ℂ))).prod
    (volume : Measure (ιS → ℂ × ℂ))

noncomputable def modelMeasureF : Measure (ModelF L ιL ιE ιS) :=
  (((nuM L).prod (volume : Measure (ιL → ℝ))).prod (volume : Measure (ιE → ℝ))).prod
    (volume : Measure (ιS → ℂ))

/-- **Theorem `nc:thm:NKinf` on the model**: for a finite factor with the one-set property
(Theorem `cm:thm:NK`), `l` Lorentzian, `e` Euclidean and `s` complex places, and every
nonempty compact `X ⊆ Λ × (ℝ²)^l × ℂ^e × (ℂ²)^s`,
`(ν × Leb)(𝐍(X - X)) ≥ (4/π)^e (6/π)^s (Haar × Leb)(X)`. -/
theorem kneserOne_model (hL : L.OneSet) :
    KneserOne (modelMeasureK L ιL ιE ιS) (modelMeasureF L ιL ιE ιS) (modelNorm L ιL ιE ιS)
      (cE ^ Fintype.card ιE * cS ^ Fintype.card ιS) := by
  have h0 := kneserOne_of_oneSet L hL
  have hN0 : Continuous L.N := continuous_of_discreteTopology
  have h1 := KneserOne.prod_pi_fintype hN0 (show Continuous fun p : ℝ × ℝ => p.1 * p.2 by fun_prop)
    h0 kneserTwo_lorentzian ιL
  have hN1 : Continuous (Prod.map L.N fun (w : ιL → ℝ × ℝ) i => (w i).1 * (w i).2) :=
    hN0.prodMap (by fun_prop)
  have h2 := KneserOne.prod_pi_fintype hN1 (show Continuous fun z : ℂ => ‖z‖ ^ 2 by fun_prop)
    h1 kneserTwo_euclidean ιE
  have hN2 : Continuous (Prod.map (Prod.map L.N fun (w : ιL → ℝ × ℝ) i => (w i).1 * (w i).2)
      fun (w : ιE → ℂ) i => ‖w i‖ ^ 2) := hN1.prodMap (by fun_prop)
  have : SigmaFinite ((haarM L).prod (Measure.pi fun _ : ιL => (volume : Measure (ℝ × ℝ)))) :=
    inferInstance
  have : SigmaFinite (((haarM L).prod (Measure.pi fun _ : ιL => (volume : Measure (ℝ × ℝ)))).prod
      (Measure.pi fun _ : ιE => (volume : Measure ℂ))) := inferInstance
  have h3 := KneserOne.prod_pi_fintype hN2 (show Continuous fun p : ℂ × ℂ => p.1 * p.2 by fun_prop)
    h2 kneserTwo_complex ιS
  simp only [one_pow, mul_one, one_mul] at h3
  exact h3

end Model

end Arch
end PartIV
end ArithmeticRigidity
