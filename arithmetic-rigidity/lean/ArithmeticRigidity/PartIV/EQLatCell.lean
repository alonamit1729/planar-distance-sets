/-
# Cells of `F_ℝ` are bounded, measurable, with null boundary

Part of the package `EQLat*` (see `EQLatCount.lean`).

* `EQL.polarRect_bounded`, `polarRect_measurable`, `polarRect_frontier`: a polar rectangle
  (`IsPolarRect`) is bounded and measurable, and its frontier is a null set (it lies in two circles
  and two lines).
* `EQL.isCell_bounded`, `isCell_measurable`, `isCell_frontier`: the same for a cell (`IsCell`).

No hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.Setting

open MeasureTheory Filter Topology Metric Bornology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQL

open PartIII

noncomputable section

/-! ## 1. Lines through `0` in `ℂ` -/

/-- The real line `{w : Im(w u) = 0}`. -/
def lineSub (u : ℂ) : Submodule ℝ ℂ where
  carrier := {w | (w * u).im = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [add_mul, Complex.add_im, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro t a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Complex.real_smul, mul_assoc, Complex.im_ofReal_mul, ha, mul_zero]

theorem mem_lineSub {u w : ℂ} : w ∈ lineSub u ↔ (w * u).im = 0 := Iff.rfl

theorem volume_lineSub {u : ℂ} (hu : u ≠ 0) : volume (lineSub u : Set ℂ) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have h1 : Complex.I * u⁻¹ ∈ lineSub u := by rw [h]; trivial
  rw [mem_lineSub, mul_assoc, inv_mul_cancel₀ hu, mul_one] at h1
  simp at h1

/-! ## 2. Sectors -/

/-- The frontier of `{v : β < arg(v c)}` lies in two lines. -/
theorem frontier_sector_subset (c : ℂ) (β : ℝ) :
    frontier {v : ℂ | β < Complex.arg (v * c)} ⊆
      (lineSub c : Set ℂ) ∪ (lineSub (c * Complex.exp (-(β : ℂ) * Complex.I)) : Set ℂ) := by
  intro v hv
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : (v * c).im ≠ 0 := h1
  have hslit : v * c ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr h1')
  have hcont : ContinuousAt (fun v : ℂ => Complex.arg (v * c)) v :=
    ContinuousAt.comp (f := fun v : ℂ => v * c) (g := Complex.arg)
      (Complex.continuousAt_arg hslit) (continuous_mul_const c).continuousAt
  have hne : Complex.arg (v * c) ≠ β := by
    intro harg
    apply h2
    rw [SetLike.mem_coe, mem_lineSub, ← mul_assoc]
    have h3 := Complex.norm_mul_exp_arg_mul_I (v * c)
    rw [harg] at h3
    rw [← h3, mul_assoc, ← Complex.exp_add]
    have : (β : ℂ) * Complex.I + -(β : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero, mul_one]
    exact Complex.ofReal_im _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : ∀ᶠ w in 𝓝 v, Complex.arg (w * c) < β := hcont.eventually (gt_mem_nhds hlt)
    have hcl := hv.1
    rw [mem_closure_iff_frequently] at hcl
    obtain ⟨w, hw1, hw2⟩ := (hcl.and_eventually hev).exists
    exact lt_asymm hw1 hw2
  · have hev : ∀ᶠ w in 𝓝 v, β < Complex.arg (w * c) := hcont.eventually (lt_mem_nhds hgt)
    exact hv.2 (mem_interior_iff_mem_nhds.2 hev)

/-! ## 3. Polar rectangles -/

/-- A polar rectangle in terms of `arg`. -/
theorem polarRect_eq {r₁ r₂ α₁ α₂ : ℝ} (hr₁ : 0 ≤ r₁) (hα : α₂ ≤ α₁ + 2 * Real.pi) :
    {v : ℂ | r₁ < ‖v‖ ∧ ‖v‖ ≤ r₂ ∧ ∃ θ : ℝ, α₁ < θ ∧ θ ≤ α₂ ∧
      v = ‖v‖ * Complex.exp (θ * Complex.I)} =
    ((closedBall (0 : ℂ) r₂) ∩ (closedBall (0 : ℂ) r₁)ᶜ) ∩
      {v : ℂ | α₁ - α₂ + Real.pi <
        Complex.arg (v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I))} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff, Set.mem_compl_iff,
    not_le]
  constructor
  · rintro ⟨h1, h2, θ, hθ1, hθ2, hv⟩
    refine ⟨⟨h2, h1⟩, ?_⟩
    have hpos : 0 < ‖v‖ := lt_of_le_of_lt hr₁ h1
    have hmem : θ - α₂ + Real.pi ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have h3 : v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I) =
        (‖v‖ : ℂ) * (Complex.cos ((θ - α₂ + Real.pi : ℝ) : ℂ) +
          Complex.sin ((θ - α₂ + Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_mul_I]
      conv_lhs => rw [hv]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h3, Complex.arg_mul_cos_add_sin_mul_I hpos hmem]
    linarith
  · rintro ⟨⟨h2, h1⟩, h3⟩
    refine ⟨h1, h2, Complex.arg (v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I)) + α₂ -
      Real.pi, by linarith, ?_, ?_⟩
    · have := Complex.arg_le_pi (v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I))
      linarith
    · have h4 := Complex.norm_mul_exp_arg_mul_I
        (v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I))
      have hn : ‖v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I)‖ = ‖v‖ := by
        rw [norm_mul]
        have : -((α₂ - Real.pi : ℝ) : ℂ) * Complex.I = ((-(α₂ - Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hn] at h4
      have h5 : v = (‖v‖ : ℂ) * Complex.exp (Complex.arg
          (v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I)) * Complex.I) *
          Complex.exp (((α₂ - Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [h4, mul_assoc, ← Complex.exp_add]
        have : -((α₂ - Real.pi : ℝ) : ℂ) * Complex.I + ((α₂ - Real.pi : ℝ) : ℂ) * Complex.I = 0 := by
          ring
        rw [this, Complex.exp_zero, mul_one]
      conv_lhs => rw [h5]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring

theorem polarRect_bounded {P : Set ℂ} (hP : IsPolarRect P) : IsBounded P := by
  obtain ⟨r₁, r₂, α₁, α₂, -, -, -, -, rfl⟩ := hP
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := r₂)).subset fun v hv => ?_
  rw [mem_closedBall_zero_iff]
  exact hv.2.1

theorem polarRect_measurable {P : Set ℂ} (hP : IsPolarRect P) : MeasurableSet P := by
  obtain ⟨r₁, r₂, α₁, α₂, hr₁, -, -, hα, rfl⟩ := hP
  rw [polarRect_eq hr₁ hα]
  refine (measurableSet_closedBall.inter measurableSet_closedBall.compl).inter ?_
  exact measurableSet_lt measurable_const
    (Complex.measurable_arg.comp (measurable_id.mul_const _))

theorem polarRect_frontier {P : Set ℂ} (hP : IsPolarRect P) : volume (frontier P) = 0 := by
  obtain ⟨r₁, r₂, α₁, α₂, hr₁, -, -, hα, rfl⟩ := hP
  rw [polarRect_eq hr₁ hα]
  have hexp : ∀ z : ℂ, Complex.exp z ≠ 0 := Complex.exp_ne_zero
  have hsub := (frontier_inter_subset ((closedBall (0 : ℂ) r₂) ∩ (closedBall (0 : ℂ) r₁)ᶜ)
    {v : ℂ | α₁ - α₂ + Real.pi <
      Complex.arg (v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I))})
  have h1 : volume (frontier ((closedBall (0 : ℂ) r₂) ∩ (closedBall (0 : ℂ) r₁)ᶜ)) = 0 := by
    refine measure_mono_null ((frontier_inter_subset _ _).trans (Set.union_subset_union
      Set.inter_subset_left Set.inter_subset_right)) ?_
    rw [frontier_compl]
    exact measure_union_null ((convex_closedBall (0 : ℂ) r₂).addHaar_frontier volume)
      ((convex_closedBall (0 : ℂ) r₁).addHaar_frontier volume)
  have h2 : volume (frontier {v : ℂ | α₁ - α₂ + Real.pi <
      Complex.arg (v * Complex.exp (-((α₂ - Real.pi : ℝ) : ℂ) * Complex.I))}) = 0 := by
    refine measure_mono_null (frontier_sector_subset _ _) (measure_union_null
      (volume_lineSub (hexp _)) (volume_lineSub (mul_ne_zero (hexp _) (hexp _))))
  exact measure_mono_null (hsub.trans (Set.union_subset_union Set.inter_subset_left
    Set.inter_subset_right)) (measure_union_null h1 h2)

/-! ## 4. Products -/

theorem frontier_pi_subset {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
    (S : ∀ i, Set (α i)) :
    frontier (Set.univ.pi S) ⊆ ⋃ i, Function.eval i ⁻¹' frontier (S i) := by
  intro x hx
  have h1 : x ∈ closure (Set.univ.pi S) := hx.1
  have h2 : x ∉ interior (Set.univ.pi S) := hx.2
  rw [closure_pi_set] at h1
  rw [interior_pi_set Set.finite_univ] at h2
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h1 h2
  obtain ⟨i, hi⟩ := h2
  exact Set.mem_iUnion.2 ⟨i, h1 i, hi⟩

theorem volume_frontier_pi {ι : Type*} [Fintype ι] {α : Type*} [TopologicalSpace α]
    [MeasureSpace α] [SigmaFinite (volume : Measure α)] (S : ι → Set α)
    (h : ∀ i, volume (frontier (S i)) = 0) :
    volume (frontier (Set.univ.pi S)) = 0 := by
  refine measure_mono_null (frontier_pi_subset S) ((measure_iUnion_null_iff).2 fun i => ?_)
  rw [volume_pi]
  exact Measure.pi_eval_preimage_null _ (h i)

/-! ## 5. Cells -/

variable {K : CField}

attribute [local instance] numberField_K numberField_F

theorem isCell_eq_prod {I : {ρ : InfinitePlace K.F // IsReal ρ} → Set ℝ}
    {P : {ρ : InfinitePlace K.F // IsComplex ρ} → Set ℂ} :
    ({t | (∀ ρ, t.1 ρ ∈ I ρ) ∧ ∀ ρ, t.2 ρ ∈ P ρ} : Set (mixedSpace K.F)) =
      (Set.univ.pi I) ×ˢ (Set.univ.pi P) := by
  ext t
  simp [Set.mem_prod, Set.mem_pi]

theorem isCell_bounded {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) : IsBounded 𝒟 := by
  obtain ⟨I, P, hI, hP, rfl⟩ := h
  rw [isCell_eq_prod]
  exact (IsBounded.pi fun ρ => (hI ρ).2.1).prod (IsBounded.pi fun ρ => polarRect_bounded (hP ρ))

theorem isCell_measurable {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) : MeasurableSet 𝒟 := by
  obtain ⟨I, P, hI, hP, rfl⟩ := h
  rw [isCell_eq_prod]
  exact (MeasurableSet.univ_pi fun ρ => (hI ρ).1.measurableSet).prod
    (MeasurableSet.univ_pi fun ρ => polarRect_measurable (hP ρ))

theorem isCell_frontier {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) :
    volume (frontier 𝒟) = 0 := by
  obtain ⟨I, P, hI, hP, rfl⟩ := h
  rw [isCell_eq_prod, frontier_prod_eq]
  have h1 : volume (frontier (Set.univ.pi I)) = 0 :=
    volume_frontier_pi I fun ρ => (hI ρ).1.convex.addHaar_frontier volume
  have h2 : volume (frontier (Set.univ.pi P)) = 0 :=
    volume_frontier_pi P fun ρ => polarRect_frontier (hP ρ)
  refine measure_union_null ?_ ?_
  · show ((volume : Measure ({ρ : InfinitePlace K.F // IsReal ρ} → ℝ)).prod
      (volume : Measure ({ρ : InfinitePlace K.F // IsComplex ρ} → ℂ))) _ = 0
    rw [Measure.prod_prod, h2, mul_zero]
  · show ((volume : Measure ({ρ : InfinitePlace K.F // IsReal ρ} → ℝ)).prod
      (volume : Measure ({ρ : InfinitePlace K.F // IsComplex ρ} → ℂ))) _ = 0
    rw [Measure.prod_prod, h1, zero_mul]

end

end EQL
end PartIV
end ArithmeticRigidity
