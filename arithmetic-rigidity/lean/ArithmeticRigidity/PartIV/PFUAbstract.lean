/-
# Part IV, Proposition `nc:prop:F`, Step 1: unfolding over a fundamental domain (abstract part)

Paper: `hexagon/part4.tex`, lines 2545-2567 (`nc:eq:unfold`).

* `PFU.unfold_abstract`: `G` a topological group with a right-invariant measure `m`, finite on
  compact sets; `E ⊆ G` measurable; `κ : U → G` any map such that the translates `E κ(u)`
  partition `G` (`∀ γ, ∃! u, γ κ(u)⁻¹ ∈ E`) and only finitely many of them meet a given compact
  set. Then for `f` continuous with compact support
  `∫_E ∑_u f(γ κ(u)) dm = ∫_G f dm`.
* `PFU.finite_of_discrete`: a subgroup of a commutative topological group that is discrete in
  the sense of `HaarAbs.exists_fundDomain` meets every compact set in a finite set.
* `PFU.isMulRightInvariant_of_compact`: a Haar probability measure of a compact group is
  right-invariant.

No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open MeasureTheory Set
open scoped Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

/-- A Haar probability measure of a compact group is right-invariant. -/
theorem isMulRightInvariant_of_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : μ.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have : IsProbabilityMeasure (Measure.map (· * g) μ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2 inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- A subgroup of a commutative topological group which is discrete (there is an open `V ∋ 1`
with `u x ∈ V`, `x ∈ V`, `u ∈ Γ` only for `u = 1`) meets every compact set in a finite set. -/
theorem finite_of_discrete {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (Γ : Subgroup A) {V : Set A} (hVo : IsOpen V) (h1 : (1 : A) ∈ V)
    (hV : ∀ u ∈ Γ, ∀ x ∈ V, u * x ∈ V → u = 1) {Q : Set A} (hQ : IsCompact Q) :
    ((Γ : Set A) ∩ Q).Finite := by
  obtain ⟨T, hT⟩ := hQ.elim_finite_subcover (fun t : A => (fun x => t⁻¹ * x) ⁻¹' V)
    (fun t => hVo.preimage (continuous_const_mul _))
    (fun x _ => mem_iUnion.2 ⟨x, by simpa using h1⟩)
  have key : ∀ t : A, ((Γ : Set A) ∩ (fun x => t⁻¹ * x) ⁻¹' V).Subsingleton := by
    rintro t u ⟨hu, hut⟩ u' ⟨hu', hut'⟩
    have := hV (u' * u⁻¹) (Γ.mul_mem hu' (Γ.inv_mem hu)) (t⁻¹ * u) hut (by
      have : u' * u⁻¹ * (t⁻¹ * u) = t⁻¹ * u' := by
        rw [mul_comm t⁻¹ u, ← mul_assoc, inv_mul_cancel_right, mul_comm]
      rw [this]; exact hut')
    exact (mul_inv_eq_one.1 this).symm
  refine ((T.finite_toSet.biUnion fun t _ => (key t).finite).subset ?_)
  rintro x ⟨hxΓ, hxQ⟩
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hT hxQ)
  exact mem_iUnion₂.2 ⟨t, ht, hxΓ, hxt⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableMul G]

/-- **Unfolding** (`nc:eq:unfold`, abstract form). -/
theorem unfold_abstract {U : Type*} (m : Measure G) [m.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts m] {E : Set G} (hE : MeasurableSet E) (κ : U → G)
    (hpart : ∀ γ : G, ∃! u : U, γ * (κ u)⁻¹ ∈ E)
    (hfin : ∀ T : Set G, IsCompact T → {u : U | ∃ γ ∈ E, γ * κ u ∈ T}.Finite)
    (f : G → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ γ in E, (∑ᶠ u : U, f (γ * κ u)) ∂m = ∫ γ, f γ ∂m := by
  classical
  set S₀ : Finset U := (hfin _ hfc).toFinset with hS₀
  have hS : ∀ γ ∈ E, ∀ u, f (γ * κ u) ≠ 0 → u ∈ S₀ := fun γ hγ u hu => by
    rw [hS₀, Finite.mem_toFinset]
    exact ⟨γ, hγ, subset_tsupport f hu⟩
  have hint : ∀ u : U, Integrable (fun γ => f (γ * κ u)) m := fun u =>
    (hf.comp (continuous_mul_const _)).integrable_of_hasCompactSupport
      (hfc.comp_homeomorph (Homeomorph.mulRight (κ u)))
  -- the sum is finite on `E`
  have h1 : ∫ γ in E, (∑ᶠ u : U, f (γ * κ u)) ∂m = ∫ γ in E, (∑ u ∈ S₀, f (γ * κ u)) ∂m := by
    refine setIntegral_congr_fun hE fun γ hγ => ?_
    refine finsum_eq_sum_of_support_subset _ fun u hu => ?_
    exact hS γ hγ u hu
  rw [h1, integral_finsetSum _ fun u _ => (hint u).integrableOn]
  -- each summand is the integral of `f` over the translate
  set Eu : U → Set G := fun u => (fun γ => γ * (κ u)⁻¹) ⁻¹' E with hEu
  have hEum : ∀ u, MeasurableSet (Eu u) := fun u => (measurable_mul_const _) hE
  have h2 : ∀ u : U, ∫ γ in E, f (γ * κ u) ∂m = ∫ γ in Eu u, f γ ∂m := fun u => by
    rw [← integral_indicator hE, ← integral_indicator (hEum u),
      ← integral_mul_right_eq_self _ (κ u)⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    simp only [indicator, hEu, mem_preimage]
    by_cases h : γ * (κ u)⁻¹ ∈ E
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun u _ => h2 u]
  have hpd : Pairwise (Function.onFun Disjoint Eu) := fun u u' huu' =>
    Set.disjoint_left.2 fun γ hu hu' => huu' ((hpart γ).unique hu hu')
  rw [← integral_biUnion_finset S₀ (fun u _ => hEum u) (fun u _ u' _ h => hpd h)
    fun u _ => hf.integrable_of_hasCompactSupport hfc |>.integrableOn]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun γ hγ => ?_
  by_contra h0
  obtain ⟨u, hu, -⟩ := hpart γ
  refine hγ (mem_iUnion₂.2 ⟨u, hS _ hu u ?_, hu⟩)
  rwa [inv_mul_cancel_right]

omit [TopologicalSpace G] [IsTopologicalGroup G] [OpensMeasurableSpace G] in
/-- `∫_E f(γ g) dm = ∫_{E g} f dm` for a right-invariant measure. -/
theorem setIntegral_mul_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Measure G) [m.IsMulRightInvariant] {E : Set G} (hE : MeasurableSet E) (f : G → F)
    (g : G) : ∫ γ in E, f (γ * g) ∂m = ∫ γ in (fun γ => γ * g⁻¹) ⁻¹' E, f γ ∂m := by
  rw [← integral_indicator hE, ← integral_indicator ((measurable_mul_const _) hE),
    ← integral_mul_right_eq_self _ g⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  simp only [indicator, mem_preimage]
  by_cases h : γ * g⁻¹ ∈ E
  · simp [h]
  · simp [h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [OpensMeasurableSpace G] in
/-- **Independence of the fundamental domain**: if the translates of `E` and those of `E'` by
`κ(u)`, `u ∈ U`, partition `G`, and `f` is invariant under right translation by `κ(U)`, then
`∫_E f = ∫_{E'} f`. -/
theorem setIntegral_domain_eq {U F : Type*} [Group U] [Countable U] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : Measure G) [m.IsMulRightInvariant] (κ : U →* G) {E E' : Set G}
    (hE : MeasurableSet E) (hE' : MeasurableSet E')
    (hpart : ∀ γ : G, ∃! u : U, γ * (κ u)⁻¹ ∈ E) (hpart' : ∀ γ : G, ∃! u : U, γ * (κ u)⁻¹ ∈ E')
    (f : G → F) (hf : ∀ γ u, f (γ * κ u) = f γ) : ∫ γ in E, f γ ∂m = ∫ γ in E', f γ ∂m := by
  let _ : MulAction U G :=
    { smul := fun u γ => γ * (κ u)⁻¹
      one_smul := fun γ => by show γ * (κ 1)⁻¹ = γ; simp
      mul_smul := fun u v γ => by
        show γ * (κ (u * v))⁻¹ = γ * (κ v)⁻¹ * (κ u)⁻¹
        rw [map_mul, mul_inv_rev, mul_assoc] }
  have hsm : ∀ (u : U) (γ : G), u • γ = γ * (κ u)⁻¹ := fun _ _ => rfl
  have : MeasurableConstSMul U G := ⟨fun u => measurable_mul_const _⟩
  have : SMulInvariantMeasure U G m := ⟨fun u s _ => measure_preimage_mul_right m _ s⟩
  have h1 : IsFundamentalDomain U E m := IsFundamentalDomain.mk' hE.nullMeasurableSet hpart
  have h2 : IsFundamentalDomain U E' m := IsFundamentalDomain.mk' hE'.nullMeasurableSet hpart'
  refine h1.setIntegral_eq h2 fun u γ => ?_
  rw [hsm, ← map_inv, hf]

end PFU
end PartIV
end ArithmeticRigidity
