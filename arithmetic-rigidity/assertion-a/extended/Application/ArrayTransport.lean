module

public import Application.ArrayNormalization
public import Application.AffineGraphTests
public import Application.EndpointTests

/-!
# Graph and endpoint comparisons on the normalized array

For any fixed choice of routes, first choose a tail of the array. On this
tail the common normalizations exist, and every choice simultaneously
has both product comparisons. The probe and the normalization can depend
on the index. Product endpoint references need not be the true marginals.
-/

public section

open MeasureTheory Real Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

/-- For a varying array with vanishing endpoint comparison cost,
the normalized routed labels approach the product of the normalized
graph laws. At the same time the complementary endpoint coordinates
approach independence, uniformly over all tests of absolute value at
most one. Both estimates apply to the same change of variables. -/
theorem NearEquality.transformed_tests {J : Type*} {l : Filter J} {j : J → ℕ}
    {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    {W : ℕ → Finset (Y → ℝ)} {Q : ∀ n, BlockLaw K (κ n)} (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route)
    (hI : Tendsto (fun n => ∫ y, (Q n).f y *
      log ((Q n).f y / ((Q n).b ((Q n).X y) * (Q n).c ((Q n).C y)))) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, Nonempty (Q n).Normalization ∧ ∀ N : (Q n).Normalization,
      let P := Q n
      let hA := N.det.trans_ne one_ne_zero
      let t := affineColumns N.A N.R N.T
      let v := directionImage N.A ∘ P.u
      let d := fun i => offsetHomeomorph hA N.invertible N.T (P.ref.unit i)
      let ν := (P.pointLaw.map t : Measure Y)
      let e := columnsLinearEquiv hA N.invertible
      let X' := P.X.comp e.symm.toLinearMap
      let C' := P.C.comp e.symm.toLinearMap
      (∀ H : κ n → κ n → Y → ℝ, (∀ i k, Measurable (H i k)) → (∀ i k z, |H i k z| ≤ 1) →
        |(∫ y, ∑ i, ∑ k, (P.f y * (r n).weights y i k) *
          H i k (offset (v i) (t y), offset (v k) (t y))) -
          productTestMean (graphMarginal P.u P.f P.p) (graphPullback d H)| < ε) ∧
      Function.Bijective (X'.prod C') ∧
      ∀ H : Y → ℝ, Measurable H → (∀ z, |H z| ≤ 1) →
        |(∫ z, H (X' z,C' z) ∂ν) - ∫ z, H z ∂(ν.map X').prod (ν.map C')| < ε := by
  have ht := ((hI.const_mul 2).sqrt.const_mul 3)
  simp only [mul_zero, sqrt_zero] at ht
  filter_upwards [h.normalizations, (h.limits r).2.2.1 ε hε,
    ht.eventually (gt_mem_nhds hε)] with n hn hg hi
  refine ⟨hn, ?_⟩
  intro N P hA t v d ν e X' C'
  obtain ⟨he,_,hb⟩ := P.ref.affine_endpoint_test P.int P.pos P.mass P.endpointLog
    hA N.invertible N.T
  refine ⟨?_,he,?_⟩
  · exact (graph_discrepancy_affine_iff hA N.invertible N.T P.ref.unit P.f
      (r n).weights (graphMarginal P.u P.f P.p) (fun a => |a| < ε)).mp hg
  · intro H hm hh
    unfold ν
    rw [ProbabilityMeasure.toMeasure_map]
    exact (hb H hm hh).trans_lt hi

end PriceEntropy.BlockLaw
