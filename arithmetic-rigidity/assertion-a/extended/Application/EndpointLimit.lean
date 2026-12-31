module

public import Application.ArrayNormalization
public import Application.EndpointTests
import Reusable.Probability.SurjectiveLimit

/-!
# Passage to independent limiting endpoint observations

Each block has its own pair of observations in the normalized coordinates.
The product estimate applies before any choice of output frames.
-/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace PriceEntropy
namespace BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

/-- Relative entropy against the two endpoint references, equal to mutual
information if they are the marginals. -/
noncomputable def endpointCost {ι : Type*} [Fintype ι] (P : BlockLaw K ι) : ℝ :=
  ∫ y, P.f y * log (P.f y / (P.b (P.X y) * P.c (P.C y)))

/-- Nonnegativity does not require marginal references. -/
theorem endpointCost_nonneg {ι : Type*} [Fintype ι] (P : BlockLaw K ι) :
    0 ≤ P.endpointCost :=
  (P.ref.endpoint_klDiv P.int P.pos P.mass P.endpointLog).1

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {P : ∀ n, BlockLaw K (ι n)}

/-- If the endpoint costs vanish, every weak limit of the normalized
point laws admits two independent linear observations of full endpoint
rank. No bound on the affine changes or their inverses is required. -/
theorem independent_limit_endpoints (N : ∀ n, (P n).Normalization)
    {ν : ProbabilityMeasure Y}
    (ht : Tendsto (fun n => (P n).pointLaw.map
        (affineColumns (N n).A (N n).R (N n).T)) atTop (𝓝 ν))
    (hi : Tendsto (fun n => (P n).endpointCost) atTop (𝓝 0)) :
    ∃ (X C : (Y) →ₗ[ℝ] V), Function.Surjective X ∧ Function.Surjective C ∧
      IndepFun X C (ν : Measure Y) := by
  let e := fun n => columnsLinearEquiv ((N n).det.trans_ne one_ne_zero) (N n).invertible
  let L := fun n => (P n).X.comp (e n).symm.toLinearMap
  let R := fun n => (P n).C.comp (e n).symm.toLinearMap
  have he (n : ℕ) := (P n).ref.affine_endpoint_test (P n).int (P n).pos (P n).mass
    (P n).endpointLog ((N n).det.trans_ne one_ne_zero) (N n).invertible (N n).T
  have hs (n : ℕ) : Function.Surjective ((L n).prod (R n)) := (he n).1.2
  refine exists_indepFun_of_surjective_tests ht (L := L) (R := R) ?_ ?_ ?_
  · intro n x
    obtain ⟨z,hz⟩ := hs n (x,0)
    exact ⟨z,congrArg Prod.fst hz⟩
  · intro n y
    obtain ⟨z,hz⟩ := hs n (0,y)
    exact ⟨z,congrArg Prod.snd hz⟩
  intro ε hε
  have hsmall : Tendsto (fun n => 3 * √(2 * (P n).endpointCost)) atTop (𝓝 0) := by
    simpa using ((hi.const_mul 2).sqrt.const_mul 3)
  filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with n hn
  intro H hm hb
  rw [ProbabilityMeasure.toMeasure_map]
  exact ((he n).2.2 H hm hb).trans_lt hn

end BlockLaw
end PriceEntropy
