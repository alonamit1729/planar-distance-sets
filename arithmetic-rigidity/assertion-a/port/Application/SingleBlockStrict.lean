module

public import Application.QuadraticLimit
public import Application.EndpointLimit
import Application.PlanePolynomial
import Reusable.Probability.ProductPolynomial

/-!
# Single-block strictness via the rank-one lines

The degree obstruction applies directly to the field from (3.13).
No classification of its coefficients or completion of squares is used.
-/

public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open MeasureTheory ProbabilityTheory Matrix RCLike Filter Topology
open scoped ComplexOrder

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => Module.finrank ℝ K

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {d : ℕ → ℕ} {Q : ∀ n, BlockLaw K (ι n)}

/-- The no-sequence assertion after (3.1) for the analytic block laws.
The list indices, truncations and the differences D−M must diverge.
The costs can use arbitrary admissible independent endpoint references. -/
theorem NearEquality.not_tendsto_endpointCost (h : NearEquality Q W d atTop) :
    ¬ Tendsto (fun n => (Q n).endpointCost) atTop (𝓝 0) := by
  intro hi
  obtain ⟨k,N,φ,ν,P,γ,A,C,hφ,ht,_,_,_,_,_,_,_,_,_,hc,hpos,hq,hinv,hd,_⟩ :=
    h.quadratic_subsequence
  have hj : Tendsto (fun n => φ n + k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) k) hφ.tendsto_atTop
  obtain ⟨X,L,hX,hL,hind⟩ := independent_limit_endpoints
    (ι := fun n => ι (φ n + k)) (P := fun n => Q (φ n + k)) (fun n => N (φ n)) ht (hi.comp hj)
  have : Measure.IsAddHaarMeasure (volume : Measure Y) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure V)
  have hp (z : Y) : 0 < re (C z).det := (RCLike.pos_iff.mp (hpos z).det_pos).1
  have hb : 0 < β := Module.finrank_pos
  refine not_indepFun_of_split_density (RCLike.continuous_re.comp hc.matrix_det)
    hp (plane_det_polynomial hq) ?_ (by positivity) (by positivity) hd hX hL rfl hind
  intro z u a b
  have hs (r : ℝ) : (r : K) • u = r • u := by
    ext i
    exact (RCLike.real_smul_eq_coe_mul r (u i)).symm
  simpa only [hs, Function.comp_apply] using plane_det_subquartic hq hpos hinv z u (a : K) (b : K)

end PriceEntropy.BlockLaw
