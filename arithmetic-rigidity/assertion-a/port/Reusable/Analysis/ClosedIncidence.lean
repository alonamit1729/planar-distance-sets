module

public import Reusable.Analysis.IncidenceDef
public import Mathlib.Topology.Instances.Matrix

/-!
# Incidence of a moving projective line and a matrix

The graph condition can be imposed on closed supports without passing
an inverse or a normalization past a singular limit.
-/

public section

namespace EuclideanGeometry

variable {K X : Type*} [RCLike K] [TopologicalSpace X]

/-- For two continuous vectors and a moving matrix on the same space the
homogeneous projective incidence locus is closed, including the kernel. -/
theorem isClosed_projectiveIncidence
    {L : X → Matrix (Fin 2) (Fin 2) K} {z w : X → EuclideanSpace K (Fin 2)}
    (hL : Continuous L) (hz : Continuous z) (hw : Continuous w) :
    IsClosed {x | projectiveIncidence (L x) (z x) (w x)} := by
  unfold projectiveIncidence
  apply isClosed_eq _ continuous_const
  have hv : Continuous (fun x => (z x).ofLp) :=
    continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp hz
  have hu (i : Fin 2) : Continuous fun x => ((L x).toEuclideanLin (z x)) i :=
    (continuous_apply i).comp (hL.matrix_mulVec hv)
  have hw' (i : Fin 2) : Continuous fun x => w x i :=
    (PiLp.continuous_apply 2 _ i).comp hw
  exact ((hu 0).mul (hw' 1)).sub ((hu 1).mul (hw' 0))

end EuclideanGeometry
