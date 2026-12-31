module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A homogeneous graph relation for two-dimensional projective maps

The relation includes all directions over a vector killed by the matrix.
-/

@[expose] public section

namespace EuclideanGeometry

variable {K : Type*} [RCLike K]

/-- A homogeneous incidence relation for the graph of the projective map
induced by a two-by-two matrix. When the first vector is in the kernel,
the relation permits every second vector. -/
def projectiveIncidence (L : Matrix (Fin 2) (Fin 2) K)
    (z w : EuclideanSpace K (Fin 2)) : Prop :=
  (L.toEuclideanLin z) 0 * w 1 - (L.toEuclideanLin z) 1 * w 0 = 0

end EuclideanGeometry
