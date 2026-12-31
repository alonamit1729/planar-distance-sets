module

public import Reusable.Combinatorics.GridMatch
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of grid indices under opposite affine actions

Two affine maps with opposite linear parts may send different source
points to a common target. If the second map varies, any of its incidences
at a prescribed pair of grid indices localizes the sum of these source points.
The count is independent of the translations and the grid origins.
-/

public section

open Finset Real

variable {ι : Type*} [Fintype ι] {δ : ℝ}

/-- The diameter of a translated Euclidean grid cell is at most the side
length times the square root of the dimension. -/
theorem EuclideanSpace.norm_sub_le_of_gridIndex_eq {x y : EuclideanSpace ℝ ι}
    {o : ι → ℝ} (hδ : 0 < δ) (he : gridIndex o δ x = gridIndex o δ y) :
    ‖x - y‖ ≤ √(Fintype.card ι : ℝ) * δ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  refine (sum_le_sum (g := fun _ => δ^2) fun k _ => ?_).trans_eq ?_
  · have hx := (gridIndex_eq_iff hδ).mp he k
    have hy := (gridIndex_eq_iff (a := o) (v := y) hδ).mp rfl k
    rw [PiLp.sub_apply]
    apply sq_le_sq' <;> linarith only [hx,hy]
  · rw [sum_const, card_univ, nsmul_eq_mul]

namespace Finset

variable [DecidableEq ι]

/-- The number of sums of grid indices of paired points is bounded by the
coordinate diameter of the actual sums. Each index may have its own origin. -/
theorem card_image_gridIndex_add_le {X : Type*} (A : Finset X)
    (x y : X → ι → ℝ) (a b : ι → ℝ) {R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ k, |(x p k + y p k) - (x q k + y q k)| ≤ R * δ) :
    ((A.image fun p => gridIndex a δ (x p) + gridIndex b δ (y p)).card : ℝ) ≤
      (2 * (R + 2) + 2) ^ Fintype.card ι := by
  let d (p : X) := gridIndex a δ (x p) + gridIndex b δ (y p)
  let z := fun p k => (d p k : ℝ) * δ
  have he (p) : gridIndex 0 δ (z p) = d p := by
    ext k
    simp [gridIndex,z,hδ.ne']
  have hz (p) (hp : p ∈ A) (q) (hq : q ∈ A) (k : ι) :
      |z p k - z q k| ≤ (R+2) * δ := by
    have hx (w : X) := (gridIndex_eq_iff (a := a) (v := x w) hδ).mp rfl k
    have hy (w : X) := (gridIndex_eq_iff (a := b) (v := y w) hδ).mp rfl k
    simp only [z,d,Pi.add_apply,Int.cast_add]
    apply abs_le.mpr
    constructor <;> linarith only [hx p,hy p,hx q,hy q,abs_le.mp (h p hp q hq k)]
  have hb := card_image_gridIndex_le_of_diam A z 0 hδ (by positivity) hz
  simp only [he] at hb
  exact hb

local notation "E" => EuclideanSpace ℝ ι

/-- Suppose each sum can be written as a point in a fixed source cell plus
the preimage of a point in a fixed target cell under a fixed affine map.
Only an inverse Lipschitz bound for that map is required. -/
theorem card_gridIndex_sum_le_of_affine {X : Type*} (A : Finset X) (x y : X → E)
    (o o' : ι → ℝ) (M : E →L[ℝ] E) (t : E) {U : ℝ}
    (hδ : 0 < δ) (hU : 0 ≤ U) (hinv : ∀ z, ‖z‖ ≤ U * ‖M z‖) (i j : ι → ℤ)
    (h : ∀ p ∈ A, ∃ u v : E, gridIndex o δ u = i ∧ gridIndex o' δ v = j ∧
      M (x p + y p - u) = v - t) :
    ((A.image fun p => gridIndex o δ (x p) + gridIndex o δ (y p)).card : ℝ) ≤
      (2 * ((U + 1) * √(Fintype.card ι : ℝ) + 2) + 2) ^ Fintype.card ι := by
  refine card_image_gridIndex_add_le A (fun p => (x p).ofLp) (fun p => (y p).ofLp)
    o o hδ (by positivity) ?_
  intro p hp q hq k
  obtain ⟨u,v,hu,hv,hm⟩ := h p hp
  obtain ⟨u',v',hu',hv',hm'⟩ := h q hq
  have hd := EuclideanSpace.norm_sub_le_of_gridIndex_eq hδ (hu.trans hu'.symm)
  have hd' := EuclideanSpace.norm_sub_le_of_gridIndex_eq hδ (hv.trans hv'.symm)
  have he := hinv (x p + y p - u - (x q + y q - u'))
  rw [map_sub M, hm, hm', sub_sub_sub_cancel_right] at he
  calc
    _ ≤ ‖x p + y p - (x q + y q)‖ := by
      simpa only [PiLp.sub_apply, PiLp.add_apply, norm_eq_abs] using
        PiLp.norm_apply_le (x p + y p - (x q + y q)) k
    _ = ‖(x p + y p - u - (x q + y q - u')) + (u-u')‖ := by
      rw [sub_sub_sub_comm, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      ((add_le_add (he.trans (mul_le_mul_of_nonneg_left hd' hU)) hd).trans_eq (by ring))

/-- Sums of source indices in comparisons with a common first affine map.
The second map has opposite linear part, and sends the second source point
to the same target as the first map sends the first source point.
The incidence in cells `(i,j)` may come from any match of the second map.
Both the target coordinates and the target grid depend on the chosen system. -/
theorem card_gridIndex_sum_le_of_opposite {Y γ τ : Type*}
    (Q : Finset ((Y × Y) × (Y × Y))) (a' : ((Y × Y) × (Y × Y)) → γ)
    (D : γ → Finset (Y × Y)) (sys : γ → τ) (s : τ) (z : Y → E) (z' : τ → Y → E)
    (o : ι → ℝ) (o' : τ → ι → ℝ) (M : γ → E →L[ℝ] E) (M₀ : E →L[ℝ] E)
    (t : γ → E) (t₀ : E) {U : ℝ} (hδ : 0 < δ) (hU : 0 ≤ U)
    (hinv : ∀ x, ‖x‖ ≤ U * ‖M₀ x‖) (hs : ∀ q ∈ Q, sys (a' q) = s)
    (hM : ∀ q ∈ Q, M (a' q) = -M₀)
    (hD : ∀ a, ∀ p ∈ D a, z' (sys a) p.2 = M a (z p.1) + t a)
    (h₀ : ∀ q ∈ Q, z' s q.1.2 = M₀ (z q.1.1) + t₀)
    (hm : ∀ q ∈ Q, (q.2.1,q.1.2) ∈ D (a' q)) (i j : ι → ℤ) :
    (((Q.filter fun q => (i,j) ∈ (D (a' q)).image (fun p =>
      (gridIndex o δ (z p.1), gridIndex (o' (sys (a' q))) δ (z' (sys (a' q)) p.2)))).image
        fun q => gridIndex o δ (z q.1.1) + gridIndex o δ (z q.2.1)).card : ℝ) ≤
      (2 * ((U + 1) * Fintype.card ι + 2) + 2)^Fintype.card ι := by
  let L (a : γ) (p : Y × Y) :=
    (gridIndex o δ (z p.1), gridIndex (o' (sys a)) δ (z' (sys a) p.2))
  let A := Q.filter fun q => (i,j) ∈ (D (a' q)).image (L (a' q))
  refine (card_gridIndex_sum_le_of_affine A (fun q => z q.1.1) (fun q => z q.2.1)
    o (o' s) M₀ t₀ hδ hU hinv i j ?_).trans ?_
  · intro q hq
    obtain ⟨hq',hinc⟩ := mem_filter.mp hq
    obtain ⟨p,hp,hij⟩ := mem_image.mp hinc
    obtain ⟨hi,hj⟩ := Prod.mk.inj hij
    refine ⟨z p.1, z' (sys (a' q)) p.2, hi, ?_, ?_⟩
    · rw [← hs q hq']
      exact hj
    have he := hD _ _ (hm q hq')
    change z' (sys (a' q)) q.1.2 = M (a' q) (z q.2.1) + t (a' q) at he
    rw [hs q hq', h₀ q hq', hM q hq', neg_apply] at he
    have ht : t (a' q) = M₀ (z q.2.1) + (M₀ (z q.1.1) + t₀) := by
      rw [he, add_neg_cancel_left]
    rw [map_sub, map_add, hD _ _ hp, hM q hq', neg_apply, ht]
    abel
  · have hd : √(Fintype.card ι : ℝ) ≤ Fintype.card ι := by
      refine sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
      rw [sq, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.le_mul_self _)
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hd (by positivity)) _) (by positivity)) _) _

end Finset
