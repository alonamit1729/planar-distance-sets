module
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! # Three isotropic directions on a plane -/

public section
open Module
namespace LinearMap

variable {K E : Type*} [Field K] [NeZero (2 : K)]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- On a plane in three-space, testing a symmetric form on three distinct
normalized directions is sufficient for total isotropy of the plane. -/
theorem IsSymm.vanishes_on_plane_of_three {B : E →ₗ[K] E →ₗ[K] K} (hs : B.IsSymm)
    (hdim : finrank K E = 3) {g : E →ₗ[K] K} (hg : g ≠ 0) (h : E →ₗ[K] K)
    {v w u : E} (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u)
    (hv : h v = 1) (hw : h w = 1) (hu : h u = 1)
    (gv : g v = 0) (gw : g w = 0) (gu : g u = 0)
    (bv : B v v = 0) (bw : B w w = 0) (bu : B u u = 0)
    (x y : E) (gx : g x = 0) (gy : g y = 0) : B x y = 0 := by
  have hli : LinearIndependent K ![v, w] := by
    rw [linearIndependent_fin2]
    change w ≠ 0 ∧ ∀ c : K, c • w ≠ v
    constructor
    · intro he
      simp [he] at hw
    · intro c he
      have hi := congrArg h he
      rw [map_smul, hw, hv, smul_eq_mul, mul_one] at hi
      rw [hi, one_smul] at he
      exact hvw he.symm
  have hplane : Submodule.span K {v, w} = ker g := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      intro z hz
      change z ∈ ({v,w} : Set E) at hz
      rcases hz with rfl|hz
      · exact mem_ker.mpr gv
      · change z = w at hz
        exact mem_ker.mpr (hz.symm ▸ gw)
    · have hdim' := finrank_span_eq_card hli
      have hr : Set.range ![v, w] = {v, w} := by
        ext z
        simp [or_comm]
      rw [hr, Fintype.card_fin] at hdim'
      have hk := Dual.finrank_ker_add_one_of_ne_zero hg
      omega
  have decomp (z : E) (hz : g z = 0) : ∃ a b : K, a • v + b • w = z := by
    rw [← Submodule.mem_span_pair, hplane, mem_ker]
    exact hz
  obtain ⟨a, b, hab⟩ := decomp u gu
  have hadd := congrArg h hab
  simp only [map_add, map_smul, hv, hw, hu, smul_eq_mul, mul_one] at hadd
  have ha : a ≠ 0 := by
    intro he
    rw [he, zero_add] at hadd
    rw [he, hadd, zero_smul, one_smul, zero_add] at hab
    exact hwu hab
  have hb : b ≠ 0 := by
    intro he
    rw [he, add_zero] at hadd
    rw [he, hadd, zero_smul, one_smul, add_zero] at hab
    exact hvu hab
  have hsym : B w v = B v w := hs.eq w v
  have hvw' : B v w = 0 := by
    refine (mul_eq_zero.mp (show 2 * a * b * B v w = 0 from ?_)).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb)
    rw [← hab] at bu
    simp [bv, bw, hsym] at bu
    ring_nf at bu ⊢
    exact bu
  obtain ⟨c,d,hcd⟩ := decomp x gx
  obtain ⟨e,f,hef⟩ := decomp y gy
  rw [← hcd, ← hef]
  simp [bv, bw, hsym, hvw']

end LinearMap
