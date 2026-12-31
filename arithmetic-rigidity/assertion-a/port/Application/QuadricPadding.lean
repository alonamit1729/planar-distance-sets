module

public import Application.QuadricCurve
import Mathlib.Tactic.Ring

/-!
# Padding a line family while retaining plane and quadric caps

Vertical lines above the graph of the real cubic have an injective label.
The height given by the seventh power of that label tests containment in
a quadric. The simultaneous exclusion of old labels ensures disjointness.
-/

public section

open Finset
namespace PriceEntropy

/-- An affine plane is already a proper real quadratic zero set.
The coefficient of the constant term accommodates arbitrary translates. -/
theorem RealQuadricCap.plane {L : Finset (ℂ × ℂ)} {N : ℝ} (h : RealQuadricCap L N) :
    PlaneCap L N := by
  intro φ hφ c J hJ hj
  let q : Fin 10 → ℝ := ![0, 0, 0, φ (1,0), 0, φ (Complex.I,0), 0, -c, φ (0,1), 0]
  have hv (w : ℂ) (s : ℝ) : quadricValue q w.re w.im s = φ (w,s) - c := by
    have hd : (w,s) = w.re • ((1,0) : ℂ × ℝ) + w.im • ((Complex.I,0) : ℂ × ℝ) +
        s • ((0,1) : ℂ × ℝ) := by
      apply Prod.ext <;> simp [Complex.real_smul, Complex.re_add_im]
    rw [hd, map_add, map_add, map_smul, map_smul, map_smul]
    simp [quadricValue, q]
    ring
  refine h q ?_ J hJ ?_
  · by_contra! hz
    have hc (w : ℂ) (s : ℝ) : φ (w,s) = c := by
      rw [← sub_eq_zero, ← hv, hz]
    apply hφ
    apply LinearMap.ext
    rintro ⟨w,s⟩
    exact (hc w s).trans ((hc 0 0).symm.trans (map_zero φ))
  · intro l hl s
    dsimp only
    rw [hv, hj l hl s, sub_self]

/-- Arbitrarily many new vertical lines can be added with an absolute cost
of fourteen on every proper real quadric, independently of the old lines. -/
theorem exists_vertical_padding (L : Finset (ℂ × ℂ)) (m : ℕ) :
    ∃ P : Finset (ℂ × ℂ), P.card = m ∧ Disjoint L P ∧ RealQuadricCap P 14 := by
  let label (l : ℂ × ℂ) : ℝ := l.1.re
  let V (t : ℝ) : ℂ × ℂ := (⟨t,t^3⟩,0)
  have hv : Function.LeftInverse label V := fun _ => rfl
  obtain ⟨T,hT,hm⟩ := (L.image label).finite_toSet.infinite_compl.exists_subset_card_eq m
  refine ⟨T.image V, (card_image_of_injective T hv.injective).trans hm, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    intro l hl hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact hT ht (mem_image.mpr ⟨_,hl,hv t⟩)
  · intro q hq J hJ hj
    have hleft : Set.LeftInvOn V label J := by
      intro l hl
      obtain ⟨t,_,rfl⟩ := mem_image.mp (hJ hl)
      rfl
    have h14 : (J.image label).card ≤ 14 := by
      apply quadric_curve_card q hq
      intro t ht
      obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
      obtain ⟨u,_,rfl⟩ := mem_image.mp (hJ hl)
      simpa only [V, label, mul_zero, add_zero] using hj (V u) hl (u^7)
    rw [card_image_of_injOn hleft.injOn] at h14
    exact_mod_cast h14

end PriceEntropy
