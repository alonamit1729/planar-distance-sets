module

public import Erdos89.ProjectedCells

@[expose] public section

/-!
# Small clusters after a change of units
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E Y : Finset ℂ} {w : ℂ → ℂ} {T R s t r ε : ℝ} {c : ℂ}

theorem diff_error (z : ℂ → ℂ) {s : ℝ} (hs : 0 < s) {x y u v : ℂ}
    (h : coarse z s x-coarse z s y = coarse z s u-coarse z s v) :
    s * ‖z x-z y - (z u-z v)‖ ≤ 4 := by
  have hh : scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v) =
      (s:ℂ) * (z x-z y-(z u-z v)) := by simp only [scaleBy,mul_sub]
  have hm : ‖scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v)‖ ≤ 2*2 := by
    apply Axes.plane.norm _ _ (by norm_num)
    intro i
    let F := fun a => Axes.plane.coord i (scaleBy s z a)
    have he : ⌊F x⌋-⌊F y⌋ = ⌊F u⌋-⌊F v⌋ := congrFun h i
    have he' : (⌊F x⌋:ℝ)-⌊F y⌋ = (⌊F u⌋:ℝ)-⌊F v⌋ := by exact_mod_cast he
    simp only [map_sub]
    change |F x-F y-(F u-F v)| ≤ 2
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (F x),Int.lt_floor_add_one (F x),
      Int.floor_le (F y),Int.lt_floor_add_one (F y),Int.floor_le (F u),
      Int.lt_floor_add_one (F u),Int.floor_le (F v),Int.lt_floor_add_one (F v)]
  rw [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hm
  linarith

theorem regrid (hw : ∀ x, w x = (z x-c)/(r:ℂ)) (hr : 0 < r) (ht : 0 < t)
    (hs : 0 < s) (hh : 2*t ≤ s*r) :
    Compatible E (coarse z s) (scaleBy t w) := by
  intro x _ y _ u _ v _ he
  have h := diff_error z hs he
  simp only [scaleBy,hw,← mul_sub,← sub_div,sub_sub_sub_cancel_right,norm_mul,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos ht]
  rw [← mul_div_assoc,div_le_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (z x-z y-(z u-z v))),
    mul_le_mul_of_nonneg_right h hr.le]

theorem Extraction.cluster (he : Extraction P z ρ R T s E) (hy : Y ⊆ E)
    (hw : ∀ x, w x = (z x-c)/(r:ℂ)) (hr : 0 < r) (ht : 0 < t)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, t * dist (w x) (w y) ≤ 2)
    (hp : 0 < P.card) (hm : ε*P.card ≤ Y.card)
    (h₁ : 1000*ρ*T^16 < ε) (hρ : 0 < ρ) :
    ((E.image (coarse w t)).card:ℝ)*ε ≤ 7744*T^96 := by
  have hs : 2*t ≤ s*r := by
    by_contra! h
    have h₂ : ((Y.image (coarse z s)).card:ℝ) ≤ 121 := by
      apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
      apply few_labels he.pos.le
      intro x hx y hy'
      have h₃ := hd x hx y hy'
      rw [hw,hw,dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm,← mul_div_assoc,div_le_iff₀ hr] at h₃
      have h₄ : s * dist (z x) (z y) ≤ 4 := by
        apply le_of_mul_le_mul_right _ hr
        linarith [mul_le_mul_of_nonneg_right h.le (dist_nonneg (x:=z x) (y:=z y))]
      push_cast
      linarith
    have h₃ := (he.count hy).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ T^16*P.card))
    have h₄ := mul_le_mul_of_nonneg_right he.lower (Nat.cast_nonneg Y.card)
    have h₅ := mul_le_mul_of_nonneg_left h₃ hρ.le
    linarith [mul_lt_mul_of_pos_right h₁ (show (0:ℝ) < P.card by positivity),
      mul_nonneg (mul_nonneg hρ.le (pow_nonneg (sq_nonneg T) 8)) (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₂ := he.project (w:=scaleBy t w) hy (regrid hw hr ht he.pos hs)
    (fun x hx y hy => by rw [scale_dist ht.le]; exact hd x hx y hy)
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ) by positivity)
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) h₂

end Erdos89.Scale
