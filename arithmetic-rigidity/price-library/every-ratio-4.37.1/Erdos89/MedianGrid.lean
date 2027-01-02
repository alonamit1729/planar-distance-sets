module

public import Erdos89.GridBudget

@[expose] public section

/-!
# A grid picked by a median radius

The median of the distances to the prescribed population performs
the two tasks of the first-crossing construction. On one side of the
median the cell itself is light. On the other, its neighborhood is
heavy, and a double count rules out too many tiny cells there.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}


def coarse (z : ℂ → ℂ) (s : ℝ) := grid (scaleBy s z)

theorem scale_dist {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ) :
    ‖scaleBy s z x - scaleBy s z y‖ = s * dist (z x) (z y) := by
  rw [scaleBy,scaleBy,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs,dist_eq_norm]

theorem local_labels {s R : ℝ} {m : ℕ} (hs : 0 ≤ s) (hm : 2*s*R+1 ≤ m)
    (x : ℂ) :
    (((ball P z x R).image (coarse z s)).card:ℝ) ≤ gridCount Bool m := by
  apply grid_card
  intro i hi j hj t
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  apply (Axes.plane.gap (scaleBy s z a) (scaleBy s z b) t).trans
  rw [scale_dist hs]
  have h₁ : dist (z a) (z b) ≤ 2*R := by
    linarith [dist_triangle_left (z a) (z b) (z x),(mem_filter.mp ha).2,(mem_filter.mp hb).2]
  linarith [mul_le_mul_of_nonneg_left h₁ hs]

def low (P : Finset ℂ) (z : ℂ → ℂ) (s v : ℝ) :=
  P.filter fun x => freq P (coarse z s) (coarse z s x) < v

def high (P : Finset ℂ) (z : ℂ → ℂ) (s v : ℝ) :=
  P.filter fun x => v ≤ freq P (coarse z s) (coarse z s x)

variable {r : ℂ → ℝ} {R s v : ℝ}

theorem Radii.positive (h : Radii P z ρ r) (hi : Set.InjOn z (P : Set ℂ))
    (hv : 1 < ρ * P.card) {x} (hx : x ∈ P) : 0 < r x := by
  by_contra! hh
  have hs : ball P z x (r x) ⊆ {x} := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have he' : z x = z y := dist_le_zero.mp (he.trans hh)
    exact mem_singleton.mpr (hi hx hy' he').symm
  have hl := (h.large x hx).trans (Nat.cast_le.mpr (card_le_card hs))
  simpa using hv.trans_le hl

theorem Radii.low (h : Radii P z ρ r) (hr : 0 < R) (hs : s*R = 4)
    {x} (hx : x ∈ P) (hh : R ≤ r x) :
    x ∈ low P z s (2*ρ*P.card) := by
  have hp : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*R) hr.le
  have hu : P.filter (fun y => coarse z s y = coarse z s x) ⊆
      P.filter (fun y => dist (z x) (z y) < r x) := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have h₁ := Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) he.symm
    rw [scale_dist hp.le] at h₁
    refine mem_filter.mpr ⟨hy',lt_of_lt_of_le (lt_of_mul_lt_mul_left ?_ hp.le) hh⟩
    linarith
  have hv : 0 < ρ * P.card := by
    have hu' : x ∈ P.filter (fun y => dist (z x) (z y) < r x) :=
      mem_filter.mpr ⟨hx,by rw [dist_self];exact hr.trans_le hh⟩
    exact (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hu'⟩)).trans_le (h.small _ hx)
  exact mem_filter.mpr ⟨hx,((Nat.cast_le.mpr (card_le_card hu)).trans
    (h.small x hx)).trans_lt (by linarith)⟩


theorem local_tiny (hv : 0 ≤ v) (hs : 0 ≤ s) (he : s*R = 4) (x : ℂ) :
    (((ball (low P z s v) z x R).card):ℝ) ≤ 361 * v := by
  let A := ball (low P z s v) z x R
  let f := coarse z s
  have h₁ : (A.image f).card ≤ (361:ℝ) := by
    have h₀ := local_labels (P:=low P z s v) (z:=z) (m:=9) hs (by push_cast; linarith) x
    norm_num [gridCount] at h₀
    exact_mod_cast h₀
  change (A.card:ℝ) ≤ _
  rw [← freq_sum (show ∀ y ∈ A, f y ∈ A.image f from fun _ hy => mem_image_of_mem _ hy)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hv)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  have h₂ := (mem_filter.mp (mem_filter.mp hy).1).2
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (show A ⊆ P from (filter_subset _ _).trans (filter_subset _ _))))) h₂.le

theorem Radii.few_tiny (h : Radii P z ρ r) (hr : 0 < R) (he : s*R = 4)
    (hp : 0 < ρ*P.card) :
    (((P.filter fun x => r x ≤ R) \ high P z s (ρ*P.card/2048)).card:ℝ) ≤ P.card/4 := by
  let v := ρ*P.card/2048
  let X := (P.filter fun x => r x ≤ R) \ high P z s v
  let A := (X ×ˢ P).filter fun p => dist (z p.1) (z p.2) ≤ R
  have hs : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*R) hr.le
  have hl : (X.card:ℝ) * (ρ*P.card) ≤ A.card := by
    have ha : ∀ p ∈ A, p.1 ∈ X := fun _ ha => (mem_product.mp (mem_filter.mp ha).1).1
    rw [card_eq_sum_card_fiberwise ha,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx',hr'⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    apply (h.large _ hx').trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy',hh⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy'⟩,hh.trans hr'⟩,rfl⟩
    exact fun u _ w _ eq => congrArg Prod.snd eq
  have hu : (A.card:ℝ) ≤ P.card * (361 * v) := by
    have ha : ∀ p ∈ A, p.2 ∈ P := fun _ ha => (mem_product.mp (mem_filter.mp ha).1).2
    rw [card_eq_sum_card_fiberwise ha,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y _
    apply le_trans _ (local_tiny (P:=P) (z:=z) (v:=v) (by unfold v; positivity) hs.le he y)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro p hp'
      obtain ⟨h₁,rfl⟩ := mem_filter.mp hp'
      obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp (mem_product.mp h₂).1
      have hx'' := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx'',lt_of_not_ge
        (fun e => hx' (mem_filter.mpr ⟨hx'',e⟩))⟩,(dist_comm ..).le.trans h₃⟩
    exact fun a ha b hb eq => Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  apply le_of_mul_le_mul_right _ hp
  apply (hl.trans hu).trans
  unfold v
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) hp.le]


theorem median (hi : Set.InjOn z (P : Set ℂ)) (hn : 0 < P.card)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hv : 1 < ρ*P.card) :
    ∃ s : ℝ, 0 < s ∧
      (P.card:ℝ)/4 ≤ (high P z s (ρ*P.card/2048)).card ∧
      (P.card:ℝ)/2 ≤ (low P z s (2*ρ*P.card)).card := by
  obtain ⟨r,h⟩ := get_radii z hn hρ hρ'
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  obtain ⟨x,hx,ha,hb⟩ := quantile P r (show 0 < (P.card:ℝ)/2 by positivity) (by linarith)
  let s := 4/r x
  have hr := h.positive hi hv hx
  have he : s*r x = 4 := div_mul_cancel₀ _ hr.ne'
  refine ⟨s,by unfold s; positivity,?_,?_⟩
  · let A := P.filter fun y => r y ≤ r x
    let B := high P z s (ρ*P.card/2048)
    have hl : (A.card:ℝ) ≤ ((A \ B).card:ℝ) + B.card := by
      have hu : A ⊆ (A \ B) ∪ B := by grind
      exact_mod_cast (card_le_card hu).trans (card_union_le _ _)
    have hu : ((A \ B).card:ℝ) ≤ P.card/4 := h.few_tiny hr he (by linarith)
    change _ ≤ (B.card:ℝ)
    change _ ≤ (A.card:ℝ) at ha
    linarith
  have hh : P ⊆ (P.filter fun y => r y < r x) ∪ low P z s (2*ρ*P.card) := by
    intro y hy
    rcases lt_or_ge (r y) (r x) with ht|ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,ht⟩)
    exact mem_union_right _ (h.low hr he hy ht)
  have hl := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hl
  linarith

end Erdos89.Scale
