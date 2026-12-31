module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Dyadic levels of distances to anchors

A witness compares the length of a segment to the distance of its
initial point from an anchor. Witnesses on the two sides of a similarity
determine the difference of the two levels to within a six-element
integer interval. Conversely, a list of levels covering the source
and target segments gives a short list of possible dyadic ranges for
the similarity ratio. The two segments may be oriented independently.
-/

public section

open Finset Real
namespace AnchorScale

variable {Y : Type*} {Z : Y → ℂ} {a b x y : Y}

/-- Integer index of the half-open dyadic interval containing a positive
real. Only the values at positive radii enter the estimates. -/
@[expose] noncomputable def index (r : ℝ) : ℤ := ⌊log r / log 2⌋

/-- The base-two logarithmic level of the distance from `a` to `x`. -/
@[expose] noncomputable def level (Z : Y → ℂ) (a x : Y) : ℤ :=
  index ‖Z x - Z a‖

/-- The distance of the initial point from the anchor is within a
factor of two of the length of this ordered segment. -/
@[expose] def Witness (Z : Y → ℂ) (a x y : Y) : Prop :=
  x ≠ y ∧ ‖Z x - Z y‖ / 2 ≤ ‖Z x - Z a‖ ∧ ‖Z x - Z a‖ ≤ 2 * ‖Z x - Z y‖

/-- Any anchor at distance at most the segment length from the first
endpoint witnesses one of the two orientations of that segment. -/
theorem witness_or_reverse (hxy : x ≠ y) (ha : ‖Z x - Z a‖ ≤ ‖Z x - Z y‖) :
    Witness Z a x y ∨ Witness Z a y x := by
  rcases le_or_gt (‖Z x - Z y‖ / 2) ‖Z x - Z a‖ with h|h
  · exact Or.inl ⟨hxy,h,ha.trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two)⟩
  right
  refine ⟨hxy.symm,?_⟩
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (Z x) (Z a) (Z y)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (Z y) (Z x) (Z a)
  rw [norm_sub_rev (Z a)] at h₁
  rw [norm_sub_rev (Z y) (Z x)] at h₂ ⊢
  constructor <;> linarith only [ha,h,h₁,h₂]

private theorem bounds (r : ℝ) :
    (index r : ℝ) * log 2 ≤ log r ∧ log r < ((index r : ℝ) + 1) * log 2 := by
  have h₂ : 0 < log 2 := log_pos one_lt_two
  exact ⟨(le_div_iff₀ h₂).mp (Int.floor_le _), (div_lt_iff₀ h₂).mp (Int.lt_floor_add_one _)⟩

/-- A positive radius lies in the dyadic interval of its index. -/
theorem index_bounds {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ index r ≤ r ∧ r < 2 * (2 : ℝ) ^ index r := by
  have hp : 0 < (2 : ℝ) ^ index r := zpow_pos zero_lt_two _
  rw [← log_le_log_iff hp hr, ← log_lt_log_iff hr (mul_pos zero_lt_two hp),
    log_mul two_ne_zero hp.ne', log_zpow]
  exact ⟨(bounds r).1, (bounds r).2.trans_eq (by ring)⟩

private theorem index_diff {r s u : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (h₁ : s ≤ 2^2 * (u*r)) (h₂ : u*r ≤ 2^2 * s) :
    index s - index r - index u ∈ Icc (-2 : ℤ) 3 := by
  have hi := log_le_log hs h₁
  have lo := log_le_log (mul_pos hu hr) h₂
  rw [log_mul (by positivity) (mul_pos hu hr).ne', log_mul hu.ne' hr.ne',
    log_pow, Nat.cast_ofNat] at hi
  rw [log_mul hu.ne' hr.ne', log_mul (by positivity) hs.ne', log_pow, Nat.cast_ofNat] at lo
  have hp : 0 < log 2 := log_pos one_lt_two
  have hleft : (-3 : ℤ) < index s - index r - index u := by
    apply (Int.cast_lt (R := ℝ)).mp
    apply (mul_lt_mul_iff_left₀ hp).mp
    push_cast
    linarith only [lo,(bounds s).2,(bounds r).1,(bounds u).1]
  have hright : index s - index r - index u < (4 : ℤ) := by
    apply (Int.cast_lt (R := ℝ)).mp
    apply (mul_lt_mul_iff_left₀ hp).mp
    push_cast
    linarith only [hi,(bounds s).1,(bounds r).2,(bounds u).2]
  rw [mem_Icc]
  omega

private theorem radius_diff {d e r s u : ℝ} (hd : 0 < d) (he : 0 < e) (hm : e = u*d)
    (hr : d/2 ≤ r ∧ r ≤ 2*d) (hs : e/2 ≤ s ∧ s ≤ 2*e) :
    0 < u ∧ index s - index r - index u ∈ Icc (-2 : ℤ) 3 := by
  have hu := pos_of_mul_pos_left (he.trans_eq hm) hd.le
  refine ⟨hu,index_diff ((half_pos hd).trans_le hr.1) ((half_pos he).trans_le hs.1) hu ?_ ?_⟩
  · linarith only [hs.2,hm,mul_le_mul_of_nonneg_left hr.1 hu.le]
  · linarith only [hs.1,hm,mul_le_mul_of_nonneg_left hr.2 hu.le]

/-- Possible level differences at the multiplier `u`, independent of
the translation, the anchors and the particular pair of matches. -/
@[expose] noncomputable def window (u : ℂ) : Finset ℤ :=
  Icc (index ‖u‖ - 2) (index ‖u‖ + 3)

/-- Exactly six consecutive integers are allowed by the window. -/
theorem card_window (u : ℂ) : (window u).card = 6 := by
  rw [window,Int.card_Icc]
  omega

variable {p q : Y × Y} {u w : ℂ}

private theorem length_ratio (hp : Z p.2 = u * Z p.1 + w)
    (hq : Z q.2 = u * Z q.1 + w) :
    ‖Z p.2 - Z q.2‖ = ‖u‖ * ‖Z p.1 - Z q.1‖ := by
  rw [hp,hq,add_sub_add_right_eq_sub,← mul_sub,norm_mul]

/-- For two matches of the same affine map, any pair of witnesses puts
the level difference at the initial match in the multiplier window. -/
theorem level_sub_mem_window (hZ : Function.Injective Z)
    (hp : Z p.2 = u * Z p.1 + w) (hq : Z q.2 = u * Z q.1 + w)
    (ha : Witness Z a p.1 q.1) (hb : Witness Z b p.2 q.2) :
    level Z b p.2 - level Z a p.1 ∈ window u := by
  have h := (radius_diff (norm_sub_pos_iff.mpr (hZ.ne ha.1))
    (norm_sub_pos_iff.mpr (hZ.ne hb.1)) (length_ratio hp hq) ha.2 hb.2).2
  rw [mem_Icc] at h
  rw [level,level,window,mem_Icc]
  omega

/-- In a restricted family of first matches, the companion giving the
two witnesses can be any match in the ambient family, depending on the
first match. No lower bound on the number of matches is required. -/
theorem card_image_level_sub_le {M N : Finset (Y × Y)} (a b : Y)
    (hZ : Function.Injective Z) (hM : ∀ p ∈ M, Z p.2 = u * Z p.1 + w) (hN : N ⊆ M)
    (hw : ∀ p ∈ N, ∃ q ∈ M, Witness Z a p.1 q.1 ∧ Witness Z b p.2 q.2) :
    (N.image fun p => level Z b p.2 - level Z a p.1).card ≤ 6 := by
  refine le_trans (card_le_card ?_) (card_window u).le
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,ha,hb⟩ := hw p hp
  exact level_sub_mem_window hZ (hM p (hN hp)) (hM q hq) ha hb

/-- A segment has a witness at a level from the list in at least one
orientation. Its anchor need not be the same as another segment's. -/
@[expose] def InLevels (Z : Y → ℂ) (H : Finset ℤ) (x y : Y) : Prop :=
  ∃ a, (Witness Z a x y ∧ level Z a x ∈ H) ∨ (Witness Z a y x ∧ level Z a y ∈ H)

variable {H : Finset ℤ}

/-- The coverage condition is independent of the segment orientation. -/
theorem InLevels.symm (h : InLevels Z H x y) : InLevels Z H y x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.symm⟩

private theorem InLevels.radius (h : InLevels Z H x y) (hZ : Function.Injective Z) :
    0 < ‖Z x - Z y‖ ∧ ∃ r : ℝ, index r ∈ H ∧
      ‖Z x - Z y‖ / 2 ≤ r ∧ r ≤ 2 * ‖Z x - Z y‖ := by
  obtain ⟨a,⟨ha,hi⟩|⟨ha,hi⟩⟩ := h
  · exact ⟨norm_sub_pos_iff.mpr (hZ.ne ha.1),_,hi,ha.2⟩
  · rw [norm_sub_rev (Z x) (Z y)]
    exact ⟨norm_sub_pos_iff.mpr (hZ.ne ha.1),_,hi,ha.2⟩

/-- Candidate lower endpoints of dyadic scale intervals from a common
list of radial levels. Duplicates are removed. -/
@[expose] noncomputable def scales (H : Finset ℤ) : Finset ℝ :=
  ((H ×ˢ H) ×ˢ Icc (-2 : ℤ) 3).image fun p => (2 : ℝ) ^ (p.1.2 - p.1.1 - p.2)

/-- There are at most six candidate scales per ordered pair of levels. -/
theorem card_scales_le (H : Finset ℤ) : (scales H).card ≤ 6 * H.card^2 := by
  refine (card_image_le (s := (H ×ˢ H) ×ˢ Icc (-2 : ℤ) 3)).trans ?_
  rw [card_product,card_product,Int.card_Icc]
  norm_num
  exact le_of_eq (by ring)

/-- Every candidate scale is positive. -/
theorem scale_pos {r : ℝ} (hr : r ∈ scales H) : 0 < r := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hr
  exact zpow_pos zero_lt_two _

/-- The multiplier lies in one of the listed half-open dyadic ranges
as soon as each segment is covered, in any orientation. The list is
independent of the motion and all the witnessing anchors. -/
theorem exists_scale (hZ : Function.Injective Z)
    (hp : Z p.2 = u * Z p.1 + w) (hq : Z q.2 = u * Z q.1 + w)
    (hs : InLevels Z H p.1 q.1) (ht : InLevels Z H p.2 q.2) :
    ∃ r ∈ scales H, r ≤ ‖u‖ ∧ ‖u‖ < 2*r := by
  obtain ⟨hd,r,hi,hr⟩ := hs.radius hZ
  obtain ⟨he,s,hj,hv⟩ := ht.radius hZ
  obtain ⟨hu,hk⟩ := radius_diff hd he (length_ratio hp hq) hr hv
  refine ⟨(2 : ℝ) ^ index ‖u‖,?_,index_bounds hu⟩
  refine mem_image.mpr ⟨((index r,index s),index s - index r - index ‖u‖),
    mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hk⟩,?_⟩
  dsimp only
  rw [sub_sub_cancel]

end AnchorScale
