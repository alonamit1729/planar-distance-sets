module

public import Erdos89.LightPairs

@[expose] public section

/-!
# A short list of scales for affine coordinates
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

def thin (P : Finset ℂ) (z : ℂ → ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  P.offDiag.filter fun p => Light P f δ p.1 ∧ |bin (length z p) - f p.1| ≤ 9

def short (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) :=
  P.offDiag.filter fun p => length z p < r p.1

def lightCost (n : ℕ) (C H δ : ℝ) :=
  64*C*n^3*Real.log H + 41*(32*δ*C*n^3*L n)

theorem Coordinate.thin_bound (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (f : ℂ → ℤ) :
    ((thin P a.val f δ).card:ℝ) ≤
      √((distinctDistances P:ℝ) * lightCost P.card C H δ) := by
  let A := thin P a.val f δ
  have ha : A ⊆ P.offDiag := filter_subset _ _
  apply Real.le_sqrt_of_sq_le
  apply (poor_via_CS ha).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs := comparisons_mono ha lengthOf
  apply mark_bound hC hc hH hd hd' hs
    (fun x hx => (mem_filter.mp (mem_comparisons.mp hx).1).2.1) (fun g => bin ‖a.slope g‖)
  intro x hx
  obtain ⟨hx',hy,_⟩ := mem_comparisons.mp hx
  have h₁ := abs_le.mp (mem_filter.mp hx').2.2
  have h₂ := abs_le.mp (mem_filter.mp hy).2.2
  have h₃ := bin_mul (a.nonzero (hs hx)) (a.positive (ha hx'))
  rw [← a.dist (hs hx),abs_le] at h₃
  change |f x.2.1 - f x.1.1 - bin ‖a.slope (ofPair x)‖| ≤ 20
  rw [abs_le]
  omega

variable {r : ℂ → ℝ}

theorem Radii.short_card (h : Radii P z ρ r) :
    ((short P z r).card:ℝ) ≤ ρ * P.card^2 := by
  have hh : ∀ x ∈ short P z r, x.1 ∈ P :=
    fun _ hx => (mem_offDiag.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  have hb (x) (hx : x ∈ P) :
      (((short P z r).filter fun p => p.1 = x).card:ℝ) ≤ ρ*P.card := by
    apply le_trans _ (h.small x hx)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro a ha
      obtain ⟨ha',rfl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_offDiag.mp (mem_filter.mp ha').1).2.1,(mem_filter.mp ha').2⟩
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  apply (sum_le_sum hb).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

def exception (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) (δ : ℝ) :=
  let D := short P z r ∪ thin P z (bin ∘ r) δ
  D ∪ D.image Prod.swap

theorem Coordinate.ex_card (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (h : Radii P a.val ρ r) :
    ((exception P a.val r δ).card:ℝ) ≤
      2*(ρ * P.card^2 + √((distinctDistances P:ℝ)*lightCost P.card C H δ)) := by
  let D := short P a.val r ∪ thin P a.val (bin ∘ r) δ
  have hh := (card_union_le D (D.image Prod.swap)).trans
    (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (card_union_le _ _)))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at ht
  apply ht.trans
  rw [two_mul]
  exact add_le_add (add_le_add h.short_card (a.thin_bound hC hc hH hd hd' _))
    (add_le_add h.short_card (a.thin_bound hC hc hH hd hd' _))

theorem classified {a : Coordinate P} {p : Segment}
    (h : p ∈ P.offDiag) (hs : p ∉ short P a.val r ∪ thin P a.val (bin ∘ r) δ)
    (hb : length a.val p ≤ 8*r p.1) :
    ∃ i ∈ heavy P (bin ∘ r) δ, |bin (length a.val p) - i| ≤ 9 := by
  have he : 0 < length a.val p := a.positive h
  have hl : r p.1 ≤ length a.val p :=
    le_of_not_gt (fun ht => hs (mem_union_left _ (mem_filter.mpr ⟨h,ht⟩)))
  have hh := bin_near he (by linarith : 0 < r p.1) hb (by linarith)
  refine ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_offDiag.mp h).1,?_⟩,hh⟩
  exact lt_of_not_ge fun hv => hs (mem_union_right _ (mem_filter.mpr ⟨h,hv,hh⟩))


def scaleList (A : Finset ℂ) (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) (δ : ℝ) :=
  (heavy P (bin ∘ r) δ ∪ (A ×ˢ A).image (bin ∘ length z)) + Icc (-9) 9

theorem in_scaleList {a : Coordinate P} {A : Finset ℂ}
    (hA : ∀ y ∈ P, ∃ x ∈ A, dist (a.val x) (a.val y) ≤ 2*r y)
    {p : Segment} (hp : p ∈ P.offDiag \ exception P a.val r δ) :
    bin (length a.val p) ∈ scaleList A P a.val r δ := by
  obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
  have hi : ∃ i ∈ heavy P (bin ∘ r) δ ∪ (A ×ˢ A).image (bin ∘ length a.val),
      |bin (length a.val p)-i| ≤ 9 := by
    by_cases h : length a.val p ≤ 8*r p.1
    · obtain ⟨i,hi,he⟩ := classified hp (fun hh => hu (mem_union_left _ hh)) h
      exact ⟨i,mem_union_left _ hi,he⟩
    by_cases h' : length a.val p ≤ 8*r p.2
    · have hm : p.swap ∈ P.offDiag := by
        obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hp
        exact mem_offDiag.mpr ⟨hy,hx,he.symm⟩
      have hs : length a.val p.swap = length a.val p := dist_comm _ _
      obtain ⟨i,hi,he⟩ := classified (a:=a) hm
        (fun hh => hu (mem_union_right _ (mem_image.mpr ⟨p.swap,hh,Prod.swap_swap p⟩)))
        (hs.symm ▸ h' : length a.val p.swap ≤ 8*r p.swap.1)
      exact ⟨i,mem_union_left _ hi,hs ▸ he⟩
    obtain ⟨x,hx,hx'⟩ := hA p.1 (mem_offDiag.mp hp).1
    obtain ⟨y,hy,hy'⟩ := hA p.2 (mem_offDiag.mp hp).2.1
    refine ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ A ×ˢ A)),?_⟩
    have h₁ := dist_triangle4_right (a.val p.1) (a.val p.2) (a.val x) (a.val y)
    have h₂ := dist_triangle4_right (a.val x) (a.val y) (a.val p.1) (a.val p.2)
    rw [dist_comm (a.val p.1) (a.val x),dist_comm (a.val p.2) (a.val y)] at h₁
    have he := a.positive hp
    unfold length at h h' he
    apply bin_near he (y:=dist (a.val x) (a.val y)) <;> linarith
  obtain ⟨i,hi,he⟩ := hi
  exact mem_add.mpr ⟨i,hi,_,mem_Icc.mpr (abs_le.mp he),add_sub_cancel ..⟩

structure Listed (P : Finset ℂ) (z : ℂ → ℂ) (B N : ℝ) : Prop where
  witness : ∃ (E : Finset Segment) (J : Finset ℤ), (E.card:ℝ) ≤ N ∧
    (J.card:ℝ) ≤ B ∧ ∀ p ∈ P.offDiag \ E, bin (length z p) ∈ J

theorem Coordinate.listed (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hp : 0 < P.card) (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 < δ)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    Listed P a.val ((1/δ^4 + (1/ρ)^2)*19)
      (2*(ρ * P.card^2 + √((distinctDistances P:ℝ)*lightCost P.card C H δ))) := by
  obtain ⟨r,h⟩ := get_radii a.val hp hr hr'
  obtain ⟨A,_,ha,hA⟩ := h.net hp
  refine ⟨_,_,a.ex_card hC hc hH hd hd'.le h,?_,fun _ => in_scaleList (a:=a) hA⟩
  unfold scaleList
  apply (Nat.cast_le.mpr card_add_le).trans
  rw [show (Icc (-9:ℤ) 9).card = 19 by decide,Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply (Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))).trans
  rw [card_product,Nat.cast_add,Nat.cast_mul,← sq]
  exact add_le_add ((le_div_iff₀ (by positivity)).mpr (heavy_card hp _ _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_div_iff₀ hr).mpr ha) _)

end Erdos89.Scale
