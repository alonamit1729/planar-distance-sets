module

public import Erdos89.TwoRoutes

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {f : Segment → ι} {I : Finset ι}

theorem bins_pop (hi : I ⊆ D.image f) (g : Motion) :
    ∑ i ∈ I, pop (bin D f i) g ≤ pop D g := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => pop_nonneg _ g)) ?_
  unfold pop
  rw [card_eq_sum_card_fiberwise (s:=matchesOf D g) (t:=D.image f)
    (f:=f) (fun _ h => mem_image_of_mem f (mem_filter.mp h).1),Nat.cast_sum]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card
    (fun _ h => by simpa [matchesOf,bin,and_assoc,and_left_comm,and_comm] using h))

theorem square_cell (r : Regular P C H) (hb : 1 ≤ B * H)
    (he : √(E.card) ≤ B*P.card) (g : Motion) :
    pop E g^2 ≤ 3*B*P.card * paid P H E g + H*pop E g := by
  have hp : 0 < H := by linarith [r.size]
  have hn := pop_nonneg E g
  have hh : (P.card:ℝ)/H ≤ B*P.card := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold paid
  split
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h : weight P H E ≤ 3*B*P.card := by unfold weight; linarith
    nth_rw 1 [← mul_div_cancel₀ (pop E g^2) (weight_pos r.nonempty hp E).ne']
    exact mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg _) (weight_pos r.nonempty hp E).le)
  · rw [mul_zero,zero_add,sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hn

def cells_sq (D : Finset Segment) (f : Segment → ι) (I : Finset ι) (g : Motion) :=
  ∑ i ∈ I, pop (bin D f i) g ^2

theorem cells_sq_nn (D : Finset Segment) (f : Segment → ι) (I : Finset ι) (g : Motion) :
    0 ≤ cells_sq D f I g := sum_nonneg fun _ _ => sq_nonneg _

theorem square_bins (r : Regular P C H) (hb : 1 ≤ B * H)
    (hd : D ⊆ P ×ˢ P) (hi : I ⊆ D.image f)
    (he : ∀ i ∈ I, √(freq D f i) ≤ B*P.card) (hg : Middle P H g) :
    cells_sq D f I g ≤ 3*B*(P.card * (∑ i ∈ D.image f, paid P H (bin D f i) g) + mass P g^2) := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ B*H) hp
  have hm : H ≤ B * mass P g := by
    linarith only [mul_le_mul_of_nonneg_right hb hp.le, mul_le_mul_of_nonneg_left hg.2.1 hB]
  have hl := (bins_pop hi g).trans ((pop_mono hd g).trans_eq (pop_full ..))
  unfold cells_sq
  refine le_trans (sum_le_sum fun i h => square_cell (E:=bin D f i) r hb (he _ h) g) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_add,← mul_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hi
      (fun _ _ _ => paid_nn r.nonempty hp _ _)) (by positivity)
  · have ht := (mul_le_mul_of_nonneg_left hl hp.le).trans
      (mul_le_mul_of_nonneg_right hm (by unfold mass; positivity))
    linarith only [ht, mul_nonneg hB (sq_nonneg (mass P g))]

theorem square_total (r : Regular P C H) (hb : 1 ≤ B * H)
    (hd : D ⊆ P ×ˢ P) (I : Motion → Finset ι)
    (hG : ∀ g ∈ G, Middle P H g) (hi : ∀ g ∈ G, I g ⊆ D.image f)
    (he : ∀ g ∈ G, ∀ i ∈ I g, √(freq D f i) ≤ B*P.card) :
    ∑ g ∈ G, cells_sq D f (I g) g ≤ 96*B*scale P C := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ B*H) hp
  have hs := r.sparse.second r.pos (fun _ h => (hG _ h).1)
    (fun _ h => (r.size.trans (middle_num r.size (hG _ h)).1).trans (hG _ h).2.1)
  have ht := pay_total r.sparse r.pos r.nonempty r.size hG hd f
  refine (sum_le_sum fun g h => square_bins r hb hd (hi _ h) (he _ h) (hG _ h)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg P.card)) hs) (by positivity : 0 ≤ 3*B)).trans_eq (by unfold scale; ring)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

def groupAt (A : Finset Comparison) (g : Motion) := A.filter fun z => ofPair z = g

def patterns (A : Finset Comparison) (g : Motion) (f : Segment → ι) (k : Segment → κ) :=
  (groupAt A g).image fun z => (f (left z),k (right z))

variable {f : Segment → ι} {k : Segment → κ}

theorem pattern_cost (a : A ⊆ Motion.all P)
    (hl : ∀ z ∈ A, left z ∈ D) (hr : ∀ z ∈ A, right z ∈ E) (g : Motion) :
    ((groupAt A g).card:ℝ)^2 ≤ (patterns A g f k).card *
    (cells_sq D f (marked A f g) g *
      cells_sq E k ((groupAt A g).image fun z => k (right z)) g) := by
  let I := marked A f g
  let J := (groupAt A g).image fun z => k (right z)
  let F := fun z => (f (left z),k (right z))
  let M := patterns A g f k
  have h₀ : M ⊆ I ×ˢ J := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_image_of_mem (fun z => f (left z)) hz,mem_image_of_mem _ hz⟩
  have h₁ : ((groupAt A g).card:ℝ) ≤
      ∑ i ∈ M, pop (bin D f i.1) g * pop (bin E k i.2) g := by
    rw [card_eq_sum_card_fiberwise (s:=groupAt A g) (t:=M) (f:=F)
      (fun _ h => mem_image_of_mem F h),Nat.cast_sum]
    apply sum_le_sum
    intro i hi
    unfold pop
    rw [← Nat.cast_mul,← card_product]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (left z,right z))
    · intro z hz
      obtain ⟨hz₀,hz₁⟩ := mem_filter.mp hz
      obtain ⟨hz₂,rfl⟩ := mem_filter.mp hz₀
      subst i
      exact mem_product.mpr
        ⟨mem_matchesOf.mpr ⟨mem_filter.mpr ⟨hl _ hz₂,rfl⟩,(mem_matchesOf.mp (left_mem (a hz₂))).2⟩,
         mem_matchesOf.mpr ⟨mem_filter.mpr ⟨hr _ hz₂,rfl⟩,(mem_matchesOf.mp (right_mem (a hz₂))).2⟩⟩
    · intro z _ w _ he
      simp only [left,right,Prod.mk.injEq] at he
      exact Prod.ext (Prod.ext he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)
  have h₂ := sum_sq_le_sum_mul_sum_of_sq_le_mul M
    (r:=fun i => pop (bin D f i.1) g * pop (bin E k i.2) g)
    (f:=fun _ => (1:ℝ)) (g:=fun i => pop (bin D f i.1) g^2 * pop (bin E k i.2) g^2)
    (fun _ _ => zero_le_one) (fun _ _ => by positivity) (fun _ _ => by rw [one_mul,mul_pow])
  rw [sum_const,nsmul_eq_mul,mul_one] at h₂
  refine ((pow_le_pow_left₀ (by positivity) h₁ 2).trans h₂).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold cells_sq
  rw [sum_mul_sum,← sum_product']
  exact sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ => by positivity)

theorem patterns_cost (r : Regular P C H) (a : Good P H A)
    (hb : 1 ≤ B * H) (hd : 0 ≤ δ)
    (hs : D ⊆ P ×ˢ P) (ht : E ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (hr : ∀ z ∈ A, right z ∈ E)
    (he : ∀ z ∈ A, √(freq D f (f (left z))) ≤ B*P.card)
    (he' : ∀ z ∈ A, √(freq E k (k (right z))) ≤ B*P.card)
    (hm : ∀ g ∈ A.image ofPair, ((patterns A g f k).card:ℝ) * B^2 ≤ δ^2) :
    (A.card:ℝ) ≤ 96*δ*scale P C := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 < B := pos_of_mul_pos_left (by linarith : 0 < B*H) hp.le
  let G := A.image ofPair
  let I := marked A f
  let J := fun g => (groupAt A g).image fun z => k (right z)
  let X := fun g => cells_sq D f (I g) g
  let Y := fun g => cells_sq E k (J g) g
  have h₀ : ∑ g ∈ G, X g ≤ 96*B*scale P C := by
    apply square_total r hb hs I a.mid_image
    · intro g _ i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      exact mem_image_of_mem _ (hl z hz)
    · intro g _ i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      exact he z hz
  have h₁ : ∑ g ∈ G, Y g ≤ 96*B*scale P C := by
    apply square_total r hb ht J a.mid_image
    · intro g _ i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem _ (hr z (mem_filter.mp hz).1)
    · intro g _ i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact he' z (mem_filter.mp hz).1
  have hn := scale_nn P r.pos
  have h₂ : (A.card:ℝ)^2 ≤ (∑ g ∈ G, δ^2/B^2 * X g) * ∑ g ∈ G, Y g := by
    rw [card_eq_sum_card_fiberwise (s:=A) (f:=ofPair) (t:=G)
      (fun _ h => mem_image_of_mem _ h),Nat.cast_sum]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun _ _ => mul_nonneg (by positivity) (cells_sq_nn ..)) (fun _ _ => cells_sq_nn ..)
    intro g hg
    rw [mul_assoc]
    exact (pattern_cost (f:=f) (k:=k) a.all hl hr g).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < B^2)).mpr (hm _ hg))
      (mul_nonneg (cells_sq_nn ..) (cells_sq_nn ..)))
  rw [← mul_sum] at h₂
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply h₂.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by positivity)) h₁
    (sum_nonneg fun _ _ => cells_sq_nn ..) (by positivity)).trans_eq (by field_simp)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

theorem retain {β : Type*} {F : Finset β} {d : ℝ} (p : β → Prop)
    (h : ∀ B ⊆ F, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p z) ∧ (F.card:ℝ) ≤ B.card + d := by
  refine ⟨F.filter p,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  have hs := h (F.filter fun z => ¬p z) (filter_subset ..) fun _ hz => (mem_filter.mp hz).2
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_filter_add_card_filter_not (s:=F) p)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add le_rfl hs)

theorem retain_image {β γ : Type*} [DecidableEq γ] {F : Finset β} {d : ℝ}
    {φ : β → γ} (hi : Function.Injective φ) (p : γ → Prop)
    (h : ∀ B ⊆ F.image φ, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p (φ z)) ∧ (F.card:ℝ) ≤ B.card + d := by
  apply retain
  intro B hb hp
  rw [← card_image_of_injective B hi]
  apply h _ (image_mono _ hb)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact hp _ hy

theorem Good.back (h : Good P H A) : Good P H (A.image backwards) := by
  constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  · exact backwards_mem (h.all ht)
  · rw [backwards_motion (h.all ht)]
    exact h.mid _ ht

theorem Good.sides (h : Good P H A) : Sides P P P A :=
  ⟨Subset.rfl,Subset.rfl,fun _ hz => mem_product.mp (mem_matchesOf.mp (left_mem (h.all hz))).1⟩

def comparable (Z a b : ℝ) := a ≤ Z^4*b ∧ b ≤ Z^4*a

theorem skew_of_not_comparable {x y : ℝ} (h : ¬comparable Z x y) (hz : 0 < Z) :
    skew Z⁻¹ x y := by
  unfold skew
  rw [inv_pow]
  by_cases h₀ : x ≤ Z^4 * y
  · exact Or.inl ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge fun h₁ => h ⟨h₀,h₁⟩))
  · exact Or.inr ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge h₀))

theorem allowance {x y m : ℝ} (r : Regular P C H) (hz : 0 < Z)
    (he : 2*P.card*Z^2 ≤ H*m) (hm : m ≤ x+y) :
    2*(P.card/H) ≤ (Z⁻¹)^2 * (x+y) := by
  have hp : 0 < H := by linarith [r.size]
  rw [inv_pow,le_inv_mul_iff₀ (by positivity),← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [he,mul_le_mul_of_nonneg_left hm hp.le]

theorem Zsmall (hz : 2 ≤ Z) : 2*Z⁻¹ ≤ 1 := by
  have : 0 < Z := by linarith
  rwa [← div_eq_mul_inv,div_le_iff₀ this,one_mul]

variable {X : ℂ → ι} {Y : ℂ → κ}

def fit (U V : Finset ℂ) (X : ℂ → ι) (Y : ℂ → κ) (Z : ℝ) (z : Comparison) :=
  comparable Z (freq U X (X z.1.1)) (freq V Y (Y z.2.1))

theorem fit_exceptions (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y) (hz : 2 ≤ Z)
    (hm : ∀ z ∈ A, 2*P.card*Z^2 ≤ H * freq U X (X z.1.1))
    (he : ∀ z ∈ A, ¬fit U V X Y Z z) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hp : 0 < Z := by linarith
  exact skew_cost r a s b (by positivity) (Zsmall hz)
    (fun _ h => skew_of_not_comparable (he _ h) hp)
    (fun _ h => allowance r hp (hm _ h) (le_add_of_nonneg_right (freq_nonneg ..)))

theorem trim_fit (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y) (hz : 2 ≤ Z)
    (hm : ∀ z ∈ A, 2*P.card*Z^2 ≤ H * freq U X (X z.1.1)) :
    ∃ D ⊆ A, (∀ z ∈ D, fit U V X Y Z z) ∧ (A.card:ℝ) ≤ D.card + 64*Z⁻¹*scale P C :=
  retain _ fun _ h => fit_exceptions r (a.mono h) (s.mono h) (b.mono h) hz (fun _ t => hm _ (h t))

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

structure Range (P : Finset ℂ) (H R Z : ℝ) : Prop where
  base : 2 ≤ Z
  pos : 0 < R
  size : 2*R*Z^3 ≤ H
  card : 0 < P.card

def balanced (R Z n a : ℝ) : Prop := n ≤ a*(R*Z) ∧ R*a ≤ n*Z

variable {X : ℂ → ι} {Y : ℂ → κ}

theorem Range.zpos (h : Range P H R Z) : 0 < Z := by linarith [h.base]

theorem Range.alloc (h : Range P H R Z) {x : ℝ} (hx : balanced R Z P.card x) :
    2*P.card*Z^2 ≤ H * x := by
  have hr := h.pos
  have hz := h.zpos
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hx.1) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hx.1 (sq_nonneg Z),
    mul_le_mul_of_nonneg_right h.size hx']

theorem Range.transfer (h : Range P H R Z) {x y : ℝ} (hx : balanced R Z P.card x)
    (he : comparable Z x y) : balanced R (Z^5) P.card y := by
  have hr := h.pos
  have hz := h.zpos
  constructor
  · linarith only [hx.1,mul_le_mul_of_nonneg_right he.1 (by positivity : 0 ≤ R*Z)]
  · linarith only [mul_le_mul_of_nonneg_left he.2 hr.le,
      mul_le_mul_of_nonneg_right hx.2 (by positivity : 0 ≤ Z^4)]

theorem Range.cell_small (h : Range P H R Z) (h₀ : balanced R Z P.card (freq U X (X z.1.1)))
    (he : fit U V X Y Z z) :
    √(freq (U ×ˢ V) (table X Y) (table X Y (left z))) ≤ Z^5/R * P.card := by
  have hz := h.zpos
  have hr := h.pos
  have h₁ := h.transfer h₀ he
  have hx : ∀ {a}, R*a ≤ (P.card:ℝ)*Z^5 → a ≤ Z^5/R * P.card := by
    intro a ha
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith
  apply le_trans (Real.sqrt_le_sqrt (joint_le _))
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [sq]
  exact mul_le_mul (hx (h₀.2.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith [h.base] : 1 ≤ Z) (by decide)) (Nat.cast_nonneg _)))) (hx h₁.2)
    (freq_nonneg ..) (by positivity)

theorem Range.bins (h : Range P H R Z) : 1 ≤ Z^5/R * H := by
  have hr := h.pos
  have hz := h.zpos
  have h₂ : R ≤ H := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [h.base] : 1 ≤ Z) (n:=3)) hr.le,
      h.size]
  rw [div_mul_eq_mul_div,one_le_div hr]
  exact h₂.trans (le_mul_of_one_le_left (hr.le.trans h₂)
    (one_le_pow₀ (by linarith [h.base] : 1 ≤ Z)))

theorem Range.thin (h : Range P H R Z)
    (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ g ∈ A.image ofPair, ((marked A (table X Y) g).card:ℝ) * Z^5 ≤ R) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hr := h.pos
  have hz := h.zpos
  have hp := h.base
  rw [show 64*Z⁻¹ = 32*(2*Z⁻¹) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) (Zsmall hp)
  intro g hg
  obtain ⟨i,j⟩ := b.table_inj g
  have ht := he g hg
  apply weight_sum P r.size
  · refine few_rows (B:=P.card*Z/R) s.src s.tgt i j ?_ ?_ (sq_nonneg Z⁻¹)
    · rw [← pow_mul,inv_pow,← mul_div_assoc,le_inv_mul_iff₀ (by positivity),← mul_div_assoc,
        div_le_iff₀ hr]
      norm_num
      linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card)]
    · intro l hl
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hl
      apply (le_div_iff₀ hr).mpr
      rw [mul_comm]
      exact (hm _ hz).2
  · rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith : 1 ≤ Z) (show (2:ℕ) ≤ 5 by decide))
      (Nat.cast_nonneg (α:=ℝ) (marked A (table X Y) g).card)
    linarith [h.size, mul_le_mul_of_nonneg_left (one_le_pow₀
      (by linarith : 1 ≤ Z) (n:=3)) hr.le]

theorem Range.dense (h : Range P H R Z)
    (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1))) :
    ∃ D ⊆ A, (∀ z ∈ D, R ≤ ((marked A (table X Y) (ofPair z)).card:ℝ) * Z^5) ∧
      (A.card:ℝ) ≤ D.card + 64*Z⁻¹*scale P C := by
  apply retain
  intro B hb he
  apply h.thin r (a.mono hb) (s.mono hb) (b.mono hb) (fun _ hx => hm _ (hb hx))
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  have := h.zpos
  apply le_trans _ (le_of_not_ge (he z hz))
  gcongr
  exact image_mono _ (filter_subset_filter _ hb)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

theorem supported_card {β : Type*} {F : Finset β} {f : β → ι} {J : Finset ι} {N : ℝ}
    (hn : 0 < N) (hF : (F.card:ℝ) ≤ N) (hr : 0 ≤ R)
    (he : ∀ i ∈ J, N ≤ freq F f i * R) :
    (J.card:ℝ) ≤ R := by
  apply le_of_mul_le_mul_right _ hn
  have h := (freq_sum_le (U:=F) (f:=f) J (u:=id) (by exact Set.injOn_id _)).trans hF
  have hs := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right h hr).trans_eq (mul_comm _ _))

theorem priced_image {β γ : Type*} {F : Finset β} {i : β → ι} {keys : β → Finset γ}
    {J : Finset γ} (h : ∀ x ∈ F, keys x ⊆ J) (h₁ : ∀ x ∈ F, B ≤ ((keys x).card:ℝ))
    (h₂ : ∀ x ∈ F, ∀ y ∈ F, ∀ k ∈ keys x, k ∈ keys y → i x = i y) :
    ((F.image i).card:ℝ) * B ≤ J.card := by
  rw [← mul_one (J.card:ℝ)]
  let p := fun x k => k ∈ keys x
  apply Spatial.pay_count F J i p
  · intro x hx
    refine (h₁ _ hx).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro k hk
    exact (@mem_filter _ (p x) (fun a => Classical.propDecidable _) J k).mpr ⟨h _ hx hk,hk⟩
  · intro k _ T ht hin ho
    exact_mod_cast card_le_one.mpr (fun x hx y hy => hin hx hy
      (h₂ x (ht hx) y (ht hy) k (ho _ hx) (ho _ hy)))

variable {X : ℂ → ι} {Y : ℂ → κ}

def available (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) :=
  A.image (fun z => table X Y (left z))

theorem marked.available (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) (g : Motion) :
    marked A (table X Y) g ⊆ Local.available A X Y := image_mono _ (filter_subset ..)

theorem Range.support (h : Range P H R Z) (s : Sides P U V A)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ A, fit U V X Y Z z) :
    ((available A X Y).card:ℝ) ≤ (R*Z)*(R*Z^5) := by
  let I := A.image (fun z => X z.1.1)
  let J := A.image (fun z => Y z.2.1)
  have hr := h.pos
  have hz := h.zpos
  have hI : (I.card:ℝ) ≤ R*Z := by
    apply supported_card (f:=X) (Nat.cast_pos.mpr h.card)
      (Nat.cast_le.mpr (card_le_card s.src)) (by positivity)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hm _ hz).1
  have hJ : (J.card:ℝ) ≤ R*Z^5 := by
    apply supported_card (f:=Y) (Nat.cast_pos.mpr h.card)
      (Nat.cast_le.mpr (card_le_card s.tgt)) (by positivity)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (h.transfer (hm _ hz) (he _ hz)).1
  have hv : available A X Y ⊆ (I ×ˢ J) ×ˢ {()} := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,
      mem_singleton_self _⟩
  apply (Nat.cast_le.mpr (card_le_card hv)).trans
  rw [card_product,card_product,card_singleton,mul_one,Nat.cast_mul]
  gcongr

def assigns (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ)
    (t : Comparison → α) : Prop :=
  ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
    ∀ a ∈ A, ofPair (opposite a) = ofPair (opposite z) →
    ∀ b ∈ A, ofPair (opposite b) = ofPair (opposite w) →
    X a.1.1 = X b.1.1 → Y a.2.2 = Y b.2.2 → t z = t w

theorem Range.keys (h : Range P H R Z)
    {F D : Finset Comparison} {t : Comparison → α}
    (s : Sides P U V D) (d : D ⊆ A.image opposite)
    (hm : ∀ z ∈ D, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ D, fit U V X Y Z z)
    (ht : assigns A X Y t) (hf : F ⊆ A)
    (hg : ∀ z ∈ F, ∀ w ∈ F, ofPair z = ofPair w)
    (hh : ∀ z ∈ F, R ≤ ((marked D (table X Y) (ofPair (opposite z))).card:ℝ) * Z^5) :
    ((F.image t).card:ℝ) ≤ R*Z^11 := by
  have hr := h.pos
  have hz := h.zpos
  have hp : ((F.image t).card:ℝ) * (R/Z^5) ≤ (R*Z)*(R*Z^5) := by
    apply le_trans _ (h.support s hm he)
    apply priced_image (keys:=fun z => marked D (table X Y) (ofPair (opposite z)))
      (fun _ _ => marked.available ..) (fun _ hx => (div_le_iff₀ (by positivity)).mpr (hh _ hx))
    intro z h₀ w h₁ i hi hj
    obtain ⟨a,ha,h₂,rfl⟩ := marked_iff.mp hi
    obtain ⟨b,hb,h₃,h₄⟩ := marked_iff.mp hj
    obtain ⟨a',ha',rfl⟩ := mem_image.mp (d ha)
    obtain ⟨b',hb',rfl⟩ := mem_image.mp (d hb)
    exact ht _ (hf h₀) _ (hf h₁) (hg _ h₀ _ h₁) _ ha' h₂ _ hb' h₃
      (congrArg (fun i => i.1.1) h₄.symm) (congrArg (fun i => i.1.2) h₄.symm)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hp
  exact le_of_mul_le_mul_right (by linarith only [hp]) hr

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ}

structure Both (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  direct : Good P H A
  other : Good P H (A.image opposite)

theorem Both.mono (b : Both P H A) {F} (hf : F ⊆ A) : Both P H F :=
  ⟨b.direct.mono hf,b.other.mono (image_mono _ hf)⟩

theorem Both.flip (b : Both P H A) : Good P H (A.image Cells.flip) := by
  rw [show A.image Cells.flip = (A.image opposite).image backwards by rw [image_image]; rfl]
  exact b.other.back

structure Link (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) : Prop where
  direct : aligned A X Y
  back : aligned (A.image backwards) X Y
  other : aligned (A.image opposite) X Y
  flip : aligned (A.image Cells.flip) X Y

theorem Link.mono (b : Link A X Y) {F} (hf : F ⊆ A) : Link F X Y :=
  ⟨b.direct.mono hf,b.back.mono (image_mono _ hf),b.other.mono (image_mono _ hf),
    b.flip.mono (image_mono _ hf)⟩

theorem Link.inj (b : Link A X Y) (ha : A ⊆ Motion.all P)
    {F : Finset Comparison} (hf : F ⊆ A)
    (hg : ∀ z ∈ F, ∀ w ∈ F, ofPair z = ofPair w) :
    (F.image (fun z => (table X Y (left z), table X Y (right z)))).card ≤
      (F.image (fun z => (X z.1.1,X z.1.2))).card := by
  apply card_le_card_of_injOn (fun i => (i.1.1.1,i.2.1.1))
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ hz
  · intro i hi j hj he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    change (X z.1.1,X z.1.2) = (X w.1.1,X w.1.2) at he
    obtain ⟨ex,ey⟩ := Prod.mk.inj he
    have h₀ := (b.direct _ (hf hz) _ (hf hw) (hg _ hz _ hw)).mp ex
    have h₁ := (b.back _ (mem_image_of_mem _ (hf hz)) _ (mem_image_of_mem _ (hf hw))
      (by rw [backwards_motion (ha (hf hz)),backwards_motion (ha (hf hw)),hg _ hz _ hw])).mp
      ey
    exact Prod.ext (Prod.ext (Prod.ext ex h₀) rfl)
      (Prod.ext (Prod.ext ey h₁) rfl)

def rare (A : Finset Comparison) (X : ℂ → ι) (t : Comparison → α) (M : ℝ) :=
  ∀ F ⊆ A, (∀ x ∈ F, ∀ y ∈ F, t x = t y) →
    ((F.image (fun z => (X z.1.1,X z.1.2))).card:ℝ) ≤ M

theorem Range.patterns (h : Range P H R Z) (a : Good P H A)
    {F D : Finset Comparison} {t : Comparison → α} (b : Link A X Y)
    (s : Sides P U V D) (d : D ⊆ A.image opposite)
    (hm : ∀ z ∈ D, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ D, fit U V X Y Z z)
    (ht : assigns A X Y t) (hf : F ⊆ A)
    (hh : ∀ z ∈ F, R ≤ ((marked D (table X Y) (ofPair (opposite z))).card:ℝ) * Z^5)
    (hw : rare A X t (R/Z^23)) (g : Motion) :
    ((Local.patterns F g (table X Y) (table X Y)).card:ℝ) * (Z^5/R)^2 ≤ (Z⁻¹)^2 := by
  have hr := h.pos
  have hz := h.zpos
  let J := groupAt F g
  have hj : J ⊆ A := (filter_subset ..).trans hf
  have h₁ : ∀ z ∈ J, ∀ w ∈ J, ofPair z = ofPair w :=
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hi := h.keys s d hm he ht hj h₁ (fun _ hz => hh _ (mem_filter.mp hz).1)
  have hk := Spatial.image_by (fun z => (X z.1.1,X z.1.2)) hi (by positivity : 0 ≤ R/Z^23)
    (fun T hT => hw T (hT.trans hj))
  have hl := (Nat.cast_le.mpr (b.inj a.all hj h₁)).trans hk
  apply le_trans (mul_le_mul_of_nonneg_right hl (sq_nonneg (Z^5/R)))
  exact le_of_eq (by field_simp)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ}

theorem retain_sub {β γ : Type*} [DecidableEq γ] {F : Finset β} {J : Finset γ} {d : ℝ}
    {φ : β → γ} (hi : Function.Injective φ) (hj : J ⊆ F.image φ)
    (hb : ((F.image φ).card:ℝ) ≤ J.card + d) :
    ∃ T ⊆ F, (∀ z ∈ T, φ z ∈ J) ∧ (F.card:ℝ) ≤ T.card + d := by
  refine ⟨F.filter fun x => φ x ∈ J,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  rw [← card_image_of_injective F hi]
  apply hb.trans
  rw [← card_image_of_injective _ hi]
  gcongr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hj hy)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)

theorem Range.rare_cost (h : Range P H R Z) (r : Regular P C H)
    (a : Both P H A) (b : Link A X Y)
    (hl : ∀ z ∈ A, balanced R Z P.card (freq P X (X z.1.1)))
    (hr : ∀ z ∈ A, balanced R Z P.card (freq P X (X z.1.2)))
    {t : Comparison → α} (ht : assigns A X Y t) (hw : rare A X t (R/Z^23)) :
    (A.card:ℝ) ≤ 352*Z⁻¹*scale P C := by
  have hz := h.zpos
  obtain ⟨D,hd,he,h₀⟩ := trim_fit r a.other a.other.sides b.other h.base
    (fun z hz => by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact h.alloc (hl w hw))
  have hm : ∀ z ∈ D, balanced R Z P.card (freq P X (X z.1.1)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hd hz)
    exact hl w hw
  obtain ⟨J,hj,hh,h₁⟩ := h.dense r (a.other.mono hd) (a.other.sides.mono hd) (b.other.mono hd) hm
  obtain ⟨T,hT,ht',h₂⟩ := retain_sub opposite_injective (hj.trans hd) (h₀.trans ((add_le_add h₁ le_rfl).trans_eq (add_assoc ..)))
  obtain ⟨E,hE,h₃,h₄⟩ := trim_fit r (a.direct.mono hT) (a.direct.sides.mono hT)
    (b.direct.mono hT) h.base (fun _ hx => h.alloc (hl _ (hT hx)))
  have ha := a.direct.mono (hE.trans hT)
  obtain ⟨F,hF,h₅,h₆⟩ := retain_image (F:=E) backwards_injective (fit P P X Y Z)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      fit_exceptions r (ha.back.mono hs) (ha.back.sides.mono hs)
        (b.back.mono (hs.trans (image_mono _ (hE.trans hT)))) h.base (by
          intro z hz
          obtain ⟨w,hw,rfl⟩ := mem_image.mp (hs hz)
          exact h.alloc (hr _ (hT (hE hw))))
  have hf := hF.trans (hE.trans hT)
  have h₇ : (F.card:ℝ) ≤ 96*Z⁻¹*scale P C := by
    have h₈ := (ha.mono hF).sides
    apply patterns_cost (f:=table X Y) (k:=table X Y) r (ha.mono hF) h.bins (by positivity)
      h₈.sub h₈.sub h₈.left_mem (fun _ hx =>
        (mem_matchesOf.mp (right_mem (a.direct.all (hf hx)))).1)
    · exact fun _ hx => h.cell_small (hl _ (hf hx)) (h₃ _ (hF hx))
    · exact fun z hx => h.cell_small (z:=backwards z) (hr _ (hf hx)) (h₅ _ hx)
    · exact fun g _ => h.patterns a.direct b (a.other.sides.mono hd) hd hm he ht hf
        (fun _ hx => hh _ (ht' _ (hE (hF hx)))) hw g
  linarith only [h₂,h₄,h₆,h₇]

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable [AddCommGroup ι] {X Y : ℂ → ι}

structure Affine (A : Finset Comparison) (X Y : ℂ → ι) where
  linear : Motion → ι ≃+ ι
  shift : Motion → ι
  first : ∀ z ∈ A, Y z.2.1 = linear (ofPair z) (X z.1.1) + shift (ofPair z)
  last : ∀ z ∈ A, Y z.2.2 = linear (ofPair z) (X z.1.2) + shift (ofPair z)
  across : ∀ z ∈ A, Y z.2.2 = -linear (ofPair z) (X z.1.1) + shift (ofPair (opposite z))
  cross : ∀ z ∈ A, Y z.2.1 = -linear (ofPair z) (X z.1.2) + shift (ofPair (opposite z))
  same : ∀ z ∈ A, ∀ w ∈ A, ofPair (opposite z) = ofPair (opposite w) →
    linear (ofPair z) = linear (ofPair w)

theorem Affine.link (a : Affine A X Y) (h : A ⊆ Motion.all P) : Link A X Y := by
  constructor
  · intro z hz w hw he
    rw [a.first _ hz,a.first _ hw,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [backwards_motion (h hx),backwards_motion (h hy)] at he
    change X x.1.2 = X y.1.2 ↔ Y x.2.2 = Y y.2.2
    rw [a.last _ hx,a.last _ hy,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    change X x.1.1 = X y.1.1 ↔ Y x.2.2 = Y y.2.2
    rw [a.across _ hx,a.across _ hy,a.same _ hx _ hy he,he,add_left_inj,
      neg_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [Cells.flip,Cells.flip,backwards_motion (opposite_mem (h hx)),
      backwards_motion (opposite_mem (h hy))] at he
    change X x.1.2 = X y.1.2 ↔ Y x.2.1 = Y y.2.1
    rw [a.cross _ hx,a.cross _ hy,a.same _ hx _ hy he,he,add_left_inj,
      neg_inj,EmbeddingLike.apply_eq_iff_eq]

def sumLabel (X : ℂ → ι) (z : Comparison) := X z.1.1 + X z.1.2

theorem Affine.sum (a : Affine A X Y) (hz : z ∈ A) :
    a.linear (ofPair z) (sumLabel X z) =
      a.shift (ofPair (opposite z)) - a.shift (ofPair z) := by
  unfold sumLabel
  rw [map_add]
  have h := (a.first _ hz).symm.trans (a.cross _ hz)
  linear_combination (norm:=abel) h

theorem Affine.assigned (a : Affine A X Y) : assigns A X Y (sumLabel X) := by
  intro z hz w hw he u hu hu' v hv hv' hx hy
  rw [a.across _ hu,a.across _ hv,a.same _ hu _ hz hu',a.same _ hv _ hw hv',hu',hv',he,hx,
    add_right_inj] at hy
  apply (a.linear (ofPair z)).injective
  rw [a.sum hz,he,a.sum hw,hy]

def popular (D E : Finset ι) (M : ℝ) :=
  (D + E).filter fun t => M ≤ freq (D ×ˢ E) (fun p => p.1+p.2) t

theorem rare_of_avoids {D E : Finset ι} {M : ℝ}
    (hx : ∀ z ∈ A, X z.1.1 ∈ D) (hy : ∀ z ∈ A, X z.1.2 ∈ E)
    (ht : ∀ z ∈ A, sumLabel X z ∉ popular D E M) (hm : 0 ≤ M) :
    rare A X (sumLabel X) M := by
  intro F hf h
  rcases F.eq_empty_or_nonempty with hF|⟨z,hz⟩
  · simpa [hF]
  have hh : freq (D ×ˢ E) (fun p => p.1+p.2) (sumLabel X z) ≤ M :=
    le_of_not_ge fun he => ht _ (hf hz) (mem_filter.mpr ⟨add_mem_add (hx _ (hf hz))
      (hy _ (hf hz)),he⟩)
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hx _ (hf hw),hy _ (hf hw)⟩,h _ hw _ hz⟩

end Erdos89.Local

end
