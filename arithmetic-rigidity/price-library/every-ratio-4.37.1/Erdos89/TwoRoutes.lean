module

public import Erdos89.SpreadResult

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

/-- A motion can use several cells of a partition.  The relevant quantity
is the sum of their square-root sizes, with a small overhead per cell. -/
def weight (P : Finset ℂ) (H : ℝ) (E : Finset Segment) := √E.card + 2*(P.card/H)

def paid (P : Finset ℂ) (H : ℝ) (E : Finset Segment) (g : Motion) :=
  if H ≤ pop E g then pop E g ^ 2 / weight P H E else 0

theorem weight_pos (hn : 0 < P.card) (hH : 0 < H) (E : Finset Segment) :
    0 < weight P H E := by unfold weight; positivity

theorem paid_nn (hn : 0 < P.card) (hH : 0 < H) (E : Finset Segment) (g : Motion) :
    0 ≤ paid P H E g := by
  unfold paid
  have := weight_pos hn hH E
  split <;> positivity

theorem paid_sum (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P) :
    ∑ g ∈ G, paid P H E g ≤ 16*C*L P.card*E.card := by
  unfold paid
  rw [← sum_filter,← sum_div,div_le_iff₀ (weight_pos hn (by linarith : 0 < H) _)]
  apply le_trans (hC.middle_high hc hH
    (fun _ h => hg _ (mem_filter.mp h).1) he (fun _ h => (mem_filter.mp h).2))
  unfold weight
  exact le_of_eq (by ring)

def bin (D : Finset Segment) (f : Segment → ι) (i : ι) :=
  D.filter fun x => f x = i

theorem pay_total (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : D ⊆ P ×ˢ P) (f : Segment → ι) :
    ∑ g ∈ G, ∑ i ∈ D.image f, paid P H (bin D f i) g ≤ 16*C*L P.card*P.card^2 := by
  rw [sum_comm]
  refine (sum_le_sum fun i hi => paid_sum hC hc hn hH hg
    (show bin D f i ⊆ P ×ˢ P from (filter_subset ..).trans he)).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  have hl := log_scale_nonneg P.card
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold bin
  rw [← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem f hx)]
  exact (Nat.cast_le.mpr (card_le_card he)).trans_eq (by rw [card_product,Nat.cast_mul,sq])

theorem pay_motion (hn : 0 < P.card) (hH : 2 ≤ H) (hg : Middle P H g)
    (f : Segment → ι) {I : Finset ι} (hi : I ⊆ D.image f)
    (hw : ∑ i ∈ I, weight P H (bin D f i) ≤ δ*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (∑ i ∈ I, pop (bin D f i) g)^2 ≤
      2*δ*(mass P g^2 + P.card * ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
  have hp : 0 < H := by linarith
  let J := I.filter fun i => H ≤ pop (bin D f i) g
  let K := I.filter fun i => ¬H ≤ pop (bin D f i) g
  let w := fun i => weight P H (bin D f i)
  let y := fun i => paid P H (bin D f i) g
  have hw' (i) : 0 ≤ w i := (weight_pos hn hp _).le
  have hy' (i) : 0 ≤ y i := paid_nn hn hp _ _
  have hh : (∑ i ∈ J, pop (bin D f i) g)^2 ≤
      δ*P.card * ∑ i ∈ D.image f, y i := by
    have hd₀ : (∑ i ∈ J, w i) ≤ δ * P.card :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hw' _)).trans hw
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun _ _ => hw' _)
      (fun _ _ => hy' _) ?_) (mul_le_mul hd₀ (sum_le_sum_of_subset_of_nonneg
        ((filter_subset ..).trans hi) (fun _ _ _ => hy' _))
        (sum_nonneg (fun _ _ => hy' _)) (by positivity))
    intro i h
    unfold y paid w
    rw [if_pos (mem_filter.mp h).2,mul_div_cancel₀ _ (weight_pos hn hp _).ne']
  have hK : (K.card:ℝ)*H ≤ δ*mass P g := by
    have h₁ : ∑ _ ∈ K, (P.card:ℝ)/H ≤ δ*P.card := by
      refine le_trans (sum_le_sum (g:=w) ?_) ((sum_le_sum_of_subset_of_nonneg
        (show K ⊆ I from filter_subset ..) (fun _ _ _ => hw' _)).trans hw)
      intro i hi
      unfold w weight
      linarith [Real.sqrt_nonneg (↑(bin D f i).card),show (0:ℝ) ≤ P.card/H by positivity]
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hp] at h₁
    have h₂ : (K.card:ℝ) ≤ δ*H := le_of_mul_le_mul_right
      (by rwa [mul_right_comm δ] at h₁) (Nat.cast_pos.mpr hn)
    exact (mul_le_mul_of_nonneg_right h₂ hp.le).trans
      (by rw [mul_assoc,← sq]; exact mul_le_mul_of_nonneg_left hg.2.1 hd)
  have hs : (∑ i ∈ K, pop (bin D f i) g)^2 ≤ δ * mass P g^2 := by
    have h₃ : ∑ i ∈ K, pop (bin D f i) g ≤ δ*mass P g := by
      apply le_trans _ hK
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun _ h => le_of_not_ge (mem_filter.mp h).2
    apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => pop_nonneg ..) h₃ 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [← sum_filter_add_sum_filter_not I (fun i => H ≤ pop (bin D f i) g)]
  change ((∑ i ∈ J, pop (bin D f i) g) + ∑ i ∈ K, pop (bin D f i) g)^2 ≤
    2*δ*(mass P g^2+P.card * ∑ i ∈ D.image f, y i)
  linarith only [hh,hs,sq_nonneg ((∑ i ∈ J, pop (bin D f i) g) -
    ∑ i ∈ K, pop (bin D f i) g)]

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

def scale (P : Finset ℂ) (C : ℝ) := C * L P.card * P.card^3

theorem scale_nn (P : Finset ℂ) (hc : 0 ≤ C) : 0 ≤ scale P C := by
  have := log_scale_nonneg P.card
  unfold scale; positivity

def part (D : Finset Segment) (f : Segment → ι) (I : Finset ι) :=
  D.filter fun p => f p ∈ I

theorem part_cost (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : D ⊆ P ×ˢ P)
    (f : Segment → ι) (I : Motion → Finset ι) (hi : ∀ g ∈ G, I g ⊆ D.image f)
    (hw : ∀ g ∈ G, ∑ i ∈ I g, weight P H (bin D f i) ≤ δ*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ∑ g ∈ G, pop (part D f (I g)) g ^2 ≤ 64*δ*scale P C := by
  have hs := hC.second hc (fun _ h => (hg _ h).1)
    (fun _ h => (hH.trans (middle_num hH (hg _ h)).1).trans (hg _ h).2.1)
  have ht := pay_total hC hc hn hH hg he f
  calc
    _ ≤ ∑ g ∈ G, 2*δ*(mass P g^2 + P.card * ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
      refine sum_le_sum fun g h => ?_
      have eq : pop (part D f (I g)) g = ∑ i ∈ I g, pop (bin D f i) g := by
        unfold pop
        rw [card_eq_sum_card_fiberwise (s:=matchesOf (part D f (I g)) g)
          (t:=I g) (f:=f) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2),Nat.cast_sum]
        apply sum_congr rfl
        intro i hi
        congr 2
        ext p
        simp only [matchesOf,bin,part,mem_filter]
        grind
      rw [eq]
      exact pay_motion hn hH (hg _ h) f (hi _ h) (hw _ h) hd hd'
    _ = 2*δ*((∑ g ∈ G, mass P g^2) +
        P.card * ∑ g ∈ G, ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
    _ ≤ 2*δ*(16*C*P.card^3*L P.card+P.card*(16*C*L P.card*P.card^2)) := by gcongr
    _ = _ := by unfold scale; ring

def marked (A : Finset Comparison) (f : Segment → ι) (g : Motion) :=
  (A.filter fun z => ofPair z = g).image (fun z => f (left z))

theorem marked_cost (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (ha : A ⊆ all P) (hg : ∀ z ∈ A, Middle P H (ofPair z)) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (f : Segment → ι)
    (hw : ∀ g ∈ A.image ofPair, ∑ i ∈ marked A f g, weight P H (bin D f i) ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) : (A.card:ℝ) ≤ 32*δ*scale P C := by
  let G := A.image ofPair
  have hG (g) (h : g ∈ G) : Middle P H g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hg z hz
  have hi (g) (_ : g ∈ G) : marked A f g ⊆ D.image f := by
    intro i h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (hl z (mem_filter.mp hz).1)
  have h₀ := part_cost hC hc hn hH hG he f (marked A f) hi hw (sq_nonneg _) (by nlinarith)
  have hs := hC.second hc (fun _ h => (hG _ h).1)
    (fun _ h => (hH.trans (middle_num hH (hG _ h)).1).trans (hG _ h).2.1)
  have hm := motion_fibers (G:=G) ha (fun _ h => mem_image_of_mem _ h)
    (fun g => part D f (marked A f g)) (fun _ => P ×ˢ P)
    (fun z hz => mem_filter.mpr ⟨hl z hz,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩,rfl⟩⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (ha h))).1)
  simp_rw [pop_full] at hm
  have hs' := scale_nn P hc
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  apply (sum_mul_sq_le_sq_mul_sq G _ _).trans
  exact (mul_le_mul h₀ hs (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
    (by unfold scale; ring)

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

theorem freq_sum_le {X : Type*} {U : Finset X} {f : X → ι}
    (I : Finset α) {u : α → ι} (hi : Set.InjOn u I) :
    ∑ i ∈ I, freq U f (u i) ≤ U.card := by
  rw [← sum_image hi]
  unfold freq
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le ..)

theorem sqrt_sum_le {T : Finset α} {x y : α → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∑ i ∈ T, x i ≤ B) (ht : ∑ i ∈ T, y i ≤ R) :
    ∑ i ∈ T, √(x i*y i) ≤ √B*√R := by
  simp_rw [sqrt_mul (hx _)]
  exact (Real.sum_sqrt_mul_sqrt_le _ hx hy).trans (by gcongr)

theorem weight_sum (P : Finset ℂ) (hH : 2 ≤ H) {f : Segment → α} {I : Finset α}
    (h₀ : ∑ i ∈ I, √(freq D f i) ≤ δ^2*P.card)
    (h₁ : 2*(I.card:ℝ) ≤ δ^2*H) :
    ∑ i ∈ I, weight P H (bin D f i) ≤ (2*δ)^2*P.card := by
  have hp : 0 < H := by linarith
  have h₂ : (I.card:ℝ) * (2*(P.card/H)) ≤ δ^2 * P.card := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold weight
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  change (∑ i ∈ I, √(freq D f i)) + _ ≤ _
  linarith only [h₀,h₂,show 0 ≤ δ^2*P.card by positivity]

def aligned (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) :=
  ∀ z ∈ A, ∀ t ∈ A, ofPair z = ofPair t → (X z.1.1 = X t.1.1 ↔ Y z.2.1 = Y t.2.1)

variable {X : ℂ → ι} {Y : ℂ → κ}

theorem aligned.mono (h : aligned A X Y) {A' : Finset Comparison} (ha : A' ⊆ A) :
    aligned A' X Y := fun _ hx _ hy => h _ (ha hx) _ (ha hy)

def joint (X : ℂ → ι) (Y : ℂ → κ) (k : Segment → α) (p : Segment) :=
  ((X p.1,Y p.2),k p)

theorem marked_iff {f : Segment → α} {i : α} :
    i ∈ marked A f g ↔ ∃ z ∈ A, ofPair z = g ∧ f (left z) = i := by
  simp [marked, and_assoc]

theorem aligned.injections (h : aligned A X Y) (k : Segment → α)
    (hk : ∀ z ∈ A, ∀ t ∈ A, ofPair z = ofPair t → X z.1.1 = X t.1.1 → k (left z) = k (left t))
    (g : Motion) :
    let I := marked A (joint X Y k) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × α)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × α)) := by
  dsimp only
  constructor <;> intro i hi j hj he <;>
    obtain ⟨z,hz,rfl,rfl⟩ := marked_iff.mp hi <;>
    obtain ⟨t,ht,ht',rfl⟩ := marked_iff.mp hj
  · exact Prod.ext (Prod.ext he ((h _ hz _ ht ht'.symm).mp he)) (hk _ hz _ ht ht'.symm he)
  · have hh := (h _ hz _ ht ht'.symm).mpr he
    exact Prod.ext (Prod.ext hh he) (hk _ hz _ ht ht'.symm hh)

theorem marked_rows {f : Segment → α} {u : α → ι} (hu : Set.InjOn u (marked A f g))
    (hl : ∀ z ∈ A, z.1.1 ∈ U)
    (he : ∀ z ∈ A, u (f (left z)) = X z.1.1) :
    (marked A f g).card ≤ (U.image X).card := by
  rw [← card_image_iff.mpr hu]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hj
  rw [he _ hz]
  exact mem_image_of_mem _ (hl z hz)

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

structure Regular (P : Finset ℂ) (C H : ℝ) : Prop where
  sparse : SparseCount C
  pos : 0 ≤ C
  nonempty : 0 < P.card
  size : 2 ≤ H

structure Good (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  all : A ⊆ Motion.all P
  mid : ∀ z ∈ A, Middle P H (ofPair z)

theorem Good.mono (h : Good P H A) {A' : Finset Comparison} (ha : A' ⊆ A) : Good P H A' :=
  ⟨ha.trans h.all,fun _ hz => h.mid _ (ha hz)⟩

theorem Good.mid_image (h : Good P H A) (g : Motion) (hg : g ∈ A.image ofPair) :
    Middle P H g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact h.mid _ hz

theorem weights_add (r : Regular P C H) {f : Segment → α} {I : Finset α}
    (h₀ : ∑ i ∈ I, √(freq D f i) ≤ δ*P.card)
    (h₁ : 2*(I.card:ℝ) ≤ δ*H) :
    ∑ i ∈ I, weight P H (bin D f i) ≤ (2*δ)*P.card := by
  have hp : 0 < H := by linarith [r.size]
  have h₂ : (I.card:ℝ) * (2*(P.card/H)) ≤ δ * P.card := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold weight
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  change (∑ i ∈ I, √(freq D f i)) + _ ≤ _
  linarith only [h₀,h₂]

theorem joint_le {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ freq U X i.1.1 * freq V Y i.1.2 := by
  unfold freq
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr (card_le_card _)
  intro p hp
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
  have h₂ := mem_product.mp h₀
  subst i
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h₂.1,rfl⟩,mem_filter.mpr ⟨h₂.2,rfl⟩⟩

theorem joint_small {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    {I : Finset ((ι × κ) × α)}
    (hu : U ⊆ P) (hv : V ⊆ P)
    (hi : Set.InjOn (fun i => i.1.1) (↑I : Set ((ι × κ) × α)))
    (hj : Set.InjOn (fun i => i.1.2) (↑I : Set ((ι × κ) × α)))
    (hd : 0 ≤ δ) (he : ∀ i ∈ I, freq (U ×ˢ V) (joint X Y k) i ≤
      δ^2 * (freq U X i.1.1 * freq V Y i.1.2)) :
    ∑ i ∈ I, √(freq (U ×ˢ V) (joint X Y k) i) ≤ δ*P.card := by
  have hs := sqrt_sum_le (T:=I) (x:=fun i => freq U X i.1.1)
    (y:=fun i => freq V Y i.1.2) (fun _ => freq_nonneg ..) (fun _ => freq_nonneg ..)
    ((freq_sum_le I hi).trans (Nat.cast_le.mpr (card_le_card hu)))
    ((freq_sum_le I hj).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hd)
  rw [mul_sum]
  refine sum_le_sum fun i h => (Real.sqrt_le_sqrt (he i h)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd]

theorem few_rows {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    {I : Finset ((ι × κ) × α)}
    (hu : U ⊆ P) (hv : V ⊆ P)
    (hi : Set.InjOn (fun i => i.1.1) (↑I : Set ((ι × κ) × α)))
    (hj : Set.InjOn (fun i => i.1.2) (↑I : Set ((ι × κ) × α)))
    (he : (I.card:ℝ) * B ≤ δ^2 * P.card)
    (hx : ∀ i ∈ I, freq U X i.1.1 ≤ B) (hd : 0 ≤ δ) :
    ∑ i ∈ I, √(freq (U ×ˢ V) (joint X Y k) i) ≤ δ*P.card := by
  have hs := sqrt_sum_le (T:=I) (x:=fun i => freq U X i.1.1)
    (y:=fun i => freq V Y i.1.2) (fun _ => freq_nonneg ..) (fun _ => freq_nonneg ..)
    ((sum_le_sum hx).trans ((show ∑ _ ∈ I, B = (I.card:ℝ)*B by simp).le.trans he))
    ((freq_sum_le I hj).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  exact le_trans (sum_le_sum fun _ _ => Real.sqrt_le_sqrt (joint_le _)) hs

theorem disparity {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    {I : Finset ((ι × κ) × α)}
    (hv : V ⊆ P)
    (hj : Set.InjOn (fun i => i.1.2) (↑I : Set ((ι × κ) × α)))
    (he : ∀ i ∈ I, freq U X i.1.1 ≤ δ^2 * freq V Y i.1.2) (hd : 0 ≤ δ) :
    ∑ i ∈ I, √(freq (U ×ˢ V) (joint X Y k) i) ≤ δ*P.card := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((freq_sum_le I (U:=V) (f:=Y) hj).trans (Nat.cast_le.mpr (card_le_card hv))) hd)
  rw [mul_sum]
  refine sum_le_sum fun i h => (Real.sqrt_le_sqrt ((joint_le i).trans
    (mul_le_mul_of_nonneg_right (he _ h) (freq_nonneg ..)))).trans_eq ?_
  rw [mul_assoc,← sq,← mul_pow,Real.sqrt_sq (mul_nonneg hd (freq_nonneg ..))]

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

abbrev table (X : ℂ → ι) (Y : ℂ → κ) := joint X Y (fun _ => ())

theorem aligned.table_inj (h : aligned A X Y) (g : Motion) :
    let I := marked A (table X Y) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × Unit)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × Unit)) :=
  h.injections _ (by intros; rfl) g

structure Sides (P U V : Finset ℂ) (A : Finset Comparison) : Prop where
  src : U ⊆ P
  tgt : V ⊆ P
  inside : ∀ z ∈ A, z.1.1 ∈ U ∧ z.2.1 ∈ V

theorem Sides.mono (h : Sides P U V A) {A' : Finset Comparison} (ha : A' ⊆ A) :
    Sides P U V A' := ⟨h.src,h.tgt,fun _ hz => h.inside _ (ha hz)⟩

theorem Sides.left_mem (h : Sides P U V A) (z) (hz : z ∈ A) : left z ∈ U ×ˢ V :=
  mem_product.mpr (h.inside z hz)

theorem Sides.sub (h : Sides P U V A) : U ×ˢ V ⊆ P ×ˢ P :=
  product_subset_product h.src h.tgt

def skew (δ x y : ℝ) : Prop := x ≤ δ^4 * y ∨ y ≤ δ^4 * x

theorem skew.sqrt {x y : ℝ} (h : skew δ x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x*y) ≤ δ^2 * (x+y) := by
  rcases h with h|h
  · apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hy))
    rw [mul_assoc,← sq,show δ^4 = (δ^2)^2 by ring,← mul_pow,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hy)]
    gcongr
    exact le_add_of_nonneg_left hx
  · apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hx))
    rw [mul_comm x, mul_assoc,← sq,show δ^4 = (δ^2)^2 by ring,← mul_pow,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hx)]
    gcongr
    exact le_add_of_nonneg_right hy

/-- Counting a mismatch needs a lower bound on just one of the populations. -/
theorem skew_cost (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hm : ∀ z ∈ A, skew δ (freq U X (X z.1.1)) (freq V Y (Y z.2.1)))
    (he : ∀ z ∈ A, 2*(P.card/H) ≤ δ^2 * (freq U X (X z.1.1) + freq V Y (Y z.2.1))) :
    (A.card:ℝ) ≤ 64*δ*scale P C := by
  rw [show 64*δ = 32*(2*δ) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) hd'
  intro g _
  let I := marked A (table X Y) g
  have hs := (freq_sum_le I (U:=U) (f:=X) (b.table_inj g).1).trans
    (Nat.cast_le.mpr (card_le_card s.src))
  have ht := (freq_sum_le I (U:=V) (f:=Y) (b.table_inj g).2).trans
    (Nat.cast_le.mpr (card_le_card s.tgt))
  calc
    _ ≤ ∑ i ∈ I, 2*δ^2*(freq U X i.1.1 + freq V Y i.1.2) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      let j := table X Y (left z)
      have h := (Real.sqrt_le_sqrt (joint_le (U:=U) (V:=V) (X:=X) (Y:=Y)
        (k:=fun _ => ()) j)).trans ((hm z hz).sqrt (freq_nonneg ..) (freq_nonneg ..))
      change √(freq (U ×ˢ V) (table X Y) j) + _ ≤ 2*δ^2*(freq U X (X z.1.1)+freq V Y (Y z.2.1))
      rw [mul_assoc, two_mul (δ^2 * _)]
      exact add_le_add h (he _ hz)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add hs ht) (by positivity : 0 ≤ 2*δ^2)).trans_eq
        (by ring)

theorem thin_cost (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hb : ∀ z ∈ A, freq U X (X z.1.1) ≤ B)
    (hl : 2*((U.image X).card:ℝ) ≤ δ^2*H)
    (he : ∀ g ∈ A.image ofPair, ((marked A (table X Y) g).card:ℝ) * B ≤ δ^4*P.card) :
    (A.card:ℝ) ≤ 64*δ*scale P C := by
  rw [show 64*δ = 32*(2*δ) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) hd'
  intro g hg
  obtain ⟨i,j⟩ := b.table_inj g
  apply weight_sum P r.size
  · refine few_rows (B:=B) s.src s.tgt i j ?_ ?_ (sq_nonneg δ)
    · rw [← pow_mul]
      exact he g hg
    · intro l hl
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hl
      exact hb _ hz
  · apply le_trans _ hl
    gcongr
    exact marked_rows i (fun z h => (s.inside z h).1) (fun _ _ => rfl)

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

variable {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}

structure Route (G : Finset Motion) (U V : Finset ℂ) (X : ℂ → ι) (Y : ℂ → κ)
    (k : Segment → α) : Prop where
  equiv : ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    (X x = X y ↔ Y (g.act x) = Y (g.act y))
  fixed : ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    X x = X y → k (x,g.act x) = k (y,g.act y)

def Split (U V : Finset ℂ) (X : ℂ → ι) (k : Segment → α) (δ : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ V, freq U (fun a => (X a,k (a,y))) (X x,k (x,y)) ≤ δ * freq U X (X x)

theorem Split.small (h : Split U V X k δ) (hd : 0 ≤ δ) (Y : ℂ → κ) (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ δ * (freq U X i.1.1 * freq V Y i.1.2) := by
  have hpos := freq_nonneg U X i.1.1
  rw [← mul_assoc,mul_comm]
  apply Spatial.count_by (f:=Prod.snd) (I:=V.filter fun y => Y y = i.1.2)
    _ le_rfl (by positivity)
  · intro T ht e
    rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp only [card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hm,hp'⟩ := mem_filter.mp (ht hp)
    subst i
    apply le_trans _ (h _ (mem_product.mp hm).1 _ (mem_product.mp hm).2)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp (ht hq)
      have hy := e q hq p hp
      refine mem_filter.mpr ⟨(mem_product.mp ha).1,Prod.ext (congrArg (fun u => u.1.1) hb) ?_⟩
      dsimp only
      rw [show (q.1,p.2) = q from Prod.ext rfl hy.symm]
      exact congrArg Prod.snd hb
    · intro x hx y hy he
      exact Prod.ext he (e x hx y hy)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    subst i
    exact mem_filter.mpr ⟨(mem_product.mp ha).2,rfl⟩

def used (U V : Finset ℂ) (f : Segment → α) (g : Motion) :=
  (matchesOf (U ×ˢ V) g).image f

theorem used_iff {f : Segment → α} {i : α} :
    i ∈ used U V f g ↔ ∃ x ∈ U, g.act x ∈ V ∧ f (x,g.act x) = i := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_matchesOf.mp hx
    dsimp at h₂
    subst y
    exact ⟨x,(mem_product.mp h₁).1,(mem_product.mp h₁).2,rfl⟩
  · rintro ⟨x,hx,hy,rfl⟩
    exact mem_image.mpr ⟨_, mem_matchesOf.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩,rfl⟩

theorem Route.injections (b : Route G U V X Y k) (hg : g ∈ G) :
    let I := used U V (joint X Y k) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × α)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × α)) := by
  dsimp only
  constructor <;> intro i hi j hj he <;>
    obtain ⟨x,hx,hx',rfl⟩ := used_iff.mp hi <;> obtain ⟨y,hy,hy',rfl⟩ := used_iff.mp hj
  · exact Prod.ext (Prod.ext he ((b.equiv _ hg _ hx hx' _ hy hy').mp he))
      (b.fixed _ hg _ hx hx' _ hy hy' he)
  · have hh := (b.equiv _ hg _ hx hx' _ hy hy').mpr he
    exact Prod.ext (Prod.ext hh he) (b.fixed _ hg _ hx hx' _ hy hy' hh)

theorem Route.rows (b : Route G U V X Y k) (hg : g ∈ G) :
    (used U V (joint X Y k) g).card ≤ (U.image X).card := by
  rw [← card_image_iff.mpr (b.injections hg).1]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,-,rfl⟩ := used_iff.mp hj
  exact mem_image_of_mem _ hx

theorem Route.energy (r : Regular P C H) (hG : ∀ g ∈ G, Middle P H g)
    (hu : U ⊆ P) (hv : V ⊆ P) (b : Route G U V X Y k) (d : Split U V X k (δ^2))
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    ∑ g ∈ G, pop (U ×ˢ V) g ^2 ≤ 128*δ*scale P C := by
  let f := joint X Y k
  have hi (g) (_ : g ∈ G) : used U V f g ⊆ (U ×ˢ V).image f :=
    image_mono _ (filter_subset ..)
  have he (g) : pop (part (U ×ˢ V) f (used U V f g)) g = pop (U ×ˢ V) g := by
    unfold pop
    congr 2
    ext p
    simp only [mem_matchesOf, part, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_image_of_mem f (mem_matchesOf.mpr h)⟩,h.2⟩⟩
  simp_rw [← he]
  rw [show 128*δ = 64*(2*δ) by ring]
  apply part_cost r.sparse r.pos r.nonempty r.size hG (product_subset_product hu hv)
    _ _ hi _ (by positivity) hd'
  intro g hg
  obtain ⟨i,j⟩ := b.injections hg
  exact weights_add r (joint_small hu hv i j hd (fun i _ => d.small (sq_nonneg _) Y i))
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b.rows hg)) (by norm_num : (0:ℝ) ≤ 2)).trans hl)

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

/-- Second-moment budget for one of the two endpoint matches. -/
structure EndCost (P : Finset ℂ) (C : ℝ) (A : Finset Comparison)
    (f : Comparison → Segment) (δ : ℝ) : Prop where
  pay : ∃ D : Finset Segment, (∀ z ∈ A, f z ∈ D) ∧
    ∑ g ∈ A.image ofPair, pop D g^2 ≤ 128*δ*scale P C

variable {f : Comparison → Segment} {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}

theorem Good.full_cost (r : Regular P C H) (a : Good P H A)
    (h : ∀ z ∈ A, f z ∈ P ×ˢ P) : EndCost P C A f 1 := by
  refine ⟨_,h,?_⟩
  simp_rw [pop_full]
  have hs := r.sparse.second r.pos (fun _ h => (a.mid_image _ h).1)
    (fun _ h => (r.size.trans (middle_num r.size (a.mid_image _ h)).1).trans (a.mid_image _ h).2.1)
  have hp := scale_nn P r.pos
  unfold scale at *
  linarith only [hs,hp]

theorem Route.end_cost (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (b : Route (A.image ofPair) U V X Y k) (d : Split U V X k (δ^2))
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    EndCost P C A f δ :=
  ⟨_,hf, b.energy r a.mid_image hu hv d hd hd' hl⟩

theorem cost_pair (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left R) (h' : EndCost P C A right T)
    (hr : 0 ≤ R) (hd : 0 ≤ δ) (hδ : R*T ≤ δ^2) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  obtain ⟨E,he,hs⟩ := h.pay
  obtain ⟨F,hf,ht⟩ := h'.pay
  have hb := scale_nn P r.pos
  have hm := motion_fibers (G:=A.image ofPair) a.all (fun _ h => mem_image_of_mem _ h)
    (fun _ => E) (fun _ => F) he hf
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact (mul_le_mul hs ht (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg (scale P C))])

theorem cost_first (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left (δ^2)) (hd : 0 ≤ δ) :
    (A.card:ℝ) ≤ 128*δ*scale P C :=
  cost_pair r a h (a.full_cost r (fun _ hz => (mem_matchesOf.mp (right_mem (a.all hz))).1))
    (sq_nonneg _) hd (by rw [mul_one])

theorem cost_both (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left δ) (h' : EndCost P C A right δ) (hd : 0 ≤ δ) :
    (A.card:ℝ) ≤ 128*δ*scale P C :=
  cost_pair r a h h' hd hd (by rw [sq])

end Erdos89.Local

end
