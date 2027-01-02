module

public import Erdos89.Placement

@[expose] public section

/-!
# Dispersion below the parent scale

Adding a cluster to sampled translates and to all the parent
representatives at once gives a scale-independent estimate. This
avoids a lower bound on individual parent populations.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}

open Erdos89.Additive

theorem place_bound (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0) (hs : 0 < s)
    (hb : Narrow B (spanLen M v) n) (ha : Set.InjOn (parent z s M v) (A : Set ℂ))
    (l : Label) :
    (((A ×ˢ range n ×ˢ B).filter fun p => place z s M n v p = l).card:ℝ) ≤ 361 := by
  rw [← card_image_iff.mpr (placement_inj hn hm hv hb ha l)]
  apply le_trans _ (show gridCount Bool 9 ≤ 361 by norm_num [gridCount])
  apply grid_card
  intro a hx b hy i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  rw [Nat.cast_ofNat]
  exact placement_parent hn hm hv hs hb (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) i

theorem place_mem {X : Finset Label} {p : Triple}
    (hn : 1 ≤ n) (hm : n ≤ M) (ha : A.image (coarse z s) ⊆ X) (hb : B ⊆ X)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • X - 4 • X)
    (hp : p ∈ A ×ˢ range n ×ˢ B) : place z s M n v p ∈ 6 • X - 4 • X := by
  obtain ⟨hx,hi,hb'⟩ := by simpa only [mem_product] using hp
  obtain ⟨a,h₁,b,h₂,he⟩ := mem_sub.mp (h _ (step_valid hn hm hi))
  have h₃ := ha (mem_image_of_mem _ hx)
  unfold place step
  rw [← he]
  refine mem_sub.mpr ⟨a + coarse z s p.1 + p.2.2,?_,b,h₂,by abel⟩
  rw [show (6:ℕ) = (4+1)+1 by decide,succ_nsmul,succ_nsmul]
  exact add_mem_add (add_mem_add h₁ h₃) (hb hb')

variable {E : Finset ℂ} {k : ℕ} {R T : ℝ}

def parents (E : Finset ℂ) (z : ℂ → ℂ) (s : ℝ) (M : ℕ) (v : Label) :=
  ((E.image (parent z s M v)).card:ℝ)

theorem label_dispersion (hn : 1 ≤ n) (hm : 4*n ≤ M) (hv : v ≠ 0) (hs : 0 < s)
    (hk : Small (E.image (coarse z s)) k)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • E.image (coarse z s) - 4 • E.image (coarse z s))
    (hy : Y ⊆ E) (hl : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    parents E z s M v * (n:ℝ) * (Y.image (coarse z s)).card ≤
      361*exp (10*k)*(E.image (coarse z s)).card := by
  obtain ⟨A,ha,hA,hi⟩ := representatives E (parent z s M v)
  let X := E.image (coarse z s)
  let D := 6 • X - 4 • X
  let B := Y.image (coarse z s)
  have hm' : n ≤ M := by omega
  have h₁ : ∀ p ∈ A ×ˢ range n ×ˢ B, place z s M n v p ∈ D := fun _ hp =>
    place_mem hn hm' (image_mono _ ha) (image_mono _ hy) h hp
  have h₂ := fibers h₁ (fun l _ => place_bound hn hm' hv hs (narrow hs hv hm hl) hi l)
  have h₃ : (D.card:ℝ) ≤ exp (10*k)*X.card := by
    simpa only [Nat.cast_ofNat,show (6:ℝ)+4 = 10 by norm_num] using hk.growth 6 4
  rw [card_product,card_product,card_range,hA] at h₂
  push_cast at h₂
  unfold parents
  change _ * _ * (B.card:ℝ) ≤ _ * (X.card:ℝ)
  linarith

theorem Extraction.dispersion (he : Extraction P z ρ R T s E)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hv : v ≠ 0) (hk : Small (E.image (coarse z s)) k)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • E.image (coarse z s) - 4 • E.image (coarse z s))
    (hy : Y ⊆ E) (hl : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    parents E z s M v * (n:ℝ) * Y.card ≤ 361*exp (10*k)*T^16*P.card := by
  let X := E.image (coarse z s)
  let B := Y.image (coarse z s)
  have ht : (X.card:ℝ)*Y.card ≤ B.card*(T^16*P.card) := by
    have hi : ∀ x ∈ Y, coarse z s x ∈ B := fun _ hx => mem_image_of_mem _ hx
    rw [← freq_sum hi,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)) (he.size x (hy hx))
  have h₁ := label_dispersion hn hm hv he.pos hk h hy hl
  have hp : 0 ≤ parents E z s M v := Nat.cast_nonneg _
  have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ parents E z s M v * n by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ T^16*P.card by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<X.card from Nat.cast_pos.mpr (card_pos.mpr hk.nonempty))
  unfold X B at *
  linarith

end Erdos89.Scale
