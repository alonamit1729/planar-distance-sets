module

public import Erdos89.Steps

@[expose] public section

/-!
# Translating a small cluster along a progression

The source of each sum consists of a parent representative, a
progression index and a fine-grid label. Once the sum and the parent
are given the index and the label are unique. Possible parents form
a bounded cluster.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise

variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}


def spanLen (M : ℕ) (v : Label) : ℝ := M * maxWidth v

def parent (z : ℂ → ℂ) (s : ℝ) (M : ℕ) (v : Label) :=
  coarse z (s / spanLen M v)

def Narrow (B : Finset Label) (D : ℝ) (n : ℕ) :=
  ∀ b ∈ B, ∀ c ∈ B, ∀ t, (n:ℝ) * |((b t-c t:ℤ):ℝ)| ≤ D/2

theorem span_ge (hv : v ≠ 0) (M : ℕ) : (M:ℝ) ≤ spanLen M v :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (maxWidth_one hv)

theorem narrow (hs : 0 < s) (hv : v ≠ 0) (hm : 4*n ≤ M)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    Narrow (Y.image (coarse z s)) (spanLen M v) n := by
  intro a ha b hb t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply (mul_le_mul_of_nonneg_left (label_gap hs.le z x y t) (Nat.cast_nonneg n)).trans
  have h₁ : 4*(n:ℝ) ≤ M := by exact_mod_cast hm
  linarith [span_ge hv M,h x hx y hy]

abbrev Triple := ℂ × ℕ × Label

def place (z : ℂ → ℂ) (s : ℝ) (M n : ℕ) (v : Label) (p : Triple) : Label :=
  coarse z s p.1 + step M n v p.2.1 + p.2.2

theorem placement_parent {p q : Triple} (hn : 1 ≤ n) (hm : n ≤ M)
    (hv : v ≠ 0) (hs : 0 < s)
    (hb : Narrow B (spanLen M v) n)
    (hp : p ∈ A ×ˢ range n ×ˢ B) (hq : q ∈ A ×ˢ range n ×ˢ B)
    (he : place z s M n v p = place z s M n v q) (t : Bool) :
    |(((parent z s M v p.1 t - parent z s M v q.1 t):ℤ):ℝ)| ≤ 9 := by
  have h₀ := span_ge hv M
  have h₁ : 1 ≤ spanLen M v := (show 1 ≤ (M:ℝ) by exact_mod_cast hn.trans hm).trans h₀
  have hd : 0 < spanLen M v := by linarith
  have hh (i) : |((coarse z s p.1 i - coarse z s q.1 i:ℤ):ℝ)| ≤ 3*spanLen M v := by
    obtain ⟨hi,ha⟩ := mem_product.mp (mem_product.mp hp).2
    obtain ⟨hj,hc⟩ := mem_product.mp (mem_product.mp hq).2
    have hl := step_diam (v:=v) hn hm hi hj i
    rw [mul_assoc] at hl
    have hl' : |(((step M n v p.2.1) i - (step M n v q.2.1) i:ℤ):ℝ)| ≤ 2*spanLen M v := hl
    have hr := hb _ ha _ hc i
    have hr' : |((p.2.2 i-q.2.2 i:ℤ):ℝ)| ≤ spanLen M v/2 :=
      (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ (n:ℝ) by exact_mod_cast hn)).trans hr
    have ht := congrArg (fun l : Label => (l i:ℝ)) he
    simp only [place,Pi.add_apply,Int.cast_add] at ht
    rw [Int.cast_sub,abs_le] at hl' hr' ⊢
    constructor <;> linarith
  have h₂ := label_dist hs.le z _ _ (by positivity) hh
  apply (label_gap (div_pos hs hd).le z p.1 q.1 t).trans
  rw [div_mul_eq_mul_div]
  have h₃ := (div_le_iff₀ hd).mpr
    (show s*dist (z p.1) (z q.1) ≤ 8*spanLen M v by linarith)
  linarith

theorem placement_inj (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0)
    (hb : Narrow B (spanLen M v) n) (ha : Set.InjOn (parent z s M v) (A : Set ℂ))
    (l : Label) :
    Set.InjOn (fun p : Triple => parent z s M v p.1)
      (↑((A ×ˢ range n ×ˢ B).filter fun p => place z s M n v p = l) : Set Triple) := by
  rintro ⟨x,i,a⟩ hp ⟨y,j,b⟩ hq he
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨hq',hq''⟩ := mem_filter.mp hq
  have hxy : x = y := ha (mem_product.mp hp').1 (mem_product.mp hq').1 he
  subst y
  have hh := hp''.trans hq''.symm
  simp only [place,add_assoc,add_right_inj] at hh
  have hij : i = j := by
    by_contra hne
    obtain ⟨t,ht⟩ := step_sep hn hm hv hne
    have h₁ := hb _ (mem_product.mp (mem_product.mp hp').2).2
      _ (mem_product.mp (mem_product.mp hq').2).2 t
    have h₂ : step M n v i t - step M n v j t = b t - a t := by
      have h₃ := congrFun hh t
      simp only [Pi.add_apply] at h₃
      omega
    rw [h₂,Int.cast_sub,abs_sub_comm,← Int.cast_sub] at ht
    have h₄ : 1 ≤ (M:ℝ) := by exact_mod_cast hn.trans hm
    change (n:ℝ) * |((a t-b t:ℤ):ℝ)| ≤ spanLen M v / 2 at h₁
    change spanLen M v ≤ _ at ht
    linarith [span_ge hv M]
  subst j
  rw [add_left_cancel hh]

end Erdos89.Scale
