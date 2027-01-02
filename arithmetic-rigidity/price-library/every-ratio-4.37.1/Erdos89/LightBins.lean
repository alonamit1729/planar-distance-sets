module

public import Erdos89.Net

@[expose] public section

/-!
# Marking the light bins of a scalar coordinate

A segment from a light bin has a prescribed logarithmic scale, up
to a fixed additive tolerance. The first match in a comparison
therefore lies in one of a bounded number of sparse parts.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}


def length (z : ℂ → ℂ) (p : Segment) := dist (z p.1) (z p.2)

def bin (x : ℝ) : ℤ := ⌊log x⌋

theorem bin_near {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ 8*y) (h₂ : y ≤ 8*x) : |bin x - bin y| ≤ 9 := by
  have hh : log 8 ≤ 8 := log_le_self (by norm_num)
  have h₃ := log_le_log hx h₁
  have h₄ := log_le_log hy h₂
  rw [log_mul (by norm_num) hy.ne'] at h₃
  rw [log_mul (by norm_num) hx.ne'] at h₄
  suffices |((⌊log x⌋ - ⌊log y⌋:ℤ):ℝ)| ≤ 9 by exact_mod_cast this
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le (log x),Int.lt_floor_add_one (log x),
    Int.floor_le (log y),Int.lt_floor_add_one (log y)]

theorem bin_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |bin (x*y) - bin x - bin y| ≤ 2 := by
  suffices |((⌊log (x*y)⌋ - ⌊log x⌋ - ⌊log y⌋:ℤ):ℝ)| ≤ 2 by exact_mod_cast this
  rw [log_mul hx.ne' hy.ne',Int.cast_sub,Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le (log x),Int.lt_floor_add_one (log x),
    Int.floor_le (log y),Int.lt_floor_add_one (log y),
    Int.floor_le (log x+log y),Int.lt_floor_add_one (log x+log y)]

def Light (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (x : ℂ) :=
  freq P f (f x) ≤ δ^4 * P.card

def heavy (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  (P.image f).filter fun i => δ^4 * P.card < freq P f i

theorem heavy_card (hp : 0 < P.card) (f : ℂ → ℤ) (δ : ℝ) :
    ((heavy P f δ).card:ℝ) * δ^4 ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  rw [mul_assoc,one_mul,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => freq_nonneg ..)).trans_eq
    (freq_sum (fun _ h => mem_image_of_mem _ h))

def lightPairs (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  (P ×ˢ P).filter fun p => Light P f δ p.1

def mark (f : ℂ → ℤ) (p : Segment) : ℤ := f p.2 - f p.1

def slice (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (i : ℤ) :=
  (lightPairs P f δ).filter fun p => mark f p = i

theorem slice_card (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (i : ℤ) :
    ((slice P f δ i).card:ℝ) ≤ (δ^2*P.card)^2 := by
  let E := slice P f δ i
  have hs (x) (hx : x ∈ E) := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hh (y) : (((E.filter fun p => p.2 = y).card):ℝ) ≤ δ^4*P.card := by
    rcases eq_empty_or_nonempty (E.filter fun p => p.2 = y) with he|⟨p,hp⟩
    · rw [he,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hp',hpy⟩ := mem_filter.mp hp
    have hl : Light P f δ p.1 := (mem_filter.mp (mem_filter.mp hp').1).2
    apply le_trans _ hl
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨ha',hay⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨(hs _ ha').1,?_⟩
      have he := (mem_filter.mp ha').2.trans (mem_filter.mp hp').2.symm
      unfold mark at he
      rw [hay,hpy] at he
      exact sub_right_injective he
    intro a ha b hb hab
    exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [card_eq_sum_card_fiberwise (s:=E) (t:=P) (f:=Prod.snd) (fun x hx => (hs x hx).2),Nat.cast_sum]
  apply (sum_le_sum (fun y _ => hh y)).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

end Erdos89.Scale
