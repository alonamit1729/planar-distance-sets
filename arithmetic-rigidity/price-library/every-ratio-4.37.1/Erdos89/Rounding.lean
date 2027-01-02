module

public import Erdos89.WordShifts
public import Erdos89.Avoid

@[expose] public section

/-!
# Rounding a real linear functional

Pass to one of 64 fractional intervals. On differences of equally long
sums, their common offset cancels. The resulting error is strictly less
than one even on differences of twelve-term sums.
-/
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}


def bucket (x : ℝ) : Fin 64 :=
  ⟨⌊64*Int.fract x⌋₊,(Nat.floor_lt (by positivity)).mpr
    (by have := Int.fract_lt_one x; push_cast; linarith)⟩

theorem bucket_error {x : ℝ} {i : Fin 64} (hi : bucket x = i) :
    |64*(x-⌊x⌋) - i.val| ≤ 1 := by
  subst i
  change |64 * Int.fract x - (⌊64*Int.fract x⌋₊:ℝ)| ≤ 1
  have ht : 0 ≤ 64 * Int.fract x := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
  linarith [Nat.lt_floor_add_one (64*Int.fract x)]

theorem round_fiber (A : Finset G) (u : G →+ ℝ) (M : ℕ) :
    ∃ C : Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card ≤ (C.image Prod.fst).card * 64 ∧
      ∃ y : ℝ, ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧
        |64*(u z.1-k)-y| ≤ 1 := by
  classical
  obtain ⟨i,hi⟩ := large_fiber A (fun x => bucket (u x))
  let B := A.filter (fun x => bucket (u x) = i)
  let C := B.image (fun x => (x,(⌊u x⌋:ZMod M)))
  have he : C.image Prod.fst = B := by simp [C,image_image,Function.comp_def]
  refine ⟨C,he ▸ ?_,?_,i.val,?_⟩
  · exact filter_subset _ _
  · rw [he]
    simpa [B] using hi
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨⌊u x⌋,rfl,bucket_error (mem_filter.mp hx).2⟩

theorem round_sum {C : Finset (G × ZMod M)} {u : G →+ ℝ} {y : ℝ}
    (h : ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (n : ℕ) (z : G × ZMod M) (hz : z ∈ n • C) :
    ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-n*y| ≤ n := by
  induction n generalizing z with
  | zero =>
    rw [zero_smul,mem_zero] at hz
    subst z
    exact ⟨0, by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨k,hk,he⟩ := ih _ ha
    obtain ⟨l,hl,hf⟩ := h _ hb
    refine ⟨k+l,by simp [hk,hl],?_⟩
    rw [Prod.fst_add,map_add,Int.cast_add,Nat.cast_succ,abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

theorem round_test {C : Finset (G × ZMod M)} {u : G →+ ℝ} {y : ℝ}
    (h : ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (z : G × ZMod M) (hz : z ∈ 12 • C - 12 • C) :
    ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |u z.1-k| < 1 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨k,hk,he⟩ := round_sum h 12 _ ha
  obtain ⟨l,hl,hf⟩ := round_sum h 12 _ hb
  refine ⟨k-l,by simp [hk,hl],?_⟩
  push_cast at he hf
  rw [Prod.fst_sub,map_sub,Int.cast_sub,abs_lt]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

end Erdos89.Additive
