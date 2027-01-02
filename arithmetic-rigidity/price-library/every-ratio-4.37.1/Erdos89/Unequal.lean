module

public import Erdos89.HeavyMismatch
public import Erdos89.Qualified

@[expose] public section

/-!
# Comparing the populations at the two ends of a segment
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {H : ℝ}

def Unequal (P : Finset ℂ) (H T : ℝ) (p : Segment) :=
  P.card * T^5 ≤ H^2 * d.sizeX (d.X p.1) ∧
    T^8 * d.sizeX (d.X p.2) < d.sizeX (d.X p.1)

def Mismatch (P : Finset ℂ) (T : ℝ) (z : Comparison) :=
  d.Skew P T (ofPair z) (d.labels (left z))

def flip (x : Comparison) := backwards (opposite x)

theorem flip_inj : Function.Injective flip := backwards_injective.comp opposite_injective

variable {d} {S : Finset Comparison}

theorem skew_aux {n k l a y u : ℝ} (ht : 1 ≤ T) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hk : H^2 ≤ k) (hl : H^2 ≤ l) (hh : n*T^5 ≤ H^2*a) (he : T^8*y < a) :
    (n*T ≤ k*(a+u) ∧ ¬(a ≤ T^4*u ∧ u ≤ T^4*a)) ∨
    (n*T ≤ l*(y+u) ∧ ¬(y ≤ T^4*u ∧ u ≤ T^4*y)) := by
  have ht' : 0 < T := by linarith
  have hk₀ := (sq_nonneg H).trans hk
  have hl₀ := (sq_nonneg H).trans hl
  have h₁ : n*T ≤ k*(a+u) := calc
    _ ≤ n*T^5 := by gcongr; exact le_self_pow₀ ht (by decide)
    _ ≤ _ := hh.trans (mul_le_mul hk (by linarith) ha (by positivity))
  by_cases h : a ≤ T^4*u
  · refine Or.inr ⟨?_,fun hz => he.not_ge (h.trans ?_)⟩
    · apply le_of_mul_le_mul_left _ (show 0 < T^4 by positivity)
      calc
        _ = n*T^5 := by ring
        _ ≤ H^2*a := hh
        _ ≤ l*(T^4*u) := mul_le_mul hl h ha (by positivity)
        _ ≤ T^4*(l*(y+u)) := by nlinarith [mul_nonneg (by positivity : 0 ≤ T^4*l) hy]
    exact (mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring)
  exact Or.inl ⟨h₁,fun hx => h hx.1⟩

theorem unequal_skew {x : Comparison} (ht : 1 ≤ T) (hx : d.Unequal P H T x.1)
    (hg : Middle P H (ofPair x)) (hr : Middle P H (ofPair (opposite x)))
    (he : x ∈ all P) : d.Mismatch P T x ∨ d.Mismatch P T (flip x) := by
  have hh := skew_aux (u:=d.sizeY (d.Y x.2.1)) ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg.2.1 hr.2.1 hx.1 hx.2
  unfold Mismatch flip
  rw [backwards_motion (opposite_mem he)]
  exact hh

theorem unequal_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U)
    (h₁ : ∀ x ∈ S, d.Valence b (ofPair x) ∧ Middle P H (ofPair x))
    (h₂ : ∀ x ∈ S, d.Valence b (ofPair (opposite x)) ∧ Middle P H (ofPair (opposite x)))
    (hu : ∀ x ∈ S, d.Unequal P H T x.1) :
    (S.card:ℝ)*T ≤ 192*b*C*L P.card*P.card^3 := by
  let A := S.filter fun x => d.Mismatch P T x
  let B := S.filter fun x => d.Mismatch P T (flip x)
  have ha : (A.card:ℝ)*T ≤ 96*b*C*L P.card*P.card^3 :=
    skewed_count hC hc ht hb hn hd ((filter_subset _ _).trans hs)
      (fun x hx => (h₁ x (mem_filter.mp hx).1).1) (fun _ hx => (mem_filter.mp hx).2)
  have hh : (B.card:ℝ)*T ≤ 96*b*C*L P.card*P.card^3 := by
    rw [← card_image_of_injective B flip_inj]
    apply skewed_count (d:=d) hC hc ht hb hn hd
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact backwards_mem (opposite_mem (hs (mem_filter.mp hy).1))
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have he := (mem_filter.mp hy).1
      rw [flip,backwards_motion (opposite_mem (hs he))]
      exact (h₂ _ he).1
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have he : S ⊆ A ∪ B := by
    intro x hx
    have h := unequal_skew ht (hu x hx) (h₁ x hx).2 (h₂ x hx).2
      (comparisons_mono (offDiag_mono hd) _ (hs hx))
    exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu'
  linarith [mul_le_mul_of_nonneg_right hu' (show 0 ≤ T by linarith)]

end Cells
end Erdos89
