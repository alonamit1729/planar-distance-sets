module
public import Reusable.Analysis.FiberMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the conditional weighted comparison bounds in both orientations -/
@[expose] public noncomputable section
open Finset Real
namespace PriceEntropy

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]
  {C D N W δ ε : ℝ}

/-- Local hypotheses for one orientation. The exceptional weight is zero off
the exceptional set and may equal the fifth power of the loss on it. All
quantities are counted with the multiplicity of ordered comparisons. -/
structure FiberSieve (m : Ω → α) (q z e u : α → ℝ) (other : Ω → ℝ)
    (C N W ε : ℝ) : Prop where
  mark : ∀ a, 0 ≤ z a
  loss : ∀ a, 0 ≤ e a
  fifth : ∀ a ∈ univ.image m, e a ^ 5 ≤ C^5 + u a
  plain : ∑ i, u (m i) ≤ C * N * ε
  weighted : ∑ i, z (m i) * u (m i) ≤ C * N * W * ε
  sieve : ∀ a ∈ univ.image m, ∑ i with m i = a, other i ≤
    C * W * (q a * e a) * ((univ.filter fun i => m i = a).card : ℝ)

variable {m : Ω → α} {q z e u : α → ℝ} {other : Ω → ℝ}

/-- The whole-square version of the single-mark bound (28.12). The fifth
moment controls both the ordinary and exceptional terms in one estimate. -/
theorem FiberSieve.single (s : FiberSieve m q z e u other C N W ε)
    (hc : 0 ≤ C) (hw : 0 ≤ W) (hn : 0 ≤ N) (hd : 0 < δ)
    (hε : ε ≤ δ^5) (hcard : (Fintype.card Ω : ℝ) ≤ N * δ^5)
    (hq : ∀ a, 0 ≤ q a) (hm : ∑ i, q (m i) ^ (5/4:ℝ) ≤ D * N) :
    ∑ i, other i ≤ C * (D+C^5+C) * N * W * δ := by
  have hf : ∑ i, e (m i)^5 ≤ ((C^5+C) * N) * δ^5 := by
    calc
      _ ≤ ∑ i, (C^5 + u (m i)) :=
        sum_le_sum fun i hi => s.fifth _ (mem_image_of_mem m hi)
      _ = (Fintype.card Ω : ℝ) * C^5 + ∑ i, u (m i) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ N * δ^5 * C^5 + C * N * δ^5 := by
        exact add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity))
          (s.plain.trans (mul_le_mul_of_nonneg_left hε (by positivity)))
      _ = _ := by ring
  have hp := sum_mul_le_of_fifth_moment univ (fun i => q (m i)) (fun i => e (m i))
    hd (fun _ _ => hq _) (fun _ _ => s.loss _) hm hf
  have h := sum_mul_le_of_fiber_average univ m other
    (fun a => C * W * (q a * e a)) (fun _ => 1) (fun _ _ => zero_le_one) s.sieve
  simp only [one_mul, ← mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hp (show 0 ≤ C*W by positivity)).trans_eq
    (by ring))

/-- The coefficient after two applications of the sieve bound. -/
def largeCoeff (C D : ℝ) := 10 * C * ((1+C^5) * (C * (D+C^5+C)) + C)


/-- Control a product on the large fibers by applying the other orientation's
single-mark estimate to the mark of this orientation. -/
theorem FiberSieve.large (s : FiberSieve m q z e u other C N W ε)
    (hc : 0 ≤ C) (hw : 0 ≤ W) (hn : 0 ≤ N) (hε : ε ≤ δ)
    (hsingle : ∑ i, z (m i) ≤ C * (D+C^5+C) * N * W * δ)
    (k : α → ℝ) (K : ℝ) (hlarge : ∀ a, K ≤ k a → q a ≤ 10)
    (P : Ω → ℝ) (hP : ∀ i, P i ≤ z (m i) * other i) :
    ∑ i with K ≤ k (m i), P i ≤ largeCoeff C D * N * W^2 * δ := by
  have he : ∑ i, z (m i) * e (m i) ≤
      (1+C^5) * (C * (D+C^5+C) * N * W * δ) + C*N*W*δ := by
    calc
      _ ≤ ∑ i, ((1+C^5) * z (m i) + z (m i) * u (m i)) := by
        refine sum_le_sum fun i hi => ?_
        have hv : e (m i) ≤ 1 + e (m i)^5 := by
          rcases le_total (e (m i)) 1 with h|h
          · exact h.trans (le_add_of_nonneg_right (pow_nonneg (s.loss _) _))
          · exact (le_self_pow₀ h (by decide : (5:ℕ) ≠ 0)).trans
              (le_add_of_nonneg_left zero_le_one)
        have hh := hv.trans (add_le_add_right (s.fifth _ (mem_image_of_mem m hi)) 1)
        exact (mul_le_mul_of_nonneg_left hh (s.mark _)).trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hsingle (by positivity))
          (s.weighted.trans (mul_le_mul_of_nonneg_left hε (by positivity)))
  let h := fun a => if K ≤ k a then z a else 0
  have hh : ∀ a ∈ univ.image m, 0 ≤ h a := fun a _ => by
    dsimp [h]; split; exacts [s.mark _, le_rfl]
  rw [sum_filter]
  calc
    _ ≤ ∑ i, h (m i) * other i := by
      refine sum_le_sum fun i _ => ?_
      dsimp [h]; split <;> simp only [zero_mul, le_refl, hP i]
    _ ≤ ∑ i, h (m i) * (C * W * (q (m i) * e (m i))) :=
      sum_mul_le_of_fiber_average univ m other _ h hh s.sieve
    _ ≤ ∑ i, (10*C*W) * (z (m i) * e (m i)) := by
      refine sum_le_sum fun i _ => ?_
      have hz := s.mark (m i)
      have hl := s.loss (m i)
      dsimp [h]
      split
      next h₁ =>
        calc
          _ ≤ z (m i) * (C * W * (10 * e (m i))) := by gcongr; exact hlarge _ h₁
          _ = _ := by ring
      next => rw [zero_mul]; positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 10*C*W by positivity)).trans_eq
        (by unfold largeCoeff; ring)

end PriceEntropy
