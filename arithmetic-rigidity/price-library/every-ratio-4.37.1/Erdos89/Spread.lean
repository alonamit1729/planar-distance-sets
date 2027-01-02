module

public import Erdos89.Dispersion

@[expose] public section

/-!
# A scale with a uniform dispersion estimate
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
variable {E : Finset ℂ} {k : ℕ} {R T D : ℝ}

def rowCount (E : Finset ℂ) (z : ℂ → ℂ) : ℝ := (E.image (grid z)).card

structure Spread (E : Finset ℂ) (z : ℂ → ℂ) (M : ℕ) (D : ℝ) (N : ℕ) : Prop where
  nonempty : E.Nonempty
  bound : ∀ n : ℕ, 1 ≤ n → 4*n ≤ M → ∀ Y ⊆ E,
    (∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*dist (z x) (z y) ≤ 1/4) →
    rowCount E z * n * Y.card ≤ D*N

theorem Extraction.spread (he : Extraction P z ρ R T s E)
    (hr : 0 < ρ) (hk : 64*T^80 ≤ exp k) (hk' : 0 < k) (hm : 1 ≤ M)
    (h : 8 * ρ * exp (Additive.loss k) * (4*(M:ℝ)+1)^(rankBound k) < 1) :
    ∃ t : ℝ, 0 < t ∧ rowCount E (scaleBy t z)*ρ ≤ 100352*T^8 ∧
      Spread E (scaleBy t z) M (361*exp (10*k)*T^16) P.card := by
  let X := E.image (coarse z s)
  have hp : (0:ℝ) < X.card := by
    by_contra! hu
    have h₁ : 1 ≤ 8 * (X.card:ℝ) * ρ := he.lower
    linarith [mul_nonpos_of_nonpos_of_nonneg hu hr.le]
  have h₁ : Small X k := ⟨hk',card_pos.mp (Nat.cast_pos.mp hp),
    he.diff.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))⟩
  have h₂ : exp (Additive.loss k) * (2*((2*M:ℕ):ℝ)+1)^rankBound k < X.card := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*ρ by positivity)
    have hh : 1 ≤ 8 * (X.card:ℝ) * ρ := he.lower
    push_cast
    rw [show (2:ℝ)*(2*M) = 4*M by ring]
    linarith
  obtain ⟨v,hv,h₃⟩ := h₁.long (detects_grid _) h₂
  have hs := he.pos
  have h₄ : 1 ≤ spanLen M v := (show (1:ℝ) ≤ M by exact_mod_cast hm).trans (span_ge hv M)
  have h₅ : 0 < spanLen M v := by linarith
  let t := s/spanLen M v
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_,image_nonempty.mp h₁.nonempty,?_⟩
  · have hf := fewer (U:=E) z ht.le (div_le_self hs.le h₄)
    have h₆ := mul_le_mul_of_nonneg_right hf hr.le
    have h₇ := he.upper
    change ((E.image (coarse z (s/spanLen M v))).card:ℝ)*ρ ≤ _
    linarith
  intro n hn hn' Y hy hl
  apply he.dispersion hn hn' hv h₁ h₃ hy
  intro x hx y hy'
  have h₆ := hl _ hx _ hy'
  rw [dist_eq_norm,scale_dist ht.le] at h₆
  unfold t at h₆
  linarith [mul_le_mul_of_nonneg_right (show (n:ℝ)*s*dist (z x) (z y) / spanLen M v ≤ 1/4 by
     convert h₆ using 1; ring) h₅.le,
    div_mul_cancel₀ ((n:ℝ)*s*dist (z x) (z y)) h₅.ne']

theorem Coordinate.scale (a : Coordinate P) (hs : 0 < s) :
    ∃ b : Coordinate P, b.val = scaleBy s a.val ∧ b.slope = a.slope := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨⟨scaleBy s a.val,?_,a.slope,?_⟩,rfl,rfl⟩
  · exact fun x hx y hy e => a.inj hx hy (mul_left_cancel₀ hs' e)
  intro g x hx y hy
  simp only [scaleBy,← mul_sub,a.rel g x hx y hy]
  ring

end Erdos89.Scale
