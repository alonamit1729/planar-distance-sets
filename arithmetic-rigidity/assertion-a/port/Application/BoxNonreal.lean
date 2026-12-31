module

public import Application.UniformSegments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluding the real line using the box count

For a sample fixed by conjugation, a comparison is specified by three
indices and a sign. The lower bound at the box scale rules this out.
-/

public section

open Real Finset
namespace PriceEntropy

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A real sample has at most two ordered comparisons for any fixed three
indices in the match indexing. The two possibilities have opposite slopes. -/
theorem card_allComparisons_le_of_star_eq (x : Y → ℂ) (hx : Function.Injective x)
    (h : ∀ i, star (x i) = x i) :
    (allComparisons x).card ≤ 2 * Fintype.card Y ^ 3 := by
  classical
  have hs (a b : Y) : (x b - x a)^2 = (‖x b - x a‖ : ℂ)^2 := by
    have hc : star (x b - x a) = x b - x a := by rw [star_sub, h, h]
    rw [Complex.star_def] at hc
    rw [← Complex.mul_conj', hc, sq]
  have hsign (a b c d : Y) (hm : ((a,b),(c,d)) ∈ allComparisons x) :
      x c - x a = x d - x b ∨ x c - x a = -(x d - x b) := by
    have he : ‖x c - x a‖ = ‖x d - x b‖ := ((mem_allComparisons hx).mp hm).2
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hs, hs, he]
  let code : ((Y × Y) × (Y × Y)) → Y × Y × Y × Bool := fun s =>
    (s.1.1, s.1.2, s.2.1, decide (x s.2.1 - x s.1.1 = x s.2.2 - x s.1.2))
  have hinj : Set.InjOn code (allComparisons x : Set ((Y × Y) × (Y × Y))) := by
    rintro ⟨⟨a,b⟩,c,d⟩ hd ⟨⟨a',b'⟩,c',e⟩ he hh
    simp only [code, Prod.mk.injEq, decide_eq_decide] at hh
    rcases hh with ⟨rfl,rfl,rfl,hh⟩
    have hde : d = e := by
      apply hx
      apply (sub_left_inj (a := x b)).mp
      by_cases hpos : x c - x a = x d - x b
      · exact hpos.symm.trans (hh.mp hpos)
      · exact neg_inj.mp (((hsign a b c d hd).resolve_left hpos).symm.trans
          ((hsign a b c e he).resolve_left (mt hh.mpr hpos)))
    rw [hde]
  calc
    _ ≤ (univ : Finset (Y × Y × Y × Bool)).card :=
      card_le_card_of_injOn code (fun _ _ => mem_univ _) hinj
    _ = _ := by simp only [card_univ, Fintype.card_prod, Fintype.card_bool]; ring

/-- The scale and full comparison count force a nonreal point, with no
extra hypothesis about the number of distances or the conjugation action. -/
theorem nonreal_of_box_count (x : Y → ℂ) (hx : Function.Injective x)
    {q : ℝ} (hq : 4 ≤ q) (hn : 2 ≤ (Fintype.card Y:ℝ))
    (hT : q^(100000000:ℕ) ≤ (log (2*(Fintype.card Y:ℝ)))^(1/1000:ℝ))
    (hc : (Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ)) /
      exp (60000000*log q) ≤ ((allComparisons x).card:ℝ)) :
    ∃ i, star (x i) ≠ x i := by
  by_contra! h
  have hcard : ((allComparisons x).card:ℝ) ≤ 2 * (Fintype.card Y:ℝ)^3 := by
    exact_mod_cast card_allComparisons_le_of_star_eq x hx h
  let n := (Fintype.card Y : ℝ)
  let L := log (2*n)
  have hn₀ : 0 < n := by unfold n; linarith only [hn]
  have hq₀ : 0 < q := by linarith only [hq]
  have hl : 0 < L := log_pos (by unfold n; linarith only [hn])
  have hlog := log_le_log (pow_pos hq₀ 100000000) hT
  rw [log_pow, Nat.cast_ofNat, log_rpow hl] at hlog
  clear hT
  have h₀ : 2 * exp (60000000*log q) < L := by
    rw [← log_lt_log_iff (by positivity) hl, log_mul (by norm_num) (exp_pos _).ne', log_exp]
    have h₂ := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ q)
    have h₁ := log_pos (by linarith : 1 < q)
    linarith only [hlog, h₂, h₁]
  have h₃ : n^3 * L ≤ 2 * n^3 * exp (60000000*log q) :=
    (div_le_iff₀ (exp_pos _)).mp (hc.trans hcard)
  rw [mul_comm 2, mul_assoc] at h₃
  exact (mul_lt_mul_of_pos_left h₀ (pow_pos hn₀ 3)).not_ge h₃

end PriceEntropy
