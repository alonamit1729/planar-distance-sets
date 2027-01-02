module

public import Erdos89.Boxes

@[expose] public section

/-!
# Passing between the uniform bound, big O, and counterexample sequences

The normalization uses log(2n). The ratio is only used for nonempty sets.
The bounds on the finite initial interval are explicit.
-/

noncomputable section

open Filter Finset Asymptotics
open scoped Topology Classical

namespace Erdos89

theorem log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < n from hn)

theorem log_le_L {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ L n := by
  exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
  apply Real.log_pos
  have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

theorem L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr

theorem L_le_log {n : ℕ} (hn : 2 ≤ n) : L n ≤ 2 * Real.log (n : ℝ) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold L
  rw [Real.log_mul (by norm_num) (by positivity), two_mul]
  exact add_le_add_left (Real.log_le_log (by norm_num) h) _

theorem sqrt_L_le {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (L n) ≤ 2 * Real.sqrt (Real.log n) := by
  have hp := log_pos hn
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hp.le]
  linarith [L_le_log hn]

theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))

theorem tendsto_W : Tendsto W atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L

theorem ratio_nonneg (P : Finset ℂ) : 0 ≤ ratio P := by
  unfold ratio
  positivity

theorem ratio_le_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    ratio P ≤ b ↔ (distinctDistances P : ℝ) ≤ b * P.card / Real.sqrt (L P.card) := by
  unfold ratio
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (Real.sqrt_pos.2 (L_pos hp))]

theorem le_ratio_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    b ≤ ratio P ↔ b * P.card / Real.sqrt (L P.card) ≤ (distinctDistances P : ℝ) := by
  unfold ratio
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (Real.sqrt_pos.2 (L_pos hp))]

theorem ratio_subset {P Q : Finset ℂ} (hs : Q ⊆ P) (hQ : 1 ≤ Q.card) :
    ratio Q * (Q.card : ℝ) ≤ ratio P * P.card := by
  have hc := card_le_card hs
  have hp := hQ.trans hc
  unfold ratio
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul (by exact_mod_cast distinctDistances_mono hs)
    (Real.sqrt_le_sqrt (L_mono hQ hc)) (Real.sqrt_nonneg _) (by positivity)

theorem ratio_subset_lt {P Q : Finset ℂ} {a b : ℝ} (hs : Q ⊆ P)
    (hQ : 1 ≤ Q.card) (ha : a * P.card ≤ (Q.card : ℝ))
    (hb : 0 ≤ b) (hr : ratio P < a * b) : ratio Q < b := by
  have hp := hQ.trans (card_le_card hs)
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ _)
  calc
    _ ≤ _ := ratio_subset hs hQ
    _ < (a*b) * P.card := mul_lt_mul_of_pos_right hr (by positivity)
    _ = b * (a * P.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha hb

/-- Extend a positive asymptotic estimate to every finite set of size ≥ 2.
The first interval uses the existence of at least one nonzero distance. -/
theorem uniform_of_eventual {X : Type*} [MetricSpace X] {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card = n →
      b * n / Real.sqrt (Real.log n) ≤ (distinctDistances P : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset X, 2 ≤ P.card →
      c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let a := Real.sqrt (Real.log 2) / ((N : ℝ) + 1)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min b a, lt_min hb ha, fun P hp => ?_⟩
  have hs : 0 < Real.sqrt (Real.log P.card) := Real.sqrt_pos.mpr (log_pos hp)
  by_cases he : N ≤ P.card
  · exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left b a) (Nat.cast_nonneg P.card)) hs.le)
      (hN _ he P rfl)
  · have hd : (1 : ℝ) ≤ distinctDistances P := by
      exact_mod_cast (show 1 ≤ distinctDistances P from distinctDistances_pos hp)
    apply le_trans _ hd
    rw [div_le_iff₀ hs, one_mul]
    calc
      _ ≤ a * ((N : ℝ) + 1) :=
        mul_le_mul (min_le_right _ _) (by
          have hle : (P.card : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_ge he)
          linarith) (by positivity) ha.le
      _ = Real.sqrt (Real.log 2) := div_mul_cancel₀ _ (by positivity)
      _ ≤ _ := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast hp))

theorem planar_iff_bigO : PlanarBound ↔ ErdosBound := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    obtain ⟨P,hP,hD⟩ := exists_minimal Plane n
    have hpos := log_pos hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) /
      Real.sqrt (Real.log n) by positivity), Nat.abs_cast]
    rw [le_inv_mul_iff₀ hc, ← mul_div_assoc, ← hD, ← hP]
    exact h P (hP.symm ▸ hn)
  · intro h
    obtain ⟨C,hC,h⟩ := Asymptotics.IsBigO.exists_pos h
    apply uniform_of_eventual (inv_pos.mpr hC)
    filter_upwards [h.bound, eventually_ge_atTop (2 : ℕ)] with n hh hn
    intro P hP
    have hpos := log_pos hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) /
      Real.sqrt (Real.log n) by positivity), Nat.abs_cast] at hh
    rw [mul_div_assoc, inv_mul_le_iff₀ hC]
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [← hP]
    exact_mod_cast minimal_le P

theorem complex_of_ratio {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → b ≤ ratio P) :
    ComplexBound := by
  apply uniform_of_eventual (half_pos hb)
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hh hn
  intro P hP
  have hc := hh P hP
  subst n
  have hs := Real.sqrt_pos.mpr (log_pos hn)
  rw [div_le_iff₀ hs]
  have h' := (le_div_iff₀ (show 0 < (P.card : ℝ) by positivity)).mp hc
  have hh' := mul_le_mul_of_nonneg_left (sqrt_L_le hn) (Nat.cast_nonneg (distinctDistances P))
  linarith only [h',hh']

theorem counterexamples (h : ¬ComplexBound) : ∃ P : ℕ → Finset ℂ, BadSequence P := by
  have bad (i : ℕ) : ∃ P : Finset ℂ, i ≤ P.card ∧ ratio P < ((i : ℝ) + 1)⁻¹ := by
    by_contra! hi
    apply h
    apply complex_of_ratio (show (0 : ℝ) < ((i : ℝ)+1)⁻¹ by positivity)
    filter_upwards [eventually_ge_atTop i] with n hn
    exact fun P hp => hi P (hp.symm ▸ hn)
  choose P hP hr using bad
  refine ⟨P,tendsto_atTop_mono hP tendsto_id, ?_⟩
  have hu : Tendsto (fun i : ℕ => ((i : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => ratio_nonneg (P i)) (fun i => (hr i).le)

end Erdos89
