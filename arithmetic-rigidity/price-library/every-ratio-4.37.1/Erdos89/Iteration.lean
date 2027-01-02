module

public import Erdos89.Asymptotics

@[expose] public section

/-!
# The iteration in §1.2

We fix a large *constant* B in the logarithmic parameter. At each step t is
halved, until B ≤ t ≤ 2B, where the terminal estimate has a fixed positive
lower bound. This avoids a second limiting sequence. The invariant for sizes
is n(t) ≥ n₀ (1 − C/t⁴). It holds initially and is preserved because the
allowance for losses grows by a factor of sixteen in the next step.
-/

noncomputable section
open Filter Finset
open scoped Topology Classical

namespace Erdos89

/-- Uniform control of the double logarithm on every subset of fixed density. -/
theorem dense_card {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a * n ≤ (m : ℝ) → 2 ≤ m ∧ W n ≤ 2 * W m := by
  filter_upwards [eventually_ge_atTop 1, tendsto_L.eventually (eventually_ge_atTop (-2 * Real.log a)),
    tendsto_W.eventually (eventually_ge_atTop (2 * Real.log 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 / a))]
    with n hn hl hw hlarge
  intro m hm
  have hm' : 2 ≤ m := by
    have h : (2 : ℝ) ≤ m := ((div_le_iff₀' ha).mp hlarge).trans hm
    exact_mod_cast h
  refine ⟨hm', ?_⟩
  have hlog : Real.log a + L n ≤ L m := by
    unfold L
    rw [← Real.log_mul ha.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith
  have hl' : L n ≤ 2 * L m := by linarith
  have hu := Real.log_le_log (L_pos hn) hl'
  rw [Real.log_mul (by norm_num) (L_pos (by omega : 1 ≤ m)).ne'] at hu
  change W n ≤ Real.log 2 + W m at hu
  change 2 * Real.log 2 ≤ W n at hw
  linarith

theorem initial_degree {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 100 * W n ^ 2 ≤ (δ * W n) ^ 3 := by
  filter_upwards [tendsto_W.eventually (eventually_ge_atTop (100 / δ ^ 3))] with n hn
  have h : 100 ≤ W n * δ ^ 3 := (div_le_iff₀ (by positivity)).mp hn
  calc
    _ ≤ (W n * δ ^ 3) * W n ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

/-- A cutoff for the loss bound and improvement, with a prescribed floor. -/
theorem step_cutoff {δ₀ C : ℝ} (_hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (y : ℝ) :
    ∃ B : ℝ, 0 < B ∧ y ≤ B ∧
      (∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2) ∧
      (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
        ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
          InBox Q (Real.exp (t / 2)) ((t / 2) ^ 3)) := by
  obtain ⟨x,hx⟩ := eventually_atTop.1 himp
  let B := max (max x y) (max 1 (2*C))
  have hB : 1 ≤ B := le_trans (le_max_left ..) (le_max_right ..)
  refine ⟨B,by linarith, (le_max_right x y).trans (le_max_left ..), ?_, fun t ht => hx t (le_trans (le_trans
    (le_max_left x y) (le_max_left ..)) ht)⟩
  intro t ht
  have ht₁ := hB.trans ht
  have ht₂ : 2*C ≤ t := le_trans (le_trans (le_max_right ..) (le_max_right ..)) ht
  have hp : t ≤ t ^ 4 := le_self_pow₀ ht₁ (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Select a common cutoff. Above B the two input theorems hold and the
cumulative loss allowance C/t⁴ is at most one half. -/
theorem common_cutoff {δ₀ C : ℝ} (hC : 0 ≤ C)
    (himp : Improvement δ₀ C) (hterm : Terminal δ₀) :
    ∃ B : ℝ, 0 < B ∧
      (∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2) ∧
      (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
        ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
          InBox Q (Real.exp (t / 2)) ((t / 2) ^ 3)) ∧
      (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t →
        Real.exp (-(Real.exp t) ^ 110) ≤ ratio P) := by
  obtain ⟨y,hy⟩ := eventually_atTop.1 hterm
  obtain ⟨B,hB,hBy,loss,step⟩ := step_cutoff hC himp y
  exact ⟨B,hB,loss,step,fun t ht => hy t (hBy.trans ht)⟩

/-- If a step retains the prescribed proportion, the larger allowance at t/2
absorbs all losses already incurred and this new one. -/
theorem transport_size {s m q C t : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hc : C / t ^ 4 ≤ 1/2)
    (h : s * (1 - C / t ^ 4) ≤ m)
    (step : m * (1 - C / t ^ 4) ≤ q) :
    s * (1 - C / (t / 2) ^ 4) ≤ q := by
  have hc' : 0 ≤ C / t ^ 4 := by positivity
  have he : C / (t / 2) ^ 4 = 16 * (C / t ^ 4) := by ring
  rw [he]
  calc
    _ ≤ s * ((1 - C / t ^ 4) * (1 - C / t ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ hs
      nlinarith only [hc',sq_nonneg (C / t ^ 4)]
    _ = s * (1 - C / t ^ 4) * (1 - C / t ^ 4) := by ring
    _ ≤ m * (1 - C / t ^ 4) := mul_le_mul_of_nonneg_right h (by linarith)
    _ ≤ q := step

/-- Finite descent. The trigger for the next step depends on the current
cardinality, so its hypotheses are checked afresh for each subset. -/
theorem descend {P : Finset ℂ} {δ₀ C B t₀ s : ℝ}
    (hB : 0 < B) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (loss : ∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2)
    (step : ∀ t : ℝ, B ≤ t → ∀ Q : Finset ℂ, Admissible Q δ₀ t → ratio Q ≤ 1/2 →
      ∃ R ⊆ Q, (Q.card : ℝ) * (1 - C / t ^ 4) ≤ R.card ∧
        InBox R (Real.exp (t / 2)) ((t / 2) ^ 3))
    (valid : ∀ Q ⊆ P, s / 2 ≤ (Q.card : ℝ) →
      2 ≤ Q.card ∧ t₀ ≤ δ₀ * W Q.card ∧ ratio Q ≤ 1/2)
    {t : ℝ} (ht : B ≤ t) (hu : t ≤ t₀)
    {Q : Finset ℂ} (hq : Q ⊆ P) (hn : s * (1 - C / t ^ 4) ≤ Q.card)
    (hbox : InBox Q (Real.exp t) (t ^ 3)) :
    ∃ R ⊆ P, s / 2 ≤ (R.card : ℝ) ∧
      ∃ u : ℝ, B ≤ u ∧ u ≤ 2 * B ∧ Admissible R δ₀ u := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t/B) (show (1 : ℝ) < 2 by norm_num)
  have bound : t ≤ 2 ^ k * B := ((div_lt_iff₀ hB).mp hk).le
  clear hk
  induction k generalizing t Q with
  | zero =>
    have hhalf : s / 2 ≤ (Q.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (loss t ht) hs
      linarith
    obtain ⟨h2,hw,_⟩ := valid Q hq hhalf
    rw [pow_zero,one_mul] at bound
    exact ⟨Q,hq,hhalf,t,ht,by linarith,h2,hu.trans hw,hbox⟩
  | succ k ih =>
    have hhalf : s / 2 ≤ (Q.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (loss t ht) hs
      linarith
    obtain ⟨h2,hw,hr⟩ := valid Q hq hhalf
    have hadm : Admissible Q δ₀ t := ⟨h2,hu.trans hw,hbox⟩
    by_cases stop : t ≤ 2 * B
    · exact ⟨Q,hq,hhalf,t,ht,stop,hadm⟩
    obtain ⟨R,hrq,hrn,hrb⟩ := step t ht Q hadm hr
    rw [pow_succ] at bound
    exact ih (t := t/2) (by linarith) (by linarith) (hrq.trans hq)
      (transport_size hs hC (loss t ht) hn hrn) hrb (by linarith)

end Erdos89
