module

public import Application.EntropyScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the finite errors with the sum of strict gaps

The endpoint coefficient and the constant in the affine estimate are kept
separate. The number of blocks and all the scales may vary along a filter.
-/

public section

open Real Finset Filter Asymptotics

namespace PriceEntropy

/-- Summed prediction penalty at noise scale `exp (J/8)`. The radii bound
the error of the noiseless centers, and `h` counts real past dimensions. -/
theorem sum_prediction_le {r : ℕ} {J C₀ : ℝ} {ρ τ : ℕ → ℝ} {h : ℕ → ℕ}
    (hρ : ∀ n < r, 0 ≤ ρ n ∧ ρ n ≤ C₀ * exp (-2 * J))
    (hτ : ∀ n < r, 0 ≤ τ n ∧ τ n ≤ exp (-2 * J))
    (hh : ∀ n < r, (h n : ℝ) ≤ 8 * r) :
    (∑ n ∈ range r, ((ρ n / exp (J / 8)) ^ 2 + τ n ^ 2 * h n)) ≤
      r * (C₀ ^ 2 * exp (-17 * J / 4) + 8 * r * exp (-4 * J)) := by
  have hsq (x : ℝ) : exp x ^ 2 = exp (x+x) := by rw [sq, exp_add]
  conv_rhs =>
    rw [← nsmul_eq_mul]
    lhs
    rw [← card_range r]
  apply sum_le_card_nsmul
  intro n hn
  have hi := mem_range.mp hn
  obtain ⟨hp,hp'⟩ := hρ n hi
  obtain ⟨ht,ht'⟩ := hτ n hi
  apply add_le_add
  · calc
      _ ≤ (C₀ * exp (-2 * J) / exp (J / 8)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hp (exp_pos _).le)
          (div_le_div_of_nonneg_right hp' (exp_pos _).le) _
      _ = _ := by
        rw [mul_div_assoc, ← exp_sub, mul_pow, hsq, show
          -2 * J - J / 8 + (-2 * J - J / 8) = -17 * J / 4 by ring]
  · calc
      _ ≤ exp (-2 * J) ^ 2 * (8 * r) :=
        mul_le_mul (pow_le_pow_left₀ ht ht' _) (hh n hi) (by positivity) (by positivity)
      _ = _ := by rw [hsq, show -2 * J + -2 * J = -4 * J by ring, mul_comm]

private theorem prediction_rate_le {Q J r : ℝ} (C₀ : ℝ) (hQ : 1 ≤ Q)
    (hr : r ≤ 10 * Q ^ 2) (hJ : Q ^ 12 ≤ J) :
    C₀ ^ 2 * exp (-17 * J / 4) + 8 * r * exp (-4 * J) ≤
      (C₀ ^ 2 + 80) * exp (-3 * J) := by
  have hJ₀ := (sq_nonneg Q).trans ((pow_le_pow_right₀ hQ (by decide : 2 ≤ 12)).trans hJ)
  have hr' : r ≤ 10 * exp J := by
    have hq : Q ^ 2 ≤ J := (pow_le_pow_right₀ hQ (by decide : 2 ≤ 12)).trans hJ
    linarith only [hr, hq, add_one_le_exp J]
  rw [add_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  · calc
      _ ≤ 8 * (10 * exp J) * exp (-4 * J) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr' (by norm_num)) (exp_pos _).le
      _ = 80 * (exp J * exp (-4 * J)) := by ring
      _ = _ := by rw [← exp_add, show J + -4 * J = -3 * J by ring]

private theorem fixed_cost_le {A U : ℝ} (C c : ℝ) (ha : 1 ≤ A) (hu : 0 ≤ U) :
    (2 + c) * A + 5 * log C + 3 * U + 35 ≤
      (40 + |c| + 5 * |log C|) * (A + U) := by
  have hc : c * A ≤ |c| * (A + U) :=
    mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
  have hl : log C ≤ |log C| * (A + U) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  linarith

variable {ι : Type*} {l : Filter ι} {Q A V J Δ : ι → ℝ} {r : ι → ℕ}

/-- The explicit upper envelope of the affine cost, endpoint bound and
prediction penalty is eventually strictly smaller than any positive fixed
gap times the block count. No lower bound on the block count is needed. -/
theorem eventually_obstruction_rate_lt (C c C₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hQ : Tendsto Q l atTop) (ha : ∀ᶠ i in l, 1 ≤ A i)
    (hV : ∀ᶠ i in l, Q i ^ 30 ≤ V i)
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * Q i ^ 2)
    (hJ : ∀ᶠ i in l, Q i ^ 12 ≤ J i)
    (hA : (fun i => A i + log (V i)) =o[l] fun i => (r i : ℝ))
    (hΔ : Δ =o[l] fun i => (r i : ℝ)) :
    ∀ᶠ i in l, (2 + c) * A i + 5 * log C + 3 * log (V i) + 35 + Δ i / 2 +
      r i * (C₀ ^ 2 * exp (-17 * J i / 4) + 8 * r i * exp (-4 * J i)) < r i * δ := by
  let M := 40 + |c| + 5 * |log C|
  have hM : 0 < M := by unfold M; positivity
  have ht : Tendsto J l atTop := by
    apply tendsto_atTop_mono' l _ hQ
    filter_upwards [hQ.eventually (eventually_ge_atTop 1), hJ] with i hqi hji
    simpa only [pow_one] using (pow_le_pow_right₀ hqi (by decide : 1 ≤ 12)).trans hji
  have he : Tendsto (fun i => (C₀ ^ 2 + 80) * exp (-3 * J i)) l (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_exp_atBot.comp
      (ht.const_mul_atTop_of_neg (by norm_num : (-3 : ℝ) < 0))).const_mul (C₀ ^ 2 + 80)
  filter_upwards [hQ.eventually (eventually_ge_atTop 1), ha, hV, hr, hJ,
    hA.bound (one_pos : (0 : ℝ) < 1),
    hA.bound (show 0 < δ / 4 / M by positivity),
    hΔ.bound (show 0 < δ / 2 by positivity),
    he.eventually_lt_const (show 0 < δ / 2 by positivity)]
    with i hqi hai hvi hri hji hr₀ hai' hdi hei
  have hl : 0 ≤ log (V i) := log_nonneg ((one_le_pow₀ hqi).trans hvi)
  have hnn : 0 ≤ A i + log (V i) := by linarith
  have hrn : 0 ≤ (r i : ℝ) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg hrn, one_mul] at hr₀ hai' hdi
  have hrp : 0 < (r i : ℝ) := by linarith only [hr₀, hai, hl]
  have hf : (2+c) * A i + 5 * log C + 3 * log (V i) + 35 ≤ δ / 4 * r i := by
    apply (fixed_cost_le C c hai hl).trans
    change M * _ ≤ _
    apply (mul_le_mul_of_nonneg_left hai' hM.le).trans
    rw [← mul_assoc, mul_div_cancel₀ _ hM.ne']
  have hd : Δ i ≤ δ / 2 * (r i : ℝ) := (le_abs_self _).trans hdi
  have hp := mul_lt_mul_of_pos_left ((prediction_rate_le C₀ hqi hri hji).trans_lt hei) hrp
  linarith only [hf, hd, hp]

/-- Strict reverse of the scalar inequality obtained by combining the
affine estimate with the Gaussian lower bound. The conclusion is uniform
over all prediction radii, operator bounds and past dimensions satisfying
the indicated estimates, including arrays chosen after the scales. -/
theorem eventually_obstruction_loss_lt (C c C₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hQ : Tendsto Q l atTop) (ha : ∀ᶠ i in l, 1 ≤ A i)
    (hV : ∀ᶠ i in l, Q i ^ 30 ≤ V i)
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * Q i ^ 2)
    (hJ : ∀ᶠ i in l, Q i ^ 12 ≤ J i)
    (hA : (fun i => A i + log (V i)) =o[l] fun i => (r i : ℝ))
    (hΔ : Δ =o[l] fun i => (r i : ℝ)) :
    ∀ᶠ i in l, ∀ ρ τ : ℕ → ℝ, ∀ h : ℕ → ℕ,
      (∀ n < r i, 0 ≤ ρ n ∧ ρ n ≤ C₀ * exp (-2 * J i)) →
      (∀ n < r i, 0 ≤ τ n ∧ τ n ≤ exp (-2 * J i)) →
      (∀ n < r i, (h n : ℝ) ≤ 8 * r i) →
      2 * A i + 5 * log C + 3 * log (V i) + 35 + Δ i / 2 + c * A i +
        (∑ n ∈ range (r i), ((ρ n / exp (J i / 8)) ^ 2 + τ n ^ 2 * h n)) < r i * δ := by
  filter_upwards [eventually_obstruction_rate_lt C c C₀ hδ hQ ha hV hr hJ hA hΔ] with i hi
  intro ρ τ h hρ hτ hh
  linarith only [hi, sum_prediction_le hρ hτ hh]

private theorem log_lower_of_scales {q v : ℝ} {n : ℕ}
    (hq : 2 ≤ q) (hv : q ^ 30 ≤ v) (hl : v ≤ log (2 * (n : ℝ)) ^ (2/25 : ℝ)) :
    q ≤ log (2 * (n : ℝ)) := by
  have hq' : 1 ≤ q := by linarith
  have hqv : q ≤ v := by
    simpa only [pow_one] using (pow_le_pow_right₀ hq' (by decide : 1 ≤ 30)).trans hv
  have h₀ : 0 ≤ log (2 * (n : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with he | hp
    · simp [he]
    have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hp
    exact log_nonneg (by linarith)
  have h₁ : 1 ≤ log (2 * (n : ℝ)) := by
    by_contra! he
    have h := rpow_le_rpow h₀ he.le (by norm_num : (0 : ℝ) ≤ 2/25)
    rw [one_rpow] at h
    linarith only [h, hqv, hl, hq]
  exact (hqv.trans hl).trans ((rpow_le_rpow_of_exponent_le h₁
    (by norm_num : (2/25 : ℝ) ≤ 1)).trans_eq (rpow_one _))

/-- On the obstruction scales the endpoint entropy estimate applies at the
manuscript cutoff. Both `8 * C` for spatial incidence and the larger cutoff
for the affine bound with middle-geometry constant `(8 * C)^2` are covered.
Here `n` is a cardinality. Its divergence follows from the other scales. -/
theorem eventually_obstruction_scale (C : ℝ) {n : ι → ℕ}
    (hQ : Tendsto Q l atTop) (ha : ∀ᶠ i in l, 1 ≤ A i)
    (hV : ∀ᶠ i in l, Q i ^ 30 ≤ V i)
    (hVL : ∀ᶠ i in l, V i ≤ log (2 * (n i : ℝ)) ^ (2/25 : ℝ))
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * Q i ^ 2)
    (hA : (fun i => A i + log (V i)) =o[l] fun i => (r i : ℝ)) :
    ∀ᶠ i in l, let K := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
               2 ≤ (n i : ℝ) ∧ 8 * C ≤ K ∧ (8 * ((8 * C) ^ 2)) ^ 2 ≤ K ∧
                 1 ≤ A i ∧ A i ≤ log K / 6 ∧
                 12 * log (2 * log (2 * (n i : ℝ))) ≤ log K := by
  let L i := log (2 * (n i : ℝ))
  have hq := hQ.eventually (eventually_ge_atTop 2)
  have hL : ∀ᶠ i in l, Q i ≤ L i := by
    filter_upwards [hq, hV, hVL] with i hqi hvi hli
    exact log_lower_of_scales hqi hvi hli
  have hn : Tendsto (fun i => (n i : ℝ)) l atTop := by
    apply tendsto_atTop_mono' l _ (hQ.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hL] with i hi
    have h : Q i ≤ 2 * (n i : ℝ) := hi.trans (log_le_self (by positivity))
    linarith
  have hs : A =o[l] fun i => L i ^ (3 / 20 : ℝ) := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hq, hL, ha, hV, hVL, hr, hA.bound (show 0 < ε / 10 by positivity)]
      with i hqi hli hai hvi hvli hri hai'
    have hq₁ : 1 ≤ Q i := by linarith
    have hl₁ := hq₁.trans hli
    have hl₀ := zero_le_one.trans hl₁
    have hv₀ : 0 ≤ log (V i) := log_nonneg ((one_le_pow₀ hq₁).trans hvi)
    have hri' : (r i : ℝ) ≤ 10 * L i ^ (3/20 : ℝ) := by
      apply hri.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ((pow_le_pow_right₀ hq₁ (by decide : 2 ≤ 30)).trans hvi).trans
        (hvli.trans (rpow_le_rpow_of_exponent_le hl₁ (by norm_num)))
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (r i) : 0 ≤ (r i : ℝ)),
      abs_of_nonneg (zero_le_one.trans hai),
      abs_of_nonneg (add_nonneg (zero_le_one.trans hai) hv₀),
      abs_of_nonneg (rpow_nonneg hl₀ _)] at hai' ⊢
    linarith only [hai', hv₀, mul_le_mul_of_nonneg_left hri' hε.le]
  let D := (8 * ((8 * C) ^ 2)) ^ 2
  filter_upwards [eventually_entropy_scale_conditions (max C (D / 8)) hn hs, ha] with i hi hai
  obtain ⟨hni,hki,hai',hli⟩ := hi
  refine ⟨hni, ?_, ?_, hai, hai', hli⟩
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hki
  · change D ≤ _
    linarith only [hki, le_max_right C (D / 8)]

end PriceEntropy
