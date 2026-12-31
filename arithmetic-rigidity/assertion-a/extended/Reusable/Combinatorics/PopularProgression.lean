module

public import Reusable.Combinatorics.ManySums
public import Reusable.Combinatorics.DyadicColor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Long signed boxes in a double difference set

A quantitative almost-period lemma followed by repeated doubling yields
a coloring. Differences selected within color classes may be combined
with arbitrary signed coefficients up to a prescribed binary length.
-/

public section
open scoped Pointwise
open Real
namespace Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem card_add_difference (X : Finset G) (hx : X.Nonempty) {K : ℝ}
    (hk : ((X-X).card : ℝ) ≤ K * X.card) :
    ((X + (X-X)).card : ℝ) ≤ K ^ 3 * X.card := by
  have hp : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hx)
  have hpr := NNRat.cast_mono (K := ℝ)
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hx X 2 1)
  have hpow (t : ℚ≥0) (n : ℕ) : ((t ^ n : ℚ≥0) : ℝ) = (t : ℝ) ^ n :=
    map_pow (NNRat.castHom ℝ) t n
  simp only [two_nsmul,one_nsmul,NNRat.cast_natCast, NNRat.cast_mul, hpow, NNRat.cast_div] at hpr
  rw [← add_sub_assoc]
  refine hpr.trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hp.le)
    ((div_le_iff₀ hp).mpr hk) _) hp.le

private theorem empirical_budget {m κ s : ℝ} (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (hs : 8192 * m^2 * (κ + log m) ≤ s) :
    4 * exp (-(s * (1/(8*m))^2 / 8)) * exp κ ^ 3 ≤ 1 / (8*m) := by
  have mp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hl : 0 ≤ log m := log_nonneg hm
  have h : 16 * (κ + log m) ≤ s * (1/(8*m))^2 / 8 := by
    field_simp
    linarith only [hs]
  have hlog : log 32 ≤ (13 : ℝ) := by
    have ha : log 2 ≤ (1 : ℝ) := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show (32:ℝ) = 2^5 by norm_num,log_pow]
    push_cast
    linarith only [ha]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = exp (log 32 + log m + -(s * (1/(8*m))^2 / 8) + 3 * κ) := by
      rw [exp_add,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<32),exp_log mp,
        show (3:ℝ) * κ = (3:ℕ) * κ by norm_num,exp_nat_mul]
      ring
    _ ≤ 1 := exp_le_one_iff.mpr (by linarith only [hlog,hκ,hl,h])

/-- If the difference ratio is at most exp κ, a subset of relative
size at least exp (−8194 m² κ (κ + log m)) has all m-fold sums
of differences inside the original double difference set. -/
theorem exists_many_sums_of_small_difference (X : Finset G) {κ : ℝ} (m : ℕ)
    (hx : X.Nonempty) (hκ : 1 ≤ κ) (hm : 0 < m)
    (hk : ((X-X).card : ℝ) ≤ exp κ * X.card) :
    ∃ U : Finset G, U.Nonempty ∧ U ⊆ X ∧
      (X.card : ℝ) ≤ exp (8194 * (m:ℝ)^2 * κ * (κ + log m)) * U.card ∧
      m • (U-U) ⊆ (2 : ℕ) • (X-X) := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl : 0 ≤ log (m:ℝ) := log_nonneg h₁
  have hp : 0 < κ := zero_lt_one.trans_le hκ
  let s := ⌈8192 * (m:ℝ)^2 * (κ + log m)⌉₊
  let ε := 1 / (8 * (m:ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₁]
  have hεm : 4 * (m:ℝ) * ε < 1 := by
    unfold ε
    field_simp
    norm_num
  have hs : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hsize : 4 * exp (-((s : ℝ) * ε^2 / 8)) * (X + (X-X)).card ≤ ε * X.card := by
    refine (mul_le_mul_of_nonneg_left (card_add_difference X hx hk) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (empirical_budget h₁ hκ (Nat.le_ceil _)) (Nat.cast_nonneg _)
  obtain ⟨U,hU,hu,hc,hv⟩ := exists_many_sums_subset X hx m s hs hε hε' hεm hk hsize
  refine ⟨U,hU,hu,hc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)),hv⟩
  have ht : (s : ℝ) < 8192 * (m:ℝ)^2 * (κ + log m) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₂ : 1 ≤ (m:ℝ)^2 * (κ + log m) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) (by linarith only [hκ,hl])
  have h₃ : 2 ≤ exp κ := by linarith only [hκ,add_one_le_exp κ]
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ exp κ ^ s)).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ht.le hp.le, mul_le_mul_of_nonneg_right h₂ hp.le]

/-- A common coloring for signed boxes. Choose r pairs of equal colors
independently, allowing repetitions and different colors between pairs.
Every combination of their differences with coefficients of absolute
value below 2^b belongs to the double difference set. -/
theorem exists_color_signed_sum_of_small_difference (X : Finset G) {κ : ℝ} (r b : ℕ)
    (hx : X.Nonempty) (hκ : 1 ≤ κ) (hr : 0 < r) (hb : 0 < b)
    (hk : ((X-X).card : ℝ) ≤ Real.exp κ * X.card) :
    ∃ c : G → Fin b → G,
      ((X.image c).card : ℝ) ≤ Real.exp
        (100000 * (r:ℝ)^2 * (b:ℝ)^3 * (κ + Real.log (2*r*b:ℝ)) ^ 2) ∧
      ∀ (x y : Fin r → G) (n : Fin r → ℤ), (∀ i, x i ∈ X) → (∀ i, y i ∈ X) →
        (∀ i, c (x i) = c (y i)) → (∀ i, |n i| < (2 : ℤ)^b) →
        ∑ i, n i • (x i - y i) ∈ (2 : ℕ) • (X-X) := by
  have hm : 0 < 2*r*b := by positivity
  obtain ⟨U,hU,hu,hc,ha⟩ := exists_many_sums_of_small_difference X (2*r*b) hx hκ hm hk
  obtain ⟨c,hn,hs⟩ := exists_color_signed_sum X U r b hU hu hk hc ha
  refine ⟨c,hn.trans ?_,hs⟩
  have h₁ : 1 ≤ (2*r*b : ℝ) := by exact_mod_cast hm
  let t := κ + log (2*r*b:ℝ)
  have ht : κ ≤ t := le_add_of_nonneg_right (log_nonneg h₁)
  have ht₁ := hκ.trans ht
  have h₂ : κ ≤ (2*r*b:ℝ)^2 * t^2 :=
    ht.trans (le_trans (le_self_pow₀ ht₁ (by decide : 2 ≠ 0))
      (le_mul_of_one_le_left (sq_nonneg t) (one_le_pow₀ h₁)))
  have h₃ : (2*r*b:ℝ)^2 * κ * t ≤ (2*r*b:ℝ)^2 * t^2 := by
    rw [mul_assoc, sq t]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (zero_le_one.trans ht₁))
      (sq_nonneg _)
  rw [← exp_nat_mul,← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  change (b:ℝ) * (5 * κ + 8194 * (2*r*b:ℝ)^2 * κ * t) ≤
    100000 * (r:ℝ)^2 * (b:ℝ)^3 * t^2
  have h₄ := Nat.cast_nonneg (α := ℝ) b
  linarith only [mul_le_mul_of_nonneg_left h₂ h₄,mul_le_mul_of_nonneg_left h₃ h₄,
    show 0 ≤ (r:ℝ)^2 * (b:ℝ)^3 * t^2 by positivity]

end Finset
