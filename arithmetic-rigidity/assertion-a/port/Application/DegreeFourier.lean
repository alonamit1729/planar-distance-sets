module

public import Reusable.Analysis.FourierCover
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A discrete alternative to the Gaussian inversion step of §8.6

Use the empirical law of all choices in the sum of progressions. Its
support can have repeated points. The covering hypothesis places this
sum in translates of the thickened difference set. The Fourier bound
and the construction of that covering are separate inputs.
-/

public section
open Finset Filter Real WithLp
open scoped Pointwise RealInnerProductSpace
namespace PriceEntropy
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem many_powers_two {T : ℝ} {p : ℕ} (hp : 100 * d * T ≤ p) :
    exp (d * T) ≤ (2 : ℝ) ^ p := by
  rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul,exp_le_exp]
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at hl
  have hl' : 1 / 2 ≤ log 2 := by linarith only [hl]
  linarith only [hp,mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg p), Nat.cast_nonneg (α := ℝ) p]

/-- A finite form of (8.8). It suffices that the Fourier sum of the
progression choices cancels on the indicated band and that their images
are covered by `F` translates of the thickened, scaled label differences.
The other combinatorial hypothesis is the doubling bound from (8.3). -/
theorem degree_grid_log_card_of_fourier {α : Type*} [Fintype α] [Nonempty α]
    (X : Finset (Fin d → ℤ)) (F : Finset E) (v : α → E) {T Q B : ℝ} {p : ℕ}
    (hd : 0 < d) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hp : 100 * d * T ≤ p)
    (hX : ((X - X).card : ℝ) ≤ exp (Q ^ 100 / 100) * X.card)
    (hF : (F.card : ℝ) ≤ exp B)
    (hc : ∀ x, ∃ f ∈ F, ∃ b ∈ X - X,
      ‖v x - (f + toLp 2 fun k => (b k : ℝ) * exp (-T))‖ ≤ 10 * √d * exp (-T))
    (hf : ∀ u : E, exp (Q ^ 5200) ≤ ‖u‖ → ‖u‖ ≤ exp (2 * T) →
      ‖∑ x, Complex.exp (↑(2 * π * ⟪u, v x⟫) * Complex.I)‖ ≤
        (Fintype.card α : ℝ) / 2 ^ p) :
    d * T - (d * (Q ^ 5200 + log (d * (1 + 2 * π) * (10 * d))) + log 8 +
      B + Q ^ 100 / 100) ≤ log (X.card : ℝ) := by
  classical
  have hd₁ : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let C := F ×ˢ (X - X)
  let w (z : E × (Fin d → ℤ)) : E := z.1 + toLp 2 fun k => (z.2 k : ℝ) * exp (-T)
  have hg (x : α) : ∃ l ∈ C, ‖v x - w l‖ ≤ 10 * d * exp (-T) := by
    obtain ⟨f,hf',b,hb,h⟩ := hc x
    exact ⟨(f,b), mem_product.mpr ⟨hf',hb⟩, h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (Or.inr hd₁)) (by norm_num)) (exp_pos _).le)⟩
  choose label hl hb using hg
  have h := log_card_ge_of_fourier_cover v C label w hd hT
    (pow_nonneg (zero_le_one.trans hQ) 5200) (by linarith only [hd₁] : (2 : ℝ) ≤ 10 * d)
    (fun u lo hi => (hf u lo hi).trans (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (exp_pos _) (many_powers_two hp))) hl hb
  have hC : 0 < (C.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hl (Classical.arbitrary α)⟩)
  have hu : (C.card : ℝ) ≤ exp B * (exp (Q ^ 100 / 100) * X.card) := by
    unfold C
    rw [card_product, Nat.cast_mul]
    exact mul_le_mul hF hX (Nat.cast_nonneg _) (exp_pos _).le
  have hx : (X.card : ℝ) ≠ 0 := by
    intro he
    rw [he,mul_zero,mul_zero] at hu
    exact hC.not_ge hu
  have hh := log_le_log hC hu
  rw [log_mul (exp_pos _).ne' (mul_ne_zero (exp_pos _).ne' hx),
    log_mul (exp_pos _).ne' hx,log_exp,log_exp] at hh
  linarith only [h,hh]

private theorem degree_fourier_cost {r e b : ℕ} (hr : r ≠ 0) (hb : b ≤ 5202)
    {Q T D M B : ℝ}
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hm : 6 * M ≤ Q) (hT : 0 ≤ T)
    (hD : 0 ≤ D) (hd : D ≤ 40 * Q ^ 2)
    (hlarge : 2 * (50 + 640000 * (1 + 2 * π) + 2 * M) * Q ^ (5202 + e) ≤ T)
    (hB : B ≤ M * ((⌈3 * T / Q ^ (r + e + b)⌉₊ : ℝ) + 1) * Q ^ b) :
    D * (Q ^ 5200 + log (D * (1 + 2 * π) * (10 * D))) + log 8 +
      B + Q ^ 100 / 100 ≤ T / Q ^ e := by
  have hq := zero_lt_one.trans_le hQ
  have hm₀ := zero_lt_one.trans_le hM
  have hπ : 0 ≤ 1 + 2 * π := by positivity
  have hpow (l : ℕ) (h : l ≤ 5202) : Q ^ l ≤ Q ^ 5202 := pow_le_pow_right₀ hQ h
  have hlog : D * log (D * (1 + 2 * π) * (10 * D)) ≤ 640000 * (1 + 2 * π) * Q ^ 5202 := by
    refine (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) hD).trans ?_
    calc
      _ = 10 * (1 + 2 * π) * D ^ 3 := by ring
      _ ≤ 10 * (1 + 2 * π) * (40 * Q ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hd _) (by positivity)
      _ = 640000 * (1 + 2 * π) * Q ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow 6 (by decide)) (by positivity)
  have hterm : D * Q ^ 5200 ≤ 40 * Q ^ 5202 := by
    refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ Q ^ 5200)).trans_eq ?_
    rw [mul_assoc, ← pow_add]
  have hround : B ≤ 3 * M * T / Q ^ (r + e) + 2 * M * Q ^ b := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * T / Q ^ (r + e + b))
    refine hB.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left hh.le 1) hm₀.le) (by positivity : 0 ≤ Q ^ b)).trans_eq ?_)
    rw [show Q ^ (r + e + b) = Q ^ (r + e) * Q ^ b by rw [← pow_add]]
    field_simp
    ring
  have hbound : 3 * M * T / Q ^ (r + e) ≤ T / Q ^ e / 2 := by
    rw [div_right_comm T, div_le_div_iff₀ (by positivity) (by positivity),
      show Q ^ (r + e) = Q ^ r * Q ^ e by rw [← pow_add]]
    have hh : 6 * M ≤ Q ^ r := hm.trans (le_self_pow₀ hQ hr)
    linarith only [mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ T * Q ^ e)]
  have hbig : (50 + 640000 * (1 + 2 * π) + 2 * M) * Q ^ 5202 ≤ T / Q ^ e / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_right_comm,
      le_div_iff₀ (by positivity), mul_assoc, ← pow_add, mul_comm _ (2 : ℝ)]
    exact hlarge
  linarith only [hterm,hlog,hbig,hbound,hround, hpow 100 (by decide),
    mul_le_mul_of_nonneg_left (hpow b hb) hm₀.le,
    one_le_pow₀ hQ (n := 5202), log_le_self (by norm_num : (0:ℝ) ≤ 8)]

/-- Grid-size bound for a general choice of contraction scale.
If the logarithmic covering cost per level grows with power `b`,
the scale in the contraction exponent can be `Q ^ (r + e + b)`
for any positive slack `r` beyond the target saving `Q ^ e`. -/
theorem eventually_degree_grid_size_of_powers (r e b : ℕ) (hr : r ≠ 0) (hb : b ≤ 5202)
    (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, let Q := log L
      ∀ {d p : ℕ} {α : Type} [Fintype α] [Nonempty α]
        (X : Finset (Fin d → ℤ)) (F : Finset (EuclideanSpace ℝ (Fin d)))
        (v : α → EuclideanSpace ℝ (Fin d)) {T : ℝ},
        0 < d → (d : ℝ) ≤ 40 * Q ^ 2 → L ^ (1/20000 : ℝ) ≤ T → 100 * d * T ≤ p →
        ((X - X).card : ℝ) ≤ exp (Q ^ 100 / 100) * X.card →
        (F.card : ℝ) ≤ exp (M * ((⌈3 * T / Q ^ (r + e + b)⌉₊ : ℝ) + 1) * Q ^ b) →
        (∀ x, ∃ f ∈ F, ∃ b ∈ X - X,
          ‖v x - (f + toLp 2 fun k => (b k : ℝ) * exp (-T))‖ ≤ 10 * √d * exp (-T)) →
        (∀ u : EuclideanSpace ℝ (Fin d), exp (Q ^ 5200) ≤ ‖u‖ → ‖u‖ ≤ exp (2 * T) →
          ‖∑ x, Complex.exp (↑(2 * π * ⟪u, v x⟫) * Complex.I)‖ ≤
            (Fintype.card α : ℝ) / 2 ^ p) →
        d * T - T / Q ^ e ≤ log (X.card : ℝ) := by
  let C := 2 * (50 + 640000 * (1 + 2 * π) + 2 * M)
  have hm := zero_lt_one.trans_le hM
  have hc : 0 < C := by unfold C; positivity
  have ho := isLittleO_log_rpow_rpow_atTop ((5202 + e : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1/20000)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (6 * M)),
    ho.bound (inv_pos.mpr hc)] with L hL hQ h
  intro Q d p α _ _ X F v T hd hd' hT hp hx hf hcover hfourier
  have hq : 1 ≤ log L := by linarith only [hQ,hM]
  have h₁ : 1 ≤ T := (one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/20000)).trans hT
  have h₂ : C * log L ^ (5202 + e) ≤ T := by
    rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hq) _),
      Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hL) _)] at h
    exact ((le_inv_mul_iff₀ hc).mp h).trans hT
  apply le_trans _ (degree_grid_log_card_of_fourier X F v hd hq h₁ hp hx hf hcover hfourier)
  exact sub_le_sub_left (degree_fourier_cost hr hb hq hM hQ (zero_le_one.trans h₁)
    (Nat.cast_nonneg _) hd' h₂ le_rfl) _

/-- The size estimate of §8.6 for either choice of scales, relative to
the doubling, covering and Fourier bounds. The constant in the covering
estimate is fixed before passing to sufficiently large `L`. -/
theorem eventually_degree_grid_size (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, let Q := log L
      ∀ {d p : ℕ} {α : Type} [Fintype α] [Nonempty α]
        (X : Finset (Fin d → ℤ)) (F : Finset (EuclideanSpace ℝ (Fin d)))
        (v : α → EuclideanSpace ℝ (Fin d)) {T : ℝ},
        0 < d → (d : ℝ) ≤ 40 * Q ^ 2 → L ^ (1/20000 : ℝ) ≤ T → 100 * d * T ≤ p →
        ((X - X).card : ℝ) ≤ exp (Q ^ 100 / 100) * X.card →
        (F.card : ℝ) ≤ exp (M * ((⌈3 * T / Q ^ 2000⌉₊ : ℝ) + 1) * Q ^ 710) →
        (∀ x, ∃ f ∈ F, ∃ b ∈ X - X,
          ‖v x - (f + toLp 2 fun k => (b k : ℝ) * exp (-T))‖ ≤ 10 * √d * exp (-T)) →
        (∀ u : EuclideanSpace ℝ (Fin d), exp (Q ^ 5200) ≤ ‖u‖ → ‖u‖ ≤ exp (2 * T) →
          ‖∑ x, Complex.exp (↑(2 * π * ⟪u, v x⟫) * Complex.I)‖ ≤
            (Fintype.card α : ℝ) / 2 ^ p) →
        d * T - T / Q ^ 1200 ≤ log (X.card : ℝ) :=
  eventually_degree_grid_size_of_powers 90 1200 710 (by decide) (by decide) M hM

end PriceEntropy

