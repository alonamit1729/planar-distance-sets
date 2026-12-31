/-
Section 21 of Price's manuscript (Hexagon 2612.03581v1): the parameters of the height assertion,
and the inequalities between them for large `L`.

"Choose `0 < ξ < min(0.01, ρ/10)`, using `ϵ = ξ/10000`." (Section 21.4)

"Its log is at most `(r + exp(O(rL^τ + L^ϵ))) exp(L^γ)`. By (21.4) all resulting log absolute
values are at most this plus `O(L + log(2r) + exp(L^γ))`, which together is `≤ exp(L^ξ)` since
`τ + ϵ < ξ`." (Section 21.3)

Here `L = log 2n`, the covering (21.3) has the exponent `ϵ = ξ/10000`, and the proof takes
`τ = ξ/4`, `φ = L^{ξ/160}` for the levels of Section 19.3 (`pairLevel_of_bounds`), the
coefficient field of `exists_coefficientField` at `L^{ξ/80}`, the exceptional proportion
`η = e^{−L^{ξ/32}/4}` and the threshold `T = n e^{−L^{3τ}}` for the bound of Guth and Katz.

* `HeightArith`: the inequalities in `L` that the proof uses; `eventually_heightArith`: they all
  hold for large `L`.
* `pairLevel_of_heightArith`: the conditions `PairLevel` at every level, and the bound on `η`.
* `badBound_of_heightArith`: the bound of `card_bad_le` is at most `ε n²`.
* `posLog_le_of_heightArith`: the final log absolute values are at most `exp(L^ξ)`.
-/
import ArithmeticRigidity.AssertionB.LevelBounds
import ArithmeticRigidity.AssertionB.BoxFromRotations

open Finset Module

namespace ArithmeticRigidity.AssertionB

/-- `c L^a (log L)^k ≤ L^b` for all large `L`, when `a < b`. -/
theorem eventually_monomial_le (c : ℝ) (k : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ L : ℝ in Filter.atTop, c * L ^ a * Real.log L ^ k ≤ L ^ b := by
  filter_upwards [eventually_mul_log_pow_le c k (sub_pos.2 hab), Filter.eventually_gt_atTop 0]
    with L h hL
  have h1 : 0 ≤ L ^ a := Real.rpow_nonneg hL.le a
  calc c * L ^ a * Real.log L ^ k = L ^ a * (c * Real.log L ^ k) := by ring
    _ ≤ L ^ a * L ^ (b - a) := mul_le_mul_of_nonneg_left h h1
    _ = L ^ b := by rw [← Real.rpow_add hL]; congr 1; ring

/-- `c L^a ≤ L^b` for all large `L`, when `a < b`. -/
theorem eventually_rpow_le (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ L : ℝ in Filter.atTop, c * L ^ a ≤ L ^ b := by
  filter_upwards [eventually_monomial_le c 0 hab] with L h
  simpa using h

/-- `c ≤ L^b` for all large `L`, when `0 < b`. -/
theorem eventually_const_le (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in Filter.atTop, c ≤ L ^ b := by
  filter_upwards [eventually_rpow_le c hb, Filter.eventually_gt_atTop 0] with L h hL
  simpa using h

/-- The conditions on `L = log 2n` used in the proof of the height assertion, for the constants
`Cz`, `Cm` of the two named hypotheses, `CG` of Guth and Katz, `C` of the bound for `D(P)`, the
exponent `ξ` and the proportion `ε`. Here `L^{ξ/10000}` bounds the rank, `L^{ξ/160}` is the
logarithm of the unit `Φ` of the levels, `L^{ξ/80}` is the base of the coefficient field, and
`τ = ξ/4`. -/
structure HeightArith (Cz Cm CG C ξ ε L : ℝ) : Prop where
  hL : 3 ≤ L
  hW : 1 ≤ Real.log L
  hφ : 4 ≤ L ^ (ξ / 160)
  hμ : 1 ≤ L ^ (ξ / 10000)
  hτ : L ^ (ξ / 4) ≤ √L
  c3 : 2000000 * (1 + Cm + |Cz|) * (L ^ (ξ / 10000)) ^ 4 * Real.log L ^ 4 ≤ L ^ (ξ / 160)
  c4 : 3 + Real.log L ≤ L ^ (ξ / 160)
  c5 : 3 * L ≤ Real.exp L
  c6 : 3 + L ^ (ξ / 160) * (3 + 210 * (L ^ (ξ / 10000)) ^ 2) ≤ L ^ (ξ / 80)
  c7 : 5 + L ^ (ξ / 160) * (4 + 210 * (L ^ (ξ / 10000)) ^ 2) +
    200 * Real.log L ^ 2 * L ^ (ξ / 80) ≤ L ^ (ξ / 4 / 10)
  c8 : L ^ (ξ / 160) + 11 * (5 + Real.log L + L ^ (ξ / 160) * (3 + 210 * (L ^ (ξ / 10000)) ^ 2) +
    200 * Real.log L ^ 2 * L ^ (ξ / 80)) + L ^ (ξ / 4 / 8) / 4 + 2 ≤ √L / 2
  c9 : 3 + L ^ (ξ / 4 / 8) / 4 ≤ L ^ (ξ / 4)
  c9' : L ^ (ξ / 160) + 1 + L ^ (ξ / 4 / 8) / 4 ≤ L ^ (ξ / 4)
  c10 : L ^ (ξ / 160) + 2 ≤ L ^ (ξ / 4 / 8) / 4
  c11 : L ^ (ξ / 160) + 2 * L ^ (ξ / 10000) * (2 + L ^ (ξ / 4)) + 9 * L ^ (ξ / 4) ≤
    L ^ (2 * (ξ / 4))
  c12 : L ^ (3 * (ξ / 4)) + 2 ≤ L
  c13 : 6 * L ^ (ξ / 10000) + Real.log (2 / ε) ≤ L ^ (ξ / 4 / 8) / 4
  c14 : 4 * L ^ (ξ / 10000) + L ^ (2 * (ξ / 4)) ≤ L ^ (3 * (ξ / 4))
  c15 : |C| * (1 + 16 * CG * (10 + 6 * L ^ (3 * (ξ / 4)))) ≤ (ε / 2) ^ 2 * √L
  c16 : L ^ (ξ / 10000) * (√L + 3) ≤ L
  c17 : 4 + 200 * Real.log L ^ 2 * L ^ (ξ / 80) +
    L ^ (ξ / 160) * (3 + 210 * (L ^ (ξ / 10000)) ^ 2) + 4 * L ^ (ξ / 10000) +
    L ^ (ξ / 10000) * L ^ (ξ / 4) + Real.log L ≤ L ^ ξ

set_option maxHeartbeats 4000000 in
/-- **The conditions on `L` hold for all large `L`.** -/
theorem eventually_heightArith (Cz Cm CG C : ℝ) {ξ ε : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01)
    (hε : 0 < ε) : ∀ᶠ L : ℝ in Filter.atTop, HeightArith Cz Cm CG C ξ ε L := by
  have hξ1' : ξ < 1 / 100 := by have h := hξ1; norm_num at h; linarith
  have hu0 : 0 < ξ / 10000 := by positivity
  have hp0 : 0 < ξ / 160 := by positivity
  have hτ0 : 0 < ξ / 4 := by positivity
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  -- c3
  have e3 := eventually_monomial_le (2000000 * (1 + Cm + |Cz|)) 4 (a := 4 * (ξ / 10000))
    (b := ξ / 160) (by linarith)
  -- c4
  have e4a := eventually_const_le 6 hp0
  have e4b := eventually_monomial_le 2 1 (a := 0) (b := ξ / 160) hp0
  -- c6
  have e6a := eventually_const_le 9 (b := ξ / 80) (by positivity)
  have e6b := eventually_rpow_le 9 (a := ξ / 160) (b := ξ / 80) (by linarith)
  have e6c := eventually_rpow_le 630 (a := ξ / 160 + 2 * (ξ / 10000)) (b := ξ / 80)
    (by linarith)
  -- c7
  have e7a := eventually_const_le 20 (b := ξ / 4 / 10) (by positivity)
  have e7b := eventually_rpow_le 16 (a := ξ / 160) (b := ξ / 4 / 10) (by linarith)
  have e7c := eventually_rpow_le 840 (a := ξ / 160 + 2 * (ξ / 10000)) (b := ξ / 4 / 10)
    (by linarith)
  have e7d := eventually_monomial_le 800 2 (a := ξ / 80) (b := ξ / 4 / 10) (by linarith)
  -- c8 (eight terms, each at most `√L / 16`)
  have e8a := eventually_rpow_le 16 (a := ξ / 160) (b := 1 / 2) (by linarith)
  have e8b := eventually_const_le (16 * 55) h12
  have e8c := eventually_monomial_le (16 * 11) 1 (a := 0) (b := 1 / 2) h12
  have e8d := eventually_rpow_le (16 * 33) (a := ξ / 160) (b := 1 / 2) (by linarith)
  have e8e := eventually_rpow_le (16 * 2310) (a := ξ / 160 + 2 * (ξ / 10000)) (b := 1 / 2)
    (by linarith)
  have e8f := eventually_monomial_le (16 * 2200) 2 (a := ξ / 80) (b := 1 / 2) (by linarith)
  have e8g := eventually_rpow_le 4 (a := ξ / 4 / 8) (b := 1 / 2) (by linarith)
  have e8h := eventually_const_le (16 * 2) h12
  -- c9, c9', c10
  have e9a := eventually_const_le 6 hτ0
  have e9b := eventually_rpow_le 1 (a := ξ / 4 / 8) (b := ξ / 4) (by linarith)
  have e9c := eventually_rpow_le 4 (a := ξ / 160) (b := ξ / 4) (by linarith)
  have e10a := eventually_rpow_le 16 (a := ξ / 160) (b := ξ / 4 / 8) (by linarith)
  have e10b := eventually_const_le 16 (b := ξ / 4 / 8) (by positivity)
  -- c11
  have e11a := eventually_rpow_le 4 (a := ξ / 160) (b := 2 * (ξ / 4)) (by linarith)
  have e11b := eventually_rpow_le 16 (a := ξ / 10000) (b := 2 * (ξ / 4)) (by linarith)
  have e11c := eventually_rpow_le 8 (a := ξ / 10000 + ξ / 4) (b := 2 * (ξ / 4)) (by linarith)
  have e11d := eventually_rpow_le 36 (a := ξ / 4) (b := 2 * (ξ / 4)) (by linarith)
  -- c12
  have e12 := eventually_rpow_le 2 (a := 3 * (ξ / 4)) (b := 1) (by linarith)
  -- c13
  have e13a := eventually_rpow_le 48 (a := ξ / 10000) (b := ξ / 4 / 8) (by linarith)
  have e13b := eventually_const_le (8 * |Real.log (2 / ε)|) (b := ξ / 4 / 8) (by positivity)
  -- c14
  have e14a := eventually_rpow_le 8 (a := ξ / 10000) (b := 3 * (ξ / 4)) (by linarith)
  have e14b := eventually_rpow_le 2 (a := 2 * (ξ / 4)) (b := 3 * (ξ / 4)) (by linarith)
  -- c15
  have e15a := eventually_const_le (2 * (|C| * (1 + 16 * |CG| * 10)) / (ε / 2) ^ 2) h12
  have e15b := eventually_rpow_le (2 * (|C| * (16 * |CG| * 6)) / (ε / 2) ^ 2)
    (a := 3 * (ξ / 4)) (b := 1 / 2) (by linarith)
  -- c16
  have e16a := eventually_rpow_le 2 (a := ξ / 10000 + 1 / 2) (b := 1) (by linarith)
  have e16b := eventually_rpow_le 6 (a := ξ / 10000) (b := 1) (by linarith)
  -- c17 (seven terms, each at most `L^ξ / 7`)
  have e17a := eventually_const_le 28 hξ
  have e17b := eventually_monomial_le 1400 2 (a := ξ / 80) (b := ξ) (by linarith)
  have e17c := eventually_rpow_le 21 (a := ξ / 160) (b := ξ) (by linarith)
  have e17d := eventually_rpow_le 1470 (a := ξ / 160 + 2 * (ξ / 10000)) (b := ξ) (by linarith)
  have e17e := eventually_rpow_le 28 (a := ξ / 10000) (b := ξ) (by linarith)
  have e17f := eventually_rpow_le 7 (a := ξ / 10000 + ξ / 4) (b := ξ) (by linarith)
  have e17g := eventually_monomial_le 7 1 (a := 0) (b := ξ) hξ
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1), Filter.eventually_ge_atTop (4 : ℝ),
    (tendsto_rpow_atTop hp0).eventually_ge_atTop 4, e3, e4a, e4b, e6a, e6b, e6c, e7a, e7b, e7c,
    e7d, e8a, e8b, e8c, e8d, e8e, e8f, e8g, e8h, e9a, e9b, e9c, e10a, e10b, e11a, e11b, e11c,
    e11d, e12, e13a, e13b, e14a, e14b, e15a, e15b, e16a, e16b, e17a, e17b, e17c, e17d, e17e,
    e17f, e17g] with L h1 h5 h2 h3 h4a h4b h6a h6b h6c h7a h7b h7c h7d h8a h8b h8c h8d h8e h8f
    h8g h8h h9a h9b h9c h10a h10b h11a h11b h11c h11d h12 h13a h13b h14a h14b h15a h15b h16a
    h16b h17a h17b h17c h17d h17e h17f h17g
  have hL0 : 0 < L := by linarith only [h5]
  have hW1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) h1
  rw [Real.rpow_zero, mul_one, pow_one] at h4b h8c h17g
  rw [Real.rpow_one] at h12 h16a h16b
  have m1 : (L ^ (ξ / 10000)) ^ 2 = L ^ (2 * (ξ / 10000)) := by
    rw [← Real.rpow_mul_natCast hL0.le]; congr 1; push_cast; ring
  have m2 : (L ^ (ξ / 10000)) ^ 4 = L ^ (4 * (ξ / 10000)) := by
    rw [← Real.rpow_mul_natCast hL0.le]; congr 1; push_cast; ring
  have m3 : L ^ (ξ / 160) * L ^ (2 * (ξ / 10000)) = L ^ (ξ / 160 + 2 * (ξ / 10000)) :=
    (Real.rpow_add hL0 _ _).symm
  have m4 : L ^ (ξ / 10000) * L ^ (ξ / 4) = L ^ (ξ / 10000 + ξ / 4) :=
    (Real.rpow_add hL0 _ _).symm
  have m5 : L ^ (ξ / 10000) * L ^ (1 / 2 : ℝ) = L ^ (ξ / 10000 + 1 / 2) :=
    (Real.rpow_add hL0 _ _).symm
  have hs : √L = L ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
  have hW : L ^ (ξ / 160) * (3 + 210 * (L ^ (ξ / 10000)) ^ 2) =
      3 * L ^ (ξ / 160) + 210 * L ^ (ξ / 160 + 2 * (ξ / 10000)) := by
    rw [m1, ← m3]; ring
  have hW' : L ^ (ξ / 160) * (4 + 210 * (L ^ (ξ / 10000)) ^ 2) =
      4 * L ^ (ξ / 160) + 210 * L ^ (ξ / 160 + 2 * (ξ / 10000)) := by
    rw [m1, ← m3]; ring
  refine ⟨by linarith only [h5], hW1, h2, Real.one_le_rpow (by linarith only [h5]) hu0.le, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [h5]) (by linarith)
  · rw [m2]; exact h3
  · linarith only [h4a, h4b]
  · have q1 := Real.quadratic_le_exp_of_nonneg hL0.le
    have q2 : 4 * L ≤ L ^ 2 := by nlinarith only [h5]
    linarith only [q1, q2]
  · rw [hW]; linarith only [h6a, h6b, h6c]
  · rw [hW']; linarith only [h7a, h7b, h7c, h7d]
  · rw [hW, hs]; linarith only [h8a, h8b, h8c, h8d, h8e, h8f, h8g, h8h]
  · linarith only [h9a, h9b]
  · linarith only [h9a, h9b, h9c]
  · linarith only [h10a, h10b]
  · have : 2 * L ^ (ξ / 10000) * (2 + L ^ (ξ / 4)) =
        4 * L ^ (ξ / 10000) + 2 * L ^ (ξ / 10000 + ξ / 4) := by rw [← m4]; ring
    rw [this]; linarith only [h11a, h11b, h11c, h11d]
  · linarith only [h12, h5]
  · have := le_abs_self (Real.log (2 / ε))
    linarith only [this, h13a, h13b]
  · linarith only [h14a, h14b]
  · rw [hs]
    have hC0 : 0 ≤ |C| := abs_nonneg C
    have hp3 : 0 ≤ L ^ (3 * (ξ / 4)) := Real.rpow_nonneg hL0.le _
    have q1 : |C| * CG ≤ |C| * |CG| := mul_le_mul_of_nonneg_left (le_abs_self CG) hC0
    have q2 : |C| * CG * L ^ (3 * (ξ / 4)) ≤ |C| * |CG| * L ^ (3 * (ξ / 4)) :=
      mul_le_mul_of_nonneg_right q1 hp3
    rw [div_le_iff₀ hε2] at h15a
    rw [div_mul_eq_mul_div, div_le_iff₀ hε2] at h15b
    linarith only [q1, q2, h15a, h15b]
  · rw [hs, mul_add, m5]; linarith only [h16a, h16b]
  · rw [hW, m4]; linarith only [h17a, h17b, h17c, h17d, h17e, h17f, h17g]

theorem five_le_exp_two : (5 : ℝ) ≤ Real.exp 2 := by
  have := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
  norm_num at this
  linarith

theorem eight_le_exp_three : (17 / 2 : ℝ) ≤ Real.exp 3 := by
  have := Real.quadratic_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num)
  norm_num at this
  linarith

theorem forty_le_exp_five : (40 : ℝ) ≤ Real.exp 5 := by
  have h : Real.exp 5 = Real.exp 2 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  rw [h]
  nlinarith [five_le_exp_two, eight_le_exp_three]

theorem exp_mul_pow_mul_exp (a t b : ℝ) (n : ℕ) :
    Real.exp a * Real.exp t ^ n * Real.exp b = Real.exp (a + n * t + b) := by
  rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul]

/-- `√(2M)/(4M+1) ≤ e^{-√L/2}` when `M ≥ e^{√L}`. -/
theorem sqrt_div_le_exp {M L : ℝ} (hM : Real.exp √L ≤ M) :
    √(2 * M) / (4 * M + 1) ≤ Real.exp (-√L / 2) := by
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos _) hM
  have hsM : 0 < √M := Real.sqrt_pos.2 hM0
  have h1 : Real.exp (√L / 2) ≤ √M := by
    rw [Real.le_sqrt (Real.exp_pos _).le hM0.le, sq, ← Real.exp_add, add_halves]
    exact hM
  have he0 : 0 < Real.exp (-√L / 2) := Real.exp_pos _
  have he : 1 ≤ Real.exp (-√L / 2) * √M := by
    have : Real.exp (-√L / 2) * Real.exp (√L / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [← this]
    exact mul_le_mul_of_nonneg_left h1 he0.le
  have h2 : √(2 * M) = √2 * √M := Real.sqrt_mul (by norm_num) M
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hMM : √M * √M = M := Real.mul_self_sqrt hM0.le
  rw [div_le_iff₀ (by positivity), h2]
  have k1 : 4 * √M * (Real.exp (-√L / 2) * √M) ≤ Real.exp (-√L / 2) * (4 * M + 1) := by
    have : 4 * √M * (Real.exp (-√L / 2) * √M) = Real.exp (-√L / 2) * (4 * (√M * √M)) := by
      ring
    rw [this, hMM]
    nlinarith
  have k2 : 4 * √M ≤ 4 * √M * (Real.exp (-√L / 2) * √M) :=
    le_mul_of_one_le_right (by positivity) he
  have k3 : √2 * √M ≤ 2 * √M := mul_le_mul_of_nonneg_right hs2 hsM.le
  linarith

set_option maxHeartbeats 2000000 in
/-- **The level conditions of one comparison, from the conditions on `L`.** With `φ = L^{ξ/160}`,
`μ = L^{ξ/10000}`, the base `H = e^{x L^{ξ/80}}` of the coefficient field (`1 ≤ x ≤ dK`), the
degrees `d ≤ dK ≤ 200 (log L)²`, the number `m ≤ 6μ` of listed elements, the sum `S` of the
widths and the largest half-width `M₁ ≥ e^{√L}`: the conditions `PairLevel` at every level
between `e^φ H` and `e^φ H e^{5φ(m+m²)}`, the bound `2m e^{Cm(md+1)²} ≤ e^φ`, and the bound on
the exceptional proportion `η = e^{-L^{ξ/32}/4}`. -/
theorem pairLevel_of_heightArith {Cz Cm CG C ξ ε L : ℝ} (hA : HeightArith Cz Cm CG C ξ ε L)
    (hCm : 0 ≤ Cm) {d m M₁ : ℕ} {dK x S : ℝ} (hd : 1 ≤ d) (hdd : (d : ℝ) ≤ dK)
    (hdK : dK ≤ 200 * Real.log L ^ 2) (hm : 1 ≤ m) (hmμ : (m : ℝ) ≤ 6 * L ^ (ξ / 10000))
    (hx : 1 ≤ x) (hxd : x ≤ dK) (hS : 0 ≤ S) (hSb : 2 + S ≤ Real.exp (3 * L))
    (hM₁ : Real.exp √L ≤ M₁) (hM₁' : (4 * M₁ : ℝ) ≤ 2 * Real.exp (2 * L)) :
    (∀ h : ℝ, Real.exp (L ^ (ξ / 160)) * Real.exp (x * L ^ (ξ / 80)) ≤ h →
      h ≤ Real.exp (L ^ (ξ / 160)) * Real.exp (x * L ^ (ξ / 80)) *
        Real.exp (5 * L ^ (ξ / 160)) ^ (m + m ^ 2) →
      PairLevel Cz Cm L (ξ / 4) (Real.exp (x * L ^ (ξ / 80)) ^ 2)
        (3 * Real.exp (2 * L ^ (ξ / 160)) * (Real.exp (L ^ (ξ / 160)) *
          Real.exp (x * L ^ (ξ / 80)) * Real.exp (5 * L ^ (ξ / 160)) ^ (m + m ^ 2)))
        (Real.exp (-(L ^ (ξ / 4 / 8)) / 4)) d m d
        (Real.exp (2 * dK * Real.exp (x * L ^ (ξ / 80)))) S M₁ h
        (Real.exp (5 * L ^ (ξ / 160)))) ∧
    2 * m * elimCount Cm (m * d) ≤ Real.exp (L ^ (ξ / 160)) ∧
    2 * m * elimCount Cm (m * d) / Real.exp (L ^ (ξ / 4)) +
      Real.exp (-(L ^ (ξ / 4 / 8)) / 2) ≤ Real.exp (-(L ^ (ξ / 4 / 8)) / 4) := by
  obtain ⟨hL, hW, hφ, hμ1, -, c3, c4, -, c6, c7, c8, c9, c9', c10, -, -, -, -, -, -, -⟩ := hA
  have hL0 : 0 < L := by linarith
  have hexpW : Real.exp (Real.log L) = L := Real.exp_log hL0
  have hLα0 : 0 ≤ L ^ (ξ / 80) := Real.rpow_nonneg hL0.le _
  generalize L ^ (ξ / 10000) = μ at *
  generalize L ^ (ξ / 160) = φ at *
  generalize Real.log L = W at *
  generalize L ^ (ξ / 80) = Lα at *
  generalize hX : L ^ (ξ / 4 / 8) = X at *
  have hμ0 : 0 ≤ μ := by linarith
  have hφ0 : 0 ≤ φ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdW : (d : ℝ) ≤ 200 * W ^ 2 := hdd.trans hdK
  have hM₁1 : (1 : ℝ) ≤ M₁ := (Real.one_le_exp (Real.sqrt_nonneg _)).trans hM₁
  -- powers of `μ` and `W`
  have hμ2 : μ ≤ μ ^ 2 := by nlinarith
  have hμ3 : μ ^ 2 ≤ μ ^ 3 := by nlinarith
  have hμ4 : μ ^ 3 ≤ μ ^ 4 := by nlinarith
  have hW2 : 1 ≤ W ^ 2 := by nlinarith
  have hW4 : W ^ 2 ≤ W ^ 4 := by nlinarith
  have hQ1 : 1 ≤ μ ^ 4 * W ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hμ1) (one_le_pow₀ hW)
  have hμQ : μ ^ 4 ≤ μ ^ 4 * W ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hW)
  have hWQ : W ^ 4 ≤ μ ^ 4 * W ^ 4 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hμ1)
  have hμWQ : μ * W ^ 2 ≤ μ ^ 4 * W ^ 4 :=
    mul_le_mul (by linarith) hW4 (by positivity) (by positivity)
  have hμ2W : μ ^ 2 * W ^ 4 ≤ μ ^ 4 * W ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hCmQ : 0 ≤ Cm * (μ ^ 4 * W ^ 4) := mul_nonneg hCm (by positivity)
  have hCzQ : 0 ≤ |Cz| * (μ ^ 4 * W ^ 4) := mul_nonneg (abs_nonneg _) (by positivity)
  -- bounds on `m` and `d`
  have hm2 : (m : ℝ) ^ 2 ≤ (6 * μ) ^ 2 := pow_le_pow_left₀ hm0 hmμ 2
  have hm4 : (m : ℝ) ^ 4 ≤ (6 * μ) ^ 4 := pow_le_pow_left₀ hm0 hmμ 4
  have hmm : (m : ℝ) + m ^ 2 ≤ 42 * μ ^ 2 := by nlinarith
  have h2m : (2 * m + 1 : ℝ) ^ 2 ≤ (13 * μ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hmd : (m : ℝ) * d ≤ 6 * μ * (200 * W ^ 2) :=
    mul_le_mul hmμ hdW (by positivity) (by positivity)
  have hlogd : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hφe : φ ≤ Real.exp φ := le_exp_self φ
  -- the level conditions
  have a5 : 2 * m * elimCount Cm (m * d) ≤ Real.exp φ := by
    unfold elimCount
    push_cast
    have k1 : 2 * (m : ℝ) ≤ Real.exp (2 * m) := by linarith [Real.add_one_le_exp (2 * (m : ℝ))]
    have k2 : 2 * (m : ℝ) * Real.exp (Cm * ((m : ℝ) * d + 1) ^ 2) ≤
        Real.exp (2 * m) * Real.exp (Cm * ((m : ℝ) * d + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right k1 (Real.exp_pos _).le
    rw [← Real.exp_add] at k2
    refine k2.trans (Real.exp_le_exp.2 ?_)
    have k3 : ((m : ℝ) * d + 1) ^ 2 ≤ (1201 * (μ * W ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have k4 : (μ * W ^ 2) ^ 2 ≤ μ ^ 4 * W ^ 4 := by
      have : (μ * W ^ 2) ^ 2 = μ ^ 2 * W ^ 4 := by ring
      rw [this]; exact hμ2W
    have k5 : Cm * ((m : ℝ) * d + 1) ^ 2 ≤ Cm * (1201 ^ 2 * (μ ^ 4 * W ^ 4)) :=
      mul_le_mul_of_nonneg_left (k3.trans (by nlinarith)) hCm
    nlinarith
  refine ⟨fun h hh₀ hh₁ => pairLevel_of_bounds hφ hd hm (Real.one_le_exp (by positivity)) hS
    (hd1.trans hdd) (by exact_mod_cast hM₁1) ?_ ?_ ?_ ?_ a5 ?_ ?_ hSb ?_ ?_ ?_ ?_ ?_ h hh₀ hh₁,
    a5, ?_⟩
  · -- a1
    have k1 : (d : ℝ) * m ^ 4 ≤ 200 * W ^ 2 * (6 * μ) ^ 4 :=
      mul_le_mul hdW hm4 (by positivity) (by positivity)
    have k2 : μ ^ 4 * W ^ 2 ≤ μ ^ 4 * W ^ 4 := mul_le_mul_of_nonneg_left hW4 (by positivity)
    nlinarith
  · -- a2
    have k1 : (d : ℝ) ^ 2 ≤ (200 * W ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hdW 2
    nlinarith
  · -- a3
    have k1 : Real.exp 3 * L ≤ Real.exp φ := by
      rw [← hexpW, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have k2 := mul_le_mul_of_nonneg_right eight_le_exp_three hL0.le
    linarith
  · -- a4
    have k1 : (m : ℝ) * d + 1 ≤ 1201 * (μ ^ 4 * W ^ 4) := by nlinarith
    have k2 : Cm * ((m : ℝ) * d + 1) ≤ Cm * (1201 * (μ ^ 4 * W ^ 4)) :=
      mul_le_mul_of_nonneg_left k1 hCm
    nlinarith
  · -- a6
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have k1 : Real.log d * |Cz| ≤ 200 * W ^ 2 * |Cz| :=
      mul_le_mul_of_nonneg_right (hlogd.trans hdW) (abs_nonneg _)
    have k2 : |Cz| * (2 * m + 1) ^ 2 ≤ |Cz| * (169 * μ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have k3 : |Cz| * W ^ 2 ≤ |Cz| * (μ ^ 4 * W ^ 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have k4 : |Cz| * μ ^ 2 ≤ |Cz| * (μ ^ 4 * W ^ 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    nlinarith
  · -- a7
    refine le_trans ?_ hφe
    have k1 : (m : ℝ) * Real.log d ≤ m * d := mul_le_mul_of_nonneg_left hlogd hm0
    have k3 : (m : ℝ) * (2 * m + 1) ^ 2 ≤ 6 * μ * (169 * μ ^ 2) :=
      mul_le_mul hmμ (by nlinarith) (by positivity) (by positivity)
    have k4 : |Cz| * ((m : ℝ) * (2 * m + 1) ^ 2) ≤ |Cz| * (6 * μ * (169 * μ ^ 2)) :=
      mul_le_mul_of_nonneg_left k3 (abs_nonneg _)
    have k5 : |Cz| * μ ^ 3 ≤ |Cz| * (μ ^ 4 * W ^ 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    have k6 : (m : ℝ) * (Real.log d + |Cz| * (2 * m + 1) ^ 2) =
        m * Real.log d + |Cz| * ((m : ℝ) * (2 * m + 1) ^ 2) := by ring
    rw [k6]
    nlinarith
  · -- b1
    have k1 : φ * (3 + 5 * ((m : ℝ) + m ^ 2)) ≤ φ * (3 + 210 * μ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hφ0
    have k2 : 8 * Real.exp (φ * (3 + 5 * ((m : ℝ) + m ^ 2))) ≤
        Real.exp (3 + φ * (3 + 210 * μ ^ 2)) := by
      rw [Real.exp_add]
      exact mul_le_mul (by linarith [eight_le_exp_three]) (Real.exp_le_exp.2 k1)
        (Real.exp_pos _).le (Real.exp_pos _).le
    refine k2.trans (Real.exp_le_exp.2 ?_)
    have : Lα ≤ x * Lα := le_mul_of_one_le_left hLα0 hx
    linarith
  · -- b2
    have k1 : φ * (4 + 5 * ((m : ℝ) + m ^ 2)) ≤ φ * (4 + 210 * μ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hφ0
    have k2 : x * Lα ≤ 200 * W ^ 2 * Lα := mul_le_mul_of_nonneg_right (hxd.trans hdK) hLα0
    have k3 : 40 * Real.exp (φ * (4 + 5 * ((m : ℝ) + m ^ 2))) * Real.exp (x * Lα) ≤
        Real.exp 5 * Real.exp (φ * (4 + 210 * μ ^ 2)) * Real.exp (200 * W ^ 2 * Lα) :=
      mul_le_mul (mul_le_mul forty_le_exp_five (Real.exp_le_exp.2 k1) (Real.exp_pos _).le
        (by positivity)) (Real.exp_le_exp.2 k2) (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_add, ← Real.exp_add] at k3
    refine k3.trans (Real.exp_le_exp.2 ?_)
    linarith
  · -- b3
    have hlog4 : Real.log (4 * M₁) ≤ 1 + 2 * L := by
      calc Real.log (4 * M₁) ≤ Real.log (2 * Real.exp (2 * L)) :=
            Real.log_le_log (by positivity) hM₁'
        _ = Real.log 2 + 2 * L := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 1 + 2 * L := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog0 : 0 ≤ Real.log (4 * M₁) := Real.log_nonneg (by linarith)
    obtain ⟨Y, hY⟩ : ∃ Y, Y = φ * (3 + 210 * μ ^ 2) + 200 * W ^ 2 * Lα := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    have hΞ : Real.exp (φ * (3 + 5 * ((m : ℝ) + m ^ 2))) * Real.exp (x * Lα) ≤ Real.exp Y := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have k1 : φ * (3 + 5 * ((m : ℝ) + m ^ 2)) ≤ φ * (3 + 210 * μ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hφ0
      have k2 : x * Lα ≤ 200 * W ^ 2 * Lα := mul_le_mul_of_nonneg_right (hxd.trans hdK) hLα0
      linarith
    have hY1 : 1 ≤ Real.exp Y := Real.one_le_exp hY0
    have hbase : 1 + 33 * Real.exp (φ * (3 + 5 * ((m : ℝ) + m ^ 2))) * Real.exp (x * Lα) +
        Real.log (4 * M₁) ≤ Real.exp (5 + W + Y) := by
      rw [Real.exp_add, Real.exp_add, hexpW]
      have p1 : 40 * (L * Real.exp Y) ≤ Real.exp 5 * (L * Real.exp Y) :=
        mul_le_mul_of_nonneg_right forty_le_exp_five (by positivity)
      have p2 : 3 * Real.exp Y ≤ L * Real.exp Y := mul_le_mul_of_nonneg_right hL (by positivity)
      have p3 : L ≤ L * Real.exp Y := le_mul_of_one_le_right hL0.le hY1
      nlinarith
    have hpow : (1 + 33 * Real.exp (φ * (3 + 5 * ((m : ℝ) + m ^ 2))) * Real.exp (x * Lα) +
        Real.log (4 * M₁)) ^ 11 ≤ Real.exp (5 + W + Y) ^ 11 :=
      pow_le_pow_left₀ (by positivity) hbase 11
    have hsq := sqrt_div_le_exp (M := (M₁ : ℝ)) hM₁
    rw [mul_div_assoc]
    calc _ ≤ Real.exp φ * Real.exp (5 + W + Y) ^ 11 * Real.exp (-√L / 2) := by
          gcongr
      _ = Real.exp (φ + (11 : ℕ) * (5 + W + Y) + -√L / 2) := exp_mul_pow_mul_exp _ _ _ _
      _ ≤ Real.exp (-X / 4 + -2) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ ≤ Real.exp (-X / 4) / 3 := by
          rw [Real.exp_add, le_div_iff₀ (by norm_num), mul_assoc]
          refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
          rw [Real.exp_neg]
          have := five_le_exp_two
          rw [inv_mul_le_iff₀ (Real.exp_pos _)]
          linarith
  · -- b4
    rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num), ← Real.exp_add]
    have : Real.exp 3 ≤ Real.exp (-X / 4 + L ^ (ξ / 4)) := Real.exp_le_exp.2 (by linarith)
    linarith [eight_le_exp_three]
  · -- b5
    rw [hX, ← Real.exp_add, le_div_iff₀ (by norm_num)]
    have k : Real.exp (φ + -X / 2) * Real.exp 2 ≤ Real.exp (-X / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have k2 : Real.exp (φ + -X / 2) * 3 ≤ Real.exp (φ + -X / 2) * Real.exp 2 :=
      mul_le_mul_of_nonneg_left (by linarith [five_le_exp_two]) (Real.exp_pos _).le
    linarith
  · -- the exceptional proportion
    have k1 : 2 * m * elimCount Cm (m * d) / Real.exp (L ^ (ξ / 4)) ≤
        Real.exp φ / Real.exp (L ^ (ξ / 4)) :=
      div_le_div_of_nonneg_right a5 (Real.exp_pos _).le
    rw [← Real.exp_sub] at k1
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have k2 : Real.exp (φ - L ^ (ξ / 4)) * Real.exp 1 ≤ Real.exp (-X / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have k3 : Real.exp (-X / 2) * Real.exp 1 ≤ Real.exp (-X / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have k4 : Real.exp (φ - L ^ (ξ / 4)) * 2 ≤ Real.exp (φ - L ^ (ξ / 4)) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
    have k5 : Real.exp (-X / 2) * 2 ≤ Real.exp (-X / 2) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
    have : -X / 2 = -(X) / 2 := by ring
    linarith

set_option maxHeartbeats 1000000 in
/-- **The bad segments are few.** The bound of `heights_of_pairs` on the bad segments is at most
`ε n²`, for `2n = e^L`, `T = n e^{-L^{3τ}}`, `τ = ξ/4`, when `|A − A|² ≤ e^{4μ}/16`, the box of
the differences has at most `e^{2μ} n` points, `Λ ≤ e^{L^{2τ}}` and `D(P) ≤ C n/√L`. -/
theorem badBound_of_heightArith {Cz Cm CG C ξ ε L : ℝ} (hA : HeightArith Cz Cm CG C ξ ε L)
    (hε : 0 < ε) (hCG : 0 ≤ CG) {n a b Λ Dd : ℝ} (hn : 2 * n = Real.exp L)
    (ha : a ^ 2 ≤ Real.exp (4 * L ^ (ξ / 10000)) / 16)
    (hb0 : 0 ≤ b) (hb : b ≤ Real.exp (2 * L ^ (ξ / 10000)) * n)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Real.exp (L ^ (2 * (ξ / 4))))
    (hD0 : 0 ≤ Dd) (hD : Dd ≤ C * n / √L) :
    2 * a ^ 2 * Real.exp (-(L ^ (ξ / 4 / 8)) / 4) * b * n +
      √(Dd * (2 * (a ^ 2 * Λ) * (n * Real.exp (-(L ^ (3 * (ξ / 4))))) * n ^ 2 +
        16 * CG * n ^ 3 * (4 + 6 * Real.log (2 * n / (n * Real.exp (-(L ^ (3 * (ξ / 4))))))))) ≤
      ε * n ^ 2 := by
  obtain ⟨hL, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c13, c14, c15, -, -⟩ := hA
  have hL0 : 0 < L := by linarith
  have hn0 : 0 < n := by have := Real.exp_pos L; linarith
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hY3 : 0 ≤ L ^ (3 * (ξ / 4)) := Real.rpow_nonneg hL0.le _
  generalize L ^ (ξ / 10000) = μ at *
  generalize L ^ (ξ / 4 / 8) = X at *
  generalize L ^ (2 * (ξ / 4)) = Y2 at *
  generalize L ^ (3 * (ξ / 4)) = Y3 at *
  -- the first term
  have hη : Real.exp (6 * μ) * Real.exp (-X / 4) ≤ ε / 2 := by
    rw [← Real.exp_add]
    calc Real.exp (6 * μ + -X / 4) ≤ Real.exp (-Real.log (2 / ε)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = ε / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have t1 : 2 * a ^ 2 * Real.exp (-X / 4) * b * n ≤ ε / 2 * n ^ 2 := by
    have k1 : a ^ 2 * Real.exp (-X / 4) * b ≤
        Real.exp (4 * μ) / 16 * Real.exp (-X / 4) * (Real.exp (2 * μ) * n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) hb hb0 (by positivity)
    have k2 : Real.exp (4 * μ) * Real.exp (2 * μ) = Real.exp (6 * μ) := by
      rw [← Real.exp_add]; ring_nf
    calc 2 * a ^ 2 * Real.exp (-X / 4) * b * n = 2 * (a ^ 2 * Real.exp (-X / 4) * b) * n := by
          ring
      _ ≤ 2 * (Real.exp (4 * μ) / 16 * Real.exp (-X / 4) * (Real.exp (2 * μ) * n)) * n := by
          gcongr
      _ = Real.exp (6 * μ) * Real.exp (-X / 4) / 8 * n ^ 2 := by rw [← k2]; ring
      _ ≤ ε / 2 / 8 * n ^ 2 := by gcongr
      _ ≤ ε / 2 * n ^ 2 := by
          have : 0 ≤ ε / 2 * n ^ 2 := by positivity
          linarith
  -- the second term
  have hlogT : Real.log (2 * n / (n * Real.exp (-Y3))) ≤ 1 + Y3 := by
    rw [show 2 * n / (n * Real.exp (-Y3)) = 2 * Real.exp Y3 by
      rw [Real.exp_neg]; field_simp]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have k1 : a ^ 2 * Λ * (n * Real.exp (-Y3)) ≤ n / 16 := by
    calc a ^ 2 * Λ * (n * Real.exp (-Y3)) ≤
          Real.exp (4 * μ) / 16 * Real.exp Y2 * (n * Real.exp (-Y3)) := by gcongr
      _ = Real.exp (4 * μ + Y2 + -Y3) / 16 * n := by rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp 0 / 16 * n := by
          gcongr
          linarith
      _ = n / 16 := by rw [Real.exp_zero]; ring
  have hZ : 2 * (a ^ 2 * Λ) * (n * Real.exp (-Y3)) * n ^ 2 +
      16 * CG * n ^ 3 * (4 + 6 * Real.log (2 * n / (n * Real.exp (-Y3)))) ≤
      n ^ 3 * (1 + 16 * CG * (10 + 6 * Y3)) := by
    have k2 : 16 * CG * n ^ 3 * (4 + 6 * Real.log (2 * n / (n * Real.exp (-Y3)))) ≤
        16 * CG * n ^ 3 * (10 + 6 * Y3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have k3 : 2 * (a ^ 2 * Λ) * (n * Real.exp (-Y3)) * n ^ 2 ≤ 2 * (n / 16) * n ^ 2 := by
      have : 2 * (a ^ 2 * Λ) * (n * Real.exp (-Y3)) * n ^ 2 =
          2 * (a ^ 2 * Λ * (n * Real.exp (-Y3))) * n ^ 2 := by ring
      rw [this]
      gcongr
    have k4 : 0 < n ^ 3 := by positivity
    nlinarith
  have hDabs : Dd ≤ |C| * n / √L := hD.trans (by gcongr; exact le_abs_self C)
  have hZ0 : 0 ≤ 1 + 16 * CG * (10 + 6 * Y3) := by positivity
  have t2 : √(Dd * (2 * (a ^ 2 * Λ) * (n * Real.exp (-Y3)) * n ^ 2 +
      16 * CG * n ^ 3 * (4 + 6 * Real.log (2 * n / (n * Real.exp (-Y3)))))) ≤ ε / 2 * n ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 2 * n ^ 2)]
    refine Real.sqrt_le_sqrt ?_
    calc _ ≤ Dd * (n ^ 3 * (1 + 16 * CG * (10 + 6 * Y3))) := mul_le_mul_of_nonneg_left hZ hD0
      _ ≤ |C| * n / √L * (n ^ 3 * (1 + 16 * CG * (10 + 6 * Y3))) :=
          mul_le_mul_of_nonneg_right hDabs (by positivity)
      _ = n ^ 4 * (|C| * (1 + 16 * CG * (10 + 6 * Y3))) / √L := by ring
      _ ≤ n ^ 4 * ((ε / 2) ^ 2 * √L) / √L := by gcongr
      _ = (ε / 2 * n ^ 2) ^ 2 := by field_simp
  linarith

set_option maxHeartbeats 1000000 in
/-- **The final heights.** With the level `h_g = 3e^{2φ} e^φ H e^{5φ(m+m²)}` of
`pairLevel_of_heightArith`, a denominator `D ≤ e^{h_g N}` with `N + 1 ≤ 2e^{4μ + μL^τ}` and the
sum `S` of the widths: a number `y ≤ D e^{h_g} (1 + S)` has `log⁺ y ≤ exp(L^ξ)`. -/
theorem posLog_le_of_heightArith {Cz Cm CG C ξ ε L : ℝ} (hA : HeightArith Cz Cm CG C ξ ε L)
    {m N : ℕ} {x dK S D y : ℝ} (hdK : dK ≤ 200 * Real.log L ^ 2)
    (hmμ : (m : ℝ) ≤ 6 * L ^ (ξ / 10000)) (hxd : x ≤ dK)
    (hN : (N : ℝ) + 1 ≤ 2 * Real.exp (4 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * L ^ (ξ / 4)))
    (hS : 0 ≤ S) (hSb : 2 + S ≤ Real.exp (3 * L))
    (hD : D ≤ Real.exp (3 * Real.exp (2 * L ^ (ξ / 160)) * (Real.exp (L ^ (ξ / 160)) *
      Real.exp (x * L ^ (ξ / 80)) * Real.exp (5 * L ^ (ξ / 160)) ^ (m + m ^ 2))) ^ N)
    (hy0 : 0 ≤ y)
    (hy : y ≤ D * Real.exp (3 * Real.exp (2 * L ^ (ξ / 160)) * (Real.exp (L ^ (ξ / 160)) *
      Real.exp (x * L ^ (ξ / 80)) * Real.exp (5 * L ^ (ξ / 160)) ^ (m + m ^ 2))) * (1 + S)) :
    Real.posLog y ≤ Real.exp (L ^ ξ) := by
  obtain ⟨hL, hW, hφ, hμ1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c17⟩ := hA
  have hL0 : 0 < L := by linarith
  have hexpW : Real.exp (Real.log L) = L := Real.exp_log hL0
  have hLα0 : 0 ≤ L ^ (ξ / 80) := Real.rpow_nonneg hL0.le _
  have hLτ0 : 0 ≤ L ^ (ξ / 4) := Real.rpow_nonneg hL0.le _
  generalize L ^ (ξ / 10000) = μ at *
  generalize L ^ (ξ / 160) = φ at *
  generalize Real.log L = W at *
  generalize L ^ (ξ / 80) = Lα at *
  generalize L ^ (ξ / 4) = Lτ at *
  have hμ0 : 0 ≤ μ := by linarith
  have hφ0 : 0 ≤ φ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) + m ^ 2 ≤ 42 * μ ^ 2 := by nlinarith
  set hg := 3 * Real.exp (2 * φ) * (Real.exp φ * Real.exp (x * Lα) *
    Real.exp (5 * φ) ^ (m + m ^ 2)) with hhg
  obtain ⟨Y, hY⟩ : ∃ Y, Y = φ * (3 + 210 * μ ^ 2) + 200 * W ^ 2 * Lα := ⟨_, rfl⟩
  have hg_le : hg ≤ 3 * Real.exp Y := by
    have e : Real.exp (2 * φ) * (Real.exp φ * Real.exp (x * Lα) * Real.exp (5 * φ) ^ (m + m ^ 2))
        = Real.exp (φ * (3 + 5 * (((m + m ^ 2 : ℕ)) : ℝ)) + x * Lα) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hhg, mul_assoc, e]
    gcongr
    push_cast
    have k1 : φ * (3 + 5 * ((m : ℝ) + m ^ 2)) ≤ φ * (3 + 210 * μ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hφ0
    have k2 : x * Lα ≤ 200 * W ^ 2 * Lα := mul_le_mul_of_nonneg_right (hxd.trans hdK) hLα0
    rw [hY]
    linarith
  have hg0 : 0 ≤ hg := by positivity
  have hy1 : y ≤ Real.exp (hg * (N + 1) + 3 * L) := by
    refine hy.trans ?_
    have k1 : D * Real.exp hg ≤ Real.exp hg ^ N * Real.exp hg :=
      mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
    have k2 : 1 + S ≤ Real.exp (3 * L) := by linarith
    have k3 : Real.exp hg ^ N * Real.exp hg * Real.exp (3 * L) =
        Real.exp (hg * (N + 1) + 3 * L) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← k3]
    exact mul_le_mul k1 k2 (by linarith) (by positivity)
  have hNb : hg * (N + 1) ≤ 3 * Real.exp Y * (2 * Real.exp (4 * μ + μ * Lτ)) :=
    mul_le_mul hg_le hN (by positivity) (by positivity)
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = Y + (4 * μ + μ * Lτ) := ⟨_, rfl⟩
  have hY'0 : 0 ≤ Y' := by rw [hY']; positivity
  have hfin : 1 + (hg * (N + 1) + 3 * L) ≤ Real.exp (4 + W + Y') := by
    have e1 : Real.exp Y * Real.exp (4 * μ + μ * Lτ) = Real.exp Y' := by
      rw [hY', ← Real.exp_add]
    have e4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have e2 : Real.exp (4 + W + Y') = Real.exp 2 * Real.exp 2 * (L * Real.exp Y') := by
      rw [Real.exp_add (4 + W) Y', Real.exp_add 4 W, hexpW, e4]; ring
    rw [e2]
    have hY'1 : 1 ≤ Real.exp Y' := Real.one_le_exp hY'0
    have p0 := five_le_exp_two
    have p1 : 25 * (L * Real.exp Y') ≤ Real.exp 2 * Real.exp 2 * (L * Real.exp Y') :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have p2 : 3 * Real.exp Y' ≤ L * Real.exp Y' := mul_le_mul_of_nonneg_right hL (by positivity)
    have p3 : L ≤ L * Real.exp Y' := le_mul_of_one_le_right hL0.le hY'1
    nlinarith
  have hlog : Real.log (1 + y) ≤ 1 + (hg * (N + 1) + 3 * L) := by
    have k : 1 + y ≤ Real.exp (1 + (hg * (N + 1) + 3 * L)) := by
      rw [Real.exp_add]
      have : 0 ≤ hg * (N + 1) + 3 * L := by positivity
      have h1 : 1 ≤ Real.exp (hg * (N + 1) + 3 * L) := Real.one_le_exp this
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    calc Real.log (1 + y) ≤ Real.log (Real.exp (1 + (hg * (N + 1) + 3 * L))) :=
          Real.log_le_log (by linarith) k
      _ = _ := Real.log_exp _
  calc Real.posLog y ≤ Real.log (1 + y) := Real.posLog_le_log_one_add hy0
    _ ≤ 1 + (hg * (N + 1) + 3 * L) := hlog
    _ ≤ Real.exp (4 + W + Y') := by linarith
    _ ≤ Real.exp (L ^ ξ) := Real.exp_le_exp.2 (by rw [hY', hY]; linarith)

end ArithmeticRigidity.AssertionB
