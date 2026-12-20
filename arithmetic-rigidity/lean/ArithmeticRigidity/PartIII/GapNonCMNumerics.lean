/-
Part IV, Section 12 (`nc:sec:kappa`): the real-variable part of the proof of Theorem
`nc:thm:kappa`. Nothing here mentions a number field.

* `sinh_le_of_le_half`      : `sinh (0.48 z) ≤ z / 2` for `0 ≤ z ≤ 1` (the paper uses the
                              concavity of `arsinh` with the constant `0.9624`; we use `0.96`,
                              which is enough for all the constants of the theorem).
* `kappa_sq_lower`          : the algebra of Proposition `nc:prop:23` and of the "insertion"
                              steps of Theorems `nc:thm:l0`, `nc:thm:l1`.
* `exists_packing_params`   : the parameters `α = π/2`, `b` of Theorem `nc:thm:l0`.
* `l0_final`, `l1_final`    : the evaluation of the closed forms.
-/
import ArithmeticRigidity.PartIII.Statements

namespace ArithmeticRigidity
namespace PartIII
namespace NonCM

open Real

/-- `sinh t ≤ t + t³/6 + t⁵/100` for `0 ≤ t ≤ 1`. -/
theorem sinh_le_poly {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.sinh t ≤ t + t ^ 3 / 6 + t ^ 5 / 100 := by
  have ha := Real.exp_bound (x := t) (by rw [abs_of_nonneg h0]; exact h1) (n := 5) (by norm_num)
  have hb := Real.exp_bound (x := -t) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 5)
    (by norm_num)
  rw [abs_of_nonneg h0] at ha
  rw [abs_neg, abs_of_nonneg h0] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ha hb
  have ha' := (abs_le.1 ha).2
  have hb' := (abs_le.1 hb).1
  rw [Real.sinh_eq]
  norm_num at ha' hb'
  nlinarith [ha', hb']

/-- `2 sinh (0.48 z) ≤ z` for `0 ≤ z ≤ 1`, with strict inequality for `z > 0`. -/
theorem two_sinh_lt {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) : 2 * Real.sinh (0.48 * z) < z := by
  have ht0 : 0 ≤ 0.48 * z := by positivity
  have ht1 : 0.48 * z ≤ 1 := by nlinarith
  have h := sinh_le_poly ht0 ht1
  have hz2 : z ^ 2 ≤ 1 := by nlinarith
  have hz4 : z ^ 4 ≤ 1 := by nlinarith
  have e3 : (0.48 * z) ^ 3 = 0.48 ^ 3 * z * z ^ 2 := by ring
  have e5 : (0.48 * z) ^ 5 = 0.48 ^ 5 * z * z ^ 4 := by ring
  rw [e3, e5] at h
  have h3 : z * z ^ 2 ≤ z := by nlinarith
  have h5 : z * z ^ 4 ≤ z := by nlinarith
  nlinarith

theorem pi_sq_lt : π ^ 2 < 9.8697 := by
  have h := Real.pi_lt_d4
  have h0 := Real.pi_pos
  nlinarith

theorem pi_pow_four_lt : π ^ 4 < 97.411 := by
  have h := pi_sq_lt
  have h0 : 0 < π ^ 2 := by positivity
  have e : π ^ 4 = π ^ 2 * π ^ 2 := by ring
  rw [e]
  nlinarith

/-- **The algebra of Proposition `nc:prop:23` and of the insertion steps.** All quantities
are real numbers: `q = 2^r`, `sK = √|d_K|`, `sF = √|d_F|`, `G` a lower bound for the relative
regulator `Reg¹`, `T0` a lower bound for `∏ t'(𝔭)`. -/
theorem kappa_sq_lower (e l s : ℕ)
    {q E sK sF RK RF hK hF wK wF j idx G T0 ρK ρF κ2 : ℝ}
    (hq : 0 < q) (hsK : 0 < sK) (hsF : 0 < sF) (hRK : 0 < RK) (hRF : 0 < RF)
    (hhK : 0 < hK) (hhF : 0 < hF) (hwK : 0 < wK) (hwF : 2 ≤ wF) (hG : 0 ≤ G) (hT0 : 0 < T0) (hE : 0 < E)
    (hρK : ρK = 2 ^ (2 * l) * (2 * π) ^ (e + 2 * s) * RK * hK / (wK * sK))
    (hρF : ρF = 2 ^ (e + l) * (2 * π) ^ s * RF * hF / (wF * sF))
    (hκ : κ2 = (2 / q) ^ 2 * (ρK / ρF * E / (π * ρF)) * ((2 / π) ^ e) ^ 2 * ((3 / π) ^ s) ^ 2 *
      (sK ^ 2 / sF ^ 2))
    (hchev : hF * q * 2 ^ e ≤ 2 * hK * idx) (hidx : idx ≤ j) (hreg : j * RF * G ≤ 2 * RK)
    (hT : T0 ≤ E * sK / (q * sF ^ 2))
    (hΨ : 1 / 2 * (6 / π) ^ (e + l) * (72 / π ^ 3) ^ s ≤ sF / ρF) :
    1 / π * (48 / π ^ 2) ^ e * (12 / π) ^ l * (1296 / π ^ 4) ^ s * T0 * (G / wK) ≤ κ2 := by
  have hπ := Real.pi_pos
  have hwF0 : 0 < wF := by linarith
  set A : ℝ := 4 / (π * q) * ((2 / π) ^ e) ^ 2 * ((3 / π) ^ s) ^ 2 * 2 ^ l * π ^ e * (2 * π) ^ s
    with hA
  have hApos : 0 < A := by positivity
  have key : κ2 = A * (E * sK / (q * sF ^ 2)) * (sF / ρF) * wF * (RK * hK / (wK * RF * hF)) := by
    rw [hκ, hA, hρK, hρF]
    field_simp
    ring
  -- the class number and regulator part
  have hM : q * 2 ^ e * G / (4 * wK) ≤ RK * hK / (wK * RF * hF) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : hF * q * 2 ^ e * (RF * G) ≤ 2 * hK * j * (RF * G) := by
      have : hF * q * 2 ^ e ≤ 2 * hK * j := hchev.trans (by gcongr)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : 2 * hK * (j * RF * G) ≤ 2 * hK * (2 * RK) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans (by linarith [h2] : 2 * hK * j * (RF * G) ≤
      2 * hK * (2 * RK))) hwK.le]
  have hM0 : 0 ≤ q * 2 ^ e * G / (4 * wK) := by positivity
  have hψ0 : 0 < 1 / 2 * (6 / π) ^ (e + l) * (72 / π ^ 3) ^ s := by positivity
  have hρF0 : 0 < ρF := by rw [hρF]; positivity
  have hT' : 0 ≤ E * sK / (q * sF ^ 2) := by positivity
  have hΨ' : 0 ≤ sF / ρF := by positivity
  have step : A * T0 * (1 / 2 * (6 / π) ^ (e + l) * (72 / π ^ 3) ^ s) * 2 *
      (q * 2 ^ e * G / (4 * wK)) ≤ κ2 := by
    rw [key]
    gcongr
  refine le_of_eq_of_le ?_ step
  have He : (48 / π ^ 2 : ℝ) ^ e = ((2 / π) ^ e) ^ 2 * π ^ e * (6 / π) ^ e * 2 ^ e := by
    rw [← pow_mul, mul_comm e 2, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
    ring
  have Hl : (12 / π : ℝ) ^ l = 2 ^ l * (6 / π) ^ l := by
    rw [← mul_pow]
    congr 1
    ring
  have Hs : (1296 / π ^ 4 : ℝ) ^ s = ((3 / π) ^ s) ^ 2 * (2 * π) ^ s * (72 / π ^ 3) ^ s := by
    rw [← pow_mul, mul_comm s 2, pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
    ring
  rw [He, Hl, Hs, hA, pow_add]
  generalize ((2 / π) ^ e) ^ 2 = X1
  generalize ((3 / π) ^ s) ^ 2 = X2
  generalize (6 / π) ^ e = X3
  generalize (6 / π) ^ l = X4
  generalize (72 / π ^ 3) ^ s = X5
  generalize (2 * π) ^ s = X6
  field_simp

/-- The parameters of Theorem `nc:thm:l0`: `α = π/2` and a `b` with `2 sinh b ≤ 2^{-e/(2s)}`
and `b² ≥ 0.2304 · 2^{-e/s}`. -/
theorem exists_l0_param (e s : ℕ) (hs : 1 ≤ s) :
    ∃ b : ℝ, 0 < b ∧ b < π / 2 ∧ (2 : ℝ) ^ e * (2 * Real.sinh b) ^ (2 * s) ≤ 1 ∧
      (b ^ 2 / 2) ^ s = 0.1152 ^ s / 2 ^ e := by
  set z : ℝ := ((1 : ℝ) / 2 ^ e) ^ ((1 : ℝ) / (2 * s)) with hz
  have hbase0 : (0 : ℝ) < 1 / 2 ^ e := by positivity
  have hbase1 : (1 : ℝ) / 2 ^ e ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hbase0 _
  have hz1 : z ≤ 1 := Real.rpow_le_one hbase0.le hbase1 (by positivity)
  have hs0 : (0 : ℝ) < 2 * s := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hzpow : z ^ (2 * s) = 1 / 2 ^ e := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hbase0.le]
    have : (1 : ℝ) / (2 * s) * ((2 * s : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  refine ⟨0.48 * z, by positivity, ?_, ?_, ?_⟩
  · have := Real.pi_gt_d4
    nlinarith
  · have h1 : (2 * Real.sinh (0.48 * z)) ^ (2 * s) ≤ z ^ (2 * s) := by
      refine pow_le_pow_left₀ ?_ (two_sinh_lt hz0 hz1).le _
      have : 0 ≤ Real.sinh (0.48 * z) := Real.sinh_nonneg_iff.2 (by positivity)
      positivity
    calc (2 : ℝ) ^ e * (2 * Real.sinh (0.48 * z)) ^ (2 * s) ≤ 2 ^ e * z ^ (2 * s) := by gcongr
      _ = 1 := by rw [hzpow]; field_simp
  · have e1 : ((0.48 * z) ^ 2 / 2) ^ s = 0.1152 ^ s * z ^ (2 * s) := by
      rw [pow_mul, ← mul_pow]
      congr 1
      ring
    rw [e1, hzpow]
    ring

/-- **The evaluation for `l = 0`** (closed form of Theorem `nc:thm:l0`, with `0.96` in place
of `0.9624`): `(1/π) (12/π²)^e (298.5984/π⁴)^s ≥ 1.186` for `e, s ≥ 1`, and `≥ 1.44` unless
`e = s = 1`. -/
theorem l0_closed (e s : ℕ) (he : 1 ≤ e) (hs : 1 ≤ s) :
    1.186 ≤ 1 / π * (12 / π ^ 2) ^ e * (298.5984 / π ^ 4) ^ s ∧
    ((e ≠ 1 ∨ s ≠ 1) → 1.44 ≤ 1 / π * (12 / π ^ 2) ^ e * (298.5984 / π ^ 4) ^ s) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have h2 := pi_sq_lt
  have h4 := pi_pow_four_lt
  have ha : (1.2158 : ℝ) ≤ 12 / π ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hb : (3.0653 : ℝ) ≤ 298.5984 / π ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hae : ∀ n : ℕ, (1.2158 : ℝ) ^ n ≤ (12 / π ^ 2) ^ n :=
    fun n => pow_le_pow_left₀ (by norm_num) ha n
  have hbs : ∀ n : ℕ, (3.0653 : ℝ) ^ n ≤ (298.5984 / π ^ 4) ^ n :=
    fun n => pow_le_pow_left₀ (by norm_num) hb n
  have hmono_a : ∀ {m n : ℕ}, m ≤ n → (1.2158 : ℝ) ^ m ≤ 1.2158 ^ n :=
    fun h => pow_le_pow_right₀ (by norm_num) h
  have hmono_b : ∀ {m n : ℕ}, m ≤ n → (3.0653 : ℝ) ^ m ≤ 3.0653 ^ n :=
    fun h => pow_le_pow_right₀ (by norm_num) h
  have hinv : (1 : ℝ) / 3.1416 ≤ 1 / π := by
    apply one_div_le_one_div_of_le hπ hπ4.le
  have gen : ∀ m n : ℕ, m ≤ e → n ≤ s →
      1 / 3.1416 * (1.2158 : ℝ) ^ m * 3.0653 ^ n ≤
        1 / π * (12 / π ^ 2) ^ e * (298.5984 / π ^ 4) ^ s := by
    intro m n hm hn
    have h1 := (hmono_a hm).trans (hae e)
    have h2 := (hmono_b hn).trans (hbs s)
    have p1 : (0 : ℝ) ≤ 1.2158 ^ m := by positivity
    have p2 : (0 : ℝ) ≤ 3.0653 ^ n := by positivity
    gcongr
  refine ⟨le_trans (by norm_num) (gen 1 1 he hs), fun h => ?_⟩
  rcases h with h | h
  · exact le_trans (by norm_num) (gen 2 1 (by omega) hs)
  · exact le_trans (by norm_num) (gen 1 2 he (by omega))

/-- The parameters of Theorem `nc:thm:l1`: `c = 1` and an `S` with
`(2 sinh (S/(2l)))^l (2 cosh (1/2))^{2s} < 2^{-e}`. -/
theorem exists_l1_param (e l s : ℕ) (hl : 1 ≤ l) :
    ∃ S : ℝ, 0 < S ∧
      (2 * Real.sinh (S / (2 * l))) ^ l * (2 * Real.cosh (1 / 2)) ^ (2 * s) < 1 / 2 ^ e ∧
      S ^ l = (0.96 * l) ^ l / (2 ^ e * (2 * Real.cosh (1 / 2)) ^ (2 * s)) := by
  set D : ℝ := (2 * Real.cosh (1 / 2)) ^ (2 * s) with hD
  have hc1 : 1 ≤ Real.cosh (1 / 2) := Real.one_le_cosh _
  have hD1 : 1 ≤ D := one_le_pow₀ (by linarith)
  have hD0 : 0 < D := by linarith
  set base : ℝ := 1 / (2 ^ e * D) with hbase
  have hbase0 : 0 < base := by positivity
  have hbase1 : base ≤ 1 := by
    rw [hbase, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    nlinarith
  set z : ℝ := base ^ ((1 : ℝ) / l) with hz
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hz0 : 0 < z := Real.rpow_pos_of_pos hbase0 _
  have hz1 : z ≤ 1 := Real.rpow_le_one hbase0.le hbase1 (by positivity)
  have hzpow : z ^ l = base := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hbase0.le]
    have : (1 : ℝ) / l * (l : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  refine ⟨0.96 * l * z, by positivity, ?_, ?_⟩
  · have harg : 0.96 * l * z / (2 * l) = 0.48 * z := by
      field_simp
      ring
    rw [harg]
    have hsn : 0 ≤ Real.sinh (0.48 * z) := Real.sinh_nonneg_iff.2 (by positivity)
    have h1 : (2 * Real.sinh (0.48 * z)) ^ l < z ^ l :=
      pow_lt_pow_left₀ (two_sinh_lt hz0 hz1) (by positivity) (by omega)
    calc (2 * Real.sinh (0.48 * z)) ^ l * D < z ^ l * D := by gcongr
      _ = 1 / 2 ^ e := by
        rw [hzpow, hbase]
        field_simp
  · rw [mul_pow, hzpow, hbase]
    field_simp

/-- `(2 cosh (1/2))² ≤ 6`. -/
theorem two_cosh_half_sq_le : (2 * Real.cosh (1 / 2)) ^ 2 ≤ 6 := by
  have h : (2 * Real.cosh (1 / 2)) ^ 2 = Real.exp 1 + Real.exp (-1) + 2 := by
    rw [Real.cosh_eq]
    have e1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    have e2 : Real.exp (-1) = Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by
      rw [← Real.exp_add]; norm_num
    have e3 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [e1, e2]
    nlinarith [e3]
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  linarith

/-- **The evaluation for `l ≥ 1`** (closed form of Theorem `nc:thm:l1` with `c = 1` and
`0.96` in place of `0.9624`). -/
theorem l1_closed (e l s : ℕ) (he : 1 ≤ e) (hl : 1 ≤ l) :
    1.419 ≤ 1 / π * (48 / π ^ 2) ^ e * (12 / π) ^ l * (1296 / π ^ 4) ^ s *
      (2 ^ s * ((0.96 * l) ^ l / (2 ^ e * (2 * Real.cosh (1 / 2)) ^ (2 * s))) /
        (2 ^ l * (l.factorial : ℝ))) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have h2 := pi_sq_lt
  have h4 := pi_pow_four_lt
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (2 * Real.cosh (1 / 2)) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    have : 1 ≤ Real.cosh (1 / 2) := Real.one_le_cosh _
    rw [hD]
    positivity
  have hD6 : D ≤ 6 := hD ▸ two_cosh_half_sq_le
  have hfact : 0 < (l.factorial : ℝ) := by exact_mod_cast l.factorial_pos
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  -- rewrite as a product of three factors
  have key : 1 / π * (48 / π ^ 2) ^ e * (12 / π) ^ l * (1296 / π ^ 4) ^ s *
      (2 ^ s * ((0.96 * l) ^ l / (2 ^ e * (2 * Real.cosh (1 / 2)) ^ (2 * s))) /
        (2 ^ l * (l.factorial : ℝ))) =
      1 / π * (24 / π ^ 2) ^ e * ((5.76 / π) ^ l * ((l : ℝ) ^ l / l.factorial)) *
        (2592 / (π ^ 4 * D)) ^ s := by
    rw [pow_mul (2 * Real.cosh (1 / 2)) 2 s, ← hD]
    have e1 : (48 / π ^ 2 : ℝ) ^ e = (24 / π ^ 2) ^ e * 2 ^ e := by
      rw [← mul_pow]; congr 1; ring
    have e2 : (12 / π : ℝ) ^ l = (5.76 / π) ^ l * 2 ^ l / 0.96 ^ l := by
      rw [← mul_pow, ← div_pow]; congr 1; ring
    have e3 : (1296 / π ^ 4 : ℝ) ^ s = (2592 / (π ^ 4 * D)) ^ s * D ^ s / 2 ^ s := by
      rw [← mul_pow, ← div_pow]; congr 1; field_simp; ring
    rw [e1, e2, e3, mul_pow]
    generalize (24 / π ^ 2) ^ e = X1
    generalize (5.76 / π) ^ l = X2
    generalize (2592 / (π ^ 4 * D)) ^ s = X3
    have h96 : (0 : ℝ) < 0.96 ^ l := by positivity
    generalize (0.96 : ℝ) ^ l = X4 at h96 ⊢
    have hDs : 0 < D ^ s := by positivity
    generalize D ^ s = X5 at hDs ⊢
    field_simp
  rw [key]
  have f1 : (2.4316 : ℝ) ≤ (24 / π ^ 2) ^ e := by
    have ha : (2.4316 : ℝ) ≤ 24 / π ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (2.4316 : ℝ) ≤ 24 / π ^ 2 := ha
      _ = (24 / π ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (24 / π ^ 2) ^ e := pow_le_pow_right₀ (le_trans (by norm_num) ha) he
  have f2 : (1.8334 : ℝ) ≤ (5.76 / π) ^ l * ((l : ℝ) ^ l / l.factorial) := by
    have ha : (1.8334 : ℝ) ≤ 5.76 / π := by
      rw [le_div_iff₀ hπ]
      nlinarith
    have hb : (5.76 / π : ℝ) ≤ (5.76 / π) ^ l := by
      calc (5.76 / π : ℝ) = (5.76 / π) ^ 1 := (pow_one _).symm
        _ ≤ (5.76 / π) ^ l := pow_le_pow_right₀ (le_trans (by norm_num) ha) hl
    have hc : (1 : ℝ) ≤ (l : ℝ) ^ l / l.factorial := by
      rw [le_div_iff₀ hfact, one_mul]
      exact_mod_cast Nat.factorial_le_pow l
    have hpos : (0 : ℝ) ≤ (5.76 / π) ^ l := by positivity
    nlinarith
  have f3 : (1 : ℝ) ≤ (2592 / (π ^ 4 * D)) ^ s := by
    apply one_le_pow₀
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hinv : (1 : ℝ) / 3.1416 ≤ 1 / π := one_div_le_one_div_of_le hπ hπ4.le
  have step : (1 : ℝ) / 3.1416 * 2.4316 * 1.8334 * 1 ≤
      1 / π * (24 / π ^ 2) ^ e * ((5.76 / π) ^ l * ((l : ℝ) ^ l / l.factorial)) *
        (2592 / (π ^ 4 * D)) ^ s := by
    gcongr
  exact le_trans (by norm_num) step

end NonCM
end PartIII
end ArithmeticRigidity
