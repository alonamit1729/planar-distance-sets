/-
The intervals of Section 15 and the inequalities in `L` that the proof of Proposition 16.1 of
Price's manuscript (Hexagon 2612.03581v1) uses.

Section 15: "Form intervals `[R, R^{1.1})` starting with `R = S^A` and replacing `R` by `R^{1.1}`,
through the last start not exceeding the eligibility bound. There are `O(W)` intervals."

Section 16: "Put `ζ = θ/10`, take `b` even with `ζb/2 > C + 50`, then take `A` sufficiently large
for Section 15. ... There are only `O(W)` groups to combine, leaving the log number `< L^θ` and the
exceptional count as asserted."

THIS FILE (Claude):
* `ivStart_zero`, `ivStart_succ`, `ivStart_mono`, `exists_interval`: `R₀ = L^A`,
  `R_{i+1} = R_i^{1.1}`, the starts increase, and every prime `L^A < p` lies in an interval.
* `card_intervals_le`: there are at most `11 log L + 1` interval starts `R_i ≤ √n F^{−20}`
  ("There are `O(W)` intervals").
* `one_le_bigF`, `eligBound_le_sqrt`, `two_le_kStar`.
* `OrderArith`: the inequalities in `L = log 2n` used in the proof of Proposition 16.1, and
  `eventually_orderArith`: they hold for all large `L`.
-/
import ArithmeticRigidity.AssertionB.GroupSegments
import ArithmeticRigidity.AssertionB.HeightConditions

open Finset Filter

namespace ArithmeticRigidity.AssertionB

/-! ### The intervals -/

theorem log_two_mul_nonneg (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    exact Real.log_nonneg (by linarith)

/-- `R₀ = L^A`. -/
theorem ivStart_zero (n : ℕ) (A : ℝ) : ivStart n A 0 = Real.log (2 * n) ^ A := by
  simp [ivStart]

/-- `R_{i+1} = R_i^{1.1}`. -/
theorem ivStart_succ (n : ℕ) (A : ℝ) (i : ℕ) :
    ivStart n A (i + 1) = ivStart n A i ^ (11 / 10 : ℝ) := by
  rw [ivStart, ivStart, ← Real.rpow_mul (log_two_mul_nonneg n), pow_succ, mul_assoc]

/-- The interval starts increase. -/
theorem ivStart_mono {n : ℕ} {A : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ Real.log (2 * n)) {i i' : ℕ}
    (h : i ≤ i') : ivStart n A i ≤ ivStart n A i' :=
  Real.rpow_le_rpow_of_exponent_le hL
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hA)

theorem ivStart_nonneg (n : ℕ) (A : ℝ) (i : ℕ) : 0 ≤ ivStart n A i :=
  Real.rpow_nonneg (log_two_mul_nonneg n) _

/-- **Every prime `p > L^A` lies in an interval** `[R_i, R_{i+1})`. -/
theorem exists_interval {n : ℕ} {A : ℝ} (hA : 0 < A) (hL : 1 < Real.log (2 * n)) {p : ℕ}
    (hp : ivStart n A 0 < p) : ∃ i, ivStart n A i ≤ p ∧ (p : ℝ) < ivStart n A (i + 1) := by
  classical
  have hex : ∃ i, (p : ℝ) < ivStart n A (i + 1) := by
    have h1 : Tendsto (fun i : ℕ => A * (11 / 10 : ℝ) ^ (i + 1)) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 11 / 10)).comp
        (tendsto_add_atTop_nat 1)).const_mul_atTop hA
    have h2 := (tendsto_rpow_atTop_of_base_gt_one _ hL).comp h1
    exact (h2.eventually_gt_atTop (p : ℝ)).exists
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    exact hp.le
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at hmin
    rw [hk]
    exact hmin

/-! ### `F`, `K_*` and the eligibility bound -/

theorem one_le_bigF (n : ℕ) : 1 ≤ bigF n :=
  Real.one_le_exp (by positivity)

theorem bigF_pos (n : ℕ) : 0 < bigF n := Real.exp_pos _

theorem eligBound_le_sqrt (n : ℕ) : eligBound n ≤ Real.sqrt n :=
  div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ (one_le_bigF n))

theorem two_le_kStar {n : ℕ} (hn : 4 ≤ n) : 2 ≤ kStar n := by
  have h1 : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h2 : 1 ≤ bigF n ^ 50 := one_le_pow₀ (one_le_bigF n)
  unfold kStar
  nlinarith

/-- **There are at most `11 log L + 1` intervals** ("There are `O(W)` intervals"): if `N` counts
the interval starts `R_i ≤ √n F^{−20}`, with `A ≥ 1` and `log L ≥ 1`, then
`N ≤ 11 log L + 1`. -/
theorem card_intervals_le {n : ℕ} {A : ℝ} (hA : 1 ≤ A) (hW : 1 ≤ Real.log (Real.log (2 * n)))
    {N : ℕ} (hN : ∀ i : ℕ, i < N ↔ ivStart n A i ≤ eligBound n) :
    (N : ℝ) ≤ 11 * Real.log (Real.log (2 * n)) + 1 := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.cast_zero]
    linarith
  obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hR := (hN k).1 (by omega)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (2 * n) := ⟨_, rfl⟩
  rw [← hLdef] at hW
  have hL1 : 1 < L := by
    by_contra h
    push Not at h
    have : Real.log L ≤ 0 := Real.log_nonpos (by rw [hLdef]; exact log_two_mul_nonneg n) h
    linarith
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [hLdef, h] at hL1
      norm_num at hL1
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- `R_k ≤ √n ≤ 2n = e^L`
  have h1 : ivStart n A k ≤ 2 * n := by
    refine hR.trans ((eligBound_le_sqrt n).trans ?_)
    have : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left hn'.le]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    linarith
  have h2 : A * (11 / 10 : ℝ) ^ k * Real.log L ≤ L := by
    have hpos : 0 < ivStart n A k := Real.rpow_pos_of_pos (by linarith) _
    have := Real.log_le_log hpos h1
    rwa [ivStart, Real.log_rpow (by linarith), ← hLdef] at this
  have h3 : (11 / 10 : ℝ) ^ k ≤ L := by
    have hk0 : 0 ≤ (11 / 10 : ℝ) ^ k := by positivity
    have e1 : (11 / 10 : ℝ) ^ k ≤ A * (11 / 10 : ℝ) ^ k := le_mul_of_one_le_left hk0 hA
    have e2 : A * (11 / 10 : ℝ) ^ k ≤ A * (11 / 10 : ℝ) ^ k * Real.log L :=
      le_mul_of_one_le_right (by positivity) hW
    linarith
  have h4 : (k : ℝ) * Real.log (11 / 10) ≤ Real.log L := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3
  have h5 : (1 : ℝ) / 11 ≤ Real.log (11 / 10) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 11 / 10) (by norm_num)
    norm_num at this ⊢
    linarith
  have hk' : (k : ℝ) ≤ 11 * Real.log L := by
    have : (k : ℝ) * (1 / 11) ≤ Real.log L :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    linarith
  rw [hk, Nat.cast_add, Nat.cast_one, ← hLdef]
  linarith

/-! ### The inequalities in `L` -/

/-- `σ(L) = 4(1 + log 2L)`: with `L = log 2n`, the bound `4(1 + log(2 log 2n))` of
`sum_inv_places_le` for the primes up to `n`. -/
noncomputable def sigL (L : ℝ) : ℝ := 4 * (1 + Real.log (2 * L))

/-- `F = exp((log L)^{6100})` as a function of `L = log 2n`. -/
noncomputable def bigFL (L : ℝ) : ℝ := Real.exp (Real.log L ^ 6100)

theorem bigF_eq (n : ℕ) : bigF n = bigFL (Real.log (2 * n)) := rfl

/-- The cost per point of a group, divided by `n`, of the segment exclusions of Section 16:
double agreements, more than `T = L^{|C|+10}` hits, more than `X = ⌊L^{2ζ}⌋` hit primes in a small
interval (with `d ≤ L^ζ` places per prime and at most `11 log L + 1` intervals). -/
noncomputable def segCost (Cp ζ : ℝ) (s : ℕ) (L : ℝ) : ℝ :=
  L ^ ζ * sigL L / L ^ (100 : ℝ) + 2 * (L ^ Cp * (L ^ ζ * sigL L)) / L ^ (|Cp| + 10) +
    (11 * Real.log L + 1) *
      (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s / ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ))

/-- The cost of a group, divided by `n²`, of the segments on rich lines and of the excluded
comparisons of Section 16. -/
noncomputable def cmpCost (Cb Cd CG A L : ℝ) : ℝ :=
  Cb * L ^ (-1 / 10 : ℝ) + Real.sqrt (Cd * L ^ (-1 / 2 : ℝ) * (Cb * L ^ (1 / 10 : ℝ) +
    2 * (8 * CG * (4 + 6 * L) / bigFL L ^ 5 +
      Real.sqrt (Cb * L ^ (-29 : ℝ) * (8 * CG * (4 + 6 * L))) +
      8 * CG * (4 + 6 * L) / L ^ (A / 10))))

theorem sigL_le {L : ℝ} (hL : 0 < L) (hW : 1 ≤ Real.log L) : sigL L ≤ 12 * Real.log L := by
  rw [sigL, Real.log_mul two_ne_zero hL.ne']
  linarith [Real.log_two_lt_d9]

theorem sigL_nonneg {L : ℝ} (hL : 1 ≤ L) : 0 ≤ sigL L := by
  have : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  rw [sigL]
  positivity

theorem le_bigFL {L : ℝ} (hL : 0 < L) (hW : 1 ≤ Real.log L) : L ≤ bigFL L := by
  calc L = Real.exp (Real.log L) := (Real.exp_log hL).symm
    _ ≤ bigFL L := Real.exp_le_exp.2 (le_self_pow₀ hW (by norm_num))

/-- `C(⌊x⌋ + 1, s) ≥ (x/2)^s/s!` for `2s ≤ x`. -/
theorem choose_floor_ge {x : ℝ} {s : ℕ} (hx : 2 * (s : ℝ) ≤ x) :
    (x / 2) ^ s / s.factorial ≤ ((⌊x⌋₊ + 1).choose s : ℝ) := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hfl : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hs : s ≤ ⌊x⌋₊ + 1 + 1 := by
    have : (s : ℝ) < ⌊x⌋₊ + 1 + 1 := by linarith
    exact_mod_cast this.le
  have h := Nat.pow_le_choose (α := ℝ) s (⌊x⌋₊ + 1)
  have hcast : ((⌊x⌋₊ + 1 + 1 - s : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) + 1 + 1 - s := by
    rw [Nat.cast_sub hs]
    push_cast
    ring
  rw [hcast] at h
  refine le_trans ?_ h
  have hle : x / 2 ≤ (⌊x⌋₊ : ℝ) + 1 + 1 - s := by linarith
  have := pow_le_pow_left₀ (by positivity) hle s
  exact div_le_div_of_nonneg_right this (by positivity)

/-- `segCost` is at most `12L^{ζ−100} log L + 24L^{ζ−10} log L + 12 s! 48^s L^{−1}(log L)^{s+1}`
for `2s ≤ L^{2ζ}` and `|C| + 1 ≤ ζs`. -/
theorem segCost_le {Cp ζ L : ℝ} {s : ℕ} (hL : 3 ≤ L) (hW : 1 ≤ Real.log L)
    (hX : 2 * (s : ℝ) ≤ L ^ (2 * ζ)) (hs : |Cp| + 1 ≤ ζ * s) :
    segCost Cp ζ s L ≤ 12 * L ^ (ζ - 100) * Real.log L ^ 1 + 24 * L ^ (ζ - 10) * Real.log L ^ 1 +
      12 * (s.factorial * 48 ^ s) * L ^ (-1 : ℝ) * Real.log L ^ (s + 1) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hσ := sigL_le hL0 hW
  have hσ0 := sigL_nonneg hL1
  have hlog0 : 0 ≤ Real.log L := by linarith
  have hy0 : 0 < L ^ ζ := Real.rpow_pos_of_pos hL0 ζ
  have hCp : L ^ Cp ≤ L ^ |Cp| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self Cp)
  have hCp0 : 0 < L ^ Cp := Real.rpow_pos_of_pos hL0 Cp
  have hA0 : 0 < L ^ |Cp| := Real.rpow_pos_of_pos hL0 _
  -- the first term
  have t1 : L ^ ζ * sigL L / L ^ (100 : ℝ) ≤ 12 * L ^ (ζ - 100) * Real.log L ^ 1 := by
    rw [Real.rpow_sub hL0, pow_one]
    have h100 : 0 < L ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
    rw [div_le_iff₀ h100]
    have : L ^ ζ * sigL L ≤ L ^ ζ * (12 * Real.log L) := mul_le_mul_of_nonneg_left hσ hy0.le
    calc L ^ ζ * sigL L ≤ L ^ ζ * (12 * Real.log L) := this
      _ = 12 * (L ^ ζ / L ^ (100 : ℝ)) * Real.log L * L ^ (100 : ℝ) := by
          field_simp
  -- the second term
  have t2 : 2 * (L ^ Cp * (L ^ ζ * sigL L)) / L ^ (|Cp| + 10) ≤
      24 * L ^ (ζ - 10) * Real.log L ^ 1 := by
    have e : L ^ (ζ - 10) = L ^ |Cp| * L ^ ζ / L ^ (|Cp| + 10) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_sub hL0]
      congr 1
      ring
    rw [e, pow_one]
    have hpos : 0 < L ^ (|Cp| + 10) := Real.rpow_pos_of_pos hL0 _
    rw [div_le_iff₀ hpos]
    have h1 : L ^ Cp * (L ^ ζ * sigL L) ≤ L ^ |Cp| * (L ^ ζ * (12 * Real.log L)) :=
      mul_le_mul hCp (mul_le_mul_of_nonneg_left hσ hy0.le) (by positivity) hA0.le
    calc 2 * (L ^ Cp * (L ^ ζ * sigL L)) ≤ 2 * (L ^ |Cp| * (L ^ ζ * (12 * Real.log L))) := by
          linarith
      _ = 24 * (L ^ |Cp| * L ^ ζ / L ^ (|Cp| + 10)) * Real.log L * L ^ (|Cp| + 10) := by
          field_simp
          ring
  -- the third term
  have t3 : (11 * Real.log L + 1) *
      (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s / ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ)) ≤
      12 * (s.factorial * 48 ^ s) * L ^ (-1 : ℝ) * Real.log L ^ (s + 1) := by
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = L ^ ζ := ⟨_, rfl⟩
    rw [← hy] at hy0 ⊢
    have hx : L ^ (2 * ζ) = y ^ 2 := by
      rw [hy, ← Real.rpow_mul_natCast hL0.le]
      congr 1
      push_cast
      ring
    rw [hx] at hX ⊢
    have hys : L ^ |Cp| * L ≤ y ^ s := by
      rw [hy, ← Real.rpow_mul_natCast hL0.le]
      calc L ^ |Cp| * L = L ^ (|Cp| + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]
        _ ≤ L ^ (ζ * s) := Real.rpow_le_rpow_of_exponent_le hL1 hs
    have hC0 : 0 < (y ^ 2 / 2) ^ s / s.factorial := by positivity
    have hC := choose_floor_ge hX
    have hnum : 0 ≤ L ^ Cp * (2 * (y * sigL L)) ^ s := by positivity
    have step1 : L ^ Cp * (2 * (y * sigL L)) ^ s / ((⌊y ^ 2⌋₊ + 1).choose s : ℝ) ≤
        L ^ Cp * (2 * (y * sigL L)) ^ s / ((y ^ 2 / 2) ^ s / s.factorial) :=
      div_le_div_of_nonneg_left hnum hC0 hC
    have step2 : L ^ Cp * (2 * (y * sigL L)) ^ s / ((y ^ 2 / 2) ^ s / s.factorial) =
        s.factorial * (L ^ Cp * (4 * sigL L) ^ s / y ^ s) := by
      have hyne : y ≠ 0 := hy0.ne'
      have e1 : (2 * (y * sigL L)) / (y ^ 2 / 2) = (4 * sigL L) / y := by
        field_simp
        ring
      have e2 : (2 * (y * sigL L)) ^ s / (y ^ 2 / 2) ^ s = (4 * sigL L) ^ s / y ^ s := by
        rw [← div_pow, e1, div_pow]
      rw [div_div_eq_mul_div]
      calc L ^ Cp * (2 * (y * sigL L)) ^ s * s.factorial / (y ^ 2 / 2) ^ s
          = s.factorial * (L ^ Cp * ((2 * (y * sigL L)) ^ s / (y ^ 2 / 2) ^ s)) := by ring
        _ = _ := by rw [e2]; ring
    have step3 : L ^ Cp * (4 * sigL L) ^ s / y ^ s ≤
        L ^ |Cp| * (48 * Real.log L) ^ s / (L ^ |Cp| * L) := by
      have hys0 : 0 < L ^ |Cp| * L := by positivity
      have h4 : (4 * sigL L) ^ s ≤ (48 * Real.log L) ^ s :=
        pow_le_pow_left₀ (by positivity) (by linarith) s
      calc L ^ Cp * (4 * sigL L) ^ s / y ^ s ≤ L ^ |Cp| * (48 * Real.log L) ^ s / y ^ s :=
            div_le_div_of_nonneg_right (mul_le_mul hCp h4 (by positivity) hA0.le)
              (by positivity)
        _ ≤ L ^ |Cp| * (48 * Real.log L) ^ s / (L ^ |Cp| * L) :=
            div_le_div_of_nonneg_left (by positivity) hys0 hys
    have step4 : L ^ |Cp| * (48 * Real.log L) ^ s / (L ^ |Cp| * L) =
        48 ^ s * Real.log L ^ s * L ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, mul_pow]
      field_simp
    have hfac : (0 : ℝ) ≤ s.factorial := by positivity
    have hmain : L ^ Cp * (2 * (y * sigL L)) ^ s / ((⌊y ^ 2⌋₊ + 1).choose s : ℝ) ≤
        s.factorial * (48 ^ s * Real.log L ^ s * L ^ (-1 : ℝ)) := by
      rw [← step4]
      calc _ ≤ _ := step1
        _ = _ := step2
        _ ≤ _ := mul_le_mul_of_nonneg_left step3 hfac
    have hlead : 11 * Real.log L + 1 ≤ 12 * Real.log L := by linarith
    have hq0 : 0 ≤ L ^ Cp * (2 * (y * sigL L)) ^ s / ((⌊y ^ 2⌋₊ + 1).choose s : ℝ) := by
      positivity
    calc (11 * Real.log L + 1) *
          (L ^ Cp * (2 * (y * sigL L)) ^ s / ((⌊y ^ 2⌋₊ + 1).choose s : ℝ))
        ≤ (12 * Real.log L) * (s.factorial * (48 ^ s * Real.log L ^ s * L ^ (-1 : ℝ))) :=
          mul_le_mul hlead hmain hq0 (by positivity)
      _ = 12 * (s.factorial * 48 ^ s) * L ^ (-1 : ℝ) * Real.log L ^ (s + 1) := by ring
  unfold segCost
  linarith

/-- `cmpCost` is at most `(C_b + √(C_d K₀)) L^{−1/10}`, `K₀ = C_b + 320 C_G + 2√(80 C_b C_G)`. -/
theorem cmpCost_le {Cb Cd CG A L : ℝ} (hL : 3 ≤ L) (hW : 1 ≤ Real.log L) (hA : 20 ≤ A)
    (hCb : 0 ≤ Cb) (hCd : 0 ≤ Cd) (hCG : 0 ≤ CG) :
    cmpCost Cb Cd CG A L ≤ (Cb + Real.sqrt (Cd * (Cb + 320 * CG +
      2 * Real.sqrt (80 * Cb * CG)))) * L ^ (-1 / 10 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hF := le_bigFL hL0 hW
  have hlin : 4 + 6 * L ≤ 10 * L := by linarith
  have u1 : 8 * CG * (4 + 6 * L) / bigFL L ^ 5 ≤ 80 * CG := by
    have hF5 : L ≤ bigFL L ^ 5 := hF.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [div_le_iff₀ (pow_pos (show 0 < bigFL L from Real.exp_pos _) 5)]
    calc 8 * CG * (4 + 6 * L) ≤ 8 * CG * (10 * L) :=
          mul_le_mul_of_nonneg_left hlin (by linarith)
      _ = 80 * CG * L := by ring
      _ ≤ 80 * CG * bigFL L ^ 5 := mul_le_mul_of_nonneg_left hF5 (by linarith)
  have u2 : Real.sqrt (Cb * L ^ (-29 : ℝ) * (8 * CG * (4 + 6 * L))) ≤
      Real.sqrt (80 * Cb * CG) := by
    apply Real.sqrt_le_sqrt
    have h1 : L ^ (-29 : ℝ) ≤ L ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : L ^ (-1 : ℝ) * (4 + 6 * L) ≤ 10 := by
      rw [Real.rpow_neg_one, inv_mul_le_iff₀ hL0]
      linarith
    have h3 : L ^ (-29 : ℝ) * (4 + 6 * L) ≤ 10 :=
      le_trans (mul_le_mul_of_nonneg_right h1 (by linarith)) h2
    calc Cb * L ^ (-29 : ℝ) * (8 * CG * (4 + 6 * L)) =
          8 * Cb * CG * (L ^ (-29 : ℝ) * (4 + 6 * L)) := by ring
      _ ≤ 8 * Cb * CG * 10 :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (by norm_num) hCb) hCG)
      _ = 80 * Cb * CG := by ring
  have u3 : 8 * CG * (4 + 6 * L) / L ^ (A / 10) ≤ 80 * CG := by
    have hLA : L ≤ L ^ (A / 10) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (A / 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    calc 8 * CG * (4 + 6 * L) ≤ 8 * CG * (10 * L) :=
          mul_le_mul_of_nonneg_left hlin (by linarith)
      _ = 80 * CG * L := by ring
      _ ≤ 80 * CG * L ^ (A / 10) := mul_le_mul_of_nonneg_left hLA (by linarith)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = Cb + 320 * CG + 2 * Real.sqrt (80 * Cb * CG) := ⟨_, rfl⟩
  rw [← hK₀]
  have hsq0 := Real.sqrt_nonneg (80 * Cb * CG)
  have hK0 : 0 ≤ K₀ := by rw [hK₀]; linarith
  have h10 : 1 ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hE : Cb * L ^ (1 / 10 : ℝ) + 2 * (8 * CG * (4 + 6 * L) / bigFL L ^ 5 +
      Real.sqrt (Cb * L ^ (-29 : ℝ) * (8 * CG * (4 + 6 * L))) +
      8 * CG * (4 + 6 * L) / L ^ (A / 10)) ≤ K₀ * L ^ (1 / 10 : ℝ) := by
    have hc : 0 ≤ 2 * (160 * CG + Real.sqrt (80 * Cb * CG)) := by linarith
    have h1 : 2 * (160 * CG + Real.sqrt (80 * Cb * CG)) ≤
        2 * (160 * CG + Real.sqrt (80 * Cb * CG)) * L ^ (1 / 10 : ℝ) :=
      le_mul_of_one_le_right hc h10
    have h2 : K₀ * L ^ (1 / 10 : ℝ) = Cb * L ^ (1 / 10 : ℝ) +
        2 * (160 * CG + Real.sqrt (80 * Cb * CG)) * L ^ (1 / 10 : ℝ) := by
      rw [hK₀]; ring
    linarith
  have hin : Cd * L ^ (-1 / 2 : ℝ) * (Cb * L ^ (1 / 10 : ℝ) +
      2 * (8 * CG * (4 + 6 * L) / bigFL L ^ 5 +
        Real.sqrt (Cb * L ^ (-29 : ℝ) * (8 * CG * (4 + 6 * L))) +
        8 * CG * (4 + 6 * L) / L ^ (A / 10))) ≤
      (Real.sqrt (Cd * K₀) * L ^ (-1 / 10 : ℝ)) ^ 2 := by
    have hp : 0 ≤ Cd * L ^ (-1 / 2 : ℝ) := mul_nonneg hCd (Real.rpow_nonneg hL0.le _)
    calc _ ≤ Cd * L ^ (-1 / 2 : ℝ) * (K₀ * L ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hE hp
      _ = Cd * K₀ * (L ^ (-1 / 2 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
      _ = Cd * K₀ * L ^ (-2 / 5 : ℝ) := by
          rw [← Real.rpow_add hL0]
          norm_num
      _ ≤ Cd * K₀ * L ^ (-1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
            (mul_nonneg hCd hK0)
      _ = (Real.sqrt (Cd * K₀) * L ^ (-1 / 10 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hCd hK0), ← Real.rpow_natCast,
            ← Real.rpow_mul hL0.le]
          norm_num
  have hsq : Real.sqrt (Cd * L ^ (-1 / 2 : ℝ) * (Cb * L ^ (1 / 10 : ℝ) +
      2 * (8 * CG * (4 + 6 * L) / bigFL L ^ 5 +
        Real.sqrt (Cb * L ^ (-29 : ℝ) * (8 * CG * (4 + 6 * L))) +
        8 * CG * (4 + 6 * L) / L ^ (A / 10)))) ≤ Real.sqrt (Cd * K₀) * L ^ (-1 / 10 : ℝ) :=
    (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hL0.le _))).2 hin
  unfold cmpCost
  calc _ ≤ Cb * L ^ (-1 / 10 : ℝ) + Real.sqrt (Cd * K₀) * L ^ (-1 / 10 : ℝ) := by linarith
    _ = (Cb + Real.sqrt (Cd * K₀)) * L ^ (-1 / 10 : ℝ) := by ring

/-- The inequalities in `L = log 2n` used in the proof of Proposition 16.1, for the constants
`C_p` (Proposition 15.1), `C_b`, `C_d`, `C_G` (Guth and Katz), `A`, `ζ = θ/10`, `θ`, `δ` and
`s = b/2`. -/
structure OrderArith (Cp Cb Cd CG A ζ θ δ : ℝ) (s : ℕ) (L : ℝ) : Prop where
  hL : 3 ≤ L
  hW : 1 ≤ Real.log L
  hF : L ^ |Cp| < bigFL L ^ 25
  hX : 2 * (s : ℝ) ≤ L ^ (2 * ζ)
  hloss : segCost Cp ζ s L + (11 * Real.log L + 2) * cmpCost Cb Cd CG A L ≤ δ / 4
  hvec : Real.log (2 * (11 * Real.log L + 2)) +
    (11 * Real.log L + 1) * (L ^ ζ * (L ^ (2 * ζ) + 2 * s)) *
      Real.log (2 * L ^ (|Cp| + 10) + 1) ≤ L ^ θ

/-- **The inequalities hold for all large `L`**, when `0 < ζ ≤ 1`, `3ζ < θ`, `|C_p| + 1 ≤ ζs`,
`A ≥ 20`, the constants are nonnegative and `δ > 0`. -/
theorem eventually_orderArith (Cp Cb Cd CG A : ℝ) {ζ θ δ : ℝ} (s : ℕ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hθ : 3 * ζ < θ) (hs : |Cp| + 1 ≤ ζ * s) (hA : 20 ≤ A) (hCb : 0 ≤ Cb) (hCd : 0 ≤ Cd)
    (hCG : 0 ≤ CG) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, OrderArith Cp Cb Cd CG A ζ θ δ s L := by
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ,
      K = Cb + Real.sqrt (Cd * (Cb + 320 * CG + 2 * Real.sqrt (80 * Cb * CG))) := ⟨_, rfl⟩
  have hK1 : 0 ≤ K₁ := by
    rw [hK₁]
    have := Real.sqrt_nonneg (Cd * (Cb + 320 * CG + 2 * Real.sqrt (80 * Cb * CG)))
    linarith
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (3 : ℝ), hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (|Cp| + 1),
    eventually_const_le (2 * s) (by positivity : (0 : ℝ) < 2 * ζ),
    eventually_monomial_le 12 1 (show ζ - 100 < -1 by linarith),
    eventually_monomial_le 24 1 (show ζ - 10 < -1 by linarith),
    eventually_monomial_le (12 * (s.factorial * 48 ^ s)) (s + 1)
      (show (-1 : ℝ) < -1 / 2 by norm_num),
    eventually_monomial_le (13 * K₁) 1 (show (-1 / 10 : ℝ) < -1 / 20 by norm_num),
    eventually_const_le (16 / δ) (show (0 : ℝ) < 1 / 20 by norm_num),
    eventually_monomial_le (48 * (|Cp| + 12)) 2 hθ,
    eventually_monomial_le 52 1 (show (0 : ℝ) < θ by linarith)]
    with L hL hW hW' hX e1 e2 e3 e4 e5 v1 v2
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  refine ⟨hL, hW, ?_, hX, ?_, ?_⟩
  · -- `L^{|C|} < F^{25}`
    rw [bigFL, ← Real.exp_natCast_mul, Real.rpow_def_of_pos hL0, Real.exp_lt_exp]
    push_cast
    have h1 : Real.log L ^ 2 ≤ Real.log L ^ 6100 := pow_le_pow_right₀ hW (by norm_num)
    have h2 : Real.log L * |Cp| + Real.log L ≤ Real.log L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hW' (by linarith : (0 : ℝ) ≤ Real.log L)
      nlinarith
    have h3 : (0 : ℝ) ≤ Real.log L ^ 2 := sq_nonneg _
    generalize Real.log L ^ 6100 = w at h1 ⊢
    linarith
  · -- the loss
    have hs1 := segCost_le hL hW hX hs
    have hc1 := cmpCost_le hL hW hA hCb hCd hCG
    rw [← hK₁] at hc1
    have hm1 : L ^ (-1 : ℝ) ≤ L ^ (-1 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hm2 : L ^ (-1 / 2 : ℝ) ≤ L ^ (-1 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hm3 : 4 * L ^ (-1 / 20 : ℝ) ≤ δ / 4 := by
      have hpos : 0 < L ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hL0 _
      have e : L ^ (-1 / 20 : ℝ) = (L ^ (1 / 20 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hL0.le]
        norm_num
      rw [e]
      rw [div_le_iff₀ hδ] at e5
      have : (L ^ (1 / 20 : ℝ))⁻¹ * 16 ≤ δ := by
        rw [inv_mul_le_iff₀ hpos]
        linarith
      linarith
    have hc0 : 0 ≤ K₁ * L ^ (-1 / 10 : ℝ) := mul_nonneg hK1 (Real.rpow_nonneg hL0.le _)
    have hcm : (11 * Real.log L + 2) * cmpCost Cb Cd CG A L ≤
        13 * K₁ * L ^ (-1 / 10 : ℝ) * Real.log L ^ 1 := by
      have h1 : (11 * Real.log L + 2) * cmpCost Cb Cd CG A L ≤
          (11 * Real.log L + 2) * (K₁ * L ^ (-1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hc1 (by linarith)
      have h2 : (11 * Real.log L + 2) * (K₁ * L ^ (-1 / 10 : ℝ)) ≤
          (13 * Real.log L) * (K₁ * L ^ (-1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hc0
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = 13 * K₁ * L ^ (-1 / 10 : ℝ) * Real.log L ^ 1 := by ring
    linarith
  · -- the number of vectors
    have hk1 : 1 ≤ L ^ (|Cp| + 10) := Real.one_le_rpow hL1 (by positivity)
    have a1 : Real.log (2 * L ^ (|Cp| + 10) + 1) ≤ (|Cp| + 12) * Real.log L := by
      have h3 : 2 * L ^ (|Cp| + 10) + 1 ≤ 3 * L ^ (|Cp| + 10) := by linarith
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hL0] at h4
      have h5 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    have a2 : L ^ ζ * (L ^ (2 * ζ) + 2 * s) ≤ 2 * L ^ (3 * ζ) := by
      have e : L ^ (3 * ζ) = L ^ ζ * L ^ (2 * ζ) := by
        rw [← Real.rpow_add hL0]
        ring_nf
      rw [e]
      have : 0 ≤ L ^ ζ := Real.rpow_nonneg hL0.le _
      nlinarith
    have a3 : Real.log (2 * (11 * Real.log L + 2)) ≤ 26 * Real.log L := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (11 * Real.log L + 2) by
        nlinarith)
      linarith
    have hl0 : 0 ≤ Real.log L := by linarith
    have hprod : (11 * Real.log L + 1) * (L ^ ζ * (L ^ (2 * ζ) + 2 * s)) *
        Real.log (2 * L ^ (|Cp| + 10) + 1) ≤
        (12 * Real.log L) * (2 * L ^ (3 * ζ)) * ((|Cp| + 12) * Real.log L) := by
      have b1 : 0 ≤ L ^ ζ * (L ^ (2 * ζ) + 2 * s) := by positivity
      have b2 : 0 ≤ Real.log (2 * L ^ (|Cp| + 10) + 1) := Real.log_nonneg (by linarith)
      apply mul_le_mul (mul_le_mul (by linarith) a2 b1 (by positivity)) a1 b2 (by positivity)
    have hv1 : (12 * Real.log L) * (2 * L ^ (3 * ζ)) * ((|Cp| + 12) * Real.log L) =
        (48 * (|Cp| + 12) * L ^ (3 * ζ) * Real.log L ^ 2) / 2 := by ring
    have hv2 : 52 * L ^ (0 : ℝ) * Real.log L ^ 1 = 52 * Real.log L := by
      rw [Real.rpow_zero, pow_one, mul_one]
    have t1 : Real.log (2 * (11 * Real.log L + 2)) ≤ L ^ θ / 2 := by
      rw [hv2] at v2
      linarith
    have t2 : (11 * Real.log L + 1) * (L ^ ζ * (L ^ (2 * ζ) + 2 * s)) *
        Real.log (2 * L ^ (|Cp| + 10) + 1) ≤ L ^ θ / 2 := by
      rw [hv1] at hprod
      linarith
    calc _ ≤ L ^ θ / 2 + L ^ θ / 2 := add_le_add t1 t2
      _ = L ^ θ := by ring

end ArithmeticRigidity.AssertionB
