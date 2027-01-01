/-
The incidence bound (15.4) of Section 15.1 of Price's manuscript (Hexagon 2612.03581v1) from the
map counts of Section 15.2, at the parameters of Section 15.1.

Section 15.2: "Test 1. There are at most `2rS^{40000}` reduced affine maps satisfying (15.5). ...
Hence `U₁ ≪ S^{40000}`, `U₂ ≪ S^{40000}/√r`. Test 3. Here `pS^{−C} ≤ r ≤ 2pS^{1100}` by test 1 and
(15.5). There are `O(r^{4/3}S^{16000})` reduced maps satisfying (15.5). ... Test 2. We select
projections giving `U₁ ≤ R^{0.05}`, `U₂ ≤ R^{−0.2}` for sufficiently large `A` and then
sufficiently large `S`. ... To finish (15.4), in test 1 use `r ≥ S^B`, `k/n ≤ S^{−10}`, and `K_*`
larger than every fixed power of `S`. In tests 2 and 3 we have `k ≫ K_* ≥ R`, `k/n ≤ R^{−1/2}` and
in test 3 also `RS^{−C} ≤ r ≤ 2R^{1.1}S^{1100}`. Thus in each test (15.6) is `O_b(S^{−510})` for
`A` sufficiently large. There are `O(L)` motion ranges and `O_b(S²)` mass-range pairs. This
proves (15.4)."

THIS FILE (Claude), in the unrestricted range `S = L = log 2n`:
* `incConst`, `inc_arith`, `incBound_of_lineSums_L`: the parameters `θ = L^{−1000}`,
  `θ₁ = L^{1000}` of Section 15.1 in `incBound_of_lineSums` (`IncidenceBound.lean`): (15.4) for
  one test, `∑ k_g l_g ≤ C_b n³L^{−499}` with `C_b = incConst C C_I`, once
  `K₁ ≥ 32(C_I + 1)L^{1002}`, `2(n/m_h)L^{1000} ≤ K₁` (few singletons), `up·L^{499} ≤ n`, and the
  line sums satisfy `X₂L^{2506} ≤ 1`, `X₁L^{3508} ≤ K₁` and `up·X₁L^{1504} ≤ n`.
* `MapArith`: the size of `n`: `L ≥ 512C₂⁶ + 32(C_I + 1)` and `log L ≥ 1000`, so
  `K_* = √n F^{50} ≥ √n L^{50000}`.
* `incBound_test1`, `incBound_test2`, `incBound_test3`: **(15.4) for each test** from its map count
  or line sums, `C₂ = max(C₁, 1)`, `R = R_i ≤ p ≤ √n`. Test 1: `r > L^{10⁸}` by individual
  diffuseness, so `C₁rL^{40000}` maps give `U₁ ≤ 2C₂L^{40000}` and `U₂ ≤ L^{−2506}`. Test 3:
  `L^{10⁸} < r ≤ 2pL^{1100} ≤ R^{6/5}`, so `C₁r^{4/3}L^{16000}` maps give
  `U₁ ≤ 2C₂L^{16000}R^{2/5}` and `U₂ ≤ L^{−2506}`. Test 2: `U₁ ≤ C₂R^{1/20}`, `U₂ ≤ C₂R^{−1/5}` as
  given, with `L^{2507} ≤ R^{1/5}` for `A ≥ 15000150`.
* `MapTests`, `MapCounts`: **the map counts of Section 15.2** (named hypothesis): the three counts
  in the form above, quantified as `TestIncidences` (`ResidueTests.lean`). Their proofs in the
  manuscript use the theorems of Stevens and de Zeeuw (test 1) and of Murphy, Petridis, Pham,
  Rudnev and Stevens (test 3), and Section 14 (test 2); they are not proved in this library.
* `testIncidences_of_mapCounts`: **(15.4) from the map counts**, with `C_b = incConst C_G C_I` and
  `A ≥ max(A₀, 15000150)`. `largeResidueClasses_of_maps`, `largeCharacteristics_of_maps`,
  `smallDifferenceSets_of_maps`: Propositions 15.1, 16.1 and 18.1 from `NormalizedSet` and
  `MapCounts` (and `JointTest`).
-/
import ArithmeticRigidity.AssertionB.IncidenceBound
import ArithmeticRigidity.AssertionB.ResidueTests

open Finset NumberField IsDedekindDomain Filter

namespace ArithmeticRigidity.AssertionB

/-- The constant of (15.4) from the constant `C` of Guth and Katz and the constant `C_I` of the
point-line bound of Section 2.1. -/
noncomputable def incConst (C Cpl : ℝ) : ℝ :=
  90 * C + 1 + 8 * (9216 * Cpl ^ 2 + 1769472 * Cpl ^ 3 + 192 * Cpl)

/-! ### The numerics of Section 15.1 -/

/-- `⌊log₂ 2n⌋ + 1 ≤ 2 log 2n` for `log 2n ≥ 3`. -/
theorem natLog_two_mul_add_one_le {n : ℕ} (hL : 3 ≤ Real.log (2 * n)) :
    (Nat.log 2 (2 * n) : ℝ) + 1 ≤ 2 * Real.log (2 * n) := by
  have hn : n ≠ 0 := by
    rintro rfl
    norm_num at hL
  have h1 : 2 ^ Nat.log 2 (2 * n) ≤ 2 * n := Nat.pow_log_le_self 2 (by omega)
  have h2 : (2 : ℝ) ^ Nat.log 2 (2 * n) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h0 : (0 : ℝ) ≤ Nat.log 2 (2 * n) := Nat.cast_nonneg _
  nlinarith

/-- `L^k (L^{k+m})^{−1} = (L^m)^{−1}`. -/
theorem pow_mul_inv_pow_add {L : ℝ} (hL : L ≠ 0) (k m : ℕ) :
    L ^ k * (L ^ (k + m))⁻¹ = (L ^ m)⁻¹ := by
  rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL), one_mul]

/-- `L^{−x} = (L^x)^{−1}` for a natural exponent. -/
theorem rpow_neg_natCast' {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : L ^ (-(k : ℝ)) = (L ^ k)⁻¹ := by
  rw [Real.rpow_neg hL, Real.rpow_natCast]

/-- **The arithmetic of Section 15.1** at `θ = L^{−1000}`, `θ₁ = L^{1000}`, `θ' = ι^{−1}`,
`ι = 2N²L^{1000}`, `N ≤ 2L`: the conditions of `incBound_of_lineSums` and the bound of its total
by `incConst C C_I · n³L^{−499}`. -/
theorem inc_arith {C Cpl L n N ι K₁ up mh X₁ X₂ ln lln : ℝ} (hC : 0 ≤ C) (hCpl : 0 ≤ Cpl)
    (hL : 3 ≤ L) (hn : 1 ≤ n) (hN2 : N ≤ 2 * L) (hln : ln + 1 ≤ N) (hln0 : 0 ≤ ln)
    (hlogn : lln ≤ L) (hι : ι = 2 * N ^ 2 * L ^ 1000)
    (hK₁ : 32 * (Cpl + 1) * L ^ 1002 ≤ K₁) (hsing : 2 * (n / mh) * L ^ 1000 ≤ K₁)
    (hup0 : 0 ≤ up) (hup : up * L ^ 499 ≤ n)
    (hX₁0 : 0 ≤ X₁) (hX₂0 : 0 ≤ X₂) (hX₂ : X₂ * L ^ 2506 ≤ 1) (hX₁ : X₁ * L ^ 3508 ≤ K₁)
    (hupX : up * X₁ * L ^ 1504 ≤ n) :
    2 ≤ K₁ ∧ ι⁻¹ = (L ^ 1000)⁻¹ / (2 * N ^ 2) ∧ n / mh ≤ (L ^ 1000)⁻¹ * K₁ / 2 ∧
      L ^ (-4000 : ℝ) ≤ (ι⁻¹) ^ 2 / (4 * L ^ 1000) ∧ 4 * Cpl ≤ ι⁻¹ * K₁ ∧
      (L ^ 1000)⁻¹ * (8 * C * n ^ 3 * (4 + 6 * lln)) +
          n / L ^ 1000 * (C * (4 + 6 * L) * n * n) + up * n ^ 2 +
          N ^ 2 * (ln + 1) * (144 * Cpl ^ 2 / (ι⁻¹) ^ 2 * (X₂ * n ^ 3) +
            3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (X₁ * n ^ 2) +
              24 * Cpl * up / ι⁻¹ * (X₁ * n ^ 2)) ≤
        incConst C Cpl * n ^ 3 * L ^ (-499 : ℝ) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hn0 : 0 < n := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hP1 : 1 ≤ L ^ 1002 := one_le_pow₀ hL1
  have hK2 : 2 ≤ K₁ := by
    have := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 32 * (Cpl + 1))
    nlinarith
  have hK0 : 0 < K₁ := by linarith
  have hιpos : 0 < ι := by rw [hι]; positivity
  have hι8 : ι ≤ 8 * L ^ 1002 := by
    have h1 : N ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hN0.le hN2 2
    rw [hι]
    calc 2 * N ^ 2 * L ^ 1000 ≤ 2 * (2 * L) ^ 2 * L ^ 1000 := by gcongr
      _ = 8 * L ^ 1002 := by ring
  refine ⟨hK2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hι, mul_inv, div_eq_mul_inv, mul_comm]
  · rw [inv_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    linarith
  · have e : L ^ (-4000 : ℝ) = (L ^ 4000)⁻¹ := by
      rw [show (-4000 : ℝ) = -((4000 : ℕ) : ℝ) by norm_num]
      exact rpow_neg_natCast' hL0.le 4000
    have e2 : (ι⁻¹) ^ 2 / (4 * L ^ 1000) = (ι ^ 2 * (4 * L ^ 1000))⁻¹ := by
      rw [inv_pow, div_eq_mul_inv, ← mul_inv]
    rw [e, e2]
    apply inv_anti₀ (by positivity)
    have h6 : (256 : ℝ) ≤ L ^ 996 := by
      calc (256 : ℝ) ≤ 3 ^ 6 := by norm_num
        _ ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL 6
        _ ≤ L ^ 996 := pow_le_pow_right₀ hL1 (by norm_num)
    calc ι ^ 2 * (4 * L ^ 1000) ≤ (8 * L ^ 1002) ^ 2 * (4 * L ^ 1000) := by gcongr
      _ = 256 * L ^ 3004 := by ring
      _ ≤ L ^ 996 * L ^ 3004 := by gcongr
      _ = L ^ 4000 := by ring
  · rw [inv_mul_eq_div, le_div_iff₀ hιpos]
    have h1 : 4 * Cpl * ι ≤ 4 * Cpl * (8 * L ^ 1002) :=
      mul_le_mul_of_nonneg_left hι8 (by positivity)
    have h2 : 32 * Cpl * L ^ 1002 ≤ 32 * (Cpl + 1) * L ^ 1002 := by
      have : 0 ≤ L ^ 1002 := by positivity
      nlinarith
    linarith
  · -- the total
    have e499 : L ^ (-499 : ℝ) = (L ^ 499)⁻¹ := by
      rw [show (-499 : ℝ) = -((499 : ℕ) : ℝ) by norm_num]
      exact rpow_neg_natCast' hL0.le 499
    have e0 : L * (L ^ 1000)⁻¹ ≤ (L ^ 499)⁻¹ := by
      have h1 : L * (L ^ 1000)⁻¹ = (L ^ 999)⁻¹ := by
        have := pow_mul_inv_pow_add hLne 1 999
        rw [pow_one] at this
        exact this
      rw [h1]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
    have hT0 : (L ^ 1000)⁻¹ * (8 * C * n ^ 3 * (4 + 6 * lln)) ≤
        80 * C * n ^ 3 * (L ^ 499)⁻¹ := by
      have h1 : 4 + 6 * lln ≤ 10 * L := by linarith
      calc (L ^ 1000)⁻¹ * (8 * C * n ^ 3 * (4 + 6 * lln))
          ≤ (L ^ 1000)⁻¹ * (8 * C * n ^ 3 * (10 * L)) := by gcongr
        _ = 80 * C * n ^ 3 * (L * (L ^ 1000)⁻¹) := by ring
        _ ≤ 80 * C * n ^ 3 * (L ^ 499)⁻¹ := by gcongr
    have hT1 : n / L ^ 1000 * (C * (4 + 6 * L) * n * n) ≤ 10 * C * n ^ 3 * (L ^ 499)⁻¹ := by
      have h1 : 4 + 6 * L ≤ 10 * L := by linarith
      calc n / L ^ 1000 * (C * (4 + 6 * L) * n * n)
          ≤ n / L ^ 1000 * (C * (10 * L) * n * n) := by gcongr
        _ = 10 * C * n ^ 3 * (L * (L ^ 1000)⁻¹) := by ring
        _ ≤ 10 * C * n ^ 3 * (L ^ 499)⁻¹ := by gcongr
    have hT2 : up * n ^ 2 ≤ n ^ 3 * (L ^ 499)⁻¹ := by
      have h1 : up ≤ n * (L ^ 499)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hup
      calc up * n ^ 2 ≤ n * (L ^ 499)⁻¹ * n ^ 2 := by gcongr
        _ = n ^ 3 * (L ^ 499)⁻¹ := by ring
    have e1 : L ^ 2004 * (L ^ 2506)⁻¹ = (L ^ 502)⁻¹ := pow_mul_inv_pow_add hLne 2004 502
    have e2 : L ^ 3006 * (L ^ 3508)⁻¹ = (L ^ 502)⁻¹ := pow_mul_inv_pow_add hLne 3006 502
    have e3 : L ^ 1002 * (L ^ 1504)⁻¹ = (L ^ 502)⁻¹ := pow_mul_inv_pow_add hLne 1002 502
    have e4 : L ^ 3 * (L ^ 502)⁻¹ = (L ^ 499)⁻¹ := pow_mul_inv_pow_add hLne 3 499
    have hb1 : 144 * Cpl ^ 2 / (ι⁻¹) ^ 2 * (X₂ * n ^ 3) ≤
        9216 * Cpl ^ 2 * n ^ 3 * (L ^ 502)⁻¹ := by
      rw [inv_pow, div_inv_eq_mul]
      have h1 : ι ^ 2 ≤ 64 * L ^ 2004 := by
        calc ι ^ 2 ≤ (8 * L ^ 1002) ^ 2 := pow_le_pow_left₀ hιpos.le hι8 2
          _ = 64 * L ^ 2004 := by ring
      have h2 : X₂ ≤ (L ^ 2506)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        exact hX₂
      calc 144 * Cpl ^ 2 * ι ^ 2 * (X₂ * n ^ 3)
          ≤ 144 * Cpl ^ 2 * (64 * L ^ 2004) * ((L ^ 2506)⁻¹ * n ^ 3) := by gcongr
        _ = 9216 * Cpl ^ 2 * n ^ 3 * (L ^ 2004 * (L ^ 2506)⁻¹) := by ring
        _ = 9216 * Cpl ^ 2 * n ^ 3 * (L ^ 502)⁻¹ := by rw [e1]
    have hb2 : 3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (X₁ * n ^ 2) ≤
        1769472 * Cpl ^ 3 * n ^ 3 * (L ^ 502)⁻¹ := by
      have h2 : X₁ ≤ K₁ * (L ^ 3508)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hX₁
      have h1 : ι ^ 3 ≤ 512 * L ^ 3006 := by
        calc ι ^ 3 ≤ (8 * L ^ 1002) ^ 3 := pow_le_pow_left₀ hιpos.le hι8 3
          _ = 512 * L ^ 3006 := by ring
      have e : 3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (K₁ * (L ^ 3508)⁻¹ * n ^ 2) =
          3456 * Cpl ^ 3 * n ^ 3 * ι ^ 3 * (L ^ 3508)⁻¹ := by
        field_simp
      calc 3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (X₁ * n ^ 2)
          ≤ 3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (K₁ * (L ^ 3508)⁻¹ * n ^ 2) := by gcongr
        _ = 3456 * Cpl ^ 3 * n ^ 3 * ι ^ 3 * (L ^ 3508)⁻¹ := e
        _ ≤ 3456 * Cpl ^ 3 * n ^ 3 * (512 * L ^ 3006) * (L ^ 3508)⁻¹ := by gcongr
        _ = 1769472 * Cpl ^ 3 * n ^ 3 * (L ^ 3006 * (L ^ 3508)⁻¹) := by ring
        _ = 1769472 * Cpl ^ 3 * n ^ 3 * (L ^ 502)⁻¹ := by rw [e2]
    have hb3 : 24 * Cpl * up / ι⁻¹ * (X₁ * n ^ 2) ≤ 192 * Cpl * n ^ 3 * (L ^ 502)⁻¹ := by
      have h2 : up * X₁ ≤ n * (L ^ 1504)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hupX
      rw [div_inv_eq_mul]
      calc 24 * Cpl * up * ι * (X₁ * n ^ 2) = 24 * Cpl * ι * (up * X₁) * n ^ 2 := by ring
        _ ≤ 24 * Cpl * (8 * L ^ 1002) * (n * (L ^ 1504)⁻¹) * n ^ 2 := by gcongr
        _ = 192 * Cpl * n ^ 3 * (L ^ 1002 * (L ^ 1504)⁻¹) := by ring
        _ = 192 * Cpl * n ^ 3 * (L ^ 502)⁻¹ := by rw [e3]
    have hNl : N ^ 2 * (ln + 1) ≤ 8 * L ^ 3 := by
      have h1 : N ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hN0.le hN2 2
      have h2 : ln + 1 ≤ 2 * L := hln.trans hN2
      calc N ^ 2 * (ln + 1) ≤ (2 * L) ^ 2 * (2 * L) := by gcongr
        _ = 8 * L ^ 3 := by ring
    set S := 9216 * Cpl ^ 2 + 1769472 * Cpl ^ 3 + 192 * Cpl with hS
    have hS0 : 0 ≤ S := by positivity
    have hT3 : N ^ 2 * (ln + 1) * (144 * Cpl ^ 2 / (ι⁻¹) ^ 2 * (X₂ * n ^ 3) +
          3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (X₁ * n ^ 2) +
            24 * Cpl * up / ι⁻¹ * (X₁ * n ^ 2)) ≤ 8 * S * n ^ 3 * (L ^ 499)⁻¹ := by
      have hin : 144 * Cpl ^ 2 / (ι⁻¹) ^ 2 * (X₂ * n ^ 3) +
          3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (X₁ * n ^ 2) +
            24 * Cpl * up / ι⁻¹ * (X₁ * n ^ 2) ≤ S * n ^ 3 * (L ^ 502)⁻¹ := by
        rw [hS]
        linarith
      calc N ^ 2 * (ln + 1) * (144 * Cpl ^ 2 / (ι⁻¹) ^ 2 * (X₂ * n ^ 3) +
            3456 * Cpl ^ 3 * n / ((ι⁻¹) ^ 3 * K₁) * (X₁ * n ^ 2) +
              24 * Cpl * up / ι⁻¹ * (X₁ * n ^ 2))
          ≤ N ^ 2 * (ln + 1) * (S * n ^ 3 * (L ^ 502)⁻¹) := by gcongr
        _ ≤ 8 * L ^ 3 * (S * n ^ 3 * (L ^ 502)⁻¹) := by gcongr
        _ = 8 * S * n ^ 3 * (L ^ 3 * (L ^ 502)⁻¹) := by ring
        _ = 8 * S * n ^ 3 * (L ^ 499)⁻¹ := by rw [e4]
    rw [e499, incConst, ← hS]
    linarith

/-- `x^{3/2} = x√x`. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `n/(nL^{−x}) = L^x`. -/
theorem div_mul_rpow_neg {n L x : ℝ} (hn : 0 < n) (hL : 0 < L) : n / (n * L ^ (-x)) = L ^ x := by
  rw [Real.rpow_neg hL.le, div_mul_eq_div_div, div_self hn.ne', one_div, inv_inv]

/-- `L^k ≤ L^x` for `L ≥ 1` and `k ≤ x`. -/
theorem pow_le_rpow_of_le {L x : ℝ} {k : ℕ} (hL : 1 ≤ L) (hk : (k : ℝ) ≤ x) : L ^ k ≤ L ^ x := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL hk

/-- `L^k ≤ R_i^s` for `k ≤ As`, since `R_i ≥ R₀ = L^A`. -/
theorem pow_le_ivStart_rpow {n : ℕ} {A s : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (hL : 1 ≤ Real.log (2 * n)) (hs : 0 ≤ s) (hk : (k : ℝ) ≤ A * s) (i : ℕ) :
    Real.log (2 * n) ^ k ≤ ivStart n A i ^ s := by
  have h1 : Real.log (2 * n) ^ A ≤ ivStart n A i := by
    rw [← ivStart_zero]
    exact ivStart_mono hA hL (Nat.zero_le i)
  calc Real.log (2 * n) ^ k ≤ Real.log (2 * n) ^ (A * s) := pow_le_rpow_of_le hL hk
    _ = (Real.log (2 * n) ^ A) ^ s := Real.rpow_mul (by linarith) A s
    _ ≤ ivStart n A i ^ s := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hs

/-- **The numerics of the assembly at `n`**: `L = log 2n ≥ 512C₂⁶ + 32(C_I + 1)` with `C₂ ≥ 1`,
`C_I ≥ 0`, and `log L ≥ 1000` (so that `F ≥ L^{1000}`). -/
structure MapArith (n : ℕ) (C₂ Cpl : ℝ) : Prop where
  hC₂ : 1 ≤ C₂
  hCpl : 0 ≤ Cpl
  hL : 512 * C₂ ^ 6 + 32 * (Cpl + 1) ≤ Real.log (2 * n)
  hW : 1000 ≤ Real.log (Real.log (2 * n))

namespace MapArith

variable {n : ℕ} {C₂ Cpl : ℝ}

theorem C₂_pow_le (ho : MapArith n C₂ Cpl) : 8 * C₂ ^ 2 ≤ 512 * C₂ ^ 6 ∧ 3 * C₂ ≤ 512 * C₂ ^ 6 := by
  have h1 := ho.hC₂
  have h2 : C₂ ≤ C₂ ^ 2 := le_self_pow₀ h1 (by norm_num)
  have h6 : C₂ ^ 2 ≤ C₂ ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
  constructor <;> nlinarith

theorem le_L (ho : MapArith n C₂ Cpl) :
    3 ≤ Real.log (2 * n) ∧ 3 * C₂ ≤ Real.log (2 * n) ∧ 8 * C₂ ^ 2 ≤ Real.log (2 * n) ∧
      512 * C₂ ^ 6 ≤ Real.log (2 * n) ∧ 32 * (Cpl + 1) ≤ Real.log (2 * n) := by
  have h := ho.C₂_pow_le
  have h1 := ho.hC₂
  have h2 := ho.hCpl
  have h3 := ho.hL
  have h6 : 1 ≤ C₂ ^ 6 := one_le_pow₀ h1
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem n_pos (ho : MapArith n C₂ Cpl) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · have := ho.le_L.1
    rw [h] at this
    norm_num at this
  · exact h

theorem one_le_sqrt (ho : MapArith n C₂ Cpl) : 1 ≤ √(n : ℝ) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast ho.n_pos
  rw [show (1 : ℝ) = √1 by rw [Real.sqrt_one]]
  exact Real.sqrt_le_sqrt this

/-- `√n L^{50000} ≤ K_* = √n F^{50}`. -/
theorem sqrt_mul_pow_le_kStar (ho : MapArith n C₂ Cpl) :
    √(n : ℝ) * Real.log (2 * n) ^ 50000 ≤ kStar n := by
  have hL0 : 0 < Real.log (2 * n) := by linarith [ho.le_L.1]
  have hF : Real.log (2 * n) ^ 1000 ≤ bigF n := by
    rw [bigF_eq]
    exact pow_thousand_le_bigFL hL0 ho.hW
  have h50 : Real.log (2 * n) ^ 50000 ≤ bigF n ^ 50 := by
    calc Real.log (2 * n) ^ 50000 = (Real.log (2 * n) ^ 1000) ^ 50 := by rw [← pow_mul]
      _ ≤ bigF n ^ 50 := pow_le_pow_left₀ (by positivity) hF 50
  unfold kStar
  exact mul_le_mul_of_nonneg_left h50 (Real.sqrt_nonneg _)

/-- `c√n L^k ≤ K_*` for `c ≤ L` and `k < 50000`. -/
theorem mul_sqrt_pow_le_kStar (ho : MapArith n C₂ Cpl) {k : ℕ} (hk : k < 50000) {c : ℝ}
    (hc : c ≤ Real.log (2 * n)) : c * √(n : ℝ) * Real.log (2 * n) ^ k ≤ kStar n := by
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith [ho.le_L.1]
  have h0 : 0 ≤ √(n : ℝ) * Real.log (2 * n) ^ k := by positivity
  calc c * √(n : ℝ) * Real.log (2 * n) ^ k = c * (√(n : ℝ) * Real.log (2 * n) ^ k) := by ring
    _ ≤ Real.log (2 * n) * (√(n : ℝ) * Real.log (2 * n) ^ k) := mul_le_mul_of_nonneg_right hc h0
    _ = √(n : ℝ) * Real.log (2 * n) ^ (k + 1) := by ring
    _ ≤ √(n : ℝ) * Real.log (2 * n) ^ 50000 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (Real.sqrt_nonneg _)
    _ ≤ kStar n := ho.sqrt_mul_pow_le_kStar

/-- `c L^k ≤ K_*` for `0 ≤ c ≤ L` and `k < 50000`. -/
theorem mul_pow_le_kStar (ho : MapArith n C₂ Cpl) {k : ℕ} (hk : k < 50000) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ Real.log (2 * n)) : c * Real.log (2 * n) ^ k ≤ kStar n := by
  have h1 := ho.one_le_sqrt
  calc c * Real.log (2 * n) ^ k ≤ c * √(n : ℝ) * Real.log (2 * n) ^ k := by
        have : 0 ≤ c * Real.log (2 * n) ^ k := by
          have : 0 ≤ Real.log (2 * n) := by linarith [ho.le_L.1]
          positivity
        nlinarith
    _ ≤ kStar n := ho.mul_sqrt_pow_le_kStar hk hc

/-- `32(C_I + 1)L^{1002} ≤ K_*`. -/
theorem kStar_ge (ho : MapArith n C₂ Cpl) :
    32 * (Cpl + 1) * Real.log (2 * n) ^ 1002 ≤ kStar n :=
  ho.mul_pow_le_kStar (by norm_num) (by linarith [ho.hCpl]) ho.le_L.2.2.2.2

end MapArith

section Tests

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a : HeightOneSpectrum (𝓞 K) → Fin 2 → K}

omit [NumberField K] in
/-- The threshold of tests 1 and 2 is at least `2√n L^{2000}`. -/
theorem two_mul_sqrt_le_listThr {n : ℕ} (hL : 2 ≤ Real.log (2 * n)) (hn : 0 < n)
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : 0 < ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) :
    2 * √(n : ℝ) * Real.log (2 * n) ^ 2000 ≤ listThr n J := by
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith
  have hT : 2 * Real.log (2 * n) ^ 2000 ≤ Real.log (2 * n) ^ (10000000 : ℕ) := by
    calc 2 * Real.log (2 * n) ^ 2000 ≤ Real.log (2 * n) * Real.log (2 * n) ^ 2000 := by gcongr
      _ = Real.log (2 * n) ^ 2001 := by ring
      _ ≤ Real.log (2 * n) ^ (10000000 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hm : 0 < min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (√(n : ℝ)) := lt_min hJ hs
  have hmin : min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (√(n : ℝ)) ≤ √(n : ℝ) := min_le_right _ _
  unfold listThr
  generalize Real.log (2 * (n : ℝ)) ^ (10000000 : ℕ) = T at hT ⊢
  rw [le_div_iff₀ hm]
  have hL0 : 0 ≤ Real.log (2 * (n : ℝ)) ^ 2000 := by positivity
  calc 2 * √(n : ℝ) * Real.log (2 * n) ^ 2000 * min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (√(n : ℝ))
      ≤ 2 * √(n : ℝ) * Real.log (2 * n) ^ 2000 * √(n : ℝ) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = n * (2 * Real.log (2 * n) ^ 2000) := by
        linear_combination (2 * Real.log (2 * n) ^ 2000) * hss
    _ ≤ n * T := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n)

/-- Larger `X₁, X₂` in `LineSums`. -/
theorem LineSums.mono {P₀ W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {J : Finset (HeightOneSpectrum (𝓞 K))} {n : ℕ} {K₁ up mh X₁ X₂ X₁' X₂' : ℝ}
    (h : LineSums hK a P₀ W Z J n K₁ up mh X₁ X₂) (h₁ : X₁ ≤ X₁') (h₂ : X₂ ≤ X₂') :
    LineSums hK a P₀ W Z J n K₁ up mh X₁' X₂' := by
  intro ε r₁ r₂ G hr₁ hr₂ hne1 hne2 hG
  obtain ⟨Y, hY, hs1, hs2⟩ := h ε r₁ r₂ G hr₁ hr₂ hne1 hne2 hG
  exact ⟨Y, hY, hs1.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),
    hs2.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))⟩

/-- **(15.4) for one test at the parameters of Section 15.1**, `θ = L^{−1000}`, `θ₁ = L^{1000}`:
if `L = log 2n ≥ 3`, `32(C_I + 1)L^{1002} ≤ K₁`, singletons are few (`2(n/m_h)L^{1000} ≤ K₁`),
`up·L^{499} ≤ n`, and the line sums satisfy `X₂L^{2506} ≤ 1`, `X₁L^{3508} ≤ K₁` and
`up·X₁L^{1504} ≤ n`, then `∑ k_g l_g ≤ C_b n³L^{−499}` with `C_b = incConst C C_I`. -/
theorem incBound_of_lineSums_L {C Cpl : ℝ} (hC : 0 ≤ C)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C) (hCpl : 0 ≤ Cpl) (hPL : PointLineBound Cpl)
    {P₀ W : Finset K} {n : ℕ} (hWP₀ : W ⊆ P₀) (hP₀ : #P₀ ≤ n)
    {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {J : Finset (HeightOneSpectrum (𝓞 K))}
    (hZJ : ∀ q ∈ Z, q.1 ∈ J) (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {K₁ up mh X₁ X₂ : ℝ}
    (hsum : LineSums hK a P₀ W Z J n K₁ up mh X₁ X₂) (hL : 3 ≤ Real.log (2 * n))
    (hK₁ : 32 * (Cpl + 1) * Real.log (2 * n) ^ 1002 ≤ K₁) (hmh : 0 < mh)
    (hsing : 2 * (n / mh) * Real.log (2 * n) ^ 1000 ≤ K₁) (hup0 : 0 ≤ up)
    (hup : up * Real.log (2 * n) ^ 499 ≤ n) (hX₁0 : 0 ≤ X₁) (hX₂0 : 0 ≤ X₂)
    (hX₂ : X₂ * Real.log (2 * n) ^ 2506 ≤ 1) (hX₁ : X₁ * Real.log (2 * n) ^ 3508 ≤ K₁)
    (hupX : up * X₁ * Real.log (2 * n) ^ 1504 ≤ n) :
    IncBound hK a P₀ W Z J K₁ up mh
      (incConst C Cpl * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hL
      norm_num at hL
    · exact_mod_cast h
  have hlogn : Real.log n ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
  have hln : (Nat.log 2 n : ℝ) + 1 ≤ (Nat.log 2 (2 * n) : ℝ) + 1 := by
    have h1 : Nat.log 2 n ≤ Nat.log 2 (2 * n) := Nat.log_mono_right (by omega)
    have h2 : (Nat.log 2 n : ℝ) ≤ Nat.log 2 (2 * n) := by exact_mod_cast h1
    linarith
  obtain ⟨hK2, hθ', hsing', hrich, habs, hX⟩ := inc_arith
    (ι := 2 * ((Nat.log 2 (2 * n) : ℝ) + 1) ^ 2 * Real.log (2 * n) ^ 1000) hC hCpl hL hn1
    (natLog_two_mul_add_one_le hL) hln (Nat.cast_nonneg _) hlogn rfl hK₁ hsing hup0 hup hX₁0
    hX₂0 hX₂ hX₁ hupX
  exact incBound_of_lineSums hC hGK hCpl hPL hWP₀ hP₀ hZJ ha hsum hK2 hup0 (by positivity)
    (by positivity) hX₁0 hX₂0 hmh rfl hθ' hsing' hrich habs hX

/-- **A mass range holding a class of at most `D` points** has `n/D < r`. -/
theorem div_lt_of_massRange_nonempty {P₀ W : Finset K} (hWP₀ : W ⊆ P₀)
    {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {q : HeightOneSpectrum (𝓞 K) × Fin 2}
    (hq : q ∈ Z) {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 < D)
    (hdiff : ∀ x ∈ P₀, (#(P₀.filter fun y => SameRes hK a q.1 q.2 x y) : ℝ) ≤ D) {mh r : ℝ}
    (hne : (massRange hK a W Z mh n r).Nonempty) : n / D < r := by
  obtain ⟨C, hC⟩ := hne
  obtain ⟨hCz, -, h1, -⟩ := mem_massRange.1 hC
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hCz
  have hsub : zcls hK a W Z x ⊆ P₀.filter fun y => SameRes hK a q.1 q.2 x y := by
    intro y hy
    obtain ⟨hyW, hyZ⟩ := mem_zcls.1 hy
    exact mem_filter.2 ⟨hWP₀ hyW, hyZ q hq⟩
  have hcard : (#(zcls hK a W Z x) : ℝ) ≤ D :=
    le_trans (by exact_mod_cast card_le_card hsub) (hdiff x (hWP₀ hx))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC0 : (0 : ℝ) ≤ #(zcls hK a W Z x) := Nat.cast_nonneg _
  have hr : 0 < r := by
    rcases le_or_gt r 0 with h | h
    · nlinarith
    · exact h
  rw [div_lt_iff₀ hD]
  calc (n : ℝ) < r * #(zcls hK a W Z x) := h1
    _ ≤ r * D := mul_le_mul_of_nonneg_left hcard hr.le

/-- **A mass range holding a class of more than `m_h` points** has `r m_h ≤ 2n`. -/
theorem mul_le_of_massRange_nonempty {W : Finset K} {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)}
    {n : ℕ} {mh r : ℝ} (hr : 0 ≤ r) (hne : (massRange hK a W Z mh n r).Nonempty) :
    r * mh ≤ 2 * n := by
  obtain ⟨C, hC⟩ := hne
  obtain ⟨-, h1, -, h2⟩ := mem_massRange.1 hC
  calc r * mh ≤ r * #C := mul_le_mul_of_nonneg_left h1.le hr
    _ ≤ 2 * n := h2

/-- `r·(n/(pM)) ≤ 2n` gives `r ≤ 2pM`. -/
theorem le_of_mul_div_le {r n p M : ℝ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M)
    (h : r * (n / (p * M)) ≤ 2 * n) : r ≤ 2 * p * M := by
  have hpM : 0 < p * M := mul_pos hp hM
  have h2 : r * n ≤ 2 * n * (p * M) := by
    have h3 := mul_le_mul_of_nonneg_right h hpM.le
    rwa [mul_assoc, div_mul_cancel₀ _ hpM.ne'] at h3
  nlinarith

/-- `√n ≤ K_* = √n F^{50}`. -/
theorem sqrt_le_kStar (n : ℕ) : √(n : ℝ) ≤ kStar n := by
  unfold kStar
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ (one_le_bigF n))

omit [NumberField K] in
/-- **Singletons in tests 1 and 2**: the threshold `t` of the test is positive, and
`m_h = t/L^{1000}` has `2(n/m_h)L^{1000} ≤ K_*`. -/
theorem sing_of_listThr {n : ℕ} {C₂ Cpl : ℝ} (ho : MapArith n C₂ Cpl)
    {J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : 0 < ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) :
    0 < listThr n J ∧
      2 * (n / (listThr n J / Real.log (2 * n) ^ (1000 : ℕ))) * Real.log (2 * n) ^ 1000 ≤
        kStar n := by
  have hL := ho.le_L.1
  have hn := ho.n_pos
  have hlist := two_mul_sqrt_le_listThr (by linarith) hn hJ
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hL0 : 0 < Real.log (2 * n) := by linarith
  have hmh' : 2 * √(n : ℝ) * Real.log (2 * n) ^ 1000 ≤
      listThr n J / Real.log (2 * n) ^ (1000 : ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * √(n : ℝ) * Real.log (2 * n) ^ 1000 * Real.log (2 * n) ^ 1000 =
        2 * √(n : ℝ) * Real.log (2 * n) ^ 2000 := by ring
      _ ≤ listThr n J := hlist
  refine ⟨lt_of_lt_of_le (by positivity) hlist, ?_⟩
  calc 2 * (n / (listThr n J / Real.log (2 * n) ^ (1000 : ℕ))) * Real.log (2 * n) ^ 1000
      ≤ 2 * (n / (2 * √(n : ℝ) * Real.log (2 * n) ^ 1000)) * Real.log (2 * n) ^ 1000 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hmh') (by norm_num))
          (by positivity)
    _ = n / √(n : ℝ) := by field_simp
    _ = √(n : ℝ) := Real.div_sqrt
    _ ≤ kStar n := sqrt_le_kStar n

/-- **The mass ranges are above `L^k`** (`k ≤ 10⁸`) when the classes of `P₀` at a place of the
partition have at most `nL^{−10⁸}` points (diffuseness). -/
theorem pow_le_of_massRange_nonempty {P₀ W : Finset K} (hWP₀ : W ⊆ P₀)
    {Z : Finset (HeightOneSpectrum (𝓞 K) × Fin 2)} {q : HeightOneSpectrum (𝓞 K) × Fin 2}
    (hq : q ∈ Z) {n : ℕ} (hn : 0 < n) (hL : 1 ≤ Real.log (2 * n))
    (hdiff : ∀ x ∈ P₀, (#(P₀.filter fun y => SameRes hK a q.1 q.2 x y) : ℝ) ≤
      n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)))
    {k : ℕ} (hk : (k : ℝ) ≤ 10 ^ 8) {mh r : ℝ} (hne : (massRange hK a W Z mh n r).Nonempty) :
    Real.log (2 * n) ^ k ≤ r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ) / (n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ))) ≤ r :=
    (div_lt_of_massRange_nonempty hWP₀ hq hn (by positivity) hdiff hne).le
  rw [div_mul_rpow_neg hn' (by linarith)] at h
  exact (pow_le_rpow_of_le hL hk).trans h

/-- **(15.4) for test 1** at a place `𝔭` from the count `N(r) = C₁rL^{40000}` of reduced maps
(Section 15.2, test 1): the mass ranges have `r > L^{10⁸}` by the diffuseness of `P₀`, so
`U₁ ≤ 2C₂L^{40000}` and `U₂ ≤ L^{−2506}`, `C₂ = max(C₁, 1)`. -/
theorem incBound_test1 {C Cpl C₁ : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hPL : PointLineBound Cpl) {n : ℕ} (ho : MapArith n (max C₁ 1) Cpl) {P₀ W : Finset K}
    (hWP₀ : W ⊆ P₀) (hP₀ : #P₀ ≤ n) {𝔭 : HeightOneSpectrum (𝓞 K)} (ha : ∀ c, a 𝔭 c ≠ 0)
    (hp : (0 : ℝ) < resChar 𝔭.asIdeal)
    (hdiff : ∀ c : Fin 2, ∀ x ∈ P₀, (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
      n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)))
    (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (hcount : MapCount hK a P₀ W (graphZ {𝔭} c) {𝔭} n (kStar n)
      (n / Real.log (2 * n) ^ (1000000 : ℕ)) (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ))
      (fun r => C₁ * r * Real.log (2 * n) ^ (40000 : ℕ))) :
    IncBound hK a P₀ W (graphZ {𝔭} c) {𝔭} (kStar n) (n / Real.log (2 * n) ^ (1000000 : ℕ))
      (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ))
      (incConst C Cpl * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ)) := by
  obtain ⟨hL3, hC3, hC8, -, -⟩ := ho.le_L
  have hn := ho.n_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith
  have hL0 : 0 < Real.log (2 * n) := by linarith
  have hC₂ : 1 ≤ max C₁ 1 := le_max_right _ _
  have hC₁₂ : C₁ ≤ max C₁ 1 := le_max_left _ _
  have hZJ : ∀ q ∈ graphZ {𝔭} c, q.1 ∈ ({𝔭} : Finset (HeightOneSpectrum (𝓞 K))) :=
    fun q hq => (mem_graphZ.1 hq).1
  have ha' : ∀ 𝔮 ∈ ({𝔭} : Finset (HeightOneSpectrum (𝓞 K))), ∀ c, a 𝔮 c ≠ 0 := by
    intro 𝔮 h𝔮 c'
    rw [mem_singleton.1 h𝔮]
    exact ha c'
  have hW : #W ≤ n := (card_le_card hWP₀).trans hP₀
  have hq : (𝔭, c 𝔭) ∈ graphZ {𝔭} c := mem_graphZ.2 ⟨mem_singleton_self 𝔭, rfl⟩
  have hsum : LineSums hK a P₀ W (graphZ {𝔭} c) {𝔭} n (kStar n)
      (n / Real.log (2 * n) ^ (1000000 : ℕ)) (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ))
      (2 * max C₁ 1 * Real.log (2 * n) ^ (40000 : ℕ)) ((Real.log (2 * n) ^ (2506 : ℕ))⁻¹) := by
    refine lineSums_of_mapCount hZJ ha' hW hcount ?_
    intro ε r₁ r₂ h1 h2 hne1 hne2
    have hr₁ : Real.log (2 * n) ^ 85013 ≤ r₁ :=
      pow_le_of_massRange_nonempty hWP₀ hq hn hL1 (hdiff (c 𝔭)) (by norm_num) hne1
    obtain ⟨r, hr⟩ : ∃ r, r = max r₁ r₂ := ⟨_, rfl⟩
    rw [← hr]
    have hr1 : r₁ ≤ r := hr ▸ le_max_left _ _
    have hr0 : 0 < r := by linarith
    have hrbig : 8 * max C₁ 1 ^ 2 * Real.log (2 * n) ^ 85012 ≤ r := by
      calc 8 * max C₁ 1 ^ 2 * Real.log (2 * n) ^ 85012
          ≤ Real.log (2 * n) * Real.log (2 * n) ^ 85012 := by gcongr
        _ = Real.log (2 * n) ^ 85013 := by ring
        _ ≤ r := hr₁.trans hr1
    have hs : (2 / r) ^ (3 / 2 : ℝ) = 2 / r * √(2 / r) := rpow_three_halves (by positivity)
    have e1 : C₁ * r * Real.log (2 * n) ^ 40000 * (2 / r) =
        2 * C₁ * Real.log (2 * n) ^ 40000 := by
      field_simp
    constructor
    · rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [hs]
      have e2 : C₁ * r * Real.log (2 * n) ^ 40000 * (2 / r * √(2 / r)) =
          2 * C₁ * Real.log (2 * n) ^ 40000 * √(2 / r) := by
        field_simp
      rw [e2]
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * max C₁ 1 * Real.log (2 * n) ^ 42506 := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; positivity
      have hsq : √(2 / r) ≤ t⁻¹ := by
        rw [Real.sqrt_le_left (by positivity), inv_pow, ← one_div,
          div_le_div_iff₀ hr0 (by positivity)]
        calc 2 * t ^ 2 = 8 * max C₁ 1 ^ 2 * Real.log (2 * n) ^ 85012 := by rw [ht]; ring
          _ ≤ 1 * r := by rw [one_mul]; exact hrbig
      calc 2 * C₁ * Real.log (2 * n) ^ 40000 * √(2 / r)
          ≤ 2 * max C₁ 1 * Real.log (2 * n) ^ 40000 * √(2 / r) := by gcongr
        _ ≤ 2 * max C₁ 1 * Real.log (2 * n) ^ 40000 * t⁻¹ := by gcongr
        _ = (Real.log (2 * n) ^ 2506)⁻¹ := by
            rw [ht]
            field_simp
  have hJ : 0 < ∏ 𝔮 ∈ ({𝔭} : Finset (HeightOneSpectrum (𝓞 K))), (resChar 𝔮.asIdeal : ℝ) := by
    rw [prod_singleton]
    exact hp
  obtain ⟨hmh, hsing⟩ := sing_of_listThr ho hJ
  refine incBound_of_lineSums_L hC hGK ho.hCpl hPL hWP₀ hP₀ hZJ ha' hsum hL3 ho.kStar_ge
    (by positivity) hsing (by positivity) ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (Nat.cast_nonneg _)
  · rw [inv_mul_cancel₀ (by positivity)]
  · calc 2 * max C₁ 1 * Real.log (2 * n) ^ 40000 * Real.log (2 * n) ^ 3508 =
        2 * max C₁ 1 * Real.log (2 * n) ^ 43508 := by ring
      _ ≤ kStar n := ho.mul_pow_le_kStar (by norm_num) (by positivity) (by linarith)
  · have key : 2 * max C₁ 1 * Real.log (2 * n) ^ 41504 ≤ Real.log (2 * n) ^ (1000000 : ℕ) := by
      calc 2 * max C₁ 1 * Real.log (2 * n) ^ 41504
          ≤ Real.log (2 * n) * Real.log (2 * n) ^ 41504 := by gcongr; linarith
        _ = Real.log (2 * n) ^ 41505 := by ring
        _ ≤ Real.log (2 * n) ^ (1000000 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
    calc (n : ℝ) / Real.log (2 * n) ^ (1000000 : ℕ) * (2 * max C₁ 1 * Real.log (2 * n) ^ 40000) *
          Real.log (2 * n) ^ 1504 =
        n * (2 * max C₁ 1 * Real.log (2 * n) ^ 41504) / Real.log (2 * n) ^ (1000000 : ℕ) := by
          ring
      _ ≤ n * Real.log (2 * n) ^ (1000000 : ℕ) / Real.log (2 * n) ^ (1000000 : ℕ) := by gcongr
      _ = n := mul_div_cancel_right₀ _ (by positivity)

/-- `r^{4/3} = r·r^{1/3}` and `(r^{1/3})³ = r` for `r > 0`. -/
theorem rpow_four_thirds {r : ℝ} (hr : 0 < r) :
    r ^ (4 / 3 : ℝ) = r * r ^ (1 / 3 : ℝ) ∧ (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
  constructor
  · rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hr, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num

/-- **(15.4) for test 3** at a place `𝔭` of the interval `i` from the count
`N(r) = C₁r^{4/3}L^{16000}` of reduced maps (Section 15.2, test 3): the mass ranges have
`L^{10⁸} < r < 2pL^{1100} ≤ R_i^{6/5}`, so `U₁ ≤ 2C₂L^{16000}R_i^{2/5}` and `U₂ ≤ L^{−2506}`,
`C₂ = max(C₁, 1)`. -/
theorem incBound_test3 {C Cpl C₁ A : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hPL : PointLineBound Cpl) {n : ℕ} (ho : MapArith n (max C₁ 1) Cpl) (hA : 15000150 ≤ A)
    {P₀ W : Finset K} (hWP₀ : W ⊆ P₀) (hP₀ : #P₀ ≤ n) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (ha : ∀ c, a 𝔭 c ≠ 0) {i : ℕ} (hiv : InIv n A i (resChar 𝔭.asIdeal))
    (hdiff : ∀ c : Fin 2, ∀ x ∈ P₀, (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
      n * Real.log (2 * n) ^ (-(10 ^ 8 : ℝ)))
    (hcount : MapCount hK a P₀ W (bothZ 𝔭) {𝔭} n (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
      (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ))
      (fun r => C₁ * r ^ (4 / 3 : ℝ) * Real.log (2 * n) ^ (16000 : ℕ))) :
    IncBound hK a P₀ W (bothZ 𝔭) {𝔭} (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
      (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ))
      (incConst C Cpl * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ)) := by
  obtain ⟨hL3, hC3, hC8, hC512, -⟩ := ho.le_L
  have hn := ho.n_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith
  have hL0 : 0 < Real.log (2 * n) := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hC₂ : 1 ≤ max C₁ 1 := le_max_right _ _
  have hC₁₂ : C₁ ≤ max C₁ 1 := le_max_left _ _
  have hZJ : ∀ q ∈ bothZ 𝔭, q.1 ∈ ({𝔭} : Finset (HeightOneSpectrum (𝓞 K))) :=
    fun q hq => mem_singleton.2 (mem_bothZ.1 hq)
  have ha' : ∀ 𝔮 ∈ ({𝔭} : Finset (HeightOneSpectrum (𝓞 K))), ∀ c, a 𝔮 c ≠ 0 := by
    intro 𝔮 h𝔮 c'
    rw [mem_singleton.1 h𝔮]
    exact ha c'
  have hW : #W ≤ n := (card_le_card hWP₀).trans hP₀
  have hq : (𝔭, (0 : Fin 2)) ∈ bothZ 𝔭 := mem_bothZ.2 rfl
  -- the interval
  obtain ⟨hRp, hpR, hpe⟩ := hiv
  rw [ivStart_succ] at hpR
  have hR1 : 1 ≤ ivStart n A i := by
    have h := pow_le_ivStart_rpow (k := 0) (s := 1) hA0 hL1 (by norm_num) (by push_cast; linarith) i
    rwa [pow_zero, Real.rpow_one] at h
  have hR10 : Real.log (2 * n) ^ 17505 ≤ ivStart n A i ^ (1 / 10 : ℝ) :=
    pow_le_ivStart_rpow hA0 hL1 (by norm_num) (by push_cast; linarith) i
  have hR2 : Real.log (2 * n) ^ 499 ≤ ivStart n A i ^ (1 / 2 : ℝ) :=
    pow_le_ivStart_rpow hA0 hL1 (by norm_num) (by push_cast; linarith) i
  have hps : (resChar 𝔭.asIdeal : ℝ) ≤ √(n : ℝ) := hpe.trans (eligBound_le_sqrt n)
  generalize ivStart n A i = R at hR1 hR10 hR2 hRp hpR hcount ⊢
  have hR0 : 0 < R := by linarith
  have hp1 : 1 ≤ (resChar 𝔭.asIdeal : ℝ) := hR1.trans hRp
  have hdbl : dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ) =
      n / ((resChar 𝔭.asIdeal : ℝ) * Real.log (2 * n) ^ 1100) := by
    unfold dblThr
    rw [div_div, mul_assoc, ← pow_add]
  rw [hdbl] at hcount ⊢
  generalize (resChar 𝔭.asIdeal : ℝ) = p at hRp hpR hps hp1 hcount ⊢
  have hp0 : 0 < p := by linarith
  have hsum : LineSums hK a P₀ W (bothZ 𝔭) {𝔭} n (kStar n) (n / R ^ (1 / 2 : ℝ))
      (n / (p * Real.log (2 * n) ^ 1100))
      (2 * max C₁ 1 * Real.log (2 * n) ^ (16000 : ℕ) * R ^ (2 / 5 : ℝ))
      ((Real.log (2 * n) ^ (2506 : ℕ))⁻¹) := by
    refine lineSums_of_mapCount hZJ ha' hW hcount ?_
    intro ε r₁ r₂ h1 h2 hne1 hne2
    have hr₁ : Real.log (2 * n) ^ 111037 ≤ r₁ :=
      pow_le_of_massRange_nonempty hWP₀ hq hn hL1 (hdiff 0) (by norm_num) hne1
    have hu1 := mul_le_of_massRange_nonempty (by linarith) hne1
    have hu2 := mul_le_of_massRange_nonempty (by linarith) hne2
    obtain ⟨r, hr⟩ : ∃ r, r = max r₁ r₂ := ⟨_, rfl⟩
    rw [← hr]
    have hr1 : r₁ ≤ r := hr ▸ le_max_left _ _
    have hr0 : 0 < r := by linarith
    have hrup : r ≤ R ^ (6 / 5 : ℝ) := by
      have hb1 : r₁ ≤ 2 * p * Real.log (2 * n) ^ 1100 :=
        le_of_mul_div_le hn' hp0 (by positivity) hu1
      have hb2 : r₂ ≤ 2 * p * Real.log (2 * n) ^ 1100 :=
        le_of_mul_div_le hn' hp0 (by positivity) hu2
      have hb : r ≤ 2 * p * Real.log (2 * n) ^ 1100 := hr ▸ max_le hb1 hb2
      have h2L : 2 * Real.log (2 * n) ^ 1100 ≤ R ^ (1 / 10 : ℝ) := by
        calc 2 * Real.log (2 * n) ^ 1100 ≤ Real.log (2 * n) * Real.log (2 * n) ^ 1100 := by
              gcongr
              linarith
          _ = Real.log (2 * n) ^ 1101 := by ring
          _ ≤ Real.log (2 * n) ^ 17505 := pow_le_pow_right₀ hL1 (by norm_num)
          _ ≤ R ^ (1 / 10 : ℝ) := hR10
      calc r ≤ 2 * p * Real.log (2 * n) ^ 1100 := hb
        _ = (2 * Real.log (2 * n) ^ 1100) * p := by ring
        _ ≤ R ^ (1 / 10 : ℝ) * R ^ (11 / 10 : ℝ) :=
            mul_le_mul h2L hpR.le hp0.le (by positivity)
        _ = R ^ (6 / 5 : ℝ) := by
            rw [← Real.rpow_add hR0]
            norm_num
    have hyR : r ^ (1 / 3 : ℝ) ≤ R ^ (2 / 5 : ℝ) := by
      calc r ^ (1 / 3 : ℝ) ≤ (R ^ (6 / 5 : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hr0.le hrup (by norm_num)
        _ = R ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_mul hR0.le]
            norm_num
    obtain ⟨e43, hy3⟩ := rpow_four_thirds hr0
    have hy0 : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 _
    rw [e43]
    generalize r ^ (1 / 3 : ℝ) = y at hyR hy3 hy0 ⊢
    have hybig : 8 * max C₁ 1 ^ 2 * Real.log (2 * n) ^ 37012 ≤ y := by
      apply le_of_pow_le_pow_left₀ three_ne_zero hy0.le
      rw [hy3]
      calc (8 * max C₁ 1 ^ 2 * Real.log (2 * n) ^ 37012) ^ 3 =
          512 * max C₁ 1 ^ 6 * Real.log (2 * n) ^ 111036 := by ring
        _ ≤ Real.log (2 * n) * Real.log (2 * n) ^ 111036 := by gcongr
        _ = Real.log (2 * n) ^ 111037 := by ring
        _ ≤ r := hr₁.trans hr1
    constructor
    · have e1 : C₁ * (r * y) * Real.log (2 * n) ^ 16000 * (2 / r) =
          2 * C₁ * Real.log (2 * n) ^ 16000 * y := by
        field_simp
      rw [e1]
      calc 2 * C₁ * Real.log (2 * n) ^ 16000 * y
          ≤ 2 * max C₁ 1 * Real.log (2 * n) ^ 16000 * y := by gcongr
        _ ≤ 2 * max C₁ 1 * Real.log (2 * n) ^ 16000 * R ^ (2 / 5 : ℝ) := by gcongr
    · rw [rpow_three_halves (by positivity)]
      have hsq : (y * √(2 / r)) ^ 2 = 2 / y := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← hy3]
        field_simp
      have e2 : y * √(2 / r) = √(2 / y) := by
        rw [← hsq, Real.sqrt_sq (by positivity)]
      have e1 : C₁ * (r * y) * Real.log (2 * n) ^ 16000 * (2 / r * √(2 / r)) =
          2 * C₁ * Real.log (2 * n) ^ 16000 * (y * √(2 / r)) := by
        field_simp
      rw [e1, e2]
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * max C₁ 1 * Real.log (2 * n) ^ 18506 := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; positivity
      have hst : √(2 / y) ≤ t⁻¹ := by
        rw [Real.sqrt_le_left (by positivity), inv_pow, ← one_div,
          div_le_div_iff₀ hy0 (by positivity)]
        calc 2 * t ^ 2 = 8 * max C₁ 1 ^ 2 * Real.log (2 * n) ^ 37012 := by rw [ht]; ring
          _ ≤ 1 * y := by rw [one_mul]; exact hybig
      calc 2 * C₁ * Real.log (2 * n) ^ 16000 * √(2 / y)
          ≤ 2 * max C₁ 1 * Real.log (2 * n) ^ 16000 * √(2 / y) := by gcongr
        _ ≤ 2 * max C₁ 1 * Real.log (2 * n) ^ 16000 * t⁻¹ := by gcongr
        _ = (Real.log (2 * n) ^ 2506)⁻¹ := by
            rw [ht]
            field_simp
  have hsing : 2 * (n / (n / (p * Real.log (2 * n) ^ 1100))) * Real.log (2 * n) ^ 1000 ≤
      kStar n := by
    rw [div_div_cancel₀ hn'.ne']
    calc 2 * (p * Real.log (2 * n) ^ 1100) * Real.log (2 * n) ^ 1000 =
        2 * p * Real.log (2 * n) ^ 2100 := by ring
      _ ≤ 2 * √(n : ℝ) * Real.log (2 * n) ^ 2100 := by gcongr
      _ ≤ kStar n := ho.mul_sqrt_pow_le_kStar (by norm_num) (by linarith)
  refine incBound_of_lineSums_L hC hGK ho.hCpl hPL hWP₀ hP₀ hZJ ha' hsum hL3 ho.kStar_ge
    (by positivity) hsing (by positivity) ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hR2 (Nat.cast_nonneg _)
  · rw [inv_mul_cancel₀ (by positivity)]
  · have hR25 : R ^ (2 / 5 : ℝ) ≤ √(n : ℝ) :=
      (Real.rpow_le_self_of_one_le hR1 (by norm_num)).trans (hRp.trans hps)
    calc 2 * max C₁ 1 * Real.log (2 * n) ^ 16000 * R ^ (2 / 5 : ℝ) * Real.log (2 * n) ^ 3508 =
        2 * max C₁ 1 * R ^ (2 / 5 : ℝ) * Real.log (2 * n) ^ 19508 := by ring
      _ ≤ 2 * max C₁ 1 * √(n : ℝ) * Real.log (2 * n) ^ 19508 := by gcongr
      _ ≤ kStar n := ho.mul_sqrt_pow_le_kStar (by norm_num) (by linarith)
  · have hsplit : R ^ (1 / 2 : ℝ) = R ^ (2 / 5 : ℝ) * R ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hR0]
      norm_num
    have key : 2 * max C₁ 1 * Real.log (2 * n) ^ 17504 ≤ R ^ (1 / 10 : ℝ) := by
      calc 2 * max C₁ 1 * Real.log (2 * n) ^ 17504
          ≤ Real.log (2 * n) * Real.log (2 * n) ^ 17504 := by gcongr; linarith
        _ = Real.log (2 * n) ^ 17505 := by ring
        _ ≤ R ^ (1 / 10 : ℝ) := hR10
    have hq0 : 0 < R ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hR0 _
    have hq1 : 0 < R ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hR0 _
    rw [hsplit]
    calc (n : ℝ) / (R ^ (2 / 5 : ℝ) * R ^ (1 / 10 : ℝ)) *
          (2 * max C₁ 1 * Real.log (2 * n) ^ 16000 * R ^ (2 / 5 : ℝ)) * Real.log (2 * n) ^ 1504 =
        n * (2 * max C₁ 1 * Real.log (2 * n) ^ 17504) / R ^ (1 / 10 : ℝ) := by
          field_simp
      _ ≤ n * R ^ (1 / 10 : ℝ) / R ^ (1 / 10 : ℝ) := by gcongr
      _ = n := mul_div_cancel_right₀ _ hq1.ne'

/-- **(15.4) for test 2** on a list `J` of places of the interval `i` from the line sums of
Section 15.2, test 2 (`U₁ ≤ C₁R_i^{1/20}`, `U₂ ≤ C₁R_i^{−1/5}`): `R_i ≤ p ≤ √n` at the places of
`J`, and `A ≥ 15000150` gives `L^{2507} ≤ R_i^{1/5}`, `L^{1505} ≤ R_i^{9/20}`,
`L^{499} ≤ R_i^{1/2}`. -/
theorem incBound_test2 {C Cpl C₁ A : ℝ} (hC : 0 ≤ C) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q C)
    (hPL : PointLineBound Cpl) {n : ℕ} (ho : MapArith n (max C₁ 1) Cpl) (hA : 15000150 ≤ A)
    {P₀ W : Finset K} (hWP₀ : W ⊆ P₀) (hP₀ : #P₀ ≤ n) {J : Finset (HeightOneSpectrum (𝓞 K))}
    (ha : ∀ 𝔭 ∈ J, ∀ c, a 𝔭 c ≠ 0) {i : ℕ} (hiv : ∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal))
    (hJ : J.Nonempty) (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    (hsum : LineSums hK a P₀ W (graphZ J c) J n (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
      (listThr n J / Real.log (2 * n) ^ (1000 : ℕ)) (C₁ * ivStart n A i ^ (1 / 20 : ℝ))
      (C₁ * ivStart n A i ^ (-1 / 5 : ℝ))) :
    IncBound hK a P₀ W (graphZ J c) J (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
      (listThr n J / Real.log (2 * n) ^ (1000 : ℕ))
      (incConst C Cpl * n ^ 3 * Real.log (2 * n) ^ (-499 : ℝ)) := by
  obtain ⟨hL3, hC3, -, -, -⟩ := ho.le_L
  have hn := ho.n_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.log (2 * n) := by linarith
  have hL0 : 0 < Real.log (2 * n) := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hC₂ : 1 ≤ max C₁ 1 := le_max_right _ _
  have hC₁₂ : C₁ ≤ max C₁ 1 := le_max_left _ _
  have hZJ : ∀ q ∈ graphZ J c, q.1 ∈ J := fun q hq => (mem_graphZ.1 hq).1
  have hR1 : 1 ≤ ivStart n A i := by
    have h := pow_le_ivStart_rpow (k := 0) (s := 1) hA0 hL1 (by norm_num) (by push_cast; linarith) i
    rwa [pow_zero, Real.rpow_one] at h
  have hprod : 0 < ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) :=
    prod_pos fun 𝔭 h𝔭 => lt_of_lt_of_le one_pos (hR1.trans (hiv 𝔭 h𝔭).1)
  obtain ⟨hmh, hsing⟩ := sing_of_listThr ho hprod
  obtain ⟨𝔭₀, h𝔭₀⟩ := hJ
  obtain ⟨hRp, -, hpe⟩ := hiv 𝔭₀ h𝔭₀
  have hRs : ivStart n A i ≤ √(n : ℝ) := hRp.trans (hpe.trans (eligBound_le_sqrt n))
  have hR5 : Real.log (2 * n) ^ 2507 ≤ ivStart n A i ^ (1 / 5 : ℝ) :=
    pow_le_ivStart_rpow hA0 hL1 (by norm_num) (by push_cast; linarith) i
  have hR920 : Real.log (2 * n) ^ 1505 ≤ ivStart n A i ^ (9 / 20 : ℝ) :=
    pow_le_ivStart_rpow hA0 hL1 (by norm_num) (by push_cast; linarith) i
  have hR2 : Real.log (2 * n) ^ 499 ≤ ivStart n A i ^ (1 / 2 : ℝ) :=
    pow_le_ivStart_rpow hA0 hL1 (by norm_num) (by push_cast; linarith) i
  have hsum' := hsum.mono (X₁' := max C₁ 1 * ivStart n A i ^ (1 / 20 : ℝ))
    (X₂' := max C₁ 1 * ivStart n A i ^ (-1 / 5 : ℝ))
    (mul_le_mul_of_nonneg_right hC₁₂ (by positivity))
    (mul_le_mul_of_nonneg_right hC₁₂ (by positivity))
  generalize ivStart n A i = R at hR1 hRs hR5 hR920 hR2 hsum' ⊢
  have hR0 : 0 < R := by linarith
  refine incBound_of_lineSums_L hC hGK ho.hCpl hPL hWP₀ hP₀ hZJ ha hsum' hL3 ho.kStar_ge
    (by positivity) hsing (by positivity) ?_ (by positivity) (by positivity) ?_ ?_ ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hR2 (Nat.cast_nonneg _)
  · have hq : 0 < R ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hR0 _
    have h5 : R ^ (-1 / 5 : ℝ) = (R ^ (1 / 5 : ℝ))⁻¹ := by
      rw [show (-1 / 5 : ℝ) = -(1 / 5) by norm_num, Real.rpow_neg hR0.le]
    rw [h5]
    calc max C₁ 1 * (R ^ (1 / 5 : ℝ))⁻¹ * Real.log (2 * n) ^ 2506 =
        max C₁ 1 * Real.log (2 * n) ^ 2506 / R ^ (1 / 5 : ℝ) := by ring
      _ ≤ Real.log (2 * n) * Real.log (2 * n) ^ 2506 / R ^ (1 / 5 : ℝ) := by
          gcongr
          linarith
      _ = Real.log (2 * n) ^ 2507 / R ^ (1 / 5 : ℝ) := by ring
      _ ≤ 1 := (div_le_one hq).2 hR5
  · have h20 : R ^ (1 / 20 : ℝ) ≤ √(n : ℝ) :=
      (Real.rpow_le_self_of_one_le hR1 (by norm_num)).trans hRs
    calc max C₁ 1 * R ^ (1 / 20 : ℝ) * Real.log (2 * n) ^ 3508
        ≤ max C₁ 1 * √(n : ℝ) * Real.log (2 * n) ^ 3508 := by gcongr
      _ ≤ kStar n := ho.mul_sqrt_pow_le_kStar (by norm_num) (by linarith)
  · have hsplit : R ^ (1 / 2 : ℝ) = R ^ (1 / 20 : ℝ) * R ^ (9 / 20 : ℝ) := by
      rw [← Real.rpow_add hR0]
      norm_num
    have key : max C₁ 1 * Real.log (2 * n) ^ 1504 ≤ R ^ (9 / 20 : ℝ) := by
      calc max C₁ 1 * Real.log (2 * n) ^ 1504
          ≤ Real.log (2 * n) * Real.log (2 * n) ^ 1504 := by gcongr; linarith
        _ = Real.log (2 * n) ^ 1505 := by ring
        _ ≤ R ^ (9 / 20 : ℝ) := hR920
    have hq0 : 0 < R ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hR0 _
    have hq1 : 0 < R ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hR0 _
    rw [hsplit]
    calc (n : ℝ) / (R ^ (1 / 20 : ℝ) * R ^ (9 / 20 : ℝ)) * (max C₁ 1 * R ^ (1 / 20 : ℝ)) *
          Real.log (2 * n) ^ 1504 =
        n * (max C₁ 1 * Real.log (2 * n) ^ 1504) / R ^ (9 / 20 : ℝ) := by
          field_simp
      _ ≤ n * R ^ (9 / 20 : ℝ) / R ^ (9 / 20 : ℝ) := by gcongr
      _ = n := mul_div_cancel_right₀ _ hq1.ne'

end Tests

section Statement

variable {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K)
  (a : HeightOneSpectrum (𝓞 K) → Fin 2 → K)

/-- **The map counts of Section 15.2 for the three tests** on every `W ⊆ P₀` where the test fails,
with the data of `IncTests` (`TestPhases.lean`) and `L = log 2n`: test 1 at a place of `Λ`, for
every partition: at most `C₁rL^{40000}` reduced maps (`MapCount`; Price: "at most `2rS^{40000}`",
from Stevens and de Zeeuw); test 2 on two to `b` eligible places of the interval `i` with
distinct primes, (15.1) on every proper sublist: line sums with `U₁ ≤ C₁R_i^{1/20}` and
`U₂ ≤ C₁R_i^{−1/5}` (`LineSums`; Price: "`U₁ ≤ R^{0.05}`, `U₂ ≤ R^{−0.2}`", from Section 14);
test 3 at an eligible place of the interval `i` with the conclusion of test 1 there: at most
`C₁r^{4/3}L^{16000}` reduced maps (Price: "`O(r^{4/3}S^{16000})`", from Murphy, Petridis, Pham,
Rudnev and Stevens). -/
def MapTests (P₀ : Finset K) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (n b : ℕ) (A C₁ : ℝ) :
    Prop :=
  ∀ W ⊆ P₀,
    (∀ 𝔭 ∈ Λ, ¬ ListConcl hK a W {𝔭} (listThr n {𝔭}) →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        MapCount hK a P₀ W (graphZ {𝔭} c) {𝔭} n (kStar n)
          (n / Real.log (2 * n) ^ (1000000 : ℕ)) (listThr n {𝔭} / Real.log (2 * n) ^ (1000 : ℕ))
          (fun r => C₁ * r * Real.log (2 * n) ^ (40000 : ℕ))) ∧
    (∀ (i : ℕ) (J : Finset (HeightOneSpectrum (𝓞 K))), J ⊆ Λ →
      (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → 2 ≤ #J → #J ≤ b →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      (∀ I ⊂ J, ListConcl hK a W I (listThr n I)) → ¬ ListConcl hK a W J (listThr n J) →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        LineSums hK a P₀ W (graphZ J c) J n (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
          (listThr n J / Real.log (2 * n) ^ (1000 : ℕ)) (C₁ * ivStart n A i ^ (1 / 20 : ℝ))
          (C₁ * ivStart n A i ^ (-1 / 5 : ℝ))) ∧
    (∀ (i : ℕ), ∀ 𝔭 ∈ Λ, InIv n A i (resChar 𝔭.asIdeal) →
      ListConcl hK a W {𝔭} (listThr n {𝔭}) → ¬ DblConcl hK a W 𝔭 (dblThr n 𝔭) →
      MapCount hK a P₀ W (bothZ 𝔭) {𝔭} n (kStar n) (n / ivStart n A i ^ (1 / 2 : ℝ))
        (dblThr n 𝔭 / Real.log (2 * n) ^ (1000 : ℕ))
        (fun r => C₁ * r ^ (4 / 3 : ℝ) * Real.log (2 * n) ^ (16000 : ℕ)))

end Statement

/-- **The map counts of Section 15.2** in the unrestricted range, quantified as
`TestIncidences` (`ResidueTests.lean`): for `S = L`, `D(P) ≤ C_d n/√L`, the integer `b ≥ 2` and
`A` large in terms of `b`, there are `C₁` and `n₀` such that for every finite list `Λ` of places
over primes `p > L^A`, nonzero normalizations `a, z₀` and every `P₀ ⊆ P` of at least `n/2` points
with all coordinates integral at the places of `Λ` and single first residue classes of at most
`nL^{−B}` points, `B = 10⁸`, the counts `MapTests` hold with the constant `C₁`. In the manuscript
they come from the theorems of Stevens and de Zeeuw (test 1) and of Murphy, Petridis, Pham,
Rudnev and Stevens (test 3) and from Section 14 (test 2). It is not proved in this library. -/
def MapCounts : Prop :=
  ∀ Cd : ℝ, ∀ b : ℕ, 2 ≤ b → ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ (C₁ : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ A < resChar 𝔭.asIdeal) →
      ∀ (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (P₀ : Finset K), P₀ ⊆ P →
      (#P : ℝ) ≤ 2 * #P₀ →
      (∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) → (∀ x ∈ P₀, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x) →
      (∀ 𝔭 ∈ Λ, ∀ c : Fin 2, ∀ x ∈ P₀,
        (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
          #P * Real.log (2 * #P) ^ (-(10 ^ 8 : ℝ))) →
      MapTests hK a P₀ Λ #P b A C₁

/-- **The incidence bound (15.4) from the map counts of Section 15.2** (Section 15.1): with the
constant `C_G` of Guth and Katz and `C_I` of the point-line bound of Section 2.1,
`C_b = incConst C_G C_I`, `A ≥ max(A₀, 15000150)`, and `n` so large that
`log 2n ≥ 512C₂⁶ + 32(C_I + 1)` and `log log 2n ≥ 1000`, `C₂ = max(C₁, 1)`. -/
theorem testIncidences_of_mapCounts (hM : MapCounts) : TestIncidences := by
  intro Cd b hb
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  obtain ⟨Cpl, hCpl, hPL⟩ := pointLineBound
  obtain ⟨A₀, hA₀⟩ := hM Cd b hb
  refine ⟨max A₀ 15000150, fun A hA => ?_⟩
  have hAA₀ : A₀ ≤ A := le_trans (le_max_left _ _) hA
  have hA15 : (15000150 : ℝ) ≤ A := le_trans (le_max_right _ _) hA
  obtain ⟨C₁, n₀, hC₁⟩ := hA₀ A hAA₀
  have hev : ∀ᶠ L : ℝ in atTop,
      512 * max C₁ 1 ^ 6 + 32 * (Cpl + 1) ≤ L ∧ 1000 ≤ Real.log L :=
    (eventually_ge_atTop _).and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1000))
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨incConst CG Cpl, max n₀ n₁, ?_⟩
  intro K _ P hP hK hFD Λ hΛ a z₀ P₀ hP₀P hhalf ha hint hdiff
  have hPn₀ : n₀ ≤ #P := le_of_max_le_left hP
  obtain ⟨hL, hW⟩ := hn₁ #P (le_of_max_le_right hP)
  have ho : MapArith #P (max C₁ 1) Cpl := ⟨le_max_right _ _, by linarith, hL, hW⟩
  have hmap := hC₁ K P hPn₀ hK hFD Λ hΛ a z₀ P₀ hP₀P hhalf ha hint hdiff
  have hP₀ : #P₀ ≤ #P := card_le_card hP₀P
  have hL1 : 1 ≤ Real.log (2 * (#P : ℝ)) := by linarith [ho.le_L.1]
  have hp : ∀ 𝔭 ∈ Λ, (0 : ℝ) < resChar 𝔭.asIdeal := fun 𝔭 h𝔭 =>
    lt_trans (Real.rpow_pos_of_pos (by linarith) _) (hΛ 𝔭 h𝔭)
  intro W hWP₀
  obtain ⟨h1, h2, h3⟩ := hmap W hWP₀
  refine ⟨?_, ?_, ?_⟩
  · intro 𝔭 h𝔭 hfail c
    exact incBound_test1 hCG hGK hPL ho hWP₀ hP₀ (ha 𝔭 h𝔭) (hp 𝔭 h𝔭)
      (fun c' x hx => hdiff 𝔭 h𝔭 c' x hx) c (h1 𝔭 h𝔭 hfail c)
  · intro i J hJΛ hiv hJ2 hJb hinj hsub hfail c
    have hJ : J.Nonempty := card_pos.1 (by omega)
    exact incBound_test2 hCG hGK hPL ho hA15 hWP₀ hP₀ (fun 𝔭 h𝔭 => ha 𝔭 (hJΛ h𝔭)) hiv hJ c
      (h2 i J hJΛ hiv hJ2 hJb hinj hsub hfail c)
  · intro i 𝔭 h𝔭 hiv hlist hfail
    exact incBound_test3 hCG hGK hPL ho hA15 hWP₀ hP₀ (ha 𝔭 h𝔭) hiv
      (fun c' x hx => hdiff 𝔭 h𝔭 c' x hx) (h3 i 𝔭 h𝔭 hiv hlist hfail)

/-- **Proposition 15.1 with Propositions 10.1, 13.1 and Section 10.9, as Section 16 uses them**,
from the named hypotheses `NormalizedSet` and `MapCounts`. -/
theorem largeResidueClasses_of_maps (hN : NormalizedSet) (hM : MapCounts) :
    LargeResidueClasses :=
  largeResidueClasses_of_tests hN (testIncidences_of_mapCounts hM)

/-- **Proposition 16.1 from Propositions 10.1, 13.1 and the map counts of Section 15.2.** -/
theorem largeCharacteristics_of_maps (hN : NormalizedSet) (hM : MapCounts) :
    LargeCharacteristics :=
  largeCharacteristics_of_tests hN (testIncidences_of_mapCounts hM)

/-- **Proposition 18.1 from Propositions 10.1, 13.1, the map counts of Section 15.2 and the joint
test (12.1).** -/
theorem smallDifferenceSets_of_maps (hN : NormalizedSet) (hM : MapCounts) (hJT : JointTest) :
    SmallDifferenceSets :=
  smallDifferenceSets_of_tests hN (testIncidences_of_mapCounts hM) hJT

end ArithmeticRigidity.AssertionB
