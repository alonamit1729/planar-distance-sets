/-
The numerical inequalities behind the removal rules of Section 15.3 of Price's manuscript
(Hexagon 2612.03581v1), with `C = 10⁷`, `B = 10⁸`, `S = L = log 2n`, `F = exp((log L)^{6100})`,
`K_* = √n F^{50}` and the cost per point `κ = K₀n²L^{−49}` of a group.

"For a first-rule group, nonunits at any one prescribed place contribute `O(n³LS^{−B})` for
`f ≥ 2`. ... For `f = 1` the cost is `O(n³/K_*)` by the first moment. On unit motions count matches
to heavy targets by (15.4), since their source is heavy. For the others the target mass is at most
`S^{−800}` times the source mass. Use (5.5) on repeated incidences between the corresponding
classes with this ratio, at cost `O(n³LS^{−200})` for their counts times `f ≤ k_g`. Singleton
incidences here number at most `J_*` per motion, since each source label has only one image. This
costs `O(n³J_*/K_*)` per group.
For a second-rule group of mass `α > D₀` ... Thus (15.3) bounds the sum of `e²` over `e ≥ 2` by
`O(n³LS^{−100}α²)`, and the sum of `ef` there by `O(n³LS^{−50}α)` by Cauchy–Schwarz. ...
For test 3 on nonunits let `M = S^C/p`. ... Thus for `e ≥ 2` the sum of `ef` is
`O(n³L α(M³/α)^{1/4}) ≪ n³LS^{−50}α` since `α > 1/(pS^{100})` and `p > S^A`." (Section 15.3)

THIS FILE (Claude): the inequalities, in the forms produced by `FirstRuleCosts.lean` and
`GroupCosts.lean`, for the constant `C` of Guth and Katz, `c = C(4 + 6L)`,
`Γ = 8Cn³(4 + 6 log n)` and `K₀ ≥ 240(C + 1)2^b`:
* `rule1_num`: a first-rule group of at least `T₁ = nL^{−100}` points costs at most `κT₁`, when
  (15.4) gives at most `C_b n³L^{−499}` with `C_b ≤ L`, the classes of more than `m_b` points are
  at most `L^{−800}` times heavier than those of the heavy threshold, `n/m_b ≤ √n L^{300}`, every
  class of one coordinate at one place has at most `nL^{−300}` points (diffuseness) and
  `F ≥ L^{1000}`;
* `rule2_sqrt_num`, `range_moment_num`: the two parts of the cost of a second-rule group of
  `G > t` points, `t ≥ √n`, each at most `κG/4`;
* `dbl_nonunit_num`: the nonunits of test 3 for a group of `G > n/(pL^{100})` points, at most
  `κG/4`, when the classes of one coordinate have at most `m_M ≤ nL^{−5000150}` points and
  `m_M ≤ GL^{10000100}` (both from `m_M = nL^C/p` and `p ≥ L^{15000150}`, that is
  `A ≥ 3C/2 + 150`).
-/
import ArithmeticRigidity.AssertionB.TestRuns

open Finset

namespace ArithmeticRigidity.AssertionB

/-- `L^{−k} = 1/L^k`. -/
theorem rpow_neg_natCast_eq {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : L ^ (-(k : ℝ)) = 1 / L ^ k := by
  rw [Real.rpow_neg hL, Real.rpow_natCast, one_div]

/-- `1 + 120C + 160bC ≤ 240(C + 1)2^b`. -/
theorem const_le_K₀ {C : ℝ} (hC : 0 ≤ C) (b : ℕ) :
    1 + 120 * C + 160 * b * C ≤ 240 * (C + 1) * 2 ^ b := by
  have h2 : (b : ℝ) + 1 ≤ 2 ^ b := by
    have : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
    exact_mod_cast this
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ C + 1)]

/-- `51200 C² e ≤ K₀²` for `0 ≤ e ≤ 2^b` and `K₀ ≥ 240(C + 1)2^b`. -/
theorem sq_K₀_ge {C K₀ e : ℝ} {b : ℕ} (hC : 0 ≤ C) (hK₀ : 240 * (C + 1) * 2 ^ b ≤ K₀)
    (he : 0 ≤ e) (he' : e ≤ 2 ^ b) : 51200 * C ^ 2 * e ≤ K₀ ^ 2 := by
  have h1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ 240 * (C + 1) * 2 ^ b := by positivity
  have h3 : (240 * (C + 1) * 2 ^ b) ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ h2 hK₀ 2
  have h4 : 51200 * C ^ 2 * e ≤ 51200 * C ^ 2 * 2 ^ b :=
    mul_le_mul_of_nonneg_left he' (by positivity)
  have h5 : 51200 * C ^ 2 * (2 : ℝ) ^ b ≤ (240 * (C + 1) * 2 ^ b) ^ 2 := by
    have h6 : C ^ 2 ≤ (C + 1) ^ 2 := pow_le_pow_left₀ hC (by linarith) 2
    have h7 : (2 : ℝ) ^ b ≤ (2 ^ b) ^ 2 := by nlinarith
    calc 51200 * C ^ 2 * (2 : ℝ) ^ b ≤ 57600 * (C + 1) ^ 2 * (2 ^ b) ^ 2 := by
          have : 0 ≤ C ^ 2 := sq_nonneg C
          have : 0 ≤ (C + 1) ^ 2 := sq_nonneg _
          have : (0 : ℝ) ≤ 2 ^ b := by positivity
          nlinarith [mul_le_mul h6 h7 (by positivity) (by positivity)]
      _ = (240 * (C + 1) * 2 ^ b) ^ 2 := by ring
  linarith

section Bounds

variable {C L n lg : ℝ}

/-- `c = C(4 + 6L) ≤ 10CL` for `L ≥ 1`. -/
theorem c_le (hC : 0 ≤ C) (hL : 1 ≤ L) : C * (4 + 6 * L) ≤ 10 * C * L := by nlinarith

/-- `Γ = 8Cn³(4 + 6 log n) ≤ 80Cn³L` for `0 ≤ log n ≤ L`, `L ≥ 1`. -/
theorem Γ_le (hC : 0 ≤ C) (hL : 1 ≤ L) (hn : 0 ≤ n) (hlg' : lg ≤ L) :
    8 * C * n ^ 3 * (4 + 6 * lg) ≤ 80 * C * n ^ 3 * L := by
  have h : 0 ≤ C * n ^ 3 := by positivity
  nlinarith

end Bounds

/-- `F ≥ L^{1000}` gives `F^{50} ≥ L^{500}`. -/
theorem pow_fifty_ge {L F : ℝ} (hL : 1 ≤ L) (hF : L ^ 1000 ≤ F) : L ^ 500 ≤ F ^ 50 := by
  have h1 : L ^ 10 ≤ F := le_trans (pow_le_pow_right₀ hL (by norm_num)) hF
  calc L ^ 500 = (L ^ 10) ^ 50 := by rw [← pow_mul]
    _ ≤ F ^ 50 := pow_le_pow_left₀ (by positivity) h1 50

/-- **The cost of a first-rule group**, numerically: with `Inc = C_b n³L^{−499}` (15.4),
`m_h = m_b/L^{800}`, the diffuseness bound `m_d ≤ nL^{−300}` and `n/m_b ≤ √n L^{300}`, the bound
of `rule1_cost` is at most `κT₁ = K₀n²L^{−49} · nL^{−100}`. -/
theorem rule1_num {C K₀ L F n s Cb mb md lg : ℝ} {j b : ℕ} (hC : 0 ≤ C) (hL : 3 ≤ L)
    (hF : L ^ 1000 ≤ F) (hn : 1 ≤ n) (hs : 1 ≤ s) (hK₀ : 240 * (C + 1) * 2 ^ b ≤ K₀)
    (hj : j ≤ b) (hCb : Cb ≤ L) (hmb : 0 < mb) (hmd : 0 ≤ md) (hmd' : md ≤ n / L ^ 300)
    (hnmb : n / mb ≤ s * L ^ 300) (hlg : 0 ≤ lg) (hlg' : lg ≤ L) :
    Cb * n ^ 3 * L ^ (-499 : ℝ) + (√(2 * (C * (4 + 6 * L)) * n ^ 3 * (√(mb / L ^ 800) / √mb)) *
        √(8 * C * n ^ 3 * (4 + 6 * lg)) + n / mb * (8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50))) +
      j * (2 * (C * (4 + 6 * L) * ((2 * (√md * n)) * (2 * (√md * n)))) +
        8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50)) ≤ K₀ * n ^ 2 / L ^ 49 * (n / L ^ 100) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hn0 : 0 < n := by linarith
  have hs0 : 0 < s := by linarith
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hF50 := pow_fifty_ge hL1 hF
  have hc := c_le hC hL1
  have hΓ := Γ_le hC hL1 hn0.le hlg'
  have hK₀0 : 0 ≤ K₀ := le_trans (by positivity) hK₀
  -- (15.4)
  have ha : Cb * n ^ 3 * L ^ (-499 : ℝ) ≤ n ^ 3 / L ^ 199 := by
    rw [show (-499 : ℝ) = -((499 : ℕ) : ℝ) by norm_num, rpow_neg_natCast_eq hL0.le]
    calc Cb * n ^ 3 * (1 / L ^ 499) ≤ L * n ^ 3 * (1 / L ^ 499) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb (by positivity))
            (by positivity)
      _ = n ^ 3 / L ^ 498 := by field_simp
      _ ≤ n ^ 3 / L ^ 199 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hL1 (by norm_num))
  -- the mass ratio (5.5)
  have hsq : √(mb / L ^ 800) / √mb = 1 / L ^ 400 := by
    have h1 : √(L ^ 800) = L ^ 400 := by
      rw [show L ^ 800 = (L ^ 400) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have h2 : 0 < √mb := Real.sqrt_pos.2 hmb
    rw [Real.sqrt_div hmb.le, h1]
    field_simp
  have hb : √(2 * (C * (4 + 6 * L)) * n ^ 3 * (√(mb / L ^ 800) / √mb)) *
      √(8 * C * n ^ 3 * (4 + 6 * lg)) ≤ 40 * C * n ^ 3 / L ^ 199 := by
    rw [hsq, ← Real.sqrt_mul (by positivity)]
    rw [show 40 * C * n ^ 3 / L ^ 199 = √((40 * C * n ^ 3 / L ^ 199) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have hc0 : 0 ≤ C * (4 + 6 * L) := by positivity
    calc 2 * (C * (4 + 6 * L)) * n ^ 3 * (1 / L ^ 400) * (8 * C * n ^ 3 * (4 + 6 * lg))
        = 2 * (C * (4 + 6 * L)) * (8 * C * n ^ 3 * (4 + 6 * lg)) * n ^ 3 / L ^ 400 := by
          field_simp
      _ ≤ 2 * (10 * C * L) * (80 * C * n ^ 3 * L) * n ^ 3 / L ^ 400 := by
          gcongr
      _ = (40 * C * n ^ 3 / L ^ 199) ^ 2 := by field_simp; ring
  -- the singletons
  have hcc : n / mb * (8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50)) ≤ 80 * C * n ^ 3 / L ^ 199 := by
    calc n / mb * (8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50))
        ≤ s * L ^ 300 * (80 * C * n ^ 3 * L / (s * F ^ 50)) := by
          gcongr
      _ = 80 * C * n ^ 3 * L ^ 301 / F ^ 50 := by field_simp
      _ ≤ 80 * C * n ^ 3 * L ^ 301 / L ^ 500 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hF50
      _ = 80 * C * n ^ 3 / L ^ 199 := by field_simp
  -- the nonunits
  have hd : (j : ℝ) * (2 * (C * (4 + 6 * L) * ((2 * (√md * n)) * (2 * (√md * n)))) +
      8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50)) ≤ b * (160 * C * n ^ 3 / L ^ 199) := by
    have e1 : (2 * (√md * n)) * (2 * (√md * n)) = 4 * md * n ^ 2 := by
      rw [show (2 * (√md * n)) * (2 * (√md * n)) = 4 * (√md * √md) * n ^ 2 by ring,
        Real.mul_self_sqrt hmd]
    have h1 : 2 * (C * (4 + 6 * L) * (4 * md * n ^ 2)) ≤ 80 * C * n ^ 3 / L ^ 199 := by
      calc 2 * (C * (4 + 6 * L) * (4 * md * n ^ 2))
          ≤ 2 * (10 * C * L * (4 * (n / L ^ 300) * n ^ 2)) := by gcongr
        _ = 80 * C * n ^ 3 / L ^ 299 := by field_simp; ring
        _ ≤ 80 * C * n ^ 3 / L ^ 199 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ hL1 (by norm_num))
    have h2 : 8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50) ≤ 80 * C * n ^ 3 / L ^ 199 := by
      calc 8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50) ≤ 80 * C * n ^ 3 * L / (1 * L ^ 500) :=
            div_le_div₀ (by positivity) hΓ (by positivity)
              (mul_le_mul hs hF50 (by positivity) (by positivity))
        _ = 80 * C * n ^ 3 / L ^ 499 := by field_simp
        _ ≤ 80 * C * n ^ 3 / L ^ 199 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ hL1 (by norm_num))
    have hj' : (j : ℝ) ≤ b := by exact_mod_cast hj
    rw [e1]
    calc (j : ℝ) * (2 * (C * (4 + 6 * L) * (4 * md * n ^ 2)) +
          8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50))
        ≤ b * (80 * C * n ^ 3 / L ^ 199 + 80 * C * n ^ 3 / L ^ 199) := by
          gcongr
      _ = b * (160 * C * n ^ 3 / L ^ 199) := by ring
  have hK := const_le_K₀ hC b
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  calc _ ≤ n ^ 3 / L ^ 199 + (40 * C * n ^ 3 / L ^ 199 + 80 * C * n ^ 3 / L ^ 199) +
        b * (160 * C * n ^ 3 / L ^ 199) := by
        have := add_le_add hb hcc
        linarith
    _ = (1 + 120 * C + 160 * b * C) * (n ^ 3 / L ^ 199) := by ring
    _ ≤ K₀ * (n ^ 3 / L ^ 199) := by gcongr; linarith
    _ ≤ K₀ * (n ^ 3 / L ^ 149) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hL1 (by norm_num))) hK₀0
    _ = K₀ * n ^ 2 / L ^ 49 * (n / L ^ 100) := by field_simp

/-- **The first part of the cost of a second-rule group**, numerically: for a group of `G > t`
points, `m_b = t/L^{200}`, `T₁ = nL^{−100}` and a factor `0 ≤ e ≤ 2^b` (the number of target
partitions), the Cauchy–Schwarz bound of `rule2_list_cost` is at most `κG/4`. -/
theorem rule2_sqrt_num {C K₀ L n G t e lg : ℝ} {b : ℕ} (hC : 0 ≤ C) (hL : 3 ≤ L) (hn : 0 ≤ n)
    (hK₀ : 240 * (C + 1) * 2 ^ b ≤ K₀) (ht : 0 < t) (hG : t < G) (he : 0 ≤ e) (he' : e ≤ 2 ^ b)
    (hlg : 0 ≤ lg) (hlg' : lg ≤ L) :
    √(2 * (C * (4 + 6 * L) * (G * √G * (e * (√G * (n / L ^ 100) + √(t / L ^ 200) * n))))) *
      √(8 * C * n ^ 3 * (4 + 6 * lg)) ≤ K₀ * n ^ 2 / L ^ 49 * G / 4 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hG0 : 0 < G := ht.trans hG
  have hc := c_le hC hL1
  have hΓ := Γ_le hC hL1 hn hlg'
  have hK₀0 : 0 ≤ K₀ := le_trans (by positivity) hK₀
  have hgg : √G * √G = G := Real.mul_self_sqrt hG0.le
  have hsq : √(t / L ^ 200) ≤ √G / L ^ 100 := by
    have h1 : √(L ^ 200) = L ^ 100 := by
      rw [show L ^ 200 = (L ^ 100) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [Real.sqrt_div ht.le, h1]
    gcongr
  have hin : √G * (n / L ^ 100) + √(t / L ^ 200) * n ≤ 2 * n * √G / L ^ 100 := by
    have : √(t / L ^ 200) * n ≤ √G / L ^ 100 * n := mul_le_mul_of_nonneg_right hsq hn
    have e1 : √G * (n / L ^ 100) + √G / L ^ 100 * n = 2 * n * √G / L ^ 100 := by ring
    linarith
  rw [← Real.sqrt_mul (by positivity)]
  rw [show K₀ * n ^ 2 / L ^ 49 * G / 4 = √((K₀ * n ^ 2 / L ^ 49 * G / 4) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  have hc0 : 0 ≤ C * (4 + 6 * L) := by positivity
  have hK := sq_K₀_ge hC hK₀ he he'
  calc 2 * (C * (4 + 6 * L) * (G * √G * (e * (√G * (n / L ^ 100) + √(t / L ^ 200) * n)))) *
        (8 * C * n ^ 3 * (4 + 6 * lg))
      ≤ 2 * (10 * C * L * (G * √G * (e * (2 * n * √G / L ^ 100)))) * (80 * C * n ^ 3 * L) := by
        gcongr
    _ = 3200 * C ^ 2 * e * (√G * √G) * G * n ^ 4 * L ^ 2 / L ^ 100 := by field_simp; ring
    _ = 3200 * C ^ 2 * e * G ^ 2 * n ^ 4 / L ^ 98 := by rw [hgg]; field_simp
    _ ≤ K₀ ^ 2 / 16 * G ^ 2 * n ^ 4 / L ^ 98 := by gcongr; linarith
    _ = (K₀ * n ^ 2 / L ^ 49 * G / 4) ^ 2 := by field_simp; ring

/-- **The matches of multiplicity one** (the first moment over the range), numerically: for a group
of `G ≥ √n` points, `Γ/K_* ≤ κG/4`. -/
theorem range_moment_num {C K₀ L F n s G lg : ℝ} {b : ℕ} (hC : 0 ≤ C) (hL : 3 ≤ L)
    (hF : L ^ 1000 ≤ F) (hs : 0 < s) (hsn : s * s = n) (hK₀ : 240 * (C + 1) * 2 ^ b ≤ K₀)
    (hG : s ≤ G) (hlg' : lg ≤ L) :
    8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50) ≤ K₀ * n ^ 2 / L ^ 49 * G / 4 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hn : 0 ≤ n := by rw [← hsn]; positivity
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hF50 := pow_fifty_ge hL1 hF
  have hΓ := Γ_le hC hL1 hn hlg'
  have hK₀0 : 0 ≤ K₀ := le_trans (by positivity) hK₀
  have h2b : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hkey : 80 * C * L / F ^ 50 ≤ K₀ / (4 * L ^ 49) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 3 * L ^ 50 ≤ L ^ 500 := by
      calc 3 * L ^ 50 ≤ L * L ^ 50 := by gcongr
        _ = L ^ 51 := by ring
        _ ≤ L ^ 500 := pow_le_pow_right₀ hL1 (by norm_num)
    have h2 : 240 * (C + 1) ≤ K₀ := le_trans (by nlinarith) hK₀
    have h3 : 0 ≤ L ^ 50 := by positivity
    calc 80 * C * L * (4 * L ^ 49) = 320 * C * L ^ 50 := by ring
      _ ≤ 240 * (C + 1) * (3 * L ^ 50) := by nlinarith
      _ ≤ K₀ * F ^ 50 := by
          apply mul_le_mul h2 (h1.trans hF50) (by positivity) hK₀0
  calc 8 * C * n ^ 3 * (4 + 6 * lg) / (s * F ^ 50) ≤ 80 * C * n ^ 3 * L / (s * F ^ 50) := by
        gcongr
    _ = n ^ 2 * s * (80 * C * L / F ^ 50) := by
        rw [← hsn]; field_simp
    _ ≤ n ^ 2 * s * (K₀ / (4 * L ^ 49)) := by gcongr
    _ = K₀ * n ^ 2 / L ^ 49 * s / 4 := by field_simp
    _ ≤ K₀ * n ^ 2 / L ^ 49 * G / 4 := by gcongr

/-- **The nonunits of test 3 in a second-rule group**, numerically: for a group of `G` points and
classes of one coordinate at the place of at most `m_M` points, with `m_M ≤ nL^{−5000150}` and
`m_M ≤ GL^{10000100}`, the bound of `rule2_double_cost` for the nonunits is at most `κG/4`. -/
theorem dbl_nonunit_num {C K₀ L n G mM : ℝ} {b : ℕ} (hC : 0 ≤ C) (hL : 3 ≤ L) (hn : 0 ≤ n)
    (hK₀ : 240 * (C + 1) * 2 ^ b ≤ K₀) (hG : 0 < G) (hmM : 0 ≤ mM)
    (hmM₁ : mM ≤ G * L ^ 10000100) (hmM₂ : mM ≤ n / L ^ 5000150) :
    √(2 * (C * (4 + 6 * L) * (G * √G * (2 * (√mM * n))))) *
      √(2 * (C * (4 + 6 * L) * ((2 * (√mM * n)) * (2 * (√mM * n))))) ≤
        K₀ * n ^ 2 / L ^ 49 * G / 4 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hc := c_le hC hL1
  have hK₀0 : 0 ≤ K₀ := le_trans (by positivity) hK₀
  have hgg : √G * √G = G := Real.mul_self_sqrt hG.le
  have hrr : √mM * √mM = mM := Real.mul_self_sqrt hmM
  have hr : √mM ≤ √G * L ^ 5000050 := by
    have h1 : √(L ^ 10000100) = L ^ 5000050 := by
      rw [show L ^ 10000100 = (L ^ 5000050) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [← h1, ← Real.sqrt_mul hG.le]
    exact Real.sqrt_le_sqrt hmM₁
  rw [← Real.sqrt_mul (by positivity)]
  rw [show K₀ * n ^ 2 / L ^ 49 * G / 4 = √((K₀ * n ^ 2 / L ^ 49 * G / 4) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  have hc0 : 0 ≤ C * (4 + 6 * L) := by positivity
  have hK := sq_K₀_ge hC hK₀ (by norm_num : (0 : ℝ) ≤ 1) (one_le_pow₀ (by norm_num))
  have e2 : (2 * (√mM * n)) * (2 * (√mM * n)) = 4 * mM * n ^ 2 := by
    rw [show (2 * (√mM * n)) * (2 * (√mM * n)) = 4 * (√mM * √mM) * n ^ 2 by ring, hrr]
  rw [e2]
  calc 2 * (C * (4 + 6 * L) * (G * √G * (2 * (√mM * n)))) *
        (2 * (C * (4 + 6 * L) * (4 * mM * n ^ 2)))
      ≤ 2 * (10 * C * L * (G * √G * (2 * (√G * L ^ 5000050 * n)))) *
          (2 * (10 * C * L * (4 * (n / L ^ 5000150) * n ^ 2))) := by
        gcongr
    _ = 3200 * C ^ 2 * (√G * √G) * G * n ^ 4 * L ^ 5000052 / L ^ 5000150 := by
        field_simp; ring
    _ = 3200 * C ^ 2 * G ^ 2 * n ^ 4 / L ^ 98 := by rw [hgg]; field_simp
    _ ≤ K₀ ^ 2 / 16 * G ^ 2 * n ^ 4 / L ^ 98 := by gcongr; linarith
    _ = (K₀ * n ^ 2 / L ^ 49 * G / 4) ^ 2 := by field_simp; ring

end ArithmeticRigidity.AssertionB
