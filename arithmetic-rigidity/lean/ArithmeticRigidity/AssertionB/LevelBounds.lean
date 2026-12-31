/-
Section 19.3 of Price's manuscript (Hexagon 2612.03581v1) in the application of Section 21.3:
the numerical conditions of one level, from simple bounds.

"There is some
                              `h = h₀ G^j`,   `0 ≤ j ≤ m + m²`                            (19.4)
at which both spans are unchanged on increasing to `Gh`, by adding their dimensions."

The proof of `exists_pair_multipliers` asks for the conditions `PairLevel` at every level
`h₀ ≤ h ≤ h₀ G^{m+m²}`: the bounds of Lemmas 19.1 and 20.1, of the product relation and of the
rank-one log sizes, and the coefficient bounds and the exceptional proportion of Section 21.1.
`pairLevel_of_bounds` derives them from a short list of inequalities between `Φ = e^φ`, `H`, `L`
and the widths, with `h₀ = Φ H`, `G = Φ⁵`, `h_k = H²` and `h_g = 3 Φ² h₀ G^{m+m²}`.

* `factorial_le_exp_sq`, `bLin_le_exp`, `bProd_le_exp`, `mfW_le_exp`, `elimBound_le_exp`,
  `zdBound_le_exp`: exponential bounds for the bounds of Sections 19 and 20.
* `pairLevel_of_bounds`: **the conditions of one level**.
-/
import ArithmeticRigidity.AssertionB.PairComparisons

open Finset Module

namespace ArithmeticRigidity.AssertionB

section Numeric

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

/-- `n! ≤ e^{n²}`. -/
theorem factorial_le_exp_sq (n : ℕ) : (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := h1
    _ ≤ Real.exp n ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_exp_self _) n
    _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem bLin_le_exp (d m : ℕ) (h : ℝ) :
    bLin d m h ≤ Real.exp ((d : ℝ) * (m : ℝ) ^ 2 + d * m * h) := by
  unfold bLin
  calc ((m.factorial : ℝ) * Real.exp h ^ m) ^ d ≤
        (Real.exp ((m : ℝ) ^ 2) * Real.exp h ^ m) ^ d := by
        gcongr
        exact factorial_le_exp_sq m
    _ = Real.exp ((d : ℝ) * (m : ℝ) ^ 2 + d * m * h) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1
        ring

theorem bProd_le_exp (d m : ℕ) (h : ℝ) :
    bProd d m h ≤ Real.exp ((d : ℝ) * (m : ℝ) ^ 4 + d * (m : ℝ) ^ 2 * h) := by
  unfold bProd
  calc (((m ^ 2).factorial : ℝ) * Real.exp h ^ (m ^ 2)) ^ d ≤
        (Real.exp ((m : ℝ) ^ 4) * Real.exp h ^ (m ^ 2)) ^ d := by
        gcongr
        calc (((m ^ 2).factorial : ℝ)) ≤ Real.exp (((m ^ 2 : ℕ) : ℝ) ^ 2) :=
              factorial_le_exp_sq _
          _ = Real.exp ((m : ℝ) ^ 4) := by push_cast; ring_nf
    _ = Real.exp ((d : ℝ) * (m : ℝ) ^ 4 + d * (m : ℝ) ^ 2 * h) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring

theorem one_le_bLin (d m : ℕ) {h : ℝ} (hh : 0 ≤ h) : 1 ≤ bLin d m h := by
  unfold bLin
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (Real.one_le_exp hh)))

theorem one_le_bProd (d m : ℕ) {h : ℝ} (hh : 0 ≤ h) : 1 ≤ bProd d m h := by
  unfold bProd
  have h1 : (1 : ℝ) ≤ (m ^ 2).factorial := by exact_mod_cast Nat.factorial_pos _
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (Real.one_le_exp hh)))

/-- A bound for the size `mfW` of the integer coefficients of the rational model. -/
theorem mfW_le_exp {d m : ℕ} {g x X : ℝ} (hd : 1 ≤ d) (hX0 : 0 ≤ X) (hX : X ≤ Real.exp x) :
    mfW d m (Real.exp g) X ≤
      Real.exp (4 * (d : ℝ) ^ 2 + (2 * d + 3) * g + 1 + 2 * m + 3 * x) := by
  unfold mfW weilBound discrBound
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e1 : (d : ℝ) ^ 2 ≤ Real.exp (2 * (d : ℝ) ^ 2) := by
    calc (d : ℝ) ^ 2 ≤ Real.exp d ^ 2 := pow_le_pow_left₀ (by positivity) (le_exp_self _) 2
      _ = Real.exp (2 * d) := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ Real.exp (2 * (d : ℝ) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  have e2 := factorial_le_exp_sq d
  have e3 : ((d : ℝ) * Real.exp g ^ 2) ^ d ≤ Real.exp ((d : ℝ) ^ 2 + 2 * d * g) := by
    calc ((d : ℝ) * Real.exp g ^ 2) ^ d ≤ (Real.exp d * Real.exp g ^ 2) ^ d := by
          gcongr
          exact le_exp_self _
      _ = _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
  have e4 : 2 * (m : ℝ) ^ 2 * X ^ 3 * Real.exp g ^ 2 ≤ Real.exp (1 + 2 * m + 3 * x + 2 * g) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm : (m : ℝ) ^ 2 ≤ Real.exp (2 * m) := by
      calc (m : ℝ) ^ 2 ≤ Real.exp m ^ 2 := pow_le_pow_left₀ (by positivity) (le_exp_self _) 2
        _ = Real.exp (2 * m) := by rw [← Real.exp_natCast_mul]; norm_num
    have hx3 : X ^ 3 ≤ Real.exp (3 * x) := by
      calc X ^ 3 ≤ Real.exp x ^ 3 := pow_le_pow_left₀ hX0 hX 3
        _ = Real.exp (3 * x) := by rw [← Real.exp_natCast_mul]; norm_num
    calc 2 * (m : ℝ) ^ 2 * X ^ 3 * Real.exp g ^ 2 ≤
          Real.exp 1 * Real.exp (2 * m) * Real.exp (3 * x) * Real.exp g ^ 2 := by
          gcongr
      _ = _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
  calc (d : ℝ) ^ 2 * ((d.factorial : ℝ) * ((d : ℝ) * Real.exp g ^ 2) ^ d) * Real.exp g *
        (2 * (m : ℝ) ^ 2 * X ^ 3 * Real.exp g ^ 2) ≤
        Real.exp (2 * (d : ℝ) ^ 2) * (Real.exp ((d : ℝ) ^ 2) *
          Real.exp ((d : ℝ) ^ 2 + 2 * d * g)) * Real.exp g *
          Real.exp (1 + 2 * m + 3 * x + 2 * g) := by
        gcongr
    _ = _ := by
        simp only [← Real.exp_add]
        congr 1
        ring

theorem elimBound_le_exp {C : ℝ} {N : ℕ} {B b E : ℝ} (hB : 1 ≤ B) (hBb : B ≤ Real.exp b)
    (hE : Real.exp (C * (N + 1)) ≤ E) :
    elimBound C N B ≤ Real.exp (E * (1 + b)) := by
  unfold elimBound
  apply Real.exp_le_exp.2
  have h1 : Real.log B ≤ b := by
    calc Real.log B ≤ Real.log (Real.exp b) := Real.log_le_log (by linarith) hBb
      _ = b := Real.log_exp b
  have h2 : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
  calc Real.exp (C * (N + 1)) * (1 + Real.log B) ≤ E * (1 + Real.log B) :=
        mul_le_mul_of_nonneg_right hE h2
    _ ≤ E * (1 + b) := mul_le_mul_of_nonneg_left (by linarith) ((Real.exp_pos _).le.trans hE)

theorem zdBound_le_exp {C : ℝ} {d m : ℕ} {B Φ : ℝ} (hd : 1 ≤ d) (hB : 0 ≤ B)
    (h1 : (m : ℝ) * (Real.log d + |C| * (2 * m + 1) ^ 2) ≤ Φ)
    (h2 : (d : ℝ) ^ |C| * Real.exp (|C| * (2 * m + 1) ^ 2) ≤ Φ) :
    zdBound C d m B ≤ Real.exp (Φ + Φ * (1 + Real.log (m ^ 2 * B + 2))) := by
  unfold zdBound
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlg : 0 ≤ 1 + Real.log ((m : ℝ) ^ 2 * B + 2) := by
    have : 1 ≤ (m : ℝ) ^ 2 * B + 2 := by
      have : 0 ≤ (m : ℝ) ^ 2 * B := by positivity
      linarith
    linarith [Real.log_nonneg this]
  have hsq : 0 ≤ ((2 : ℝ) * m + 1) ^ 2 := sq_nonneg _
  have e1 : ((d : ℝ) * Real.exp (C * (2 * m + 1) ^ 2)) ^ m ≤ Real.exp Φ := by
    have : (d : ℝ) * Real.exp (C * (2 * m + 1) ^ 2) =
        Real.exp (Real.log d + C * (2 * m + 1) ^ 2) := by
      rw [Real.exp_add, Real.exp_log hd0]
    rw [this, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    calc (m : ℝ) * (Real.log d + C * (2 * m + 1) ^ 2) ≤
          m * (Real.log d + |C| * (2 * m + 1) ^ 2) := by
          gcongr
          exact le_abs_self C
      _ ≤ Φ := h1
  have e2 : (d : ℝ) ^ C * Real.exp (C * (2 * m + 1) ^ 2) ≤ Φ := by
    refine le_trans ?_ h2
    gcongr
    all_goals exact le_abs_self C
  calc ((d : ℝ) * Real.exp (C * (2 * m + 1) ^ 2)) ^ m *
        Real.exp ((d : ℝ) ^ C * Real.exp (C * (2 * m + 1) ^ 2) *
          (1 + Real.log ((m : ℝ) ^ 2 * B + 2))) ≤
        Real.exp Φ * Real.exp (Φ * (1 + Real.log ((m : ℝ) ^ 2 * B + 2))) := by
        gcongr
    _ = _ := (Real.exp_add _ _).symm

set_option maxHeartbeats 1000000 in
/-- **The numeric conditions of one level (Section 19.3)**, from simple bounds. With
`Φ = e^φ`, the levels run from `h₀ = Φ H` to `h₀ G^{m + m²}` with `G = Φ⁵`; `h_k = H²`,
`h_g = 3 Φ² h₀ G^{m+m²}`, and the field of coefficients has a basis with conjugates at most
`e^{2 d_K H}`. The hypotheses bound the polynomial quantities by `Φ`, and compare `H`, the
double exponential `exp(exp(L^{τ/10}))` and the proportion `η` with the top level. -/
theorem pairLevel_of_bounds {Cz Cm L τ φ H dK S η : ℝ} {d m M₁ : ℕ}
    (hφ : 4 ≤ φ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hdK : 1 ≤ dK) (hM₁ : 1 ≤ M₁)
    (a1 : (d : ℝ) * (m : ℝ) ^ 4 ≤ Real.exp φ) (a2 : (d : ℝ) ^ 2 + dK ≤ Real.exp φ)
    (a3 : 6 * L + 3 ≤ Real.exp φ) (a4 : Cm * (m * d + 1) ≤ φ)
    (a5 : 2 * m * elimCount Cm (m * d) ≤ Real.exp φ)
    (a6 : (d : ℝ) ^ |Cz| * Real.exp (|Cz| * (2 * m + 1) ^ 2) ≤ Real.exp φ)
    (a7 : (m : ℝ) * (Real.log d + |Cz| * (2 * m + 1) ^ 2) ≤ Real.exp φ)
    (a8 : 2 + S ≤ Real.exp (3 * L))
    (b1 : 8 * Real.exp (φ * (3 + 5 * ((m : ℝ) + m ^ 2))) ≤ H)
    (b2 : 40 * Real.exp (φ * (4 + 5 * ((m : ℝ) + m ^ 2))) * H ≤ Real.exp (L ^ (τ / 10)))
    (b3 : Real.exp φ * (1 + 33 * Real.exp (φ * (3 + 5 * ((m : ℝ) + m ^ 2))) * H +
      Real.log (4 * M₁)) ^ 11 * √(2 * M₁) / (4 * M₁ + 1) ≤ η / 3)
    (b4 : 2 / Real.exp (L ^ τ) ≤ η / 3)
    (b5 : Real.exp φ * Real.exp (-(L ^ (τ / 8)) / 2) ≤ η / 3) (h : ℝ)
    (hh₀ : Real.exp φ * H ≤ h) (hh₁ : h ≤ Real.exp φ * H * Real.exp (5 * φ) ^ (m + m ^ 2)) :
    PairLevel Cz Cm L τ (H ^ 2)
      (3 * Real.exp (2 * φ) * (Real.exp φ * H * Real.exp (5 * φ) ^ (m + m ^ 2))) η d m d
      (Real.exp (2 * dK * H)) S M₁ h (Real.exp (5 * φ)) := by
  set Φ := Real.exp φ with hΦdef
  set hM := Real.exp φ * H * Real.exp (5 * φ) ^ (m + m ^ 2) with hMdef
  set Ξ := Real.exp (φ * (3 + 5 * ((m : ℝ) + m ^ 2))) with hΞdef
  have hΦ9 : 9 ≤ Φ := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ φ)
    have h16 : (16 : ℝ) ≤ φ ^ 2 := by nlinarith only [hφ]
    linarith
  have hΦ1 : 1 ≤ Φ := by linarith
  have hφΦ : φ ≤ Φ := le_exp_self φ
  have hG : Real.exp (5 * φ) = Φ ^ 5 := by rw [hΦdef, ← Real.exp_natCast_mul]; norm_num
  have hΞ : Φ ^ 2 * hM = Ξ * H := by
    have e : Φ ^ 2 * hM =
        Real.exp (((2 : ℕ) : ℝ) * φ + φ + ((m + m ^ 2 : ℕ) : ℝ) * (5 * φ)) * H := by
      rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, hMdef]
      ring
    rw [e, hΞdef, show ((2 : ℕ) : ℝ) * φ + φ + ((m + m ^ 2 : ℕ) : ℝ) * (5 * φ) =
      φ * (3 + 5 * ((m : ℝ) + m ^ 2)) by push_cast; ring]
  have hΞ' : Real.exp (φ * (4 + 5 * ((m : ℝ) + m ^ 2))) = Φ * Ξ := by
    rw [hΦdef, hΞdef, ← Real.exp_add, show φ + φ * (3 + 5 * ((m : ℝ) + m ^ 2)) =
      φ * (4 + 5 * ((m : ℝ) + m ^ 2)) by ring]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := le_self_pow₀ hm1 two_ne_zero
  have hm4 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
  have hdm4 : (m : ℝ) ^ 4 ≤ d * (m : ℝ) ^ 4 := le_mul_of_one_le_left (by positivity) hd1
  have hmΦ : (m : ℝ) ≤ Φ := by linarith
  have hm2Φ : (m : ℝ) ^ 2 ≤ Φ := by linarith
  have hdm : (d : ℝ) * m ≤ Φ := by
    have : (d : ℝ) * m ≤ d * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hdm2 : (d : ℝ) * (m : ℝ) ^ 2 ≤ Φ := by
    have : (d : ℝ) * (m : ℝ) ^ 2 ≤ d * (m : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hm4 (by linarith)
    linarith
  have hd2Φ : (d : ℝ) ^ 2 ≤ Φ := by linarith
  have hdΦ : (d : ℝ) ≤ Φ := (le_self_pow₀ hd1 two_ne_zero).trans hd2Φ
  have hdKΦ : dK ≤ Φ := by linarith [sq_nonneg (d : ℝ)]
  have hLΦ : 3 * L ≤ Φ := by linarith
  have hh1 : Φ ≤ h := (le_mul_of_one_le_right (by linarith) hH).trans hh₀
  have hHh : H ≤ h := (le_mul_of_one_le_left (by linarith) hΦ1).trans hh₀
  have hh0 : 1 ≤ h := by linarith
  have hhM : h ≤ hM := hh₁
  have hΦh : Φ ≤ Φ * h := le_mul_of_one_le_right (by linarith) hh0
  have hΦ2h : Φ * h ≤ Φ ^ 2 * h :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hΦ1 two_ne_zero) (by linarith)
  have hΦ3h : Φ ^ 2 * h ≤ Φ ^ 3 * h :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΦ1 (by norm_num)) (by linarith)
  have hΦΦ2h : Φ ^ 2 ≤ Φ ^ 2 * h := le_mul_of_one_le_right (by positivity) hh0
  have hS1 : 1 + S ≤ Real.exp Φ := by
    have : Real.exp (3 * L) ≤ Real.exp Φ := Real.exp_le_exp.2 hLΦ
    linarith
  have hS2 : 2 + S ≤ Real.exp Φ := (a8.trans (Real.exp_le_exp.2 hLΦ))
  -- the size `X` of the moving factors at level `h`
  have hbL : bLin d m h ≤ Real.exp (Φ + Φ * h) := by
    refine (bLin_le_exp d m h).trans (Real.exp_le_exp.2 ?_)
    have : (d : ℝ) * m * h ≤ Φ * h := mul_le_mul_of_nonneg_right hdm (by linarith)
    have : (d : ℝ) * (m : ℝ) ^ 2 ≤ Φ := hdm2
    linarith
  have hbP : bProd d m h ≤ Real.exp (Φ + Φ * h) := by
    refine (bProd_le_exp d m h).trans (Real.exp_le_exp.2 ?_)
    have : (d : ℝ) * (m : ℝ) ^ 2 * h ≤ Φ * h := mul_le_mul_of_nonneg_right hdm2 (by linarith)
    linarith
  have hbL1 : 1 ≤ bLin d m h := one_le_bLin d m (by linarith)
  have hbP1 : 1 ≤ bProd d m h := one_le_bProd d m (by linarith)
  set X := bLin d m h * bProd d m h * (1 + S) with hXdef
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ 1 + S := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbL1 hbP1) this
  have hXle : X ≤ Real.exp (5 * (Φ * h)) := by
    calc X ≤ Real.exp (Φ + Φ * h) * Real.exp (Φ + Φ * h) * Real.exp Φ := by
          rw [hXdef]
          gcongr
      _ = Real.exp (3 * Φ + 2 * (Φ * h)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (5 * (Φ * h)) := Real.exp_le_exp.2 (by linarith)
  -- the size of the integer coefficients of the rational model
  have hW1 : 1 ≤ mfW d m (Real.exp (2 * dK * H)) X := by
    unfold mfW
    refine one_le_weilBound hd (Real.one_le_exp (by positivity)) ?_
    have : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ hX1
    nlinarith
  have hWle : mfW d m (Real.exp (2 * dK * H)) X ≤ Real.exp (32 * (Φ ^ 2 * h)) := by
    refine (mfW_le_exp hd (by linarith) hXle).trans (Real.exp_le_exp.2 ?_)
    have e1 : (2 * (d : ℝ) + 3) * (2 * dK * H) ≤ 10 * (Φ ^ 2 * h) := by
      have h1 : 2 * (d : ℝ) + 3 ≤ 5 * d := by linarith
      have h2 : (d : ℝ) * dK ≤ Φ * Φ := mul_le_mul hdΦ hdKΦ (by linarith) (by linarith)
      have h3 : (d : ℝ) * dK * H ≤ Φ ^ 2 * h := by
        calc (d : ℝ) * dK * H ≤ Φ * Φ * h :=
              mul_le_mul h2 hHh (by linarith) (by nlinarith)
          _ = Φ ^ 2 * h := by ring
      calc (2 * (d : ℝ) + 3) * (2 * dK * H) ≤ 5 * d * (2 * dK * H) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 10 * ((d : ℝ) * dK * H) := by ring
        _ ≤ 10 * (Φ ^ 2 * h) := by linarith
    linarith
  -- the elimination bound
  have hE : Real.exp (Cm * (((m * d : ℕ) : ℝ) + 1)) ≤ Φ := by
    rw [hΦdef]
    apply Real.exp_le_exp.2
    push_cast
    exact a4
  have heB : elimBound Cm (m * d) (mfW d m (Real.exp (2 * dK * H)) X) ≤
      Real.exp (33 * (Φ ^ 3 * h)) := by
    refine (elimBound_le_exp hW1 hWle hE).trans (Real.exp_le_exp.2 ?_)
    have : Φ * (1 + 32 * (Φ ^ 2 * h)) = Φ + 32 * (Φ ^ 3 * h) := by ring
    linarith
  have heB1 : 1 ≤ elimBound Cm (m * d) (mfW d m (Real.exp (2 * dK * H)) X) := by
    unfold elimBound
    apply Real.one_le_exp
    exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.log_nonneg hW1])
  -- the bound of Lemma 19.1
  have hzd : zdBound Cz d m (bProd d m h) ≤ Real.exp (6 * (Φ ^ 2 * h)) := by
    refine (zdBound_le_exp hd (by linarith) a7 a6).trans (Real.exp_le_exp.2 ?_)
    have hlog : Real.log ((m : ℝ) ^ 2 * bProd d m h + 2) ≤ 2 * Φ + 1 + Φ * h := by
      have hpos : (0 : ℝ) < (m : ℝ) ^ 2 + 2 := by positivity
      have e1 : (m : ℝ) ^ 2 * bProd d m h + 2 ≤ ((m : ℝ) ^ 2 + 2) * bProd d m h := by nlinarith
      have e2 : Real.log ((m : ℝ) ^ 2 + 2) ≤ (m : ℝ) ^ 2 + 1 := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      have e3 : Real.log (bProd d m h) ≤ Φ + Φ * h := by
        calc Real.log (bProd d m h) ≤ Real.log (Real.exp (Φ + Φ * h)) :=
              Real.log_le_log (by linarith) hbP
          _ = Φ + Φ * h := Real.log_exp _
      calc Real.log ((m : ℝ) ^ 2 * bProd d m h + 2) ≤
            Real.log (((m : ℝ) ^ 2 + 2) * bProd d m h) :=
            Real.log_le_log (by positivity) e1
        _ = Real.log ((m : ℝ) ^ 2 + 2) + Real.log (bProd d m h) :=
            Real.log_mul hpos.ne' (by linarith)
        _ ≤ 2 * Φ + 1 + Φ * h := by linarith
    have : Φ * (1 + Real.log ((m : ℝ) ^ 2 * bProd d m h + 2)) ≤ Φ * (2 * Φ + 2 + Φ * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : Φ * (2 * Φ + 2 + Φ * h) = 2 * Φ ^ 2 + 2 * Φ + Φ ^ 2 * h := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- N1a
    refine hzd.trans (Real.exp_le_exp.2 ?_)
    rw [hG]
    have h6 : 6 ≤ Φ ^ 3 := by linarith [le_self_pow₀ hΦ1 (by norm_num : 3 ≠ 0)]
    calc 6 * (Φ ^ 2 * h) ≤ Φ ^ 3 * (Φ ^ 2 * h) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = h * Φ ^ 5 := by ring
  · -- N1b
    refine hzd.trans (Real.exp_le_exp.2 ?_)
    have e1 : Φ ^ 2 * h ≤ Ξ * H := by
      rw [← hΞ]
      exact mul_le_mul_of_nonneg_left hhM (by positivity)
    have e3 : 8 * Ξ * H ≤ H * H := mul_le_mul_of_nonneg_right b1 (by linarith)
    have e2 : 0 ≤ Ξ * H := by positivity
    nlinarith only [e1, e2, e3]
  · -- N2
    rw [hG]
    calc 2 * X * elimBound Cm (m * d) (mfW d m (Real.exp (2 * dK * H)) X) ^ 2 ≤
          Real.exp 1 * Real.exp (5 * (Φ * h)) * Real.exp (33 * (Φ ^ 3 * h)) ^ 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          gcongr
      _ = Real.exp (1 + 5 * (Φ * h) + 66 * (Φ ^ 3 * h)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp (h * Φ ^ 5) := by
          apply Real.exp_le_exp.2
          have h72 : 72 ≤ Φ ^ 2 := by nlinarith only [hΦ9]
          have : 72 * (Φ ^ 3 * h) ≤ h * Φ ^ 5 := by
            calc 72 * (Φ ^ 3 * h) ≤ Φ ^ 2 * (Φ ^ 3 * h) :=
                  mul_le_mul_of_nonneg_right h72 (by positivity)
              _ = h * Φ ^ 5 := by ring
          linarith
  · -- N3
    calc 2 * (1 + S) ^ 2 ≤ Real.exp 1 * Real.exp (3 * L) ^ 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have : 1 + S ≤ Real.exp (3 * L) := by linarith
          gcongr
      _ = Real.exp (1 + 6 * L) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp h := Real.exp_le_exp.2 (by linarith)
  · -- N4
    have hlog : Real.log (bLin d m h * (2 + S)) ≤ 3 * (Φ * h) := by
      calc Real.log (bLin d m h * (2 + S)) ≤ Real.log (Real.exp (Φ + Φ * h) * Real.exp Φ) :=
            Real.log_le_log (by nlinarith) (by gcongr)
        _ = Φ + Φ * h + Φ := by rw [← Real.exp_add, Real.log_exp]
        _ ≤ 3 * (Φ * h) := by linarith
    have hlog0 : 0 ≤ Real.log (bLin d m h * (2 + S)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hbL1 (by linarith))
    calc (d : ℝ) * Real.log (bLin d m h * (2 + S)) ≤ Φ * (3 * (Φ * h)) :=
          mul_le_mul hdΦ hlog hlog0 (by linarith)
      _ = 3 * (Φ ^ 2 * h) := by ring
      _ ≤ 3 * (Φ ^ 2 * hM) := by
          have : Φ ^ 2 * h ≤ Φ ^ 2 * hM := mul_le_mul_of_nonneg_left hhM (by positivity)
          linarith
      _ = 3 * Real.exp (2 * φ) * hM := by
          rw [hΦdef, ← Real.exp_natCast_mul]
          push_cast
          ring
  · -- N5a
    have htop : 37 * (Φ ^ 3 * h) ≤ Real.exp (L ^ (τ / 10)) := by
      have e1 : Φ ^ 3 * h ≤ Φ * (Ξ * H) := by
        rw [← hΞ]
        have : Φ ^ 3 * h ≤ Φ ^ 3 * hM := mul_le_mul_of_nonneg_left hhM (by positivity)
        linarith
      have e2 : 40 * (Φ * Ξ) * H ≤ Real.exp (L ^ (τ / 10)) := by rw [← hΞ']; exact b2
      have e3 : 0 ≤ Φ * (Ξ * H) := by positivity
      have e4 : 40 * (Φ * Ξ) * H = 40 * (Φ * (Ξ * H)) := by ring
      linarith
    calc (m : ℝ) * elimBound Cm (m * d) (mfW d m (Real.exp (2 * dK * H)) X) *
          bProd d m h * (1 + S) ≤
          Real.exp Φ * Real.exp (33 * (Φ ^ 3 * h)) * Real.exp (Φ + Φ * h) * Real.exp Φ := by
          have : (m : ℝ) ≤ Real.exp Φ := hmΦ.trans (le_exp_self Φ)
          gcongr
      _ = Real.exp (Φ + 33 * (Φ ^ 3 * h) + (Φ + Φ * h) + Φ) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (Real.exp (L ^ (τ / 10))) := by
          apply Real.exp_le_exp.2
          linarith
  · -- N5b
    have htop : 37 * (Φ ^ 3 * h) ≤ Real.exp (L ^ (τ / 10)) := by
      have e1 : Φ ^ 3 * h ≤ Φ * (Ξ * H) := by
        rw [← hΞ]
        have : Φ ^ 3 * h ≤ Φ ^ 3 * hM := mul_le_mul_of_nonneg_left hhM (by positivity)
        linarith
      have e2 : 40 * (Φ * Ξ) * H ≤ Real.exp (L ^ (τ / 10)) := by rw [← hΞ']; exact b2
      have e3 : 0 ≤ Φ * (Ξ * H) := by positivity
      have e4 : 40 * (Φ * Ξ) * H = 40 * (Φ * (Ξ * H)) := by ring
      linarith
    calc bProd d m h * (1 + S) ≤ Real.exp (Φ + Φ * h) * Real.exp Φ := by gcongr
      _ = Real.exp (Φ + Φ * h + Φ) := by rw [← Real.exp_add]
      _ ≤ Real.exp (Real.exp (L ^ (τ / 10))) := by
          apply Real.exp_le_exp.2
          linarith
  · -- N6
    have hmc : (m : ℝ) * elimCount Cm (m * d) ≤ Φ := by
      have : 0 ≤ (m : ℝ) * elimCount Cm (m * d) := by unfold elimCount; positivity
      linarith
    have hlogW : Real.log (mfW d m (Real.exp (2 * dK * H)) X) ≤ 33 * Ξ * H := by
      calc Real.log (mfW d m (Real.exp (2 * dK * H)) X) ≤
            Real.log (Real.exp (32 * (Φ ^ 2 * h))) := Real.log_le_log (by linarith) hWle
        _ = 32 * (Φ ^ 2 * h) := Real.log_exp _
        _ ≤ 32 * (Ξ * H) := by
            rw [← hΞ]
            have : Φ ^ 2 * h ≤ Φ ^ 2 * hM := mul_le_mul_of_nonneg_left hhM (by positivity)
            linarith
        _ ≤ 33 * Ξ * H := by
            have : 0 ≤ Ξ * H := by positivity
            linarith
    have hM1 : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
    have hmp : (m : ℝ) * mpBound Cm (m * d) (mfW d m (Real.exp (2 * dK * H)) X) (2 * M₁) /
        (4 * M₁ + 1) ≤ η / 3 := by
      refine le_trans ?_ b3
      unfold mpBound
      have hb0 : 0 ≤ 1 + Real.log (mfW d m (Real.exp (2 * dK * H)) X) +
          Real.log (2 * (2 * (M₁ : ℝ))) := by
        have := Real.log_nonneg hW1
        have : 0 ≤ Real.log (2 * (2 * (M₁ : ℝ))) := Real.log_nonneg (by linarith)
        linarith
      have e4 : (2 : ℝ) * (2 * M₁) = 4 * M₁ := by ring
      rw [e4] at hb0 ⊢
      have hden : (0 : ℝ) < 4 * M₁ + 1 := by positivity
      rw [div_le_div_iff_of_pos_right hden]
      have hmc' : (m : ℝ) * Real.exp (Cm * (((m * d : ℕ) : ℝ) + 1) ^ 2) ≤ Φ := hmc
      calc (m : ℝ) * (Real.exp (Cm * (((m * d : ℕ) : ℝ) + 1) ^ 2) *
            (1 + Real.log (mfW d m (Real.exp (2 * dK * H)) X) + Real.log (4 * M₁)) ^ 11 *
            √(2 * M₁)) =
            (m : ℝ) * Real.exp (Cm * (((m * d : ℕ) : ℝ) + 1) ^ 2) *
            (1 + Real.log (mfW d m (Real.exp (2 * dK * H)) X) + Real.log (4 * M₁)) ^ 11 *
            √(2 * M₁) := by ring
        _ ≤ Φ * (1 + 33 * Ξ * H + Real.log (4 * M₁)) ^ 11 * √(2 * M₁) := by
            gcongr
    have h3 : 2 * (m : ℝ) * elimCount Cm (m * d) * Real.exp (-(L ^ (τ / 8)) / 2) ≤ η / 3 := by
      refine le_trans ?_ b5
      exact mul_le_mul_of_nonneg_right a5 (Real.exp_pos _).le
    linarith

end Numeric

end ArithmeticRigidity.AssertionB
