/-
# Part IV, Lemma `nc:lem:X` (exceptional norms)

## Results

* `LemX.lemmaX_of : 0 ≤ C_Λ → 0 ≤ C_G → ReducedRep K C_Λ → FibreFinite K 𝔞 →
    FibreMajorant K 𝔞 C_G → SplitMertens K → PrimeZetaTwo K → LemmaX K 𝔞 C_Λ`.
* `LemX.lemmaX K 𝔞 : SplitMertens K → LemmaX K 𝔞 (2 * Geo.logConst K.K)`
  (with `Sieve.reducedRep`, `Geo.fibreFinite`, `LemG.fibreMajorant`, `Sieve.primeZetaTwo`).
* `LemX.countingBound : SplitMertens K → LemmaR K 𝔞 → CountingBound K 𝔞` and
  `LemX.theoremE : LemmaR K 𝔞 → WindowsExist K → SplitMertens K → TheoremE K 𝔞`:
  `Sieve.countingBound` and `Sieve.theoremE` without the hypotheses `FibreMajorant`, `LemmaX`.

`LemmaX` takes the conclusion `LemmaRAt` of Lemma R as a hypothesis in its statement; only
`nc:eq:R1` is used, with `𝔢 = (1)` and with `𝔢 ∈ {𝔓², 𝔓τ𝔓, τ𝔓²}`.

## Proof (that of Lemma `cm:lem:X`, as the paper says)

`C₂ = C_G · (vol 𝔅₁ C₅ / covol 𝔞) · C₀ · (4 e^{C'} + 24 [F:ℚ])`, where `C₀` is the constant of
`avgFactor_le` and `C'` bounds `∑_𝔭 N𝔭⁻²`. With `z = x^{γ₁}`, `𝒮` the split primes of norm
`≤ z` (so `𝒲 ⊆ 𝒮`), and `R'` the radii of Lemma `nc:lem:count`:
1. `count_le_sum_E` and Lemma G: the count is at most `C_G ∑_{0 ≠ y ∈ 𝔞 ∩ 𝔅(R')} 1_ℰ(N y) 2^{-𝗉_𝒮(y)}`.
2. `pointwise` (from `trichotomy`): `1_ℰ(N y) 2^{-𝗉_𝒮(y)}` is at most the sum of
   `e^{ϰ/4} 2^{-𝗉_𝒮(y)} 2^{-𝗉_𝒲(y)}`, `e^{-2ϰ} 2^{-𝗉_{𝒮∖𝒲}(y)}` and
   `∑_{𝔭 ∈ 𝒲} ∑_𝔢 1_{𝔢𝔞}(y) 2^{-𝗉_{𝒮∖{𝔭}}(y)}`. (The paper has `2^{ϰ/4}` and `2^{-4ϰ}`; the weaker
   constants `e^{ϰ/4} ≥ 2^{𝗉}` for `𝗉 < ϰ/4`, `e^{-2ϰ} ≥ 2^{-𝗉}` for `𝗉 > 4ϰ` suffice.)
3. `sieve_avg` for the three sums, the products `prod_case_*`, `avgFactor_le` (Mertens) and
   `sum_inv_sq_tail`.

## ISSUES

1. (Paper, Lemma `nc:lem:X`.) Nothing wrong was found. The conditions `x ≥ P₂^{1/γ₁}` and
   `x ≥ exp(P₂²)` are used as `z = x^{γ₁} ≥ P₂ ≥ 5` (so that `𝒲 ⊆ 𝒮` and Mertens applies for
   `z ≥ 3`), `x ≥ 1`, and `N𝔢 = N𝔭² ≤ P₂² ≤ log x ≤ log x(R')`; `C₅ ≥ 1` gives `x(R') ≥ Y₀` and
   `z ≤ x(R')^{2γ₁}`. The constant `C₂` does not depend on `ε₁`.
2. (Lean.) `Sieve.Window` does not require `primes ≠ ∅` or `P1 ≤ P2`. For an empty window
   every norm is good (`good_of_empty`) and the set of exceptional norms is empty; this case is
   treated separately, because then `P2` is not bounded below.
3. In case (i) the paper uses `∑_𝒲 N𝔭⁻² ≤ g`; here the constant of `PrimeZetaTwo` is used.
   In case (iii), `∑_{𝔭 ∈ 𝒲} N𝔭⁻² ≤ 2[F:ℚ]/P₁` is `sum_inv_sq_tail` (`LemXTail.lean`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.LemXProducts
import ArithmeticRigidity.PartIV.LemXTail
import ArithmeticRigidity.PartIV.SieveMain

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemX

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- For an empty window every norm is good. -/
theorem good_of_empty (W : Window K) (hW : W.primes = ∅) {ν : K.F} (hν : ν ∈ normSetA K 𝔞) :
    Good K 𝔞 W ν := by
  have hm : W.mass = 0 := by unfold Window.mass; rw [hW, Finset.sum_empty]
  refine ⟨∅, W.mem_G.2 ⟨Finset.empty_subset _, ?_, ?_⟩, ν, hν, ?_, ?_⟩
  · rw [hm]; simp
  · rw [hm]; simp
  · intro y _ hy0 _
    rw [hW]; exact sieveInd_empty K 𝔞 hy0
  · unfold Window.m; rw [Finset.prod_empty, one_mul]

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  by_contra h
  rw [not_le] at h
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  nlinarith

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

/-- The three majorants of the proof of Lemma `nc:lem:X`, pointwise: for `y ∈ 𝔞 ∖ {0}` with
`N(y)₁ ∉ 𝒢_𝒲`, and `𝒮 ⊇ 𝒲`,
`2^{-𝗉_𝒮(y)} ≤ e^{ϰ/4} 2^{-𝗉_𝒮(y)} 2^{-𝗉_𝒲(y)} + e^{-2ϰ} 2^{-𝗉_{𝒮∖𝒲}(y)}
  + ∑_{𝔭 ∈ 𝒲} ∑_{𝔢} 1_{𝔢𝔞}(y) 2^{-𝗉_{𝒮∖{𝔭}}(y)}`. -/
theorem pointwise (W : Window K) {𝒮 : Finset (PrimeF K)} (hsub : W.primes ⊆ 𝒮) {y : K.K}
    (hy : y ∈ 𝔞) (hy0 : y ≠ 0) (hng : ¬ Good K 𝔞 W (relNorm K y)) :
    (1 / 2 : ℝ) ^ (𝒮.filter fun 𝔭 => Hits K 𝔞 y 𝔭).card
      ≤ Real.exp (W.mass / 4) * (∏ 𝔭 ∈ 𝒮.filter (fun 𝔭 => Hits K 𝔞 y 𝔭),
            (1 - (if 𝔭 ∈ W.primes then (3 / 4 : ℝ) else 1 / 2)))
        + Real.exp (-(2 * W.mass)) * (∏ _𝔭 ∈ (𝒮 \ W.primes).filter (fun 𝔭 => Hits K 𝔞 y 𝔭),
            (1 - (1 / 2 : ℝ)))
        + ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, (if ∃ w ∈ 𝔞, y = ((a : 𝓞 K.K) : K.K) * w then
            ∏ _𝔮 ∈ (𝒮.erase 𝔭).filter (fun 𝔮 => Hits K 𝔞 y 𝔮), (1 - (1 / 2 : ℝ)) else 0) := by
  set HW := W.primes.filter fun 𝔭 => Hits K 𝔞 y 𝔭 with hHW
  set HO := (𝒮 \ W.primes).filter fun 𝔭 => Hits K 𝔞 y 𝔭 with hHO
  have hH : (𝒮.filter fun 𝔭 => Hits K 𝔞 y 𝔭) = HW ∪ HO := by
    rw [hHW, hHO, ← Finset.filter_union, Finset.union_sdiff_of_subset hsub]
  have hdisj : Disjoint HW HO := by
    rw [Finset.disjoint_left]
    intro 𝔭 h1 h2
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
  have hprod1 : ∏ 𝔭 ∈ HW ∪ HO, (1 - (if 𝔭 ∈ W.primes then (3 / 4 : ℝ) else 1 / 2))
      = (1 / 4 : ℝ) ^ HW.card * (1 / 2 : ℝ) ^ HO.card := by
    rw [Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_congr rfl (fun 𝔭 h𝔭 => by
        rw [if_pos (Finset.mem_filter.1 h𝔭).1] :
          ∀ 𝔭 ∈ HW, (1 - (if 𝔭 ∈ W.primes then (3 / 4 : ℝ) else 1 / 2)) = 1 - 3 / 4),
        Finset.prod_const]
      norm_num
    · rw [Finset.prod_congr rfl (fun 𝔭 h𝔭 => by
        rw [if_neg (Finset.mem_sdiff.1 (Finset.mem_filter.1 h𝔭).1).2] :
          ∀ 𝔭 ∈ HO, (1 - (if 𝔭 ∈ W.primes then (3 / 4 : ℝ) else 1 / 2)) = 1 - 1 / 2),
        Finset.prod_const]
      norm_num
  have hprod2 : ∏ _𝔭 ∈ HO, (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ HO.card := by
    rw [Finset.prod_const]; norm_num
  have hpow : (1 / 2 : ℝ) ^ (HW ∪ HO).card = (1 / 2 : ℝ) ^ HW.card * (1 / 2 : ℝ) ^ HO.card := by
    rw [Finset.card_union_of_disjoint hdisj, pow_add]
  have ht3 : ∀ 𝔭 ∈ W.primes, ∀ a ∈ sqSet W 𝔭,
      (0 : ℝ) ≤ (if ∃ w ∈ 𝔞, y = ((a : 𝓞 K.K) : K.K) * w then
        ∏ _𝔮 ∈ (𝒮.erase 𝔭).filter (fun 𝔮 => Hits K 𝔞 y 𝔮), (1 - (1 / 2 : ℝ)) else 0) := by
    intro 𝔭 _ a _
    split_ifs
    · exact Finset.prod_nonneg fun _ _ => by norm_num
    · exact le_rfl
  have ht3' : (0 : ℝ) ≤ ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭,
      (if ∃ w ∈ 𝔞, y = ((a : 𝓞 K.K) : K.K) * w then
        ∏ _𝔮 ∈ (𝒮.erase 𝔭).filter (fun 𝔮 => Hits K 𝔞 y 𝔮), (1 - (1 / 2 : ℝ)) else 0) :=
    Finset.sum_nonneg fun 𝔭 h𝔭 => Finset.sum_nonneg fun a ha => ht3 𝔭 h𝔭 a ha
  rw [hH, hprod1, hprod2, hpow]
  have hO0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ HO.card := by positivity
  have hE1 : 0 ≤ Real.exp (W.mass / 4) * ((1 / 4 : ℝ) ^ HW.card * (1 / 2 : ℝ) ^ HO.card) := by
    positivity
  have hE2 : 0 ≤ Real.exp (-(2 * W.mass)) * (1 / 2 : ℝ) ^ HO.card := by positivity
  rcases trichotomy W hy hy0 hng with h | h | ⟨𝔭, h𝔭, a, ha, hw⟩
  · -- (i)
    have e2 : (2 : ℝ) ^ HW.card ≤ Real.exp (W.mass / 4) := by
      calc (2 : ℝ) ^ HW.card ≤ Real.exp 1 ^ HW.card :=
            pow_le_pow_left₀ (by norm_num) two_le_exp_one _
        _ = Real.exp (HW.card : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (W.mass / 4) := Real.exp_le_exp.2 h.le
    have e3 : (1 / 2 : ℝ) ^ HW.card ≤ Real.exp (W.mass / 4) * (1 / 4 : ℝ) ^ HW.card := by
      have h4 : (1 / 4 : ℝ) ^ HW.card = (1 / 2 : ℝ) ^ HW.card * (1 / 2 : ℝ) ^ HW.card := by
        rw [← mul_pow]; norm_num
      have h5 : (1 / 2 : ℝ) ^ HW.card * (2 : ℝ) ^ HW.card = 1 := by
        rw [← mul_pow]; norm_num
      have h6 : (0 : ℝ) < (1 / 2 : ℝ) ^ HW.card := by positivity
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_left e2 (mul_nonneg h6.le h6.le)]
    have := mul_le_mul_of_nonneg_right e3 hO0
    nlinarith
  · -- (ii)
    have e2 : Real.exp (2 * W.mass) ≤ (2 : ℝ) ^ HW.card := by
      calc Real.exp (2 * W.mass) ≤ Real.exp ((HW.card : ℝ) * (1 / 2)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1 / 2) ^ HW.card := by rw [Real.exp_nat_mul]
        _ ≤ (2 : ℝ) ^ HW.card := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _
    have e3 : (1 / 2 : ℝ) ^ HW.card ≤ Real.exp (-(2 * W.mass)) := by
      rw [Real.exp_neg, one_div, inv_pow]
      exact inv_anti₀ (Real.exp_pos _) e2
    have := mul_le_mul_of_nonneg_right e3 hO0
    nlinarith
  · -- (iii)
    have hterm : (1 / 2 : ℝ) ^ HW.card * (1 / 2 : ℝ) ^ HO.card
        ≤ (if ∃ w ∈ 𝔞, y = ((a : 𝓞 K.K) : K.K) * w then
          ∏ _𝔮 ∈ (𝒮.erase 𝔭).filter (fun 𝔮 => Hits K 𝔞 y 𝔮), (1 - (1 / 2 : ℝ)) else 0) := by
      rw [if_pos hw, Finset.prod_const, ← hpow, ← hH]
      have hc : ((𝒮.erase 𝔭).filter fun 𝔮 => Hits K 𝔞 y 𝔮).card
          ≤ (𝒮.filter fun 𝔮 => Hits K 𝔞 y 𝔮).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [this]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    have h1 := Finset.single_le_sum (fun a ha => ht3 𝔭 h𝔭 a ha) ha
    have h2 := Finset.single_le_sum (f := fun 𝔭 => ∑ a ∈ sqSet W 𝔭,
      (if ∃ w ∈ 𝔞, y = ((a : 𝓞 K.K) : K.K) * w then
        ∏ _𝔮 ∈ (𝒮.erase 𝔭).filter (fun 𝔮 => Hits K 𝔞 y 𝔮), (1 - (1 / 2 : ℝ)) else 0))
      (fun 𝔭 h𝔭 => Finset.sum_nonneg fun a ha => ht3 𝔭 h𝔭 a ha) h𝔭
    linarith

set_option maxHeartbeats 1600000 in
/-- **Lemma `nc:lem:X`** (exceptional norms), from reduced representatives, Lemma G and
Mertens' theorem for split primes. -/
theorem lemmaX_of {CΛ CG : ℝ} (hCΛ : 0 ≤ CΛ) (hCG : 0 ≤ CG) (hRed : ReducedRep K CΛ)
    (hfin : FibreFinite K 𝔞) (hMaj : FibreMajorant K 𝔞 CG) (hM : SplitMertens K)
    (hZ : PrimeZetaTwo K) : LemmaX K 𝔞 CΛ := by
  obtain ⟨C₀, hC₀, hAvg⟩ := avgFactor_le K hM hZ
  obtain ⟨C', hC'⟩ := hZ
  set c₁ : ℝ := 9 * Real.exp (2 * CΛ) with hc₁
  set c : ℝ := c₁ * Real.exp (2 * CΛ) with hc
  have hexp1 : 1 ≤ Real.exp (2 * CΛ) := Real.one_le_exp (by positivity)
  have hc1 : 1 ≤ c := by rw [hc, hc₁]; nlinarith
  have hc0 : 0 < c := by linarith
  set C5 : ℝ := Real.sqrt (c ^ Fintype.card (K.K →+* ℂ)) with hC5
  have hC51 : 1 ≤ C5 := Real.one_le_sqrt.2 (one_le_pow₀ hc1)
  have hC5pos : 0 < C5 := by linarith
  set V₁ : ℝ := Real.pi ^ nrComplexPlaces K.K * (2 : ℝ) ^ nrRealPlaces K.K with hV₁
  have hV₁0 : 0 ≤ V₁ := by positivity
  have hcov : 0 ≤ covolA K 𝔞 := covolA_nonneg
  set d : ℝ := (Module.finrank ℚ K.F : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set A : ℝ := V₁ * C5 / covolA K 𝔞 with hA
  have hA0 : 0 ≤ A := div_nonneg (by positivity) hcov
  refine ⟨CG * A * C₀ * (4 * Real.exp C' + 24 * d), by positivity, ?_⟩
  intro ε₁ Q₁ 𝒦₁ γ₁ Y₀ hε0 hε1 hγ0 hγ1 H W R hR hxY₀ hxP hxE
  set x := xR K R with hxdef
  have hx0 : 0 < x := Finset.prod_pos fun σ _ => hR.1 σ
  rcases W.primes.eq_empty_or_nonempty with hWe | ⟨𝔭₁, h𝔭₁⟩
  · -- the empty window: no exceptional norms
    have hset : {ν | ν ∈ normsOfType K 𝔞 R (typeBox K (9 * Real.exp (2 * CΛ))) ∧
        ¬ Good K 𝔞 W ν} = ∅ := by
      ext ν
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hν => good_of_empty W hWe hν.1
    rw [hset, Set.ncard_empty, Nat.cast_zero]
    have h1 : 0 ≤ sa x := by
      unfold sa; exact div_nonneg hx0.le (Real.sqrt_nonneg _)
    have h2 : 0 < Real.exp (-(W.mass / 4)) + 1 / W.P1 := by
      have := W.hP1
      have : 0 < 1 / W.P1 := by positivity
      have := Real.exp_pos (-(W.mass / 4))
      linarith
    have h3 : 0 ≤ CG * A * C₀ * (4 * Real.exp C' + 24 * d) / Real.sqrt γ₁ := by positivity
    positivity
  -- the window is not empty
  have hP1 := W.hP1
  have hP2 : 5 ≤ W.P2 := le_trans hP1 (le_trans (W.le_norm 𝔭₁ h𝔭₁) (W.norm_le 𝔭₁ h𝔭₁))
  have hlogx : W.P2 ^ 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxE
    rwa [Real.log_exp] at this
  have hlogx0 : 0 < Real.log x := by nlinarith
  have hx1 : 1 ≤ x := by
    by_contra h
    rw [not_le] at h
    have := Real.log_neg hx0 h
    linarith
  -- the radii `R'`
  set R' := geoRadii K c R with hR'def
  have hR' : IsRadii K.K R' := isRadii_geoRadii hc0 hR
  have hxR' : xR K R' = C5 * x := xR_geoRadii hc0 hR
  have hxle : x ≤ C5 * x := le_mul_of_one_le_left hx0.le hC51
  -- `z = x^{γ₁}`
  set z : ℝ := x ^ γ₁ with hz
  have hlogz : Real.log z = γ₁ * Real.log x := Real.log_rpow hx0 γ₁
  have hzP : W.P2 ≤ z := by
    have hP20 : 0 ≤ W.P2 := by linarith
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hP20 _) hxP hγ0.le
    rwa [← Real.rpow_mul hP20, one_div, inv_mul_cancel₀ hγ0.ne', Real.rpow_one] at h1
  have hz3 : 3 ≤ z := by linarith
  have hz2 : 2 ≤ z := by linarith
  have hzle : z ≤ xR K R' ^ (2 * γ₁) := by
    rw [hxR', hz]
    calc x ^ γ₁ ≤ (C5 * x) ^ γ₁ := Real.rpow_le_rpow hx0.le hxle hγ0.le
      _ ≤ (C5 * x) ^ (2 * γ₁) :=
          Real.rpow_le_rpow_of_exponent_le (le_trans hx1 hxle) (by linarith)
  have hY0 : Y₀ ≤ xR K R' := by rw [hxR']; linarith
  have hlogR' : Real.log x ≤ Real.log (xR K R') := by
    rw [hxR']; exact Real.log_le_log hx0 hxle
  set 𝒮 := splitUpTo K z with h𝒮def
  have h𝒮 : ∀ 𝔭 ∈ 𝒮, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z := fun 𝔭 h => mem_splitUpTo.1 h
  have hsub : W.primes ⊆ 𝒮 := fun 𝔭 h =>
    mem_splitUpTo.2 ⟨W.split 𝔭 h, le_trans (W.norm_le 𝔭 h) hzP⟩
  have hq1 : ∀ 𝔭 ∈ W.primes, (1 : ℝ) ≤ qv K 𝔭 := fun 𝔭 h => W.one_le_qv h
  set ϰ := W.mass with hϰ
  have hϰ0 : 0 ≤ ϰ := by
    rw [hϰ]; unfold Window.mass
    exact Finset.sum_nonneg fun 𝔭 _ => by positivity
  set SgW : ℝ := ∑ 𝔭 ∈ W.primes, 1 / (qv K 𝔭 : ℝ) ^ 2 with hSgW
  have hSgW1 : SgW ≤ C' := hC' W.primes
  have hSgW2 : SgW ≤ 2 * d / W.P1 :=
    sum_inv_sq_tail K W.primes (by linarith) fun 𝔭 h => W.le_norm 𝔭 h
  set L : ℝ := C₀ / Real.sqrt (Real.log z) with hL
  have hL0 : 0 ≤ L := div_nonneg hC₀.le (Real.sqrt_nonneg _)
  have hAvg𝒮 : avgFactor K 𝒮 ≤ L := hAvg z hz3
  set Bx : ℝ := volBox K R' / covolA K 𝔞 with hBx
  have hBxA : Bx = A * x := by
    rw [hBx, hA]; unfold volBox; rw [hxR', hV₁]; ring
  have hBx0 : 0 ≤ Bx := by rw [hBxA]; positivity
  have h1ε : 1 + ε₁ ≤ 2 := by linarith
  have h1ε0 : 0 ≤ 1 + ε₁ := by linarith
  set D := boxPts K 𝔞 R' with hD
  set D₀ := D.filter (fun y => y ≠ 0) with hD₀
  -- the three functions
  set θW : PrimeF K → ℝ := fun 𝔭 => if 𝔭 ∈ W.primes then (3 / 4 : ℝ) else 1 / 2 with hθW
  set f1 : K.K → ℝ := fun y => ∏ 𝔭 ∈ 𝒮.filter (fun 𝔭 => Hits K 𝔞 y 𝔭), (1 - θW 𝔭) with hf1
  set f2 : K.K → ℝ := fun y => ∏ _𝔭 ∈ (𝒮 \ W.primes).filter (fun 𝔭 => Hits K 𝔞 y 𝔭),
    (1 - (1 / 2 : ℝ)) with hf2
  set f3 : PrimeF K → 𝓞 K.K → K.K → ℝ := fun 𝔭 a y =>
    if ∃ w ∈ 𝔞, y = ((a : 𝓞 K.K) : K.K) * w then
      ∏ _𝔮 ∈ (𝒮.erase 𝔭).filter (fun 𝔮 => Hits K 𝔞 y 𝔮), (1 - (1 / 2 : ℝ)) else 0 with hf3
  have hf1nn : ∀ y, 0 ≤ f1 y := fun y => Finset.prod_nonneg fun 𝔭 _ => by
    simp only [hθW]; split_ifs <;> norm_num
  have hf2nn : ∀ y, 0 ≤ f2 y := fun y => Finset.prod_nonneg fun _ _ => by norm_num
  have hf3nn : ∀ 𝔭 a y, 0 ≤ f3 𝔭 a y := fun 𝔭 a y => by
    simp only [hf3]; split_ifs
    · exact Finset.prod_nonneg fun _ _ => by norm_num
    · exact le_rfl
  -- Step 1: counting by reduced representatives, Lemma G, the three cases
  have hstep1 := count_le_sum_E (c₁ := c₁) hRed hfin hR (fun ν => ¬ Good K 𝔞 W ν)
  rw [← hc, ← hR'def, ← hD, ← hD₀] at hstep1
  have hstep2 : ∀ F : Finset K.K, (∀ y ∈ F, y ∈ D₀ ∧ ¬ Good K 𝔞 W (relNorm K y)) →
      ∑ y ∈ F, 1 / (rStar K 𝔞 (relNorm K y) : ℝ)
      ≤ ∑ y ∈ D₀, CG * (Real.exp (ϰ / 4) * f1 y + Real.exp (-(2 * ϰ)) * f2 y
          + ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, f3 𝔭 a y) := by
    have hnn : ∀ y, 0 ≤ CG * (Real.exp (ϰ / 4) * f1 y + Real.exp (-(2 * ϰ)) * f2 y
          + ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, f3 𝔭 a y) := by
      intro y
      have h1 := hf1nn y
      have h2 := hf2nn y
      have h3 : 0 ≤ ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, f3 𝔭 a y :=
        Finset.sum_nonneg fun 𝔭 _ => Finset.sum_nonneg fun a _ => hf3nn 𝔭 a y
      positivity
    intro F hF
    refine le_trans (Finset.sum_le_sum fun y hy => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (hF y hy).1) fun y _ _ => hnn y)
    obtain ⟨hyD₀, hyng⟩ := hF y hy
    obtain ⟨hyD, hy0⟩ := Finset.mem_filter.1 hyD₀
    have hy𝔞 : y ∈ 𝔞 := (mem_boxPts.1 hyD).1
    have h1 := hMaj 𝒮 (fun 𝔭 h => (h𝒮 𝔭 h).1) y hy𝔞 hy0
    have h2 := pointwise W hsub hy𝔞 hy0 hyng
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCG)
  have hsplit : ∑ y ∈ D₀, CG * (Real.exp (ϰ / 4) * f1 y + Real.exp (-(2 * ϰ)) * f2 y
          + ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, f3 𝔭 a y)
      = CG * (Real.exp (ϰ / 4) * ∑ y ∈ D₀, f1 y + Real.exp (-(2 * ϰ)) * ∑ y ∈ D₀, f2 y
          + ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, ∑ y ∈ D₀, f3 𝔭 a y) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun 𝔭 _ => Finset.sum_comm
  -- Step 2: the three sieve bounds
  have htop : ∀ (𝒮' : Finset (PrimeF K)) (θ : PrimeF K → ℝ),
      (∀ 𝔭 ∈ 𝒮', IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) → (∀ 𝔭 ∈ 𝒮', 0 ≤ θ 𝔭 ∧ θ 𝔭 ≤ 1) →
      ∑ y ∈ D₀, ∏ 𝔭 ∈ 𝒮'.filter (fun 𝔭 => Hits K 𝔞 y 𝔭), (1 - θ 𝔭)
        ≤ (1 + ε₁) * (∏ 𝔭 ∈ 𝒮', (1 - θ 𝔭 + θ 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2)) * Bx := by
    intro 𝒮' θ h𝒮' hθ
    have h := sieve_avg H hR' hY0 hz2 hzle h𝒮' hθ (𝔢 := ⊤) (by simp)
      (by rw [Ideal.absNorm_top, Nat.cast_one]; nlinarith)
      (fun 𝔓 _ hle => 𝔓.isPrime.ne_top (top_le_iff.1 hle))
    rw [FractionalIdeal.coeIdeal_top, one_mul, Ideal.absNorm_top, Nat.cast_one, one_mul] at h
    exact h
  have hSg1 : ∑ y ∈ D₀, f1 y ≤ 2 * (L * Real.exp (-(ϰ / 2) + C')) * Bx := by
    have h := htop 𝒮 θW h𝒮 (fun 𝔭 _ => by simp only [hθW]; split_ifs <;> norm_num)
    have hp := prod_case_one hsub hq1
    have hp' : ∏ 𝔭 ∈ 𝒮, (1 - θW 𝔭 + θW 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2)
        ≤ L * Real.exp (-(ϰ / 2) + C') := by
      refine hp.trans ?_
      refine mul_le_mul hAvg𝒮 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hL0
      have : ϰ = ∑ 𝔭 ∈ W.primes, 1 / (qv K 𝔭 : ℝ) := rfl
      rw [← this]; linarith
    have hU0 : 0 ≤ L * Real.exp (-(ϰ / 2) + C') := mul_nonneg hL0 (Real.exp_pos _).le
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hBx0
    calc (1 + ε₁) * _ ≤ (1 + ε₁) * (L * Real.exp (-(ϰ / 2) + C')) :=
          mul_le_mul_of_nonneg_left hp' h1ε0
      _ ≤ 2 * (L * Real.exp (-(ϰ / 2) + C')) := mul_le_mul_of_nonneg_right h1ε hU0
  have hSg2 : ∑ y ∈ D₀, f2 y ≤ 2 * (L * Real.exp (ϰ + C')) * Bx := by
    have h := htop (𝒮 \ W.primes) (fun _ => 1 / 2)
      (fun 𝔭 h𝔭 => h𝒮 𝔭 (Finset.mem_sdiff.1 h𝔭).1) (fun 𝔭 _ => by norm_num)
    rw [avgFactor_eq] at h
    have hp := prod_case_two hsub hq1
    have hp' : avgFactor K (𝒮 \ W.primes) ≤ L * Real.exp (ϰ + C') := by
      refine hp.trans ?_
      refine mul_le_mul hAvg𝒮 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hL0
      have : ϰ = ∑ 𝔭 ∈ W.primes, 1 / (qv K 𝔭 : ℝ) := rfl
      rw [← this]; linarith
    have hU0 : 0 ≤ L * Real.exp (ϰ + C') := mul_nonneg hL0 (Real.exp_pos _).le
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hBx0
    calc (1 + ε₁) * _ ≤ (1 + ε₁) * (L * Real.exp (ϰ + C')) :=
          mul_le_mul_of_nonneg_left hp' h1ε0
      _ ≤ 2 * (L * Real.exp (ϰ + C')) := mul_le_mul_of_nonneg_right h1ε hU0
  have hSg3a : ∀ 𝔭 ∈ W.primes, ∀ a ∈ sqSet W 𝔭,
      ∑ y ∈ D₀, f3 𝔭 a y ≤ 4 * L * Bx * (1 / (qv K 𝔭 : ℝ) ^ 2) := by
    intro 𝔭 h𝔭 a ha
    obtain ⟨hne, hnorm, hcop⟩ := sqSet_props W h𝔭 ha
    have hq𝔭 : (qv K 𝔭 : ℝ) ≤ W.P2 := W.norm_le 𝔭 h𝔭
    have hq0 : (0 : ℝ) < qv K 𝔭 := W.qv_pos h𝔭
    have hNle : (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ Real.log (xR K R') := by
      rw [hnorm]; push_cast
      have : (qv K 𝔭 : ℝ) ^ 2 ≤ W.P2 ^ 2 := pow_le_pow_left₀ hq0.le hq𝔭 2
      linarith
    have h := sieve_avg H hR' hY0 hz2 hzle (𝒮 := 𝒮.erase 𝔭) (θ := fun _ => 1 / 2)
      (fun 𝔮 h𝔮 => h𝒮 𝔮 (Finset.mem_of_mem_erase h𝔮)) (fun 𝔮 _ => by norm_num) hne hNle
      (fun 𝔓 ⟨𝔮, h𝔮, ho⟩ => hcop 𝔓 𝔮 (Finset.ne_of_mem_erase h𝔮) ho)
    rw [avgFactor_eq, hnorm] at h
    have hle1 : ∑ y ∈ D₀, f3 𝔭 a y
        ≤ ∑ y ∈ (boxPts K (((Ideal.span {a} : Ideal (𝓞 K.K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) R').filter (fun y => y ≠ 0),
          ∏ _𝔮 ∈ (𝒮.erase 𝔭).filter (fun 𝔮 => Hits K 𝔞 y 𝔮), (1 - (1 / 2 : ℝ)) := by
      simp only [hf3]
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun y _ _ => Finset.prod_nonneg fun _ _ => by norm_num
      intro y hy
      obtain ⟨hyD₀, hyw⟩ := Finset.mem_filter.1 hy
      obtain ⟨hyD, hy0⟩ := Finset.mem_filter.1 hyD₀
      exact Finset.mem_filter.2 ⟨mem_boxPts.2 ⟨mem_span_mul.2 hyw, (mem_boxPts.1 hyD).2⟩, hy0⟩
    refine hle1.trans (h.trans ?_)
    have hp := prod_case_three (hsub h𝔭) (hq1 𝔭 h𝔭)
    have hp' : avgFactor K (𝒮.erase 𝔭) ≤ 2 * L := by linarith
    have hvol : volBox K R' / (((qv K 𝔭 ^ 2 : ℕ) : ℝ) * covolA K 𝔞)
        = Bx * (1 / (qv K 𝔭 : ℝ) ^ 2) := by
      rw [hBx, div_mul_eq_div_div_swap]; push_cast; ring
    rw [hvol]
    have hB' : 0 ≤ Bx * (1 / (qv K 𝔭 : ℝ) ^ 2) := by positivity
    calc (1 + ε₁) * avgFactor K (𝒮.erase 𝔭) * (Bx * (1 / (qv K 𝔭 : ℝ) ^ 2))
        ≤ 2 * (2 * L) * (Bx * (1 / (qv K 𝔭 : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ hB'
          exact mul_le_mul h1ε hp' (avgFactor_nonneg K _) (by norm_num)
      _ = _ := by ring
  have hSg3 : ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, ∑ y ∈ D₀, f3 𝔭 a y
      ≤ 24 * d * (1 / W.P1) * (L * Bx) := by
    calc ∑ 𝔭 ∈ W.primes, ∑ a ∈ sqSet W 𝔭, ∑ y ∈ D₀, f3 𝔭 a y
        ≤ ∑ 𝔭 ∈ W.primes, 3 * (4 * L * Bx * (1 / (qv K 𝔭 : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
          refine (Finset.sum_le_sum fun a ha => hSg3a 𝔭 h𝔭 a ha).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_sqSet_le W 𝔭
      _ = 12 * (L * Bx) * SgW := by
          rw [hSgW, Finset.mul_sum]
          exact Finset.sum_congr rfl fun 𝔭 _ => by ring
      _ ≤ 12 * (L * Bx) * (2 * d / W.P1) :=
          mul_le_mul_of_nonneg_left hSgW2 (by positivity)
      _ = _ := by ring
  -- Step 3: the conclusion
  have hLB : L * Bx = A * C₀ / Real.sqrt γ₁ * sa x := by
    have hsqrt : Real.sqrt (Real.log z) = Real.sqrt γ₁ * Real.sqrt (Real.log x) := by
      rw [hlogz, Real.sqrt_mul hγ0.le]
    rw [hL, hBxA, hsqrt]
    unfold sa
    have h1 : Real.sqrt γ₁ ≠ 0 := (Real.sqrt_pos.2 hγ0).ne'
    have h2 : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.2 hlogx0).ne'
    field_simp
  have hLB0 : 0 ≤ L * Bx := mul_nonneg hL0 hBx0
  have hE'0 : 0 < Real.exp C' := Real.exp_pos _
  have heκ : 0 < Real.exp (-(ϰ / 4)) := Real.exp_pos _
  have hip : 0 < 1 / W.P1 := by positivity
  have hT1 : Real.exp (ϰ / 4) * ∑ y ∈ D₀, f1 y
      ≤ 2 * Real.exp C' * Real.exp (-(ϰ / 4)) * (L * Bx) := by
    have h := mul_le_mul_of_nonneg_left hSg1 (Real.exp_pos (ϰ / 4)).le
    have e : Real.exp (ϰ / 4) * Real.exp (-(ϰ / 2) + C')
        = Real.exp C' * Real.exp (-(ϰ / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (ϰ / 4) * ∑ y ∈ D₀, f1 y
        ≤ Real.exp (ϰ / 4) * (2 * (L * Real.exp (-(ϰ / 2) + C')) * Bx) := h
      _ = 2 * (Real.exp (ϰ / 4) * Real.exp (-(ϰ / 2) + C')) * (L * Bx) := by ring
      _ = _ := by rw [e]; ring
  have hT2 : Real.exp (-(2 * ϰ)) * ∑ y ∈ D₀, f2 y
      ≤ 2 * Real.exp C' * Real.exp (-(ϰ / 4)) * (L * Bx) := by
    have h := mul_le_mul_of_nonneg_left hSg2 (Real.exp_pos (-(2 * ϰ))).le
    have e : Real.exp (-(2 * ϰ)) * Real.exp (ϰ + C') = Real.exp C' * Real.exp (-ϰ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-ϰ) ≤ Real.exp (-(ϰ / 4)) := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-(2 * ϰ)) * ∑ y ∈ D₀, f2 y
        ≤ Real.exp (-(2 * ϰ)) * (2 * (L * Real.exp (ϰ + C')) * Bx) := h
      _ = 2 * (Real.exp (-(2 * ϰ)) * Real.exp (ϰ + C')) * (L * Bx) := by ring
      _ = 2 * Real.exp C' * Real.exp (-ϰ) * (L * Bx) := by rw [e]; ring
      _ ≤ 2 * Real.exp C' * Real.exp (-(ϰ / 4)) * (L * Bx) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) hLB0
  have hfinal : CG * A * C₀ * (4 * Real.exp C' + 24 * d) / Real.sqrt γ₁
        * (Real.exp (-(ϰ / 4)) + 1 / W.P1) * sa x
      = CG * ((4 * Real.exp C' + 24 * d) * (Real.exp (-(ϰ / 4)) + 1 / W.P1) * (L * Bx)) := by
    rw [hLB]; ring
  rw [hfinal]
  refine hstep1.trans ((hstep2 _ fun y hy => by
    simp only [Finset.mem_filter] at hy; exact hy).trans ?_)
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ hCG
  have hcross : 0 ≤ (4 * Real.exp C' * (1 / W.P1) + 24 * d * Real.exp (-(ϰ / 4))) * (L * Bx) := by
    positivity
  have hexpand : (4 * Real.exp C' + 24 * d) * (Real.exp (-(ϰ / 4)) + 1 / W.P1) * (L * Bx)
      = 2 * Real.exp C' * Real.exp (-(ϰ / 4)) * (L * Bx)
        + 2 * Real.exp C' * Real.exp (-(ϰ / 4)) * (L * Bx)
        + 24 * d * (1 / W.P1) * (L * Bx)
        + (4 * Real.exp C' * (1 / W.P1) + 24 * d * Real.exp (-(ϰ / 4))) * (L * Bx) := by ring
  rw [hexpand]
  linarith [hT1, hT2, hSg3, hcross]

variable (K 𝔞)

/-- **Lemma `nc:lem:X`** with `C_Λ = 2 · Geo.logConst K`, from Mertens' theorem for the split
primes. -/
theorem lemmaX (hM : SplitMertens K) : LemmaX K 𝔞 (2 * Geo.logConst K.K) :=
  lemmaX_of (mul_nonneg (by norm_num) (Geo.logConst_nonneg K.K)) (by positivity)
    (reducedRep K) (Geo.fibreFinite K 𝔞) (LemG.fibreMajorant K 𝔞) hM (primeZetaTwo K)


/-- **`nc:eq:C4`** from Lemma R and Mertens' theorem for the split primes. -/
theorem countingBound (hM : SplitMertens K) (hLR : LemmaR K 𝔞) : CountingBound K 𝔞 :=
  Sieve.countingBound (by positivity) (LemG.fibreMajorant K 𝔞) hM hLR

/-- **Theorem `nc:thm:E`** from Lemma R and the two literature statements on split primes. -/
theorem theoremE (hLR : LemmaR K 𝔞) (hWE : WindowsExist K) (hM : SplitMertens K) :
    TheoremE K 𝔞 :=
  Sieve.theoremE (by positivity) hLR (LemG.fibreMajorant K 𝔞) hWE (lemmaX K 𝔞 hM) hM

end

end LemX
end PartIV
end ArithmeticRigidity
