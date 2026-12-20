/-
# Part IV, Lemma `nc:lem:R`, case (II): the pieces of the conclusion

Paper: `hexagon/part3.tex`, proof of Lemma `cm:lem:R`, "Case (II)", "The Ramanujan-type sum",
"Conclusion"; `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, item 7.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `small_error_log`: `C (log 𝓎)^m 𝓎^{1-κ} ≤ ε V_𝒬 vol 𝔅(Y)/covol 𝔞` for `𝓎 ≥ Y₀` (uses (L)
  `VLower`);
* `err_part`: the sum of `ℰ(y) 1_ℛ(y)` over `𝔞 ∩ 𝔅(Y) ∖ 0`, by inclusion and exclusion over the
  divisors of `𝔔`, from the sums of `ℰ` over `𝔡𝔞 ∩ 𝔅(Y) ∖ 0`;
* `theta_indR_sum`: `∑_y ϑ⁺(y) 1_ℛ(y) e(⟨φ,y⟩) = ∑_𝔠 ∑_{𝔡 ∣ 𝔔} a⁺_𝔠 μ(𝔡) (T_{𝔡𝔠}(φ) - 1)`;
* `main_part`: if `T_{𝔡𝔠}(φ) - 1` is within `B` of `1_{𝔡 ⊆ 𝔣} T/(N𝔡 N𝔠)`, then the double sum is
  within `#T · 2^{ω(𝔔)} · B` of `T · (∑_𝔠 a⁺_𝔠/N𝔠) · ∑_{𝔡 ∣ 𝔔, 𝔡 ⊆ 𝔣} μ(𝔡)/N𝔡`.
-/
import ArithmeticRigidity.PartIV.CaseIISplit
import ArithmeticRigidity.PartIV.CaseIIClassSums
import ArithmeticRigidity.PartIV.CaseIIArch

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace CaseII

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K : CField}

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-- `C (log 𝓎)^m 𝓎^{1-κ} ≤ ε V_𝒬 vol 𝔅(Y)/covol 𝔞` for `𝓎 ≥ Y₀`. -/
theorem small_error_log (hV : VLower K) {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (m : ℕ) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y → Y₀ ≤ xR K Y →
      ∀ (z : ℝ) (𝒬 : Finset (PrimeF K)), 2 ≤ z → z ≤ xR K Y → (∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) ≤ z) →
      C * Real.log (xR K Y) ^ m * xR K Y ^ (1 - kap K)
        ≤ ε * (sieveV K 𝒬 * (volBox K Y / covolA K 𝔞)) := by
  obtain ⟨c₀, hc₀, hVl⟩ := hV
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ, K.degree = A := ⟨_, rfl⟩
  rw [hAdef] at hVl
  have hA := Geo.covolA_pos K h𝔞
  have hV₁ := Geo.volBox_one_pos K
  set V₁ := volBox K (fun _ => 1) with hV₁def
  set C' : ℝ := C * 2 ^ A * covolA K 𝔞 / (ε * c₀ * V₁) with hC'
  have hC'0 : 0 < C' := by positivity
  obtain ⟨Y₀, hY₀, hpl⟩ := polylog_le (kap_pos K) (m + A) hC'0
  refine ⟨Y₀, hY₀, fun Y hY hx z 𝒬 hz hzx h𝒬 => ?_⟩
  have hx3 : (3 : ℝ) ≤ xR K Y := hY₀.trans hx
  have hv := hVl z 𝒬 hz h𝒬
  have hp := hpl _ hx
  rw [Geo.volBox_eq K Y, ← hV₁def]
  set x := xR K Y with hxdef
  have hx0 : 0 < x := by linarith
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hlogx : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2
  have hlog2z : 0 < Real.log (2 * z) := Real.log_pos (by linarith)
  have hlog2x : Real.log (2 * z) ≤ 2 * Real.log x := by
    have h1 : Real.log (2 * z) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    linarith
  have hlogA : Real.log (2 * z) ^ A ≤ 2 ^ A * Real.log x ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog2z.le hlog2x A
  have hv' : c₀ / (2 ^ A * Real.log x ^ A) ≤ sieveV K 𝒬 :=
    (div_le_div_of_nonneg_left hc₀.le (by positivity) hlogA).trans hv
  set P := x ^ (1 - kap K) with hP
  set Q := x ^ kap K with hQ
  have hP0 : 0 < P := Real.rpow_pos_of_pos hx0 _
  have hPQ : P * Q = x := by
    rw [hP, hQ, ← Real.rpow_add hx0]
    simp
  have hM0 : 0 ≤ V₁ * x / covolA K 𝔞 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv' hM0) hε.le)
  have e1 : ε * (c₀ / (2 ^ A * Real.log x ^ A) * (V₁ * x / covolA K 𝔞))
      = (ε * c₀ * V₁ * P / (2 ^ A * Real.log x ^ A * covolA K 𝔞)) * Q := by
    have : V₁ * x = V₁ * P * Q := by rw [← hPQ]; ring
    rw [this]
    field_simp
  have e2 : C * Real.log x ^ m * P
      = (ε * c₀ * V₁ * P / (2 ^ A * Real.log x ^ A * covolA K 𝔞)) * (C' * Real.log x ^ (m + A)) := by
    rw [hC', pow_add]
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- The sum of `ℰ(y) 1_ℛ(y)`, by inclusion and exclusion. -/
theorem err_part {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y)
    (PP : Finset (PrimeK K)) (aE : Ideal (𝓞 K.K) → ℝ) {A B : ℝ}
    (hE : ∀ S ∈ PP.powerset,
      |∑ y ∈ (nzPts_finite h𝔞 (idl_ne_bot S) hY).toFinset, theta K 𝔞 aE y
        - volBox K Y / ((Ideal.absNorm (LemR.idl S) : ℝ) * covolA K 𝔞) * A| ≤ B) :
    |∑ y ∈ (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset, theta K 𝔞 aE y * indR 𝔞 PP y
        - volBox K Y / covolA K 𝔞 * A * ∏ 𝔓 ∈ PP, (1 - 1 / wP 𝔓)| ≤ 2 ^ PP.card * B := by
  have hA := Geo.covolA_pos K h𝔞
  have e1 : ∑ y ∈ (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset, theta K 𝔞 aE y * indR 𝔞 PP y
      = ∑ S ∈ PP.powerset, (-1 : ℝ) ^ S.card
          * ∑ y ∈ (nzPts_finite h𝔞 (idl_ne_bot S) hY).toFinset, theta K 𝔞 aE y := by
    unfold indR
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hset : (nzPts_finite h𝔞 (idl_ne_bot S) hY).toFinset
        = (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset.filter
          (fun y => y ∈ ((LemR.idl S : Ideal (𝓞 K.K)) : FI) * 𝔞) := by
      ext y
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter, nzPts, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨?_, h2, h3⟩, h1⟩
        rw [FractionalIdeal.coeIdeal_top, one_mul]
        exact mem_of_mem_mul h1
      · rintro ⟨⟨-, h2, h3⟩, h1⟩
        exact ⟨h1, h2, h3⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have e2 : volBox K Y / covolA K 𝔞 * A * ∏ 𝔓 ∈ PP, (1 - 1 / wP 𝔓)
      = ∑ S ∈ PP.powerset, (-1 : ℝ) ^ S.card
          * (volBox K Y / ((Ideal.absNorm (LemR.idl S) : ℝ) * covolA K 𝔞) * A) := by
    rw [← sum_powerset_signed, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [absNorm_idl']
    have : (0 : ℝ) < ∏ 𝔓 ∈ S, wP 𝔓 :=
      Finset.prod_pos fun 𝔓 _ => by linarith [two_le_wP 𝔓]
    field_simp
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∑ S ∈ PP.powerset, B = 2 ^ PP.card * B := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring
  rw [← this]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hE S hS

/-- `∑_y ϑ⁺(y) 1_ℛ(y) e(⟨φ,y⟩) = ∑_𝔠 ∑_{𝔡 ∣ 𝔔} a⁺_𝔠 μ(𝔡) (T_{𝔡𝔠}(φ) - 1)`. -/
theorem theta_indR_sum {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y)
    {aP : Ideal (𝓞 K.K) → ℝ} {T : Finset (Ideal (𝓞 K.K))} (hT : ∀ 𝔠, aP 𝔠 ≠ 0 → 𝔠 ∈ T)
    (PP : Finset (PrimeK K))
    (hcop : ∀ 𝔠 ∈ T, ∀ S ∈ PP.powerset, 𝔠 ≠ ⊥ ∧ IsCoprime (LemR.idl S) 𝔠)
    (φ : mixedSpace K.K) :
    ∑ y ∈ (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset,
        ((theta K 𝔞 aP y * indR 𝔞 PP y : ℝ) : ℂ) * eC (pairing K φ (mixedEmbedding K.K y))
      = ∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset, ((aP 𝔠 * (-1 : ℝ) ^ S.card : ℝ) : ℂ)
          * (typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ - 1) := by
  set e : K.K → ℂ := fun y => eC (pairing K φ (mixedEmbedding K.K y)) with he
  have h1 : ∀ y, ((theta K 𝔞 aP y * indR 𝔞 PP y : ℝ) : ℂ) * e y
      = ∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset,
          if y ∈ (𝔠 : FI) * 𝔞 ∧ y ∈ ((LemR.idl S : Ideal (𝓞 K.K)) : FI) * 𝔞
            then ((aP 𝔠 * (-1 : ℝ) ^ S.card : ℝ) : ℂ) * e y else 0 := by
    intro y
    rw [theta_eq_sum 𝔞 hT]
    unfold indR
    rw [Finset.sum_mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun 𝔠 _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h1 : y ∈ (𝔠 : FI) * 𝔞 <;> by_cases h2 : y ∈ ((LemR.idl S : Ideal (𝓞 K.K)) : FI) * 𝔞 <;>
      simp [h1, h2]
  show ∑ y ∈ (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset,
      ((theta K 𝔞 aP y * indR 𝔞 PP y : ℝ) : ℂ) * e y = _
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun 𝔠 h𝔠 => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨h𝔠0, hc⟩ := hcop 𝔠 h𝔠 S hS
  have hne : LemR.idl S * 𝔠 ≠ ⊥ := mul_ne_zero (idl_ne_bot S) h𝔠0
  rw [typeISum_eq h𝔞 hne hY φ, ← Finset.sum_filter, ← Finset.mul_sum, add_sub_cancel_left]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter]
  rw [mem_mul_iff_of_isCoprime h𝔞 hc y]
  tauto

/-- The main term and the remainder of the double sum over `𝔠` and the divisors of `𝔔`. -/
theorem main_part (T : Finset (Ideal (𝓞 K.K))) (PP : Finset (PrimeK K)) (𝔣 : Ideal (𝓞 K.K))
    (aP : Ideal (𝓞 K.K) → ℝ) (ha : ∀ 𝔠, |aP 𝔠| ≤ 1)
    (τ : Ideal (𝓞 K.K) → Finset (PrimeK K) → ℂ) (T₁ : ℂ) {B : ℝ}
    (h : ∀ 𝔠 ∈ T, ∀ S ∈ PP.powerset,
      ‖τ 𝔠 S - 1 - (if LemR.idl S ≤ 𝔣
          then T₁ / (((Ideal.absNorm (LemR.idl S) : ℝ) : ℂ) * ((Ideal.absNorm 𝔠 : ℝ) : ℂ))
          else 0)‖ ≤ B) :
    ‖∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset, ((aP 𝔠 * (-1 : ℝ) ^ S.card : ℝ) : ℂ) * (τ 𝔠 S - 1)
        - T₁ * ((∑ 𝔠 ∈ T, aP 𝔠 / (Ideal.absNorm 𝔠 : ℝ) : ℝ) : ℂ)
          * ((∑ S ∈ PP.powerset.filter (fun S => LemR.idl S ≤ 𝔣),
              (-1 : ℝ) ^ S.card / (Ideal.absNorm (LemR.idl S) : ℝ) : ℝ) : ℂ)‖
      ≤ T.card * 2 ^ PP.card * B := by
  have e : T₁ * ((∑ 𝔠 ∈ T, aP 𝔠 / (Ideal.absNorm 𝔠 : ℝ) : ℝ) : ℂ)
        * ((∑ S ∈ PP.powerset.filter (fun S => LemR.idl S ≤ 𝔣),
            (-1 : ℝ) ^ S.card / (Ideal.absNorm (LemR.idl S) : ℝ) : ℝ) : ℂ)
      = ∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset, ((aP 𝔠 * (-1 : ℝ) ^ S.card : ℝ) : ℂ)
          * (if LemR.idl S ≤ 𝔣
            then T₁ / (((Ideal.absNorm (LemR.idl S) : ℝ) : ℂ) * ((Ideal.absNorm 𝔠 : ℝ) : ℂ))
            else 0) := by
    rw [Finset.sum_filter, Complex.ofReal_sum, Complex.ofReal_sum, mul_assoc,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔠 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · push_cast
      ring
    · simp
  rw [e, ← Finset.sum_sub_distrib]
  have hB : (T.card : ℝ) * 2 ^ PP.card * B = ∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset, B := by
    simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring
  rw [hB]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝔠 h𝔠 => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, mul_one]
  have h1 := h 𝔠 h𝔠 S hS
  have h2 := ha 𝔠
  have h3 := norm_nonneg (τ 𝔠 S - 1 - (if LemR.idl S ≤ 𝔣
          then T₁ / (((Ideal.absNorm (LemR.idl S) : ℝ) : ℂ) * ((Ideal.absNorm 𝔠 : ℝ) : ℂ))
          else 0))
  calc |aP 𝔠| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h2 h3
    _ ≤ B := by rw [one_mul]; exact h1

end

end CaseII
end PartIV
end ArithmeticRigidity
