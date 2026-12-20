/-
# Part IV, Lemma `nc:lem:X`: averaging over random sets of split primes with weights

The random sets of the proof of Lemma `cm:lem:X` (primes of the window with probability `3/4`,
the others with probability `1/2`, and so on) are finite weighted averages here: the set
`𝒬 ⊆ 𝒮` has weight `wt θ 𝒮 𝒬 = ∏_{𝔭 ∈ 𝒬} θ_𝔭 ∏_{𝔭 ∈ 𝒮 ∖ 𝒬} (1 - θ_𝔭)`.

* `avg_sieveInd_wt`: `E ρ_𝐐(y) = ∏_{𝔭 ∈ 𝒮, 𝔭 ∣ 𝔪_{N(y)}} (1 - θ_𝔭)` for `y ≠ 0`.
* `avg_sieveV_wt`: `E V_𝐐 = ∏_{𝔭 ∈ 𝒮} (1 - θ_𝔭 + θ_𝔭 (1 - 1/N𝔭)²)`.
* `sieve_avg`: `nc:eq:R1` (from `LemmaRAt`, for an ideal `𝔢` prime to `𝒮`) averaged over `𝐐`:
  `∑_{0 ≠ y ∈ 𝔢𝔞 ∩ 𝔅(Y)} ∏_{𝔭 ∈ 𝒮, 𝔭 ∣ 𝔪_{N(y)}} (1 - θ_𝔭) ≤ (1 + ε₁) E V_𝐐 vol 𝔅(Y) / (N𝔢 covol 𝔞)`.
* `factor_bounds`: for `q ≥ 1`, with `f(q) = 1 - 1/q + 1/(2q²)`: `f ≥ 1/2`,
  `f ≥ exp(-1/q - 1/q²)`, and `1 - 3/(2q) + 3/(4q²) ≤ f(q) exp(-1/(2q) + 1/q²)`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveWindow

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemX

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## Random sets with inclusion probabilities `θ` -/

/-- The probability of the set `𝒬 ⊆ 𝒮` when each `𝔭 ∈ 𝒮` is taken independently with
probability `θ 𝔭`. -/
def wt (θ : PrimeF K → ℝ) (𝒮 𝒬 : Finset (PrimeF K)) : ℝ :=
  (∏ 𝔭 ∈ 𝒬, θ 𝔭) * ∏ 𝔭 ∈ 𝒮 \ 𝒬, (1 - θ 𝔭)

variable {K}

theorem wt_nonneg {θ : PrimeF K → ℝ} {𝒮 𝒬 : Finset (PrimeF K)} (h𝒬 : 𝒬 ⊆ 𝒮)
    (hθ : ∀ 𝔭 ∈ 𝒮, 0 ≤ θ 𝔭 ∧ θ 𝔭 ≤ 1) : 0 ≤ wt K θ 𝒮 𝒬 :=
  mul_nonneg (Finset.prod_nonneg fun 𝔭 h => (hθ 𝔭 (h𝒬 h)).1)
    (Finset.prod_nonneg fun 𝔭 h => by
      have := (hθ 𝔭 (Finset.mem_sdiff.1 h).1).2; linarith)

variable (K)

/-- **`E ρ_𝐐(y) = ∏_{𝔭 ∈ 𝒮, 𝔭 ∣ 𝔪_{N(y)}} (1 - θ_𝔭)`**. -/
theorem avg_sieveInd_wt (θ : PrimeF K → ℝ) (𝒮 : Finset (PrimeF K)) {y : K.K} (hy : y ≠ 0) :
    ∑ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * sieveInd K 𝔞 𝒬 y
      = ∏ 𝔭 ∈ 𝒮.filter (fun 𝔭 => Hits K 𝔞 y 𝔭), (1 - θ 𝔭) := by
  have hind : ∀ 𝒬 : Finset (PrimeF K), sieveInd K 𝔞 𝒬 y
      = ∏ 𝔭 ∈ 𝒬, (if Hits K 𝔞 y 𝔭 then (0 : ℝ) else 1) := by
    intro 𝒬
    rw [sieveInd_eq]
    by_cases h : ∀ 𝔭 ∈ 𝒬, ¬ Hits K 𝔞 y 𝔭
    · rw [if_pos ⟨hy, h⟩, Finset.prod_eq_one]
      intro 𝔭 h𝔭
      rw [if_neg (h 𝔭 h𝔭)]
    · rw [if_neg (fun hh => h hh.2)]
      push Not at h
      obtain ⟨𝔭, h𝔭, hh⟩ := h
      have h0 : (if Hits K 𝔞 y 𝔭 then (0 : ℝ) else 1) = 0 := if_pos hh
      rw [Finset.prod_eq_zero h𝔭 h0]
  have h1 : ∀ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * sieveInd K 𝔞 𝒬 y
      = (∏ 𝔭 ∈ 𝒬, θ 𝔭 * (if Hits K 𝔞 y 𝔭 then (0 : ℝ) else 1)) * ∏ 𝔭 ∈ 𝒮 \ 𝒬, (1 - θ 𝔭) := by
    intro 𝒬 _
    rw [hind, Finset.prod_mul_distrib]
    unfold wt
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.prod_add, Finset.prod_filter]
  refine Finset.prod_congr rfl fun 𝔭 _ => ?_
  split_ifs <;> ring

/-- **`E V_𝐐 = ∏_{𝔭 ∈ 𝒮} (1 - θ_𝔭 + θ_𝔭 (1 - 1/N𝔭)²)`**. -/
theorem avg_sieveV_wt (θ : PrimeF K → ℝ) (𝒮 : Finset (PrimeF K)) :
    ∑ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * sieveV K 𝒬
      = ∏ 𝔭 ∈ 𝒮, (1 - θ 𝔭 + θ 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2) := by
  have h1 : ∀ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * sieveV K 𝒬
      = (∏ 𝔭 ∈ 𝒬, θ 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2) * ∏ 𝔭 ∈ 𝒮 \ 𝒬, (1 - θ 𝔭) := by
    intro 𝒬 _
    rw [Finset.prod_mul_distrib]
    unfold wt sieveV
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.prod_add]
  exact Finset.prod_congr rfl fun 𝔭 _ => by ring

variable {K 𝔞}

/-- The sum of `nc:eq:R1` is the sum over `𝔢𝔞 ∩ 𝔅(Y)`. -/
theorem finsum_ideal_eq (𝔢 : Ideal (𝓞 K.K)) (𝒬 : Finset (PrimeF K)) (Y : (K.K →+* ℂ) → ℝ) :
    ∑ᶠ y ∈ {y : K.K | y ∈ (𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ∧
        mixedEmbedding K.K y ∈ box K Y}, sieveInd K 𝔞 𝒬 y
      = ∑ y ∈ boxPts K ((𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) Y,
          sieveInd K 𝔞 𝒬 y := by
  have : {y : K.K | y ∈ (𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ∧
        mixedEmbedding K.K y ∈ box K Y}
      = ↑(boxPts K ((𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) Y) := by
    ext y
    rw [Finset.mem_coe, mem_boxPts, Set.mem_ofPred_eq, mem_box_iff]
  rw [this, finsum_mem_coe_finset]

/-- **The sieve bound `nc:eq:R1`, averaged over a random set `𝐐 ⊆ 𝒮`** with inclusion
probabilities `θ`:
`∑_{0 ≠ y ∈ 𝔢𝔞 ∩ 𝔅(Y)} ∏_{𝔭 ∈ 𝒮, 𝔭 ∣ 𝔪_{N(y)}} (1 - θ_𝔭)
  ≤ (1 + ε₁) ∏_{𝔭 ∈ 𝒮} (1 - θ_𝔭 + θ_𝔭 (1 - 1/N𝔭)²) vol 𝔅(Y) / (N𝔢 covol 𝔞)`. -/
theorem sieve_avg {ε₁ Q₁ 𝒦₁ γ₁ Y₀ : ℝ} (H : LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀)
    {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) (hY₀ : Y₀ ≤ xR K Y) {z : ℝ} (hz : 2 ≤ z)
    (hzle : z ≤ xR K Y ^ (2 * γ₁)) {𝒮 : Finset (PrimeF K)}
    (h𝒮 : ∀ 𝔭 ∈ 𝒮, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) {θ : PrimeF K → ℝ}
    (hθ : ∀ 𝔭 ∈ 𝒮, 0 ≤ θ 𝔭 ∧ θ 𝔭 ≤ 1) {𝔢 : Ideal (𝓞 K.K)} (h𝔢 : 𝔢 ≠ ⊥)
    (hN : (Ideal.absNorm 𝔢 : ℝ) ≤ Real.log (xR K Y))
    (hcop : ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒮, LiesOver K 𝔓 𝔭) → ¬ 𝔢 ≤ 𝔓.asIdeal) :
    ∑ y ∈ (boxPts K ((𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) Y).filter
        (fun y => y ≠ 0), ∏ 𝔭 ∈ 𝒮.filter (fun 𝔭 => Hits K 𝔞 y 𝔭), (1 - θ 𝔭)
      ≤ (1 + ε₁) * (∏ 𝔭 ∈ 𝒮, (1 - θ 𝔭 + θ 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2))
        * (volBox K Y / (Ideal.absNorm 𝔢 * covolA K 𝔞)) := by
  set D := boxPts K ((𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞) Y with hD
  set B : ℝ := volBox K Y / (Ideal.absNorm 𝔢 * covolA K 𝔞) with hB
  have hR1 : ∀ 𝒬 ∈ 𝒮.powerset, ∑ y ∈ D, sieveInd K 𝔞 𝒬 y ≤ (1 + ε₁) * sieveV K 𝒬 * B := by
    intro 𝒬 h𝒬
    have h𝒬' := Finset.mem_powerset.1 h𝒬
    have h1 := (H Y z 𝒬 hY hY₀ hz hzle (fun 𝔭 h => h𝒮 𝔭 (h𝒬' h))).1 𝔢 h𝔢 hN
      (fun 𝔓 ⟨𝔭, h𝔭, ho⟩ => hcop 𝔓 ⟨𝔭, h𝒬' h𝔭, ho⟩)
    rwa [finsum_ideal_eq] at h1
  calc ∑ y ∈ D.filter (fun y => y ≠ 0), ∏ 𝔭 ∈ 𝒮.filter (fun 𝔭 => Hits K 𝔞 y 𝔭), (1 - θ 𝔭)
      = ∑ y ∈ D.filter (fun y => y ≠ 0), ∑ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * sieveInd K 𝔞 𝒬 y :=
        Finset.sum_congr rfl fun y hy =>
          (avg_sieveInd_wt K 𝔞 θ 𝒮 (Finset.mem_filter.1 hy).2).symm
    _ = ∑ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * ∑ y ∈ D.filter (fun y => y ≠ 0), sieveInd K 𝔞 𝒬 y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun 𝒬 _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * ((1 + ε₁) * sieveV K 𝒬 * B) := by
        refine Finset.sum_le_sum fun 𝒬 h𝒬 => ?_
        refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg (Finset.mem_powerset.1 h𝒬) hθ)
        refine le_trans ?_ (hR1 𝒬 h𝒬)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ => sieveInd_nonneg K 𝔞 𝒬 y
    _ = (1 + ε₁) * (∑ 𝒬 ∈ 𝒮.powerset, wt K θ 𝒮 𝒬 * sieveV K 𝒬) * B := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun 𝒬 _ => by ring
    _ = _ := by rw [avg_sieveV_wt]

/-! ## The products -/

theorem half_factor (q : ℝ) :
    1 - (1 / 2 : ℝ) + 1 / 2 * (1 - 1 / q) ^ 2 = 1 - 1 / q + 1 / (2 * q ^ 2) := by
  have : 1 / (2 * q ^ 2) = (1 / q) ^ 2 / 2 := by
    rw [one_div, one_div, mul_inv, inv_pow]; ring
  rw [this]; ring

theorem avgFactor_eq (𝒮 : Finset (PrimeF K)) :
    ∏ 𝔭 ∈ 𝒮, (1 - (1 / 2 : ℝ) + 1 / 2 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2) = avgFactor K 𝒮 :=
  Finset.prod_congr rfl fun 𝔭 _ => half_factor _

theorem factor_bounds {q : ℝ} (hq : 1 ≤ q) :
    1 / 2 ≤ 1 - 1 / q + 1 / (2 * q ^ 2) ∧
    Real.exp (-(1 / q) - 1 / q ^ 2) ≤ 1 - 1 / q + 1 / (2 * q ^ 2) ∧
    1 - (3 / 4 : ℝ) + 3 / 4 * (1 - 1 / q) ^ 2
      ≤ (1 - 1 / q + 1 / (2 * q ^ 2)) * Real.exp (-(1 / (2 * q)) + 1 / q ^ 2) := by
  set t : ℝ := 1 / q with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; exact hq
  have e1 : 1 / (2 * q ^ 2) = t ^ 2 / 2 := by
    rw [ht, one_div, one_div, mul_inv, inv_pow]; ring
  have e2 : 1 / q ^ 2 = t ^ 2 := by rw [ht, one_div, one_div, inv_pow]
  have e3 : 1 / (2 * q) = t / 2 := by rw [ht, one_div, one_div, mul_inv]; ring
  rw [e1, e2, e3]
  have hf : 1 / 2 ≤ 1 - t + t ^ 2 / 2 := by nlinarith [sq_nonneg (1 - t)]
  refine ⟨hf, ?_, ?_⟩
  · have h1 : Real.exp (-t - t ^ 2) = (Real.exp (t + t ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h2 : 1 + t + t ^ 2 ≤ Real.exp (t + t ^ 2) := by
      have := Real.add_one_le_exp (t + t ^ 2); linarith
    have h3 : (0 : ℝ) < 1 + t + t ^ 2 := by positivity
    rw [h1]
    refine (inv_anti₀ h3 h2).trans ?_
    rw [inv_le_iff_one_le_mul₀ h3]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 ht1), sq_nonneg (t ^ 2),
      mul_nonneg (mul_nonneg (sq_nonneg t) ht0.le) (sub_nonneg.2 ht1)]
  · have h2 : 1 + (-(t / 2) + t ^ 2) ≤ Real.exp (-(t / 2) + t ^ 2) := by
      have := Real.add_one_le_exp (-(t / 2) + t ^ 2); linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by linarith))
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 ht1), sq_nonneg (t ^ 2),
      mul_nonneg (mul_nonneg (sq_nonneg t) ht0.le) (sub_nonneg.2 ht1)]

end

end LemX
end PartIV
end ArithmeticRigidity
