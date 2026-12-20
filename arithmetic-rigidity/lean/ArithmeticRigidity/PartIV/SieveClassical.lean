/-
# Part IV, Section `nc:sec:sieve`: the hypotheses of the sieve section, and averaging over
random sets of split primes

## Hypotheses defined here (nothing is asserted)

(L) literature:
* `SplitMertens K`: the second formula of `nc:eq:Ppr`,
  `∑_{𝔭 split, N𝔭 ≤ y} 1/N𝔭 = ½ log log y + O_K(1)` for `y ≥ 3` (Mertens' theorem for the
  primes of `F` that split in `K`; from Hecke's theorem (H) for the quadratic character of
  `K/F`, and Mertens (M) for `F`).
* `PrimeZetaTwo K`: `∑_𝔭 N𝔭⁻² ≤ C` over the primes of `F` (convergence of `ζ_F(2)`; elementary:
  at most `[F:ℚ]` primes above each rational prime).

(P) steps of the paper proved elsewhere in Part IV (Sections 2 and 4), used here as hypotheses:
* `ReducedRep K C_Λ`: every orbit `yU¹` contains a reduced element, with the bounds
  `nc:eq:reducedsize` (Section `nc:sub:pos`; Lemma `nc:lem:U1`).
* `FibreMajorant K 𝔞 C_G`: Lemma `nc:lem:fibre`(c) ("Lemma G") in the form
  `1 / r_*(N(y)) ≤ C_G 2^{-#{𝔭 ∈ 𝒮 : 𝔭 ∣ 𝔪_{N(y)}}}` for every finite set `𝒮` of split primes;
  the paper has `C_G = 2^{|𝒢|²}`.
* `SettingStatements.FibreFinite K 𝔞`: Lemma `nc:lem:fibre`(b).

## Proved here

* `sieveInd_eq`, `avg_sieveInd`: `E ρ_𝐐(y) = ρ_𝒲(y) 2^{-#{𝔭 ∈ 𝒮' : 𝔭 ∣ 𝔪_{N(y)}}}` for the random
  set `𝐐 = 𝒲 ∪ 𝐐'`, `𝐐' ⊆ 𝒮'` uniform (the expectation is the mean over `𝒮'.powerset`).
* `avg_sieveV`: `E V_𝐐 = V_𝒲 ∏_{𝔭 ∈ 𝒮'} (1 - 1/N𝔭 + 1/(2N𝔭²))`.
* `finite_primes_le`, `splitUpTo`: the split primes of norm at most `z` form a finite set.
* `avgFactor_le`: `∏_{𝔭 split, N𝔭 ≤ z} (1 - 1/N𝔭 + 1/(2N𝔭²)) ≤ C₀ / √(log z)` for `z ≥ 3`, from
  `SplitMertens` and `PrimeZetaTwo` (this is the bound for `E V_𝐐` in `nc:lem:count` and
  `nc:eq:EV`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveRadii

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## The sieve indicator -/

/-- The prime `𝔭` of `F` divides `𝔪_{N(y)}` (for split `𝔭`): `y ∈ 𝔓𝔞` for a prime `𝔓` of `K`
above `𝔭`. -/
def Hits (y : K.K) (𝔭 : PrimeF K) : Prop :=
  ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧
    y ∈ (𝔓.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞

theorem sieveInd_eq (𝒬 : Finset (PrimeF K)) (y : K.K) :
    sieveInd K 𝔞 𝒬 y = if y ≠ 0 ∧ ∀ 𝔭 ∈ 𝒬, ¬ Hits K 𝔞 y 𝔭 then 1 else 0 := by
  unfold sieveInd
  refine if_congr (and_congr Iff.rfl ⟨fun h 𝔭 h𝔭 ⟨𝔓, h1, h2⟩ => h 𝔓 ⟨𝔭, h𝔭, h1⟩ h2,
    fun h 𝔓 ⟨𝔭, h𝔭, h1⟩ h2 => h 𝔭 h𝔭 ⟨𝔓, h1, h2⟩⟩) rfl rfl

theorem sieveInd_nonneg (𝒬 : Finset (PrimeF K)) (y : K.K) : 0 ≤ sieveInd K 𝔞 𝒬 y := by
  unfold sieveInd; split_ifs <;> norm_num

theorem sieveInd_le_one (𝒬 : Finset (PrimeF K)) (y : K.K) : sieveInd K 𝔞 𝒬 y ≤ 1 := by
  unfold sieveInd; split_ifs <;> norm_num

@[simp] theorem sieveInd_zero (𝒬 : Finset (PrimeF K)) : sieveInd K 𝔞 𝒬 0 = 0 := by
  unfold sieveInd; simp

theorem sieveInd_empty {y : K.K} (hy : y ≠ 0) : sieveInd K 𝔞 ∅ y = 1 := by
  rw [sieveInd_eq]; simp [hy]

theorem sieveInd_union (𝒲 𝒬 : Finset (PrimeF K)) (y : K.K) :
    sieveInd K 𝔞 (𝒲 ∪ 𝒬) y
      = sieveInd K 𝔞 𝒲 y * if ∀ 𝔭 ∈ 𝒬, ¬ Hits K 𝔞 y 𝔭 then 1 else 0 := by
  rw [sieveInd_eq, sieveInd_eq]
  by_cases h1 : y ≠ 0 ∧ ∀ 𝔭 ∈ 𝒲, ¬ Hits K 𝔞 y 𝔭
  · by_cases h2 : ∀ 𝔭 ∈ 𝒬, ¬ Hits K 𝔞 y 𝔭
    · rw [if_pos h1, if_pos h2, if_pos, mul_one]
      exact ⟨h1.1, fun 𝔭 h𝔭 => (Finset.mem_union.1 h𝔭).elim (h1.2 𝔭) (h2 𝔭)⟩
    · rw [if_pos h1, if_neg h2, if_neg, mul_zero]
      exact fun h => h2 fun 𝔭 h𝔭 => h.2 𝔭 (Finset.mem_union_right _ h𝔭)
  · rw [if_neg h1, zero_mul, if_neg]
    exact fun h => h1 ⟨h.1, fun 𝔭 h𝔭 => h.2 𝔭 (Finset.mem_union_left _ h𝔭)⟩

/-- **The expectation of `ρ_𝐐(y)`** for `𝐐 = 𝒲 ∪ 𝐐'` with `𝐐'` a uniformly random subset of
`𝒮'`: it is `ρ_𝒲(y) 2^{-#{𝔭 ∈ 𝒮' : 𝔭 ∣ 𝔪_{N(y)}}}` (`nc:eq:majorant`, and the first line of the
proof of `nc:eq:C4`). -/
theorem avg_sieveInd (𝒲 𝒮' : Finset (PrimeF K)) (y : K.K) :
    (1 / 2 : ℝ) ^ 𝒮'.card * ∑ 𝒬 ∈ 𝒮'.powerset, sieveInd K 𝔞 (𝒲 ∪ 𝒬) y
      = sieveInd K 𝔞 𝒲 y * (1 / 2 : ℝ) ^ (𝒮'.filter fun 𝔭 => Hits K 𝔞 y 𝔭).card := by
  simp_rw [sieveInd_union, ← Finset.mul_sum]
  have h1 : ∑ 𝒬 ∈ 𝒮'.powerset, (if ∀ 𝔭 ∈ 𝒬, ¬ Hits K 𝔞 y 𝔭 then (1 : ℝ) else 0)
      = (2 : ℝ) ^ (𝒮'.filter fun 𝔭 => ¬ Hits K 𝔞 y 𝔭).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (𝒮'.powerset.filter fun 𝒬 => ∀ 𝔭 ∈ 𝒬, ¬ Hits K 𝔞 y 𝔭)
        = (𝒮'.filter fun 𝔭 => ¬ Hits K 𝔞 y 𝔭).powerset := by
      ext 𝒬
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      exact ⟨fun h 𝔭 h𝔭 => ⟨h.1 h𝔭, h.2 𝔭 h𝔭⟩, fun h => ⟨fun 𝔭 h𝔭 => (h h𝔭).1,
        fun 𝔭 h𝔭 => (h h𝔭).2⟩⟩
    rw [this, Finset.card_powerset]
    push_cast
    rfl
  rw [h1]
  have h2 := Finset.card_filter_add_card_filter_not (s := 𝒮') (fun 𝔭 => Hits K 𝔞 y 𝔭)
  rw [← h2, pow_add]
  have h3 : (1 / 2 : ℝ) ^ (𝒮'.filter fun 𝔭 => ¬ Hits K 𝔞 y 𝔭).card
      * (2 : ℝ) ^ (𝒮'.filter fun 𝔭 => ¬ Hits K 𝔞 y 𝔭).card = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (sieveInd K 𝔞 𝒲 y *
    (1 / 2 : ℝ) ^ (𝒮'.filter fun 𝔭 => Hits K 𝔞 y 𝔭).card) * h3

/-! ## `V_𝒬` -/

theorem sieveV_nonneg (𝒬 : Finset (PrimeF K)) : 0 ≤ sieveV K 𝒬 :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- `∏_{𝔭 ∈ 𝒮} (1 - 1/N𝔭 + 1/(2 N𝔭²))`, the expectation of `V_𝐐` for a uniformly random subset
`𝐐` of `𝒮`. -/
def avgFactor (𝒮 : Finset (PrimeF K)) : ℝ :=
  ∏ 𝔭 ∈ 𝒮, (1 - 1 / (qv K 𝔭 : ℝ) + 1 / (2 * (qv K 𝔭 : ℝ) ^ 2))

/-- **The expectation of `V_𝐐`** for `𝐐 = 𝒲 ∪ 𝐐'`, `𝐐' ⊆ 𝒮'` uniform, `𝒲 ∩ 𝒮' = ∅`. -/
theorem avg_sieveV {𝒲 𝒮' : Finset (PrimeF K)} (hd : Disjoint 𝒲 𝒮') :
    (1 / 2 : ℝ) ^ 𝒮'.card * ∑ 𝒬 ∈ 𝒮'.powerset, sieveV K (𝒲 ∪ 𝒬)
      = sieveV K 𝒲 * avgFactor K 𝒮' := by
  have h1 : ∀ 𝒬 ∈ 𝒮'.powerset, sieveV K (𝒲 ∪ 𝒬) = sieveV K 𝒲 * sieveV K 𝒬 := by
    intro 𝒬 h𝒬
    unfold sieveV
    exact Finset.prod_union (hd.mono_right (Finset.mem_powerset.1 h𝒬))
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have h2 : ∑ 𝒬 ∈ 𝒮'.powerset, sieveV K 𝒬
      = ∏ 𝔭 ∈ 𝒮', (1 + (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2) := by
    rw [Finset.prod_one_add]; rfl
  rw [h2]
  have h3 : (1 / 2 : ℝ) ^ 𝒮'.card = ∏ _𝔭 ∈ 𝒮', (1 / 2 : ℝ) := by
    rw [Finset.prod_const]
  unfold avgFactor
  rw [mul_left_comm, h3, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun 𝔭 _ => ?_
  by_cases hq : (qv K 𝔭 : ℝ) = 0
  · rw [hq]; norm_num
  · field_simp
    ring

theorem avgFactor_nonneg (𝒮 : Finset (PrimeF K)) : 0 ≤ avgFactor K 𝒮 := by
  refine Finset.prod_nonneg fun 𝔭 _ => ?_
  have h : 1 - 1 / (qv K 𝔭 : ℝ) + 1 / (2 * (qv K 𝔭 : ℝ) ^ 2)
      = (1 + (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2) / 2 := by
    by_cases hq : (qv K 𝔭 : ℝ) = 0
    · rw [hq]; norm_num
    · field_simp
      ring
  rw [h]; positivity

/-! ## Split primes of bounded norm -/

/-- The primes of `F` of norm at most `z` are finitely many. -/
theorem finite_primes_le (z : ℝ) : {𝔭 : PrimeF K | (qv K 𝔭 : ℝ) ≤ z}.Finite := by
  have h := Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K.F) ⌊z⌋₊
  refine (h.preimage (f := fun 𝔭 : PrimeF K => 𝔭.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact IsDedekindDomain.HeightOneSpectrum.ext hab
  · intro 𝔭 h𝔭
    exact Nat.le_floor h𝔭

/-- The split primes of `F` of norm at most `z`. -/
def splitUpTo (z : ℝ) : Finset (PrimeF K) :=
  (finite_primes_le K z).toFinset.filter fun 𝔭 => IsSplitPrime K 𝔭

variable {K}

theorem mem_splitUpTo {z : ℝ} {𝔭 : PrimeF K} :
    𝔭 ∈ splitUpTo K z ↔ IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z := by
  unfold splitUpTo
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_comm]

variable (K)

/-! ## The hypotheses -/

/-- **(L) Mertens' theorem for the split primes** (`nc:eq:Ppr`, second formula):
`∑_{𝔭 split, N𝔭 ≤ y} 1/N𝔭 = ½ log log y + O_K(1)` for `y ≥ 3`. -/
def SplitMertens : Prop :=
  ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    |∑ 𝔭 ∈ splitUpTo K y, 1 / (qv K 𝔭 : ℝ) - 1 / 2 * Real.log (Real.log y)| ≤ C

/-- **(L)** `∑_𝔭 N𝔭⁻² < ∞` over the primes of `F`. Proved in `SieveZeta.lean`
(`primeZetaTwo`). -/
def PrimeZetaTwo : Prop :=
  ∃ C : ℝ, ∀ T : Finset (PrimeF K), ∑ 𝔭 ∈ T, 1 / (qv K 𝔭 : ℝ) ^ 2 ≤ C

/-- **(P) Reduced representatives**; proved in `SieveUnits.lean` (`reducedRep`, with
`C_Λ = 2 · Geo.logConst K`). (Section `nc:sub:pos`, `nc:eq:reducedsize`): every orbit
`yU¹`, `y ≠ 0`, contains an element `uy` with
`e^{-C_Λ} √|ρ(N y)| ≤ |σ(uy)| ≤ e^{C_Λ} √|ρ(N y)|` for every embedding `σ` of `K` (`ρ = σ|_F`,
`|ρ(N y)| = |σ y| |σ(τ y)|`; at a Euclidean place both bounds are equalities with `C_Λ = 0`). -/
def ReducedRep (CΛ : ℝ) : Prop :=
  ∀ y : K.K, y ≠ 0 → ∃ u ∈ U1 K, ∀ σ : K.K →+* ℂ,
    Real.exp (-(2 * CΛ)) * (‖σ y‖ * ‖σ (tau K y)‖) ≤ ‖σ (((u : 𝓞 K.K) : K.K) * y)‖ ^ 2 ∧
    ‖σ (((u : 𝓞 K.K) : K.K) * y)‖ ^ 2 ≤ Real.exp (2 * CΛ) * (‖σ y‖ * ‖σ (tau K y)‖)

/-- **(P) Lemma `nc:lem:fibre`(c)** (Lemma G), as a majorant:
`1 / r_*(N(y)) ≤ C_G 2^{-#{𝔭 ∈ 𝒮 : 𝔭 ∣ 𝔪_{N(y)}}}` for `y ∈ 𝔞 ∖ {0}` and every finite set `𝒮` of
split primes of `F`. In the paper `C_G = 2^{|𝒢|²}`, and `r_*(ν) ≥ 2^{p_s(𝔪_ν) - |𝒢|²}`. -/
def FibreMajorant (CG : ℝ) : Prop :=
  ∀ 𝒮 : Finset (PrimeF K), (∀ 𝔭 ∈ 𝒮, IsSplitPrime K 𝔭) → ∀ y : K.K, y ∈ 𝔞 → y ≠ 0 →
    1 / (rStar K 𝔞 (relNorm K y) : ℝ)
      ≤ CG * (1 / 2 : ℝ) ^ (𝒮.filter fun 𝔭 => Hits K 𝔞 y 𝔭).card

/-! ## The product over split primes -/

theorem factor_le_exp (q : ℝ) :
    1 - 1 / q + 1 / (2 * q ^ 2) ≤ Real.exp (-(1 / q) + 1 / 2 * (1 / q ^ 2)) := by
  have h := Real.add_one_le_exp (-(1 / q) + 1 / 2 * (1 / q ^ 2))
  have e : 1 - 1 / q + 1 / (2 * q ^ 2) = -(1 / q) + 1 / 2 * (1 / q ^ 2) + 1 := by
    by_cases hq : q = 0
    · rw [hq]; norm_num
    · field_simp
      ring
  rw [e]; exact h

/-- **`E V_𝐐 ≤ C₀ / √(log z)`** (`nc:eq:EV`, and the proof of `nc:eq:C4`), from Mertens. -/
theorem avgFactor_le (hM : SplitMertens K) (hZ : PrimeZetaTwo K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℝ, 3 ≤ z →
      avgFactor K (splitUpTo K z) ≤ C₀ / Real.sqrt (Real.log z) := by
  obtain ⟨C, hC⟩ := hM
  obtain ⟨C', hC'⟩ := hZ
  refine ⟨Real.exp (C + 1 / 2 * C'), Real.exp_pos _, fun z hz => ?_⟩
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have h1 : avgFactor K (splitUpTo K z)
      ≤ Real.exp (∑ 𝔭 ∈ splitUpTo K z,
          (-(1 / (qv K 𝔭 : ℝ)) + 1 / 2 * (1 / (qv K 𝔭 : ℝ) ^ 2))) := by
    rw [Real.exp_sum]
    unfold avgFactor
    refine Finset.prod_le_prod₀ (fun 𝔭 _ => ?_) fun 𝔭 _ => factor_le_exp _
    have h : 1 - 1 / (qv K 𝔭 : ℝ) + 1 / (2 * (qv K 𝔭 : ℝ) ^ 2)
        = (1 + (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2) / 2 := by
      by_cases hq : (qv K 𝔭 : ℝ) = 0
      · rw [hq]; norm_num
      · field_simp
        ring
    rw [h]; positivity
  refine h1.trans ?_
  have h2 : ∑ 𝔭 ∈ splitUpTo K z, (-(1 / (qv K 𝔭 : ℝ)) + 1 / 2 * (1 / (qv K 𝔭 : ℝ) ^ 2))
      ≤ C + 1 / 2 * C' - Real.log (Real.log z) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have a1 := (abs_le.1 (hC z hz)).1
    have a2 := hC' (splitUpTo K z)
    linarith
  refine (Real.exp_le_exp.2 h2).trans (le_of_eq ?_)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_half, Real.exp_log hlz]
  rfl

end

end Sieve
end PartIV
end ArithmeticRigidity
