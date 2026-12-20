/-
# Part IV, Lemma `nc:lem:R`: sums of sieve weights over ideal lattices in a box

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, items 2 and 4; `part3.tex`, proof of
Lemma `cm:lem:R` ("Proof of `cm:eq:R1`", the display after it, and `cm:eq:Esum`).

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `mem_mul_iff_of_isCoprime`: `𝔢𝔞 ∩ 𝔠𝔞 = 𝔢𝔠𝔞` for coprime integral ideals `𝔢`, `𝔠`;
* `isCoprime_of_primes`: `𝔢` prime to every prime above `𝒬` and `𝔠` a product of primes above
  `𝒬` are coprime;
* `ideal_count_le`: `τ_K(t) ≤ C t` for `t ≥ 1` (from Mathlib's asymptotic count of ideals;
  `cm:lem:lattice`(a) has `t (1 + log t)^{2g-1}`, the bound here is sharper);
* `theta K 𝔞 a y = ∑_{𝔠 : y ∈ 𝔠𝔞} a_𝔠` and **`weighted_count`**: for balanced `Y`, an integral
  ideal `𝔢 ≠ 0`, and coefficients `|a_𝔠| ≤ 1` supported on a finite set `T` of nonzero ideals
  coprime to `𝔢`,
  `|∑_{0 ≠ y ∈ 𝔢𝔞 ∩ 𝔅(Y)} ϑ_a(y) - (vol 𝔅(Y)/(N𝔢 covol 𝔞)) ∑_𝔠 a_𝔠/N𝔠|
     ≤ |T| (C (1 + (x(Y)/N𝔞)^{1-1/2g}) + 1)`.
-/
import ArithmeticRigidity.PartIV.LemRLattice
import ArithmeticRigidity.PartIV.SieveClassical
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemR

open PartIII Geo

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## Membership in `𝔠𝔞` -/

variable {K} in
/-- `𝔢𝔞 ∩ 𝔠𝔞 = 𝔢𝔠𝔞` for coprime integral ideals. -/
theorem mem_mul_iff_of_isCoprime {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 𝔠 : Ideal (𝓞 K.K)}
    (hcop : IsCoprime 𝔢 𝔠) (y : K.K) :
    y ∈ ((𝔢 * 𝔠 : Ideal (𝓞 K.K)) : FI) * 𝔞 ↔ y ∈ (𝔢 : FI) * 𝔞 ∧ y ∈ (𝔠 : FI) * 𝔞 := by
  constructor
  · intro h
    have h1 : ((𝔢 * 𝔠 : Ideal (𝓞 K.K)) : FI) ≤ (𝔢 : FI) :=
      (FractionalIdeal.coeIdeal_le_coeIdeal K.K).2 Ideal.mul_le_left
    have h2 : ((𝔢 * 𝔠 : Ideal (𝓞 K.K)) : FI) ≤ (𝔠 : FI) :=
      (FractionalIdeal.coeIdeal_le_coeIdeal K.K).2 Ideal.mul_le_right
    exact ⟨mul_le_mul' h1 le_rfl h, mul_le_mul' h2 le_rfl h⟩
  · rintro ⟨h1, h2⟩
    rw [← FractionalIdeal.spanSingleton_le_iff_mem] at h1 h2 ⊢
    set 𝔡 : FI := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y * 𝔞⁻¹ with h𝔡
    have e1 : ∀ I : FI, I * 𝔞 * 𝔞⁻¹ = I := fun I => by
      rw [mul_assoc, mul_inv_cancel₀ h𝔞, mul_one]
    have hd1 : 𝔡 ≤ (𝔢 : FI) := by
      have := mul_le_mul' h1 (le_refl 𝔞⁻¹)
      rwa [e1] at this
    have hd2 : 𝔡 ≤ (𝔠 : FI) := by
      have := mul_le_mul' h2 (le_refl 𝔞⁻¹)
      rwa [e1] at this
    have hd : 𝔡 ≤ ((𝔢 * 𝔠 : Ideal (𝓞 K.K)) : FI) := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hd1 hz)
      obtain ⟨b, hb, hab⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hd2 hz)
      have : b = a := FaithfulSMul.algebraMap_injective (𝓞 K.K) K.K hab
      subst this
      refine (FractionalIdeal.mem_coeIdeal _).2 ⟨b, ?_, rfl⟩
      rw [Ideal.mul_eq_inf_of_isCoprime hcop]
      exact ⟨ha, hb⟩
    have := mul_le_mul' hd (le_refl 𝔞)
    rwa [h𝔡, mul_assoc, inv_mul_cancel₀ h𝔞, mul_one] at this

variable {K} in
/-- `𝔠𝔞 ⊆ 𝔞`. -/
theorem mem_of_mem_mul {𝔞 : FI} {𝔠 : Ideal (𝓞 K.K)} {y : K.K} (h : y ∈ (𝔠 : FI) * 𝔞) : y ∈ 𝔞 := by
  have h1 : (𝔠 : FI) ≤ 1 := by
    rw [← FractionalIdeal.coeIdeal_top]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal K.K).2 le_top
  have := mul_le_mul' h1 (le_refl 𝔞) h
  rwa [one_mul] at this

variable {K} in
/-- An ideal `𝔢` prime to every prime above `𝒬` is coprime to an ideal `𝔠 ≠ 0` all of whose
prime divisors lie above `𝒬`. -/
theorem isCoprime_of_primes {𝒬 : Finset (PrimeF K)} {𝔢 𝔠 : Ideal (𝓞 K.K)}
    (h𝔢 : ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) → ¬ 𝔢 ≤ 𝔓.asIdeal) (h𝔠0 : 𝔠 ≠ ⊥)
    (h𝔠 : ∀ 𝔓 : PrimeK K, 𝔠 ≤ 𝔓.asIdeal → ∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) : IsCoprime 𝔢 𝔠 := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hM0 : M ≠ ⊥ := fun h => h𝔠0 (le_bot_iff.1 (h ▸ le_sup_right.trans hle))
  let 𝔓 : PrimeK K := ⟨M, hM.isPrime, hM0⟩
  exact h𝔢 𝔓 (h𝔠 𝔓 (le_sup_right.trans hle)) (le_sup_left.trans hle)

/-! ## The number of ideals of bounded norm -/

/-- The ideals of norm at most `t` (including `0`), as a finite set. -/
def idealsLe (t : ℝ) : Finset (Ideal (𝓞 K.K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K.K) ⌊t⌋₊).toFinset

variable {K} in
theorem mem_idealsLe {t : ℝ} (ht : 0 ≤ t) {I : Ideal (𝓞 K.K)} :
    I ∈ idealsLe K t ↔ (Ideal.absNorm I : ℝ) ≤ t := by
  unfold idealsLe
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.le_floor_iff ht]

theorem idealsLe_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : idealsLe K s ⊆ idealsLe K t :=
  fun I hI => (mem_idealsLe (hs.trans hst)).2 (((mem_idealsLe hs).1 hI).trans hst)

/-- **`τ_K(t) ≤ C t`** for `t ≥ 1` (`cm:lem:lattice`(a)). -/
theorem ideal_count_le : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ((idealsLe K t).card : ℝ) ≤ C * t := by
  have hcard : ∀ t : ℝ, 0 ≤ t →
      (Nat.card {I : Ideal (𝓞 K.K) // (Ideal.absNorm I : ℝ) ≤ t} : ℝ) = (idealsLe K t).card := by
    intro t ht
    have : {I : Ideal (𝓞 K.K) | (Ideal.absNorm I : ℝ) ≤ t} = ↑(idealsLe K t) := by
      ext I
      simp [mem_idealsLe ht]
    rw [← Set.ncard_coe_finset, ← this]
    rfl
  have h := NumberField.Ideal.tendsto_norm_le_div_atTop K.K
  set L := (2 ^ nrRealPlaces K.K * (2 * Real.pi) ^ nrComplexPlaces K.K * Units.regulator K.K
    * (classNumber K.K : ℝ) / ((Units.torsionOrder K.K : ℝ) * √|(discr K.K : ℝ)|)) with hL
  have hev := h.eventually (eventually_le_nhds (lt_add_one L))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hev
  set T₁ := max T 1 with hT₁
  have hT₁1 : (1 : ℝ) ≤ T₁ := le_max_right _ _
  set C := max (|L| + 1) ((idealsLe K T₁).card : ℝ) + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ |L| := abs_nonneg L
    have : |L| + 1 ≤ max (|L| + 1) ((idealsLe K T₁).card : ℝ) := le_max_left _ _
    linarith
  refine ⟨C, hC0, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := by linarith
  by_cases hcase : T₁ ≤ t
  · have h1 := hT t ((le_max_left _ _).trans hcase)
    rw [hcard t ht0.le, div_le_iff₀ ht0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ ht0.le)
    have : L ≤ |L| := le_abs_self L
    have : |L| + 1 ≤ max (|L| + 1) ((idealsLe K T₁).card : ℝ) := le_max_left _ _
    linarith
  · rw [not_le] at hcase
    have h1 : ((idealsLe K t).card : ℝ) ≤ (idealsLe K T₁).card := by
      exact_mod_cast Finset.card_le_card (idealsLe_mono K ht0.le hcase.le)
    have h2 : ((idealsLe K T₁).card : ℝ) ≤ max (|L| + 1) ((idealsLe K T₁).card : ℝ) :=
      le_max_right _ _
    have h3 : (0 : ℝ) ≤ (idealsLe K T₁).card := Nat.cast_nonneg _
    nlinarith

/-! ## Sums of weights `ϑ_a(y) = ∑_{𝔠 : y ∈ 𝔠𝔞} a_𝔠` -/

/-- `ϑ_a(y) = ∑_{𝔠 : y ∈ 𝔠𝔞} a_𝔠` (a finite sum when `a` has finite support). -/
def theta (𝔞 : FI) (a : Ideal (𝓞 K.K) → ℝ) (y : K.K) : ℝ :=
  ∑ᶠ 𝔠 : Ideal (𝓞 K.K), if y ∈ (𝔠 : FI) * 𝔞 then a 𝔠 else 0

variable {K} in
theorem theta_eq_sum (𝔞 : FI) {a : Ideal (𝓞 K.K) → ℝ} {T : Finset (Ideal (𝓞 K.K))}
    (hT : ∀ 𝔠, a 𝔠 ≠ 0 → 𝔠 ∈ T) (y : K.K) :
    theta K 𝔞 a y = ∑ 𝔠 ∈ T, if y ∈ (𝔠 : FI) * 𝔞 then a 𝔠 else 0 := by
  unfold theta
  refine finsum_eq_sum_of_support_subset _ fun 𝔠 h𝔠 => ?_
  rw [Function.mem_support] at h𝔠
  refine hT 𝔠 fun h0 => h𝔠 ?_
  rw [h0, ite_self]

variable {K} in
theorem finsum_div_eq_sum {a : Ideal (𝓞 K.K) → ℝ} {T : Finset (Ideal (𝓞 K.K))}
    (hT : ∀ 𝔠, a 𝔠 ≠ 0 → 𝔠 ∈ T) :
    ∑ᶠ 𝔠 : Ideal (𝓞 K.K), a 𝔠 / (Ideal.absNorm 𝔠 : ℝ) = ∑ 𝔠 ∈ T, a 𝔠 / (Ideal.absNorm 𝔠 : ℝ) := by
  refine finsum_eq_sum_of_support_subset _ fun 𝔠 h𝔠 => ?_
  rw [Function.mem_support] at h𝔠
  refine hT 𝔠 fun h0 => h𝔠 ?_
  rw [h0, zero_div]

theorem covolA_coe_mul (I : Ideal (𝓞 K.K)) (𝔞 : FI) :
    covolA K ((I : FI) * 𝔞) = (Ideal.absNorm I : ℝ) * covolA K 𝔞 := by
  unfold covolA
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  ring

theorem normR_coe_mul (I : Ideal (𝓞 K.K)) (𝔞 : FI) :
    normR K ((I : FI) * 𝔞) = (Ideal.absNorm I : ℝ) * normR K 𝔞 := by
  unfold normR
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  ring

variable {K} in
theorem one_le_absNorm {I : Ideal (𝓞 K.K)} (hI : I ≠ ⊥) : (1 : ℝ) ≤ Ideal.absNorm I := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

variable {K} in
theorem coe_mul_ne_zero {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {I : Ideal (𝓞 K.K)} (hI : I ≠ ⊥) :
    (I : FI) * 𝔞 ≠ 0 :=
  mul_ne_zero (by rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]) h𝔞

/-- The nonzero points of `𝔢𝔞 ∩ 𝔅(Y)`. -/
def nzPts (𝔞 : FI) (𝔢 : Ideal (𝓞 K.K)) (Y : (K.K →+* ℂ) → ℝ) : Set K.K :=
  {y | y ∈ (𝔢 : FI) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y ∧ y ≠ 0}

variable {K} in
theorem zero_mem_box {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) :
    mixedEmbedding K.K (0 : K.K) ∈ box K Y := by
  rw [Sieve.mem_box_iff]
  intro w
  rw [map_zero]
  exact (hY.1 _).le

variable {K} in
theorem nzPts_finite {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 : Ideal (𝓞 K.K)} (h𝔢 : 𝔢 ≠ ⊥)
    {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) : (nzPts K 𝔞 𝔢 Y).Finite :=
  (cosetPts_finite K (coe_mul_ne_zero h𝔞 h𝔢) hY 0).subset fun y hy =>
    ⟨by simpa using hy.1, hy.2.1⟩

variable {K} in
/-- `#{0 ≠ y ∈ 𝔢𝔞 ∩ 𝔅(Y) : y ∈ 𝔠𝔞} + 1 = #(𝔢𝔠𝔞 ∩ 𝔅(Y))` for coprime `𝔢`, `𝔠`. -/
theorem card_filter_add_one {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔢 𝔠 : Ideal (𝓞 K.K)} (h𝔢 : 𝔢 ≠ ⊥)
    (h𝔠 : 𝔠 ≠ ⊥) (hcop : IsCoprime 𝔢 𝔠) {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) :
    (((nzPts_finite h𝔞 h𝔢 hY).toFinset.filter fun y => y ∈ (𝔠 : FI) * 𝔞).card : ℝ) + 1
      = ((cosetPts K (((𝔢 * 𝔠 : Ideal (𝓞 K.K)) : FI) * 𝔞) 0 Y).ncard : ℝ) := by
  have hfin := cosetPts_finite K (coe_mul_ne_zero h𝔞 (mul_ne_zero h𝔢 h𝔠)) hY 0
  have hset : cosetPts K (((𝔢 * 𝔠 : Ideal (𝓞 K.K)) : FI) * 𝔞) 0 Y
      = insert 0 (((nzPts_finite h𝔞 h𝔢 hY).toFinset.filter fun y => y ∈ (𝔠 : FI) * 𝔞 :
        Finset K.K) : Set K.K) := by
    ext y
    simp only [cosetPts, sub_zero, Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.coe_filter,
      Set.Finite.mem_toFinset, nzPts]
    rw [mem_mul_iff_of_isCoprime h𝔞 hcop]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hy : y = 0
      · exact Or.inl hy
      · exact Or.inr ⟨⟨h1, h3, hy⟩, h2⟩
    · rintro (rfl | ⟨⟨h1, h3, -⟩, h2⟩)
      · exact ⟨⟨FractionalIdeal.zero_mem _, FractionalIdeal.zero_mem _⟩, zero_mem_box hY⟩
      · exact ⟨⟨h1, h2⟩, h3⟩
  rw [hset, Set.ncard_insert_of_notMem (by simp [nzPts]) (Finset.finite_toSet _),
    Set.ncard_coe_finset]
  push_cast
  rfl

/-- **Sums of weights over an ideal lattice in a balanced box** (the display after
"Proof of `cm:eq:R1`" and `cm:eq:Esum`). -/
theorem weighted_count {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : (K.K →+* ℂ) → ℝ) (hY : IsRadii K.K Y), IsBalanced K c Y →
      ∀ (𝔢 : Ideal (𝓞 K.K)) (h𝔢 : 𝔢 ≠ ⊥) (T : Finset (Ideal (𝓞 K.K))),
      (∀ 𝔠 ∈ T, 𝔠 ≠ ⊥ ∧ IsCoprime 𝔢 𝔠) → ∀ a : Ideal (𝓞 K.K) → ℝ, (∀ 𝔠, |a 𝔠| ≤ 1) →
      (∀ 𝔠, a 𝔠 ≠ 0 → 𝔠 ∈ T) →
      |∑ y ∈ (nzPts_finite h𝔞 h𝔢 hY).toFinset, theta K 𝔞 a y
          - volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * covolA K 𝔞)
            * ∑ 𝔠 ∈ T, a 𝔠 / (Ideal.absNorm 𝔠 : ℝ)|
        ≤ T.card * (C * (1 + xR K Y ^ (1 - 1 / (K.degree : ℝ)))) := by
  obtain ⟨C₀, hC₀, hcount⟩ := coset_count K c
  set s : ℝ := 1 - 1 / (K.degree : ℝ) with hs
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  have hs0 : 0 ≤ s := by
    rw [hs, sub_nonneg, div_le_one hd0]
    exact_mod_cast degree_pos K
  have hn := normR_pos h𝔞
  set m := max 1 (normR K 𝔞 ^ s)⁻¹ with hm
  have hm1 : (1 : ℝ) ≤ m := le_max_left _ _
  refine ⟨C₀ * m + 1, by positivity, fun Y hY hbal 𝔢 h𝔢 T hT a ha hsupp => ?_⟩
  have hA := covolA_pos K h𝔞
  have hx := xR_pos K hY
  have hNe := one_le_absNorm h𝔢
  set M := volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * covolA K 𝔞) with hM
  set E := (nzPts_finite h𝔞 h𝔢 hY).toFinset with hE
  have h1 : ∑ y ∈ E, theta K 𝔞 a y
      = ∑ 𝔠 ∈ T, a 𝔠 * ((E.filter fun y => y ∈ (𝔠 : FI) * 𝔞).card : ℝ) := by
    simp only [theta_eq_sum 𝔞 hsupp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun 𝔠 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun 𝔠 h𝔠 => ?_
  obtain ⟨h𝔠0, hcop⟩ := hT 𝔠 h𝔠
  have hNc := one_le_absNorm h𝔠0
  have hcard := card_filter_add_one h𝔞 h𝔢 h𝔠0 hcop hY
  have hb := (hcount _ (coe_mul_ne_zero h𝔞 (mul_ne_zero h𝔢 h𝔠0)) Y hY hbal 0).2
  rw [covolA_coe_mul, normR_coe_mul, map_mul, Nat.cast_mul] at hb
  set n : ℝ := ((cosetPts K (((𝔢 * 𝔠 : Ideal (𝓞 K.K)) : FI) * 𝔞) 0 Y).ncard : ℝ) with hn'
  have e1 : a 𝔠 * ((E.filter fun y => y ∈ (𝔠 : FI) * 𝔞).card : ℝ) - M * (a 𝔠 / (Ideal.absNorm 𝔠 : ℝ))
      = a 𝔠 * (n - volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔠 : ℝ) * covolA K 𝔞))
        - a 𝔠 := by
    rw [← hcard, hM]
    field_simp
    ring
  rw [e1]
  have h2 : (xR K Y / ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔠 : ℝ) * normR K 𝔞)) ^ s
      ≤ xR K Y ^ s * m := by
    have h3 : xR K Y / ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔠 : ℝ) * normR K 𝔞)
        ≤ xR K Y / normR K 𝔞 := by
      refine div_le_div_of_nonneg_left hx.le hn ?_
      nlinarith [mul_le_mul hNe hNc zero_le_one (by linarith : (0 : ℝ) ≤ Ideal.absNorm 𝔢)]
    refine (Real.rpow_le_rpow (by positivity) h3 hs0).trans ?_
    rw [Real.div_rpow hx.le hn.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg hx.le _)
  have hxs : 0 ≤ xR K Y ^ s := Real.rpow_nonneg hx.le _
  have ha' := ha 𝔠
  calc |a 𝔠 * (n - volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔠 : ℝ) * covolA K 𝔞))
        - a 𝔠|
      ≤ |a 𝔠 * (n - volBox K Y / ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔠 : ℝ) * covolA K 𝔞))|
        + |a 𝔠| := abs_sub _ _
    _ ≤ C₀ * (1 + xR K Y ^ s * m) + 1 := by
        rw [abs_mul]
        have h4 := abs_nonneg (n - volBox K Y
          / ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔠 : ℝ) * covolA K 𝔞))
        have h5 := mul_le_mul_of_nonneg_left h2 hC₀.le
        nlinarith [mul_le_mul ha' hb h4 zero_le_one]
    _ ≤ (C₀ * m + 1) * (1 + xR K Y ^ s) := by
        nlinarith [mul_nonneg hC₀.le hxs, mul_nonneg (mul_nonneg hC₀.le hxs) (by linarith : (0:ℝ) ≤ m - 1)]

end

end LemR
end PartIV
end ArithmeticRigidity
