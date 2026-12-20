/-
# Part IV, Section `nc:sec:EQ`: the primes of `K` above the primes of `F`, for Euler products

See the header of `EQEFinal.lean`. Here, for `K : CField`:

* `mD 𝔭 = 2` if `𝔭` is inert (`𝔭𝒪_K` prime, as in `EQI.SPaper`), `1` otherwise;
* `not_prime_of_split`, `isRam_of_not_prime`: a split prime is not inert, and a prime that is
  neither split nor inert is in `Ram` (which is finite, `EQO.ramCount`);
* `sq_le_absNorm_of_inert`: `N𝔓 ≥ N𝔭²` for the prime `𝔓 = Pov 𝔭` above an inert `𝔭`;
* `fibre_sum`: `∑_{𝔓 ∣ 𝔭} f(𝔓)` is `f(π₁𝔭) + f(π₂𝔭)` at a split prime and `f(Pov 𝔭)` otherwise;
  `tsum_primeK`: `∑_𝔓 f(𝔓) = ∑_𝔭 ∑_{𝔓 ∣ 𝔭} f(𝔓)`;
* `pow_mul_mem_SNorm_iff`: `𝔭^{mD 𝔭} 𝔪 ∈ S ↔ 𝔪 ∈ S`; `exists_pow_dvd_of_mem_SNorm`.
-/
import ArithmeticRigidity.PartIV.EQEAn
import ArithmeticRigidity.PartIV.EQIFinal
import ArithmeticRigidity.PartIV.EQISPaper
import ArithmeticRigidity.PartIV.EQORam
import ArithmeticRigidity.PartIV.Asm2Split
import ArithmeticRigidity.PartIV.NKLevelStruct

open Filter Topology NumberField IsDedekindDomain
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI UniqueFactorizationMonoid

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- `𝔭` is inert: `𝔭𝒪_K` is a prime ideal. -/
def IsInert (𝔭 : PrimeF K) : Prop := (𝔭.asIdeal.map (inclO K)).IsPrime

/-- The exponent of the Euler factor of `𝒟₁` at `𝔭`. -/
def mD (𝔭 : PrimeF K) : ℕ := if IsInert K 𝔭 then 2 else 1

theorem mD_ne_zero (𝔭 : PrimeF K) : mD K 𝔭 ≠ 0 := by unfold mD; split_ifs <;> norm_num

theorem one_le_mD (𝔭 : PrimeF K) : 1 ≤ mD K 𝔭 := Nat.one_le_iff_ne_zero.2 (mD_ne_zero K 𝔭)

/-- A chosen prime of `K` above `𝔭`. -/
def Pov (𝔭 : PrimeF K) : PrimeK K := (NKLevel.exists_prime_over K 𝔭).choose

theorem liesOver_Pov (𝔭 : PrimeF K) : LiesOver K (Pov K 𝔭) 𝔭 :=
  (NKLevel.exists_prime_over K 𝔭).choose_spec

theorem not_isPrime_mul {R : Type*} [CommRing R] [IsDedekindDomain R] {A B : Ideal R}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (h0 : A * B ≠ ⊥) : ¬ (A * B).IsPrime := by
  intro h
  have hp : Prime (A * B) := Ideal.prime_of_isPrime h0 h
  rcases hp.irreducible.isUnit_or_isUnit rfl with hu | hu
  · exact hA (Ideal.isUnit_iff.1 hu)
  · exact hB (Ideal.isUnit_iff.1 hu)

theorem not_prime_of_split {𝔭 : PrimeF K} (h : IsSplitPrime K 𝔭) : ¬ IsInert K 𝔭 := by
  obtain ⟨𝔓, hov, hns⟩ := h
  unfold IsInert
  rw [map_of_split K 𝔓 hov hns]
  have hc : conjI K 𝔓.asIdeal ≠ ⊤ := by
    intro hc
    have := congrArg (conjI K) hc
    rw [conjI_conjI] at this
    apply 𝔓.isPrime.ne_top
    rw [this]; unfold conjI; exact Ideal.map_top _
  exact not_isPrime_mul 𝔓.isPrime.ne_top hc (mul_ne_zero 𝔓.ne_bot (conjI_ne_bot K 𝔓.ne_bot))

/-- A prime that is neither split nor inert is ramified. -/
theorem isRam_of_not_prime {𝔭 : PrimeF K} (hns : ¬ IsSplitPrime K 𝔭) (hin : ¬ IsInert K 𝔭) :
    IsRamPrime K 𝔭 := by
  by_contra hnr
  have hk : kindOf K 𝔭 = .inert := by unfold kindOf; simp [hns, hnr]
  obtain ⟨D, -⟩ := NKLevel.nonSplitData_inert K 𝔭 hk
  apply hin
  unfold IsInert
  rw [D.map_eq, pow_one]
  exact D.𝔓.isPrime

theorem not_isRam_of_inert {𝔭 : PrimeF K} (hin : IsInert K 𝔭) : ¬ IsRamPrime K 𝔭 := by
  intro hr
  have hns : ¬ IsSplitPrime K 𝔭 := fun h => not_prime_of_split K h hin
  have hk : kindOf K 𝔭 = .ramified := by unfold kindOf; simp [hns, hr]
  obtain ⟨D, -⟩ := NKLevel.nonSplitData_ramified K 𝔭 hk
  unfold IsInert at hin
  rw [D.map_eq, pow_two] at hin
  exact not_isPrime_mul D.𝔓.isPrime.ne_top D.𝔓.isPrime.ne_top
    (mul_ne_zero D.𝔓.ne_bot D.𝔓.ne_bot) hin

/-- `N𝔓 ≥ N𝔭²` for the prime above an inert prime. -/
theorem sq_le_absNorm_of_inert {𝔭 : PrimeF K} (hin : IsInert K 𝔭) :
    Ideal.absNorm 𝔭.asIdeal ^ 2 ≤ Ideal.absNorm (Pov K 𝔭).asIdeal := by
  have hns : ¬ IsSplitPrime K 𝔭 := fun h => not_prime_of_split K h hin
  have hk : kindOf K 𝔭 = .inert := by
    unfold kindOf; simp [hns, not_isRam_of_inert K hin]
  obtain ⟨D, -⟩ := NKLevel.nonSplitData_inert K 𝔭 hk
  have h1 : D.𝔓.asIdeal = (Pov K 𝔭).asIdeal :=
    NKLevel.unique_prime_over K hns (liesOver_Pov K 𝔭) D.𝔓.isPrime
      (by rw [D.map_eq, pow_one])
  have h2 := D.card_le
  rw [h1] at h2
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact h2

/-! ## Sums over the primes of `K` -/

theorem tsum_subtype_eq_sum {α : Type*} (p : α → Prop) (S : Finset α) (h : ∀ x, p x ↔ x ∈ S)
    (g : α → ℂ) : ∑' y : {x // p x}, g y.1 = ∑ x ∈ S, g x := by
  rw [← Finset.tsum_subtype S g]
  exact (Equiv.subtypeEquivRight h).tsum_eq (fun y : {x // x ∈ S} => g y.1) |>.symm ▸ rfl

/-- The two primes above a split prime (`Asm2.splitPair`). -/
def pi1 : PrimeF K → PrimeK K := (Asm2.splitPair K).choose
def pi2 : PrimeF K → PrimeK K := (Asm2.splitPair K).choose_spec.choose

theorem pi_spec {𝔭 : PrimeF K} (h : IsSplitPrime K 𝔭) :
    pi1 K 𝔭 ≠ pi2 K 𝔭 ∧ (∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ↔ 𝔓 = pi1 K 𝔭 ∨ 𝔓 = pi2 K 𝔭) ∧
    Ideal.absNorm (pi1 K 𝔭).asIdeal = Ideal.absNorm 𝔭.asIdeal ∧
    Ideal.absNorm (pi2 K 𝔭).asIdeal = Ideal.absNorm 𝔭.asIdeal :=
  (Asm2.splitPair K).choose_spec.choose_spec 𝔭 h

theorem below_iff (𝔓 : PrimeK K) (𝔭 : PrimeF K) : EQO.belowP K 𝔓 = 𝔭 ↔ LiesOver K 𝔓 𝔭 :=
  ⟨fun h => h ▸ EQO.liesOver_belowP K 𝔓, fun h => EQO.belowP_eq K h⟩

/-- The sum over the primes of `K` above `𝔭`. -/
theorem fibre_sum (f : PrimeK K → ℂ) (𝔭 : PrimeF K) :
    ∑' y : {𝔓 : PrimeK K // EQO.belowP K 𝔓 = 𝔭}, f y.1 =
      if IsSplitPrime K 𝔭 then f (pi1 K 𝔭) + f (pi2 K 𝔭) else f (Pov K 𝔭) := by
  split_ifs with hs
  · obtain ⟨hne, hov, -, -⟩ := pi_spec K hs
    rw [tsum_subtype_eq_sum _ {pi1 K 𝔭, pi2 K 𝔭} (fun 𝔓 => by
      rw [below_iff, hov, Finset.mem_insert, Finset.mem_singleton]) f, Finset.sum_pair hne]
  · rw [tsum_subtype_eq_sum _ {Pov K 𝔭} (fun 𝔓 => by
      rw [below_iff, Finset.mem_singleton]
      constructor
      · intro h
        exact HeightOneSpectrum.ext
          (NKLevel.unique_prime_over K hs (liesOver_Pov K 𝔭) 𝔓.isPrime (by
            rw [Ideal.map_le_iff_le_comap]; exact le_of_eq (Eq.symm h)))
      · rintro rfl; exact liesOver_Pov K 𝔭) f, Finset.sum_singleton]

/-- Grouping the primes of `K` by the prime of `F` below. -/
theorem tsum_primeK (f : PrimeK K → ℂ) (hf : Summable f) :
    Summable (fun 𝔭 : PrimeF K => ∑' y : {𝔓 : PrimeK K // EQO.belowP K 𝔓 = 𝔭}, f y.1) ∧
    ∑' 𝔓, f 𝔓 = ∑' 𝔭 : PrimeF K, ∑' y : {𝔓 : PrimeK K // EQO.belowP K 𝔓 = 𝔭}, f y.1 := by
  set e := Equiv.sigmaFiberEquiv (EQO.belowP K) with he
  have hs' : Summable (fun c : (Σ 𝔭 : PrimeF K, {𝔓 : PrimeK K // EQO.belowP K 𝔓 = 𝔭}) =>
      f (e c)) := e.summable_iff.2 hf
  refine ⟨hs'.sigma, ?_⟩
  rw [← e.tsum_eq, hs'.tsum_sigma]
  rfl

/-! ## The set `S` -/

theorem count_pow_mul (𝔮 𝔭 : PrimeF K) (n : ℕ) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) :
    (normalizedFactors (𝔭.asIdeal ^ n * I)).count 𝔮.asIdeal =
      (if 𝔮 = 𝔭 then n else 0) + (normalizedFactors I).count 𝔮.asIdeal := by
  rw [normalizedFactors_mul (pow_ne_zero _ 𝔭.ne_bot) hI, normalizedFactors_pow,
    Multiset.count_add, Multiset.count_nsmul, count_prime]
  split_ifs <;> simp

theorem pow_mem_SNorm (𝔭 : PrimeF K) : 𝔭.asIdeal ^ mD K 𝔭 ∈ SNorm K := by
  unfold mD
  split_ifs with h
  · rw [pow_two]; exact sq_mem_SNorm K 𝔭
  · rw [pow_one]; exact prime_mem_SNorm_of_not_inert K 𝔭 h

theorem pow_mul_mem_SNorm_iff (𝔭 : PrimeF K) (I : Ideal (𝓞 K.F)) :
    𝔭.asIdeal ^ mD K 𝔭 * I ∈ SNorm K ↔ I ∈ SNorm K := by
  refine ⟨fun h => ?_, fun h => mul_mem_SNorm K (pow_mem_SNorm K 𝔭) h⟩
  rw [SNorm_eq_SPaper] at h ⊢
  obtain ⟨h0, hev⟩ := h
  have hI : I ≠ ⊥ := fun hI => h0 (by rw [hI]; simp)
  refine ⟨hI, fun 𝔮 h𝔮 => ?_⟩
  have h1 := hev 𝔮 h𝔮
  rw [count_pow_mul K 𝔮 𝔭 _ hI] at h1
  by_cases hq : 𝔮 = 𝔭
  · subst hq
    have hm : mD K 𝔮 = 2 := by unfold mD; rw [if_pos (show IsInert K 𝔮 from h𝔮)]
    rw [if_pos rfl, hm] at h1
    exact (Nat.even_add.1 h1).1 even_two
  · rwa [if_neg hq, zero_add] at h1

/-- A proper ideal in `S` is divisible by some `𝔭^{mD 𝔭}`. -/
theorem exists_pow_dvd_of_mem_SNorm {I : Ideal (𝓞 K.F)} (hI : I ∈ SNorm K) (h1 : I ≠ ⊤) :
    ∃ 𝔭 : PrimeF K, 𝔭.asIdeal ^ mD K 𝔭 ∣ I := by
  rw [SNorm_eq_SPaper] at hI
  obtain ⟨h0, hev⟩ := hI
  obtain ⟨𝔭, h𝔭⟩ := exists_prime_dvd K.F h0 h1
  refine ⟨𝔭, ?_⟩
  obtain ⟨a, I', hI', -, hcount⟩ := exists_pow_decomp 𝔭.isPrime 𝔭.ne_bot h0
  have ha : mD K 𝔭 ≤ a := by
    have ha1 : 1 ≤ a := by
      rw [← hcount]
      exact Multiset.count_pos.2 ((Ideal.mem_normalizedFactors_iff h0).2
        ⟨𝔭.isPrime, Ideal.le_of_dvd h𝔭⟩)
    unfold mD
    split_ifs with hin
    · have := hev 𝔭 hin
      rw [hcount] at this
      obtain ⟨c, hc⟩ := this
      omega
    · exact ha1
  rw [hI']
  exact (pow_dvd_pow _ ha).mul_right _

end
end EQE
end PartIV
end ArithmeticRigidity
