import ArithmeticRigidity.PartIV.HeckeLevel
import ArithmeticRigidity.PartIV.HeckeChar

/-!
# `κ_p(τα/α)` depends only on `α` mod `M^j`, up to level `j`

`sOf α = τα/α`, `sOf_mem_K1M`, `kapP_congr`. No hypotheses; no issues.
-/

open NumberField NumberField.mixedEmbedding IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII FibM HaarOne PFW Loc FibP PF PFC HeightOneSpectrum FractionalIdeal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} {M : ℕ}

/-! ## The elements `τα/α` -/

/-- `s_α = τα/α`. -/
def sOf (α : 𝓞 K.K) : K.K := tau K (α : K.K) / (α : K.K)

theorem coe_ne_zero {α : 𝓞 K.K} (hα : α ≠ 0) : (α : K.K) ≠ 0 :=
  fun h => hα (RingOfIntegers.ext h)

theorem relNorm_sOf {α : 𝓞 K.K} (hα : α ≠ 0) : relNorm K (sOf α) = 1 :=
  (hilbert90 K _).2 ⟨_, coe_ne_zero hα, rfl⟩

theorem sOf_ne_zero {α : 𝓞 K.K} (hα : α ≠ 0) : sOf α ≠ 0 :=
  div_ne_zero ((_root_.map_ne_zero _).2 (coe_ne_zero hα)) (coe_ne_zero hα)

theorem count_eq_zero_of_coprime {α : 𝓞 K.K} (hα : α ≠ 0)
    (hc : IsCoprime (Ideal.span {α}) (modM K M)) {v : PrimeK K} (hv : aboveM K M v) :
    count K.K v ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K) = 0 := by
  by_contra h
  have h𝔠 : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K.K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have h1 := le_of_count_ne_zero h𝔠 h
  have h2 : Ideal.span {α} ⊔ modM K M ≤ v.asIdeal := sup_le h1 (modM_le_iff.2 hv)
  rw [Ideal.isCoprime_iff_sup_eq.1 hc] at h2
  exact v.isPrime.ne_top (top_le_iff.1 h2)

theorem aboveM_of_dvd {p : ℕ} (hp : p ∣ M) {v : PrimeK K} (hv : ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal) :
    aboveM K M v := by
  obtain ⟨c, rfl⟩ := hp
  show (((p * c : ℕ) : ℕ) : 𝓞 K.K) ∈ v.asIdeal
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hv

theorem count_span_eq (α : 𝓞 K.K) (v : PrimeK K) :
    count K.K v (spanSingleton (𝓞 K.K)⁰ (α : K.K))
      = count K.K v ((Ideal.span {α} : Ideal (𝓞 K.K)) : FI K) := by
  rw [coeIdeal_span_singleton]

theorem unitAt_sOf {α : 𝓞 K.K} (hα : α ≠ 0) (hc : IsCoprime (Ideal.span {α}) (modM K M))
    {p : ℕ} (hp : p ∣ M) : UnitAt (K := K) p (sOf α) := by
  intro v hv
  have hα' := coe_ne_zero hα
  have e : spanSingleton (𝓞 K.K)⁰ (sOf α)
      = tauI K (spanSingleton (𝓞 K.K)⁰ (α : K.K)) * (spanSingleton (𝓞 K.K)⁰ (α : K.K))⁻¹ := by
    rw [tauI_spanSingleton, spanSingleton_inv, spanSingleton_mul_spanSingleton]
    rfl
  have hs : spanSingleton (𝓞 K.K)⁰ (α : K.K) ≠ 0 := spanSingleton_ne_zero_iff.2 hα'
  rw [e, count_mul K.K v (tauI_ne_zero K hs) (inv_ne_zero hs), count_inv, count_tauI K v hs,
    count_span_eq, count_span_eq,
    count_eq_zero_of_coprime hα hc (aboveM_of_dvd hp hv),
    count_eq_zero_of_coprime hα hc (aboveM_tau.2 (aboveM_of_dvd hp hv))]
  rfl

theorem sOf_mem_K1M {α : 𝓞 K.K} (hα : α ≠ 0) (hc : IsCoprime (Ideal.span {α}) (modM K M)) :
    sOf α ∈ K1M K M :=
  ⟨relNorm_sOf hα, fun _ hq => unitAt_sOf hα hc hq⟩

/-- A cofactor: `α α' = m` with `p ∤ m`. -/
theorem exists_cofactor {α : 𝓞 K.K} (hα : α ≠ 0) (hc : IsCoprime (Ideal.span {α}) (modM K M))
    {p : ℕ} (hpp : p.Prime) (hp : p ∣ M) :
    ∃ (m : ℕ) (α' : 𝓞 K.K), ¬ p ∣ m ∧ α * α' = ((m : ℕ) : 𝓞 K.K) := by
  have hα' := coe_ne_zero hα
  obtain ⟨m, α', hm, h⟩ := exists_nat_mul_mem K hpp (inv_ne_zero hα') (fun v hv => by
    rw [← spanSingleton_inv, count_inv, count_span_eq,
      count_eq_zero_of_coprime hα hc (aboveM_of_dvd hp hv), neg_zero])
  refine ⟨m, α', hm, RingOfIntegers.ext ?_⟩
  show (α : K.K) * (α' : K.K) = ((m : ℕ) : K.K)
  rw [h]
  field_simp

/-! ## `κ_p(τα/α)` in coordinates -/

variable (𝔞) in
/-- `m · κ_p(s_α)` is multiplication by `τα · α'` on `𝔞` (`α α' = m`). -/
theorem kapP_scaled (p : ℕ) [hp : Fact p.Prime] {α α' : 𝓞 K.K} {m : ℕ} (hα : α ≠ 0)
    (hs : UnitAt (K := K) p (sOf α)) (hm : α * α' = ((m : ℕ) : 𝓞 K.K))
    (y : (𝔞 : Submodule (𝓞 K.K) K.K)) :
    ((m : ℕ) : ℤ_[p]) • (mat (kapP K 𝔞 p (sOf α))).mulVec (dg p (basisA K 𝔞) y)
      = dg p (basisA K 𝔞) ((tauO K α * α') • y) := by
  have hα' := coe_ne_zero hα
  have hm' : (α : K.K) * (α' : K.K) = (m : K.K) := by
    have := congrArg (fun z : 𝓞 K.K => (z : K.K)) hm
    simpa using this
  have hy : ((((tauO K α * α') • y : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K))
      = sOf α * ((((m : ℤ) • y : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K)) := by
    simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul, Int.cast_natCast]
    rw [← hm']
    unfold sOf
    show ((tauO K α * α' : 𝓞 K.K) : K.K) * (y : K.K) = _
    have : ((tauO K α * α' : 𝓞 K.K) : K.K) = tau K (α : K.K) * (α' : K.K) := rfl
    rw [this]
    field_simp
  have h2 : (mat (kapP K 𝔞 p (sOf α))).mulVec (dg p (basisA K 𝔞) ((m : ℤ) • y))
      = dg p (basisA K 𝔞) ((tauO K α * α') • y) :=
    kapP_spec (𝔞 := 𝔞) p (relNorm_sOf hα) hs ((m : ℤ) • y) ((tauO K α * α') • y) hy
  rw [dg_zsmul, Matrix.mulVec_smul, Int.cast_natCast] at h2
  exact h2

theorem dg_basis (p : ℕ) [Fact p.Prime] (k : IdxA K 𝔞) :
    dg p (basisA K 𝔞) (basisA K 𝔞 k) = Pi.single k 1 := by
  funext i
  simp [dg, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem norm_nat_eq_one {p : ℕ} [hp : Fact p.Prime] {m : ℕ} (hm : ¬ p ∣ m) :
    ‖((m : ℕ) : ℤ_[p])‖ = 1 := by
  rw [PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hm

variable (𝔞) in
/-- **`κ_p(τα/α)` depends only on `α` modulo `M^j`, modulo `M^j`.** -/
theorem kapP_congr (p : ℕ) [hp : Fact p.Prime] (hpM : p ∣ M) {α β : 𝓞 K.K} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hαc : IsCoprime (Ideal.span {α}) (modM K M))
    (hβc : IsCoprime (Ideal.span {β}) (modM K M)) {j : ℕ}
    (hαβ : α - β ∈ Ideal.span {(((M ^ j : ℕ) : ℕ) : 𝓞 K.K)}) (i k : IdxA K 𝔞) :
    ‖(mat (kapP K 𝔞 p (sOf α)) - mat (kapP K 𝔞 p (sOf β))) i k‖
      ≤ ‖((M : ℕ) : ℤ_[p])‖ ^ j := by
  obtain ⟨m, α', hpm, hm⟩ := exists_cofactor hα hαc hp.out hpM
  obtain ⟨n, β', hpn, hn⟩ := exists_cofactor hβ hβc hp.out hpM
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton'.1 hαβ
  set D : 𝓞 K.K := (((M ^ j : ℕ) : ℕ) : 𝓞 K.K) with hD
  have hα2 : α = β + D * δ := by rw [mul_comm, hδ]; ring
  have hτ : tauO K α = tauO K β + D * tauO K δ := by
    have := congrArg (tauO K) hα2
    rwa [map_add, map_mul, hD, map_natCast] at this
  set E : 𝓞 K.K := α' * β' * (β * tauO K δ - δ * tauO K β) with hE
  have hmI : ((n : ℕ) : 𝓞 K.K) * (tauO K α * α')
      = ((m : ℕ) : 𝓞 K.K) * (tauO K β * β') + D * E := by
    rw [← hn, ← hm, hE]
    linear_combination (β * β' * α') * hτ - (α' * tauO K β * β') * hα2
  set y : (𝔞 : Submodule (𝓞 K.K) K.K) := basisA K 𝔞 k with hy
  have hI : (n : ℤ) • ((tauO K α * α') • y)
      = (m : ℤ) • ((tauO K β * β') • y) + ((M ^ j : ℕ) : ℤ) • (E • y) := by
    rw [← Int.cast_smul_eq_zsmul (𝓞 K.K), ← Int.cast_smul_eq_zsmul (𝓞 K.K) (m : ℤ),
      ← Int.cast_smul_eq_zsmul (𝓞 K.K) ((M ^ j : ℕ) : ℤ), ← mul_smul, ← mul_smul, ← mul_smul,
      ← add_smul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, hmI]
  have h1 := kapP_scaled 𝔞 p hα (unitAt_sOf hα hαc hpM) hm y
  have h2 := kapP_scaled 𝔞 p hβ (unitAt_sOf hβ hβc hpM) hn y
  have h3 := congrArg (dg p (basisA K 𝔞)) hI
  rw [dg_add, dg_zsmul, dg_zsmul, dg_zsmul, ← h1, ← h2, hy, dg_basis] at h3
  have h4 := congrFun h3 i
  simp only [Matrix.mulVec_single_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_natCast, Matrix.col_apply] at h4
  have key : ((n : ℕ) : ℤ_[p]) * ((m : ℕ) : ℤ_[p]) *
        (mat (kapP K 𝔞 p (sOf α)) - mat (kapP K 𝔞 p (sOf β))) i k
      = (((M ^ j : ℕ) : ℕ) : ℤ_[p]) * dg p (basisA K 𝔞) (E • basisA K 𝔞 k) i := by
    rw [Matrix.sub_apply]
    linear_combination h4
  have hnorm := congrArg (fun z : ℤ_[p] => ‖z‖) key
  simp only [norm_mul, norm_nat_eq_one hpm, norm_nat_eq_one hpn, one_mul] at hnorm
  rw [hnorm]
  have e : ‖(((M ^ j : ℕ) : ℕ) : ℤ_[p])‖ = ‖((M : ℕ) : ℤ_[p])‖ ^ j := by
    push_cast; rw [norm_pow]
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

end

end Hecke
end PartIV
end ArithmeticRigidity
