/-
# Part IV, Proposition `nc:prop:F`, Step 2: the groups `𝒥^{(M)}`, `𝒢^{(M)}` and the ideals
`τ𝔓/𝔓`

Paper: `hexagon/part4.tex`, lines 2585-2589. No hypotheses; axioms `propext`,
`Classical.choice`, `Quot.sound`.

* `aboveM K M 𝔓`: the prime `𝔓` of `K` divides `M`; `aboveM_tau`.
* `JM K M` (`𝒥^{(M)}`): the ideals of `𝒥` (`PF.JGrp`) prime to `M`;
  `GM K M = 𝒥^{(M)} / (𝒫¹ ∩ 𝒥^{(M)})` (`𝒢^{(M)}`; `𝒫¹ ∩ 𝒥^{(M)} = 𝒫^{1,(M)}`), `finite_GM`
  (it embeds in `𝒢`, `GM_to_GGrp_injective`).
* `tp K 𝔓 = τ𝔓/𝔓`, `count_tp`; `tpM` (as an element of `𝒥^{(M)}` for `𝔓 ∤ M`), `gOf K M 𝔓`
  (its class in `𝒢^{(M)}`; `1` for `𝔓 ∣ M`), `gOf_tau : [τ(τ𝔓)/τ𝔓] = [τ𝔓/𝔓]⁻¹`.
* `JkM K M I k = ∏_{𝔓 ∈ I} (τ𝔓/𝔓)^{k_𝔓}` (`𝔍'(i')` of the paper) for a finite set `I` of primes
  not dividing `M`, with its exponents (`count_Jk_tau`, `count_Jk_self`, `count_Jk_other`) and
  its class (`mk_JkM`).
-/
import ArithmeticRigidity.PartIV.PFHilbert

open NumberField
open scoped nonZeroDivisors Classical

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFC

open PartIII PF IsDedekindDomain HeightOneSpectrum FractionalIdeal

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (M : ℕ)

/-- The prime `𝔓` of `K` divides `M`. -/
def aboveM (𝔓 : PrimeK K) : Prop := ((M : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal

variable {K M}

theorem aboveM_tau {𝔓 : PrimeK K} : aboveM K M (tauPrime K 𝔓) ↔ aboveM K M 𝔓 := by
  unfold aboveM
  rw [mem_tauPrime, map_natCast]

theorem unit_ne_zero (J : (FI K)ˣ) : (J : FI K) ≠ 0 := J.ne_zero

theorem count_unit_mul (𝔓 : PrimeK K) (J J' : (FI K)ˣ) :
    count K.K 𝔓 ((J * J' : (FI K)ˣ) : FI K) = count K.K 𝔓 (J : FI K) + count K.K 𝔓 (J' : FI K) := by
  rw [Units.val_mul, count_mul K.K 𝔓 J.ne_zero J'.ne_zero]

theorem count_unit_inv (𝔓 : PrimeK K) (J : (FI K)ˣ) :
    count K.K 𝔓 ((J⁻¹ : (FI K)ˣ) : FI K) = -count K.K 𝔓 (J : FI K) := by
  rw [Units.val_inv_eq_inv_val, count_inv]

variable (K)

/-- `v_𝔓` as a homomorphism on the group of invertible fractional ideals. -/
def countHom (𝔓 : PrimeK K) : (FI K)ˣ →* Multiplicative ℤ where
  toFun J := Multiplicative.ofAdd (count K.K 𝔓 (J : FI K))
  map_one' := by rw [Units.val_one, count_one]; rfl
  map_mul' J J' := by rw [count_unit_mul, ofAdd_add]

variable (M)

/-- `𝒥^{(M)}`: the ideals of `𝒥` prime to `M`. -/
def JM : Subgroup (FI K)ˣ where
  carrier := {J | J ∈ JGrp K ∧ ∀ 𝔓 : PrimeK K, aboveM K M 𝔓 → count K.K 𝔓 (J : FI K) = 0}
  one_mem' := ⟨one_mem _, fun 𝔓 _ => by rw [Units.val_one, count_one]⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun 𝔓 h𝔓 => by
    rw [count_unit_mul, ha.2 𝔓 h𝔓, hb.2 𝔓 h𝔓, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun 𝔓 h𝔓 => by
    rw [count_unit_inv, ha.2 𝔓 h𝔓, neg_zero]⟩

variable {K M}

theorem mem_JM {J : (FI K)ˣ} : J ∈ JM K M ↔
    J ∈ JGrp K ∧ ∀ 𝔓 : PrimeK K, aboveM K M 𝔓 → count K.K 𝔓 (J : FI K) = 0 := Iff.rfl

theorem JM_le : JM K M ≤ JGrp K := fun _ h => h.1

variable (K M)

/-- `𝒢^{(M)} = 𝒥^{(M)} / 𝒫^{1,(M)}`, with `𝒫^{1,(M)} = 𝒫¹ ∩ 𝒥^{(M)}`. -/
abbrev GM : Type := JM K M ⧸ (P1 K).subgroupOf (JM K M)

theorem P1M_le_comap : (P1 K).subgroupOf (JM K M)
    ≤ Subgroup.comap (Subgroup.inclusion (JM_le (K := K) (M := M))) ((P1 K).subgroupOf (JGrp K)) := by
  intro x hx
  rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
  exact Subgroup.mem_subgroupOf.1 hx

instance commGroup_JM : CommGroup (JM K M) := Subgroup.toCommGroup _

instance commGroup_GM : CommGroup (GM K M) := QuotientGroup.Quotient.commGroup _

/-- `𝒢^{(M)} → 𝒢`. -/
def GM_to_GGrp : GM K M →* GGrp K :=
  QuotientGroup.map _ _ (Subgroup.inclusion (JM_le (K := K) (M := M))) (P1M_le_comap K M)

theorem GM_to_GGrp_injective : Function.Injective (GM_to_GGrp K M) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using QuotientGroup.induction_on with
  | H J =>
    have h1 : GM_to_GGrp K M (QuotientGroup.mk J)
        = QuotientGroup.mk (Subgroup.inclusion (JM_le (K := K) (M := M)) J) := rfl
    rw [h1, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hg
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hg)

/-- `𝒢^{(M)}` is finite (it embeds in `𝒢`). -/
instance finite_GM : Finite (GM K M) := Finite.of_injective _ (GM_to_GGrp_injective K M)

/-! ## The ideals `τ𝔓/𝔓` -/

/-- The prime `𝔓` as an invertible fractional ideal. -/
def primeU (𝔓 : PrimeK K) : (FI K)ˣ :=
  Units.mk0 (𝔓.asIdeal : FI K) (coeIdeal_ne_zero.2 𝔓.ne_bot)

/-- `τ𝔓/𝔓`. -/
def tp (𝔓 : PrimeK K) : (FI K)ˣ := tauDiv K (primeU K 𝔓)

theorem tp_mem_JGrp (𝔓 : PrimeK K) : tp K 𝔓 ∈ JGrp K := tauDiv_mem K _

/-- The exponents of `τ𝔓/𝔓`. -/
theorem count_tp (𝔓 𝔔 : PrimeK K) :
    count K.K 𝔔 (tp K 𝔓 : FI K)
      = (if tauPrime K 𝔓 = 𝔔 then 1 else 0) - (if 𝔓 = 𝔔 then 1 else 0) := by
  have h : (tp K 𝔓 : FI K) = ((tauPrime K 𝔓).asIdeal : FI K) * ((𝔓.asIdeal : FI K))⁻¹ := by
    show ((tauU K (primeU K 𝔓) / primeU K 𝔓 : (FI K)ˣ) : FI K) = _
    rw [Units.val_div_eq_div_val, coe_tauU, div_eq_mul_inv, coe_tauPrime]
    rfl
  rw [h, count_mul K.K 𝔔 (coeIdeal_ne_zero.2 (tauPrime K 𝔓).ne_bot)
    (inv_ne_zero (coeIdeal_ne_zero.2 𝔓.ne_bot)), count_inv, count_maximal, count_maximal]
  ring

variable {K M}

theorem tp_mem_JM {𝔓 : PrimeK K} (h : ¬ aboveM K M 𝔓) : tp K 𝔓 ∈ JM K M := by
  refine ⟨tp_mem_JGrp K 𝔓, fun 𝔔 h𝔔 => ?_⟩
  rw [count_tp]
  have h1 : tauPrime K 𝔓 ≠ 𝔔 := fun e => h (aboveM_tau.1 (e ▸ h𝔔))
  have h2 : 𝔓 ≠ 𝔔 := fun e => h (e ▸ h𝔔)
  rw [if_neg h1, if_neg h2, sub_zero]

variable (K M)

/-- `τ𝔓/𝔓` as an element of `𝒥^{(M)}`, for `𝔓 ∤ M`. -/
def tpM (𝔓 : PrimeK K) (h : ¬ aboveM K M 𝔓) : JM K M := ⟨tp K 𝔓, tp_mem_JM h⟩

/-- The class of `τ𝔓/𝔓` in `𝒢^{(M)}` (and `1` if `𝔓 ∣ M`). -/
def gOf (𝔓 : PrimeK K) : GM K M :=
  if h : ¬ aboveM K M 𝔓 then QuotientGroup.mk (tpM K M 𝔓 h) else 1

variable {K M}

theorem tp_tau (𝔓 : PrimeK K) : tp K (tauPrime K 𝔓) = (tp K 𝔓)⁻¹ := by
  apply Units.ext
  apply eq_of_count_eq K (unit_ne_zero _) (unit_ne_zero _)
  intro 𝔔
  rw [count_unit_inv, count_tp, count_tp, tauPrime_tauPrime]
  ring

/-- `[τ(τ𝔓)/τ𝔓] = [τ𝔓/𝔓]⁻¹`. -/
theorem gOf_tau (𝔓 : PrimeK K) : gOf K M (tauPrime K 𝔓) = (gOf K M 𝔓)⁻¹ := by
  unfold gOf
  by_cases h : aboveM K M 𝔓
  · rw [dif_neg (not_not.2 h), dif_neg (not_not.2 (aboveM_tau.2 h)), inv_one]
  · rw [dif_pos h, dif_pos (fun h' => h (aboveM_tau.1 h')), ← QuotientGroup.mk_inv]
    congr 1
    exact Subtype.ext (tp_tau 𝔓)

/-! ## The ideals `∏ (τ𝔓/𝔓)^{k_𝔓}` -/

variable (K M)

/-- `𝔍'(k) = ∏_{𝔓 ∈ I} (τ𝔓/𝔓)^{k_𝔓}`, as an element of `𝒥^{(M)}`. -/
def JkM (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (k : I → ℤ) : JM K M :=
  ∏ i : I, tpM K M i.1 (hI i.1 i.2) ^ k i

variable {K M}

theorem mk_JkM (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (k : I → ℤ) :
    (QuotientGroup.mk (JkM K M I hI k) : GM K M) = ∏ i : I, gOf K M i.1 ^ k i := by
  unfold JkM
  rw [← QuotientGroup.mk'_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, QuotientGroup.mk'_apply, gOf, dif_pos (hI i.1 i.2)]

theorem count_JkM (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (k : I → ℤ)
    (𝔔 : PrimeK K) :
    count K.K 𝔔 (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K)
      = ∑ i : I, k i * ((if tauPrime K i.1 = 𝔔 then 1 else 0) - (if i.1 = 𝔔 then 1 else 0)) := by
  have h1 : ((JkM K M I hI k : JM K M) : (FI K)ˣ) = ∏ i : I, tp K i.1 ^ k i := by
    unfold JkM
    rw [← Subgroup.coe_subtype, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow]; rfl
  have h2 := congrArg (countHom K 𝔔) h1
  rw [map_prod] at h2
  have h3 : count K.K 𝔔 (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K)
      = Multiplicative.toAdd (countHom K 𝔔 ((JkM K M I hI k : JM K M) : (FI K)ˣ)) := rfl
  rw [h3, h2, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zpow, toAdd_zpow, smul_eq_mul]
  congr 1
  exact count_tp K i.1 𝔔

/-- `v_{τ𝔓}(𝔍'(k)) = k_𝔓` for `𝔓 ∈ I`, if `I` contains no pair `𝔓, τ𝔓`. -/
theorem count_Jk_tau (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓)
    (hτ : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I) (k : I → ℤ) (i : I) :
    count K.K (tauPrime K i.1) (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K) = k i := by
  rw [count_JkM, Finset.sum_eq_single i]
  · have : i.1 ≠ tauPrime K i.1 := fun e => hτ i.1 i.2 (e ▸ i.2)
    rw [if_pos rfl, if_neg this]; ring
  · intro j _ hj
    have h1 : tauPrime K j.1 ≠ tauPrime K i.1 := fun e =>
      hj (Subtype.ext ((tauPrimeEquiv K).injective e))
    have h2 : j.1 ≠ tauPrime K i.1 := fun e => hτ i.1 i.2 (e ▸ j.2)
    rw [if_neg h1, if_neg h2]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `v_𝔓(𝔍'(k)) = -k_𝔓` for `𝔓 ∈ I`. -/
theorem count_Jk_self (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓)
    (hτ : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I) (k : I → ℤ) (i : I) :
    count K.K i.1 (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K) = -k i := by
  rw [count_JkM, Finset.sum_eq_single i]
  · have : tauPrime K i.1 ≠ i.1 := fun e => hτ i.1 i.2 (e.symm ▸ i.2)
    rw [if_pos rfl, if_neg this]; ring
  · intro j _ hj
    have h1 : tauPrime K j.1 ≠ i.1 := fun e => hτ j.1 j.2 (e.symm ▸ i.2)
    have h2 : j.1 ≠ i.1 := fun e => hj (Subtype.ext e)
    rw [if_neg h1, if_neg h2]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `v_𝔔(𝔍'(k)) = 0` if neither `𝔔` nor `τ𝔔` is in `I`. -/
theorem count_Jk_other (I : Finset (PrimeK K)) (hI : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (k : I → ℤ)
    {𝔔 : PrimeK K} (h1 : 𝔔 ∉ I) (h2 : tauPrime K 𝔔 ∉ I) :
    count K.K 𝔔 (((JkM K M I hI k : JM K M) : (FI K)ˣ) : FI K) = 0 := by
  rw [count_JkM]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e1 : tauPrime K i.1 ≠ 𝔔 := fun e => h2 (by rw [← e, tauPrime_tauPrime]; exact i.2)
  have e2 : i.1 ≠ 𝔔 := fun e => h1 (e ▸ i.2)
  rw [if_neg e1, if_neg e2]; ring

end
end PFC
end PartIV
end ArithmeticRigidity
