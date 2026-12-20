/-
# Part IV, Section `nc:sec:EQ`: the prime sum over `𝒬_γ` (`EQI.PrimeSum`, proved from (H))

See the header of `EQEFinal.lean`. Here, from `HeckeL K.K` and `HeckeZeta K.K`:

* `classSum`: `∑_{𝔓 : γ_𝔓 = δ} N𝔓^{-s} = |𝒢|⁻¹ log(1/(s-1)) + A_δ(s)` (orthogonality on `𝒢`);
* **`primeSum : PrimeSum K γ`** for every `γ ∈ 𝒢` (also `γ = 1`): the primes `𝔓` of `K` with
  `γ_𝔓 ∈ {γ, γ⁻¹}` are the two primes above each `𝔭 ∈ 𝒬_γ`, of norm `N𝔭`, and some primes above
  primes of `F` that do not split, whose contribution is holomorphic on `Re s > 3/4`.
-/
import ArithmeticRigidity.PartIV.EQEChar
import ArithmeticRigidity.PartIV.LemGFibre

open Filter Topology NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## The classes `γ_𝔓 = δ` -/

theorem summable_ite_nP (p : PrimeK K → Prop) [DecidablePred p] {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔓 : PrimeK K => if p 𝔓 then nP K.K 𝔓 s else 0) := by
  refine Summable.of_norm_bounded (summable_prime_rpow K.K hs) (fun 𝔓 => ?_)
  split_ifs
  · rw [norm_nP]
  · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- **The primes of `K` in a class of `𝒢`**:
`∑_{γ_𝔓 = δ} N𝔓^{-s} = |𝒢|⁻¹ log(1/(s-1)) + A_δ(s)`. -/
theorem classSum {α : Type} [AddCommGroup α] [Finite α] (e : Ggrp K → α)
    (he : ∀ g h : Ggrp K, e (g * h) = e g + e h) (hbij : Function.Bijective e)
    (hL : HeckeL K.K) (hZ : HeckeZeta K.K) (δ : Ggrp K) :
    ∃ A : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ A s) ∧ ∀ s : ℂ, 1 < s.re →
      ∑' 𝔓 : PrimeK K, (if gammaP K 𝔓 = δ then nP K.K 𝔓 s else 0) =
        (1 / (Nat.card (Ggrp K) : ℂ)) * (-Complex.log (s - 1)) + A s := by
  have : Fintype α := Fintype.ofFinite _
  choose E hEa hE using charSum K e he hbij.2 hL hZ
  have hcard : (Fintype.card α : ℂ) = (Nat.card (Ggrp K) : ℂ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective e hbij)]
  have hc0 : (Nat.card (Ggrp K) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine ⟨fun s => (1 / (Nat.card (Ggrp K) : ℂ)) *
      ∑ ψ : AddChar α ℂ, (ψ (e δ))⁻¹ * E ψ s,
    fun s hs => analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun ψ _ =>
      analyticAt_const.mul (hEa ψ s hs)), fun s hs => ?_⟩
  -- orthogonality
  have horth : ∀ 𝔓 : PrimeK K, (if gammaP K 𝔓 = δ then nP K.K 𝔓 s else 0) =
      (1 / (Nat.card (Ggrp K) : ℂ)) * ∑ ψ : AddChar α ℂ,
        (ψ (e δ))⁻¹ * (ψ (e (gammaP K 𝔓)) * nP K.K 𝔓 s) := by
    intro 𝔓
    have h1 := AddChar.sum_apply_eq_ite (e (gammaP K 𝔓) - e δ : α)
    have h2 : ∑ ψ : AddChar α ℂ, (ψ (e δ))⁻¹ * (ψ (e (gammaP K 𝔓)) * nP K.K 𝔓 s) =
        (∑ ψ : AddChar α ℂ, ψ (e (gammaP K 𝔓) - e δ)) * nP K.K 𝔓 s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [AddChar.map_sub_eq_div]; ring
    rw [h2, h1, hcard]
    by_cases h : gammaP K 𝔓 = δ
    · rw [if_pos h, if_pos (by rw [h, sub_self])]
      field_simp
    · rw [if_neg h, if_neg (fun h0 => h (hbij.1 (sub_eq_zero.1 h0)))]
      ring
  rw [tsum_congr horth, tsum_mul_left, Summable.tsum_finsetSum, ← mul_add]
  · congr 1
    have h3 : ∀ ψ : AddChar α ℂ,
        ∑' 𝔓 : PrimeK K, (ψ (e δ))⁻¹ * (ψ (e (gammaP K 𝔓)) * nP K.K 𝔓 s)
        = (if ψ = 0 then -Complex.log (s - 1) else 0) + (ψ (e δ))⁻¹ * E ψ s := by
      intro ψ
      rw [tsum_mul_left, hE ψ s hs, mul_add]
      congr 1
      by_cases hψ : ψ = 0
      · rw [if_pos hψ, hψ, AddChar.zero_apply, inv_one, one_mul]
      · rw [if_neg hψ, mul_zero]
    rw [Finset.sum_congr rfl fun ψ _ => h3 ψ, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  · intro ψ _
    refine Summable.mul_left _ ?_
    have := summable_prime_term (k := K.K) (υ := ups K e ψ) (fun I _ => (norm_ups K e ψ I).le) hs
    exact this.congr fun 𝔓 => by rw [ups_prime]

/-! ## The primes above `𝒬_γ` -/

theorem gammaP_conjPrime (𝔓 : PrimeK K) : gammaP K (LemX.conjPrime 𝔓) = (gammaP K 𝔓)⁻¹ := by
  unfold gammaP
  rw [← phi_tauU]
  congr 1
  apply Units.ext
  rw [coe_tauU, coe_uI, coe_uI, tauFI_coeIdeal, conjI_eq]
  rfl

/-- At a split prime, both primes above have `γ_𝔓 ∈ {γ, γ⁻¹}` iff `𝔭 ∈ 𝒬_γ`. -/
theorem mem_Qset_iff_of_split {𝔭 : PrimeF K} (hs : IsSplitPrime K 𝔭) (γ : Ggrp K) :
    ((gammaP K (pi1 K 𝔭) = γ ∨ gammaP K (pi1 K 𝔭) = γ⁻¹) ↔ 𝔭 ∈ Qset K γ) ∧
    ((gammaP K (pi2 K 𝔭) = γ ∨ gammaP K (pi2 K 𝔭) = γ⁻¹) ↔ 𝔭 ∈ Qset K γ) := by
  obtain ⟨hne, hov, -, -⟩ := pi_spec K hs
  have ho1 : LiesOver K (pi1 K 𝔭) 𝔭 := (hov _).2 (Or.inl rfl)
  have ho2 : LiesOver K (pi2 K 𝔭) 𝔭 := (hov _).2 (Or.inr rfl)
  have hc : LemX.conjPrime (pi1 K 𝔭) = pi2 K 𝔭 := by
    rcases (hov _).1 (LemX.conjPrime_liesOver ho1) with h | h
    · exact absurd h.symm (Asm2.conjPrime_ne_of_split hs ho1)
    · exact h
  have hg : gammaP K (pi2 K 𝔭) = (gammaP K (pi1 K 𝔭))⁻¹ := by rw [← hc, gammaP_conjPrime]
  have h12 : (gammaP K (pi2 K 𝔭) = γ ∨ gammaP K (pi2 K 𝔭) = γ⁻¹) ↔
      (gammaP K (pi1 K 𝔭) = γ ∨ gammaP K (pi1 K 𝔭) = γ⁻¹) := by
    rw [hg]
    constructor
    · rintro (h | h)
      · exact Or.inr ((inv_eq_iff_eq_inv (G := Ggrp K)).1 h)
      · exact Or.inl (inv_injective h)
    · rintro (h | h)
      · exact Or.inr (congrArg _ h)
      · exact Or.inl ((inv_eq_iff_eq_inv (G := Ggrp K)).2 h)
  have h1 : (gammaP K (pi1 K 𝔭) = γ ∨ gammaP K (pi1 K 𝔭) = γ⁻¹) ↔ 𝔭 ∈ Qset K γ := by
    constructor
    · intro h
      exact ⟨pi1 K 𝔭, ho1, LemG.not_stable_of_split hs ho1, h⟩
    · rintro ⟨𝔓, ho, -, h⟩
      rcases (hov 𝔓).1 ho with rfl | rfl
      · exact h
      · exact h12.1 h
  exact ⟨h1, h12.trans h1⟩

/-- `N𝔓^{-σ} ≤ uB` for the prime above a prime that does not split, `σ > 3/4`. -/
theorem norm_nP_Pov_le {𝔭 : PrimeF K} (hsp : ¬ IsSplitPrime K 𝔭) {s : ℂ} (hs : 3 / 4 < s.re) :
    ‖nP K.K (Pov K 𝔭) s‖ ≤ uB K 𝔭 := by
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℕ) := by exact_mod_cast two_le_absNorm K.F 𝔭
  have h32 : 0 ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  rw [norm_nP]
  unfold uB
  split_ifs with hram
  · have := rpow_le_three_quarters K.K (Pov K 𝔭) hs.le
    linarith
  · have hin : IsInert K 𝔭 := by
      by_contra hin; exact hram (isRam_of_not_prime K hsp hin)
    have hsq : (((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ)) ^ 2 ≤
        ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ) := by
      exact_mod_cast sq_le_absNorm_of_inert K hin
    have : ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ) ^ (-s.re) ≤
        ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc ((Ideal.absNorm (Pov K 𝔭).asIdeal : ℕ) : ℝ) ^ (-s.re)
          ≤ ((((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ)) ^ 2) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
        _ = ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (2 * -s.re) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith

/-- The contribution of the primes that do not split. -/
def nsTerm (γ : Ggrp K) (𝔭 : PrimeF K) (s : ℂ) : ℂ :=
  if IsSplitPrime K 𝔭 then 0 else
    if gammaP K (Pov K 𝔭) = γ ∨ gammaP K (Pov K 𝔭) = γ⁻¹ then nP K.K (Pov K 𝔭) s else 0

theorem norm_nsTerm_le (γ : Ggrp K) (𝔭 : PrimeF K) {s : ℂ} (hs : 3 / 4 < s.re) :
    ‖nsTerm K γ 𝔭 s‖ ≤ uB K 𝔭 := by
  have h0 : 0 ≤ uB K 𝔭 := by
    unfold uB
    have : 0 ≤ ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    split_ifs <;> linarith
  unfold nsTerm
  split_ifs with h1 h2
  · rw [norm_zero]; exact h0
  · exact norm_nP_Pov_le K h1 hs
  · rw [norm_zero]; exact h0

theorem differentiableOn_nsSum (γ : Ggrp K) :
    DifferentiableOn ℂ (fun s => ∑' 𝔭 : PrimeF K, nsTerm K γ 𝔭 s) {s : ℂ | 3 / 4 < s.re} := by
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_uB K) (fun 𝔭 => ?_)
    (isOpen_re_gt _) (fun 𝔭 _ hs => norm_nsTerm_le K γ 𝔭 hs)
  unfold nsTerm
  split_ifs
  · exact differentiableOn_const _
  · exact (differentiable_nP K.K _).differentiableOn
  · exact differentiableOn_const _

/-- The term of the sum over the primes of `K` with `γ_𝔓 ∈ {γ, γ⁻¹}`. -/
def gTerm (γ : Ggrp K) (s : ℂ) (𝔓 : PrimeK K) : ℂ :=
  if gammaP K 𝔓 = γ ∨ gammaP K 𝔓 = γ⁻¹ then nP K.K 𝔓 s else 0

/-- **`EQI.PrimeSum K γ`**, from (H) for the characters of `𝒢` and for `ζ_K`. -/
theorem primeSum (hL : HeckeL K.K) (hZ : HeckeZeta K.K) (γ : Ggrp K) : PrimeSum K γ := by
  obtain ⟨A1, hA1, hT1⟩ := classSum K (α := Additive (Ggrp K)) Additive.ofMul (fun g h => ofMul_mul g h)
    Additive.ofMul.bijective hL hZ γ
  obtain ⟨A2, hA2, hT2⟩ := classSum K (α := Additive (Ggrp K)) Additive.ofMul (fun g h => ofMul_mul g h)
    Additive.ofMul.bijective hL hZ γ⁻¹
  set NS : ℂ → ℂ := fun s => ∑' 𝔭 : PrimeF K, nsTerm K γ 𝔭 s with hNS
  have hNSa : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ NS s := fun s hs =>
    (differentiableOn_nsSum K γ).analyticAt
      ((isOpen_re_gt _).mem_nhds (by show 3 / 4 < s.re; linarith))
  refine ⟨fun s => (1 / 2 : ℂ) * (A1 s + (if γ = γ⁻¹ then 0 else A2 s) - NS s), fun s hs => ?_,
    fun s hs => ?_⟩
  · refine analyticAt_const.mul (((hA1 s hs).add ?_).sub (hNSa s hs))
    split_ifs
    · exact analyticAt_const
    · exact hA2 s hs
  -- the sum over the primes of `K` with `γ_𝔓 ∈ {γ, γ⁻¹}`, in two ways
  have hfs : Summable (gTerm K γ s) :=
    summable_ite_nP K (fun 𝔓 => gammaP K 𝔓 = γ ∨ gammaP K 𝔓 = γ⁻¹) hs
  -- first way: classes
  have hway1 : ∑' 𝔓, gTerm K γ s 𝔓 = ∑' 𝔓 : PrimeK K, (if gammaP K 𝔓 = γ then nP K.K 𝔓 s else 0) +
      (if γ = γ⁻¹ then 0 else
        ∑' 𝔓 : PrimeK K, (if gammaP K 𝔓 = γ⁻¹ then nP K.K 𝔓 s else 0)) := by
    by_cases hγ : γ = γ⁻¹
    · rw [if_pos hγ, add_zero]
      refine tsum_congr fun 𝔓 => ?_
      simp only [gTerm, ← hγ, or_self]
    · rw [if_neg hγ, ← (summable_ite_nP K (fun 𝔓 => gammaP K 𝔓 = γ) hs).tsum_add
        (summable_ite_nP K (fun 𝔓 => gammaP K 𝔓 = γ⁻¹) hs)]
      refine tsum_congr fun 𝔓 => ?_
      simp only [gTerm]
      by_cases h1 : gammaP K 𝔓 = γ
      · have h2 : gammaP K 𝔓 ≠ γ⁻¹ := fun h => hγ (h1.symm.trans h)
        simp [h1, hγ]
      · by_cases h2 : gammaP K 𝔓 = γ⁻¹ <;> simp [h1, h2, Ne.symm hγ]
  -- second way: fibres over the primes of `F`
  have hfib : ∀ 𝔭 : PrimeF K, ∑' y : {𝔓 : PrimeK K // EQO.belowP K 𝔓 = 𝔭}, gTerm K γ s y.1 =
      2 * (Qset K γ).indicator (fun 𝔭 => uP K 𝔭 s) 𝔭 + nsTerm K γ 𝔭 s := by
    intro 𝔭
    rw [fibre_sum K (gTerm K γ s) 𝔭]
    by_cases hsp : IsSplitPrime K 𝔭
    · have hns : nsTerm K γ 𝔭 s = 0 := by unfold nsTerm; rw [if_pos hsp]
      rw [if_pos hsp, hns, add_zero]
      obtain ⟨-, -, hn1, hn2⟩ := pi_spec K hsp
      obtain ⟨hq1, hq2⟩ := mem_Qset_iff_of_split K hsp γ
      have e1 : nP K.K (pi1 K 𝔭) s = uP K 𝔭 s := by unfold nP uP; rw [hn1]
      have e2 : nP K.K (pi2 K 𝔭) s = uP K 𝔭 s := by unfold nP uP; rw [hn2]
      unfold gTerm
      by_cases hq : 𝔭 ∈ Qset K γ
      · rw [if_pos (hq1.2 hq), if_pos (hq2.2 hq), Set.indicator_of_mem hq, e1, e2]; ring
      · rw [if_neg (fun h => hq (hq1.1 h)), if_neg (fun h => hq (hq2.1 h)),
          Set.indicator_of_notMem hq]; ring
    · have hns : nsTerm K γ 𝔭 s = gTerm K γ s (Pov K 𝔭) := by
        unfold nsTerm gTerm; rw [if_neg hsp]
      have hq : 𝔭 ∉ Qset K γ := fun h => hsp (isSplit_of_mem_Qset K h)
      rw [if_neg hsp, hns, Set.indicator_of_notMem hq, mul_zero, zero_add]
  have hQs : Summable (fun 𝔭 : PrimeF K => (Qset K γ).indicator (fun 𝔭 => uP K 𝔭 s) 𝔭) := by
    refine Summable.indicator (Summable.of_norm ?_) _
    simp only [norm_uP]
    exact EQI.summable_prime_rpow K hs
  have hnss : Summable (fun 𝔭 : PrimeF K => nsTerm K γ 𝔭 s) :=
    Summable.of_norm_bounded (summable_uB K) (fun 𝔭 => norm_nsTerm_le K γ 𝔭 (by linarith))
  have hway2 : ∑' 𝔓, gTerm K γ s 𝔓 = 2 * ∑' 𝔭 : Qset K γ, uP K 𝔭.1 s + NS s := by
    rw [(tsum_primeK K (gTerm K γ s) hfs).2, tsum_congr hfib, (hQs.mul_left 2).tsum_add hnss, tsum_mul_left,
      tsum_subtype (Qset K γ) (fun 𝔭 => uP K 𝔭 s)]
  rw [hway1, hT1 s hs] at hway2
  have hc0 : (Nat.card (Ggrp K) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hk : (kappaG K γ : ℂ) = (if γ = γ⁻¹ then 1 else 2) / (2 * (Nat.card (Ggrp K) : ℂ)) := by
    unfold kappaG; push_cast; split_ifs <;> simp
  rw [hk]
  show ∑' 𝔭 : Qset K γ, uP K 𝔭.1 s =
    (if γ = γ⁻¹ then 1 else 2) / (2 * (Nat.card (Ggrp K) : ℂ)) * -Complex.log (s - 1) +
      (1 / 2 : ℂ) * (A1 s + (if γ = γ⁻¹ then 0 else A2 s) - NS s)
  by_cases hγ : γ = γ⁻¹
  · simp only [if_pos hγ] at hway2 ⊢
    have : ∑' 𝔭 : Qset K γ, uP K 𝔭.1 s = (1 / 2 : ℂ) *
        (1 / (Nat.card (Ggrp K) : ℂ) * -Complex.log (s - 1) + A1 s + 0 - NS s) := by
      linear_combination (-1 / 2 : ℂ) * hway2
    rw [this]; field_simp; ring
  · simp only [if_neg hγ] at hway2 ⊢
    rw [hT2 s hs] at hway2
    have : ∑' 𝔭 : Qset K γ, uP K 𝔭.1 s = (1 / 2 : ℂ) *
        (1 / (Nat.card (Ggrp K) : ℂ) * -Complex.log (s - 1) + A1 s +
          (1 / (Nat.card (Ggrp K) : ℂ) * -Complex.log (s - 1) + A2 s) - NS s) := by
      linear_combination (-1 / 2 : ℂ) * hway2
    rw [this]; field_simp; ring

end
end EQE
end PartIV
end ArithmeticRigidity
