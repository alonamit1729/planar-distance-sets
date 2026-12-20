/-
# Part IV, Lemma `nc:lem:hasse`(b) and the first half of (c)

Paper: `hexagon/part4.tex`, Lemma `nc:lem:hasse`. See the header of `EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`), from (N) (`LocalSymbols`,
`SymbolProductFormula`):

* `inert_norm_iff_even`: at a prime `v` that is neither split nor ramified, `a ∈ 𝒪_F ∖ {0}` is a
  local norm if and only if `v(a)` is even;
* `hasseB : LemHasseB K`: **Lemma `nc:lem:hasse`(b)**, `χ((ν)) = η_Ram(ν) sgn_E(ν)`;
* `hasseC1`: if `r = 0`, then `χ((ν)) = sgn_E(ν)`, `sgn_E` is trivial on the units, and `e` is
  even (the first three assertions of `LemHasseC`).
-/
import ArithmeticRigidity.PartIV.EQOLemmas
import ArithmeticRigidity.PartIV.EQOHasse

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- `|a|_v = q_v^{-v(a)}` for `a ∈ 𝒪_F ∖ {0}` (in the value group `exp ℤ`). -/
theorem valued_coe_int (v : PrimeF K) {a : 𝓞 K.F} (ha : a ≠ 0) :
    Valued.v (((a : 𝓞 K.F) : K.F) : v.adicCompletion K.F) =
      WithZero.exp (-(vcount K v (Ideal.span {a}) : ℤ)) := by
  rw [v.valuedAdicCompletion_eq_valuation']
  show v.valuation K.F (algebraMap (𝓞 K.F) K.F a) = _
  rw [v.valuation_of_algebraMap, v.intValuation_apply, v.intValuationDef_if_neg ha]
  rfl

theorem vcount_eq_zero (v : PrimeF K) {a : 𝓞 K.F} (ha : a ∉ v.asIdeal) :
    vcount K v (Ideal.span {a}) = 0 := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ zero_mem _)
  have h1 : v.intValuation a = 1 := (v.intValuation_eq_one_iff_mem_primeCompl a).2 ha
  rw [v.intValuation_apply, v.intValuationDef_if_neg ha0, ← WithZero.exp_zero,
    WithZero.exp_inj] at h1
  have : ((vcount K v (Ideal.span {a}) : ℕ) : ℤ) = 0 := by
    unfold vcount; omega
  exact_mod_cast this

/-- At a prime that is neither split nor ramified, `a` is a local norm iff `v(a)` is even. -/
theorem inert_norm_iff_even (hLS : LocalSymbols K) {v : PrimeF K} (hv : IsInertP K v) {a : 𝓞 K.F}
    (ha : a ≠ 0) : IsLocalNorm K v (((a : 𝓞 K.F) : K.F) : v.adicCompletion K.F) ↔
      Even (vcount K v (Ideal.span {a})) := by
  have ha' : (((a : 𝓞 K.F) : K.F) : v.adicCompletion K.F) ≠ 0 :=
    coe_ne_zero K v (by exact_mod_cast ha)
  rw [(hLS v).2.1 hv.1 hv.2 _ ha', valued_coe_int K v ha]
  constructor
  · rintro ⟨b, hb⟩
    have hb0 : Valued.v b ≠ 0 := by
      intro h0
      rw [h0] at hb
      simp at hb
    rw [← WithZero.exp_log hb0, ← WithZero.exp_nsmul, WithZero.exp_inj] at hb
    have h2 : ((vcount K v (Ideal.span {a}) : ℕ) : ℤ) = 2 * (-(WithZero.log (Valued.v b))) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hb; omega
    have : Even ((vcount K v (Ideal.span {a}) : ℕ) : ℤ) := ⟨-(WithZero.log (Valued.v b)), by omega⟩
    exact (Int.even_coe_nat _).1 this
  · rintro ⟨m, hm⟩
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K.F
    refine ⟨((π ^ m : K.F) : v.adicCompletion K.F), ?_⟩
    rw [v.valuedAdicCompletion_eq_valuation', map_pow, hπ, ← pow_mul, ← WithZero.exp_nsmul,
      WithZero.exp_inj, hm]
    simp only [nsmul_eq_mul]; push_cast; ring

theorem chiF_eq (𝔪 : Ideal (𝓞 K.F)) :
    chiF K 𝔪 = ∏ᶠ v : PrimeF K, if IsInertP K v then (-1 : ℂ) ^ vcount K v 𝔪 else 1 := by
  unfold chiF
  exact finprod_congr fun v => finprod_eq_if

theorem sgnE_mul_self (a : K.F) : sgnE K a * sgnE K a = 1 := by
  unfold sgnE
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- `χ((a)) η_Ram(a) = (-1)^{#{v : η_v(a) = -1}}`. -/
theorem chiF_mul_etaJ (hLS : LocalSymbols K) (hP : SymbolProductFormula K)
    {Rf : Finset (PrimeF K)} (hRf : (Rf : Set (PrimeF K)) = Ram K) {a : 𝓞 K.F} (ha : a ≠ 0) :
    chiF K (Ideal.span {a}) * etaJ K Rf (a : K.F) =
      (-1 : ℂ) ^ {v : PrimeF K | ¬ IsLocalNorm K v (((a : 𝓞 K.F) : K.F) : v.adicCompletion K.F)}.ncard := by
  have ha' : ((a : 𝓞 K.F) : K.F) ≠ 0 := by exact_mod_cast ha
  have hT := (hP _ ha').1
  set T := {v : PrimeF K | ¬ IsLocalNorm K v (((a : 𝓞 K.F) : K.F) : v.adicCompletion K.F)} with hTdef
  set U : Finset (PrimeF K) := hT.toFinset ∪ Rf with hU
  have hram : ∀ v, v ∈ Rf ↔ IsRamPrime K v := fun v => by
    have : v ∈ (Rf : Set (PrimeF K)) ↔ v ∈ Ram K := by rw [hRf]
    exact this
  -- the three products over `U`
  have key : ∀ v : PrimeF K, eta K v (a : K.F) =
      (if IsInertP K v then (-1 : ℂ) ^ vcount K v (Ideal.span {a}) else 1) *
        (if v ∈ Rf then eta K v (a : K.F) else 1) := by
    intro v
    by_cases hin : IsInertP K v
    · have hnr : v ∉ Rf := fun h => hin.2 ((hram v).1 h)
      rw [if_pos hin, if_neg hnr, mul_one]
      unfold eta
      by_cases hev : Even (vcount K v (Ideal.span {a}))
      · rw [if_pos ((inert_norm_iff_even K hLS hin ha).2 hev), hev.neg_one_pow]
      · rw [if_neg (fun h => hev ((inert_norm_iff_even K hLS hin ha).1 h)),
          (Nat.not_even_iff_odd.1 hev).neg_one_pow]
    · rw [if_neg hin, one_mul]
      by_cases hr : v ∈ Rf
      · rw [if_pos hr]
      · rw [if_neg hr]
        have hsp : IsSplitPrime K v := by
          by_contra hs
          exact hin ⟨hs, fun h => hr ((hram v).2 h)⟩
        unfold eta
        rw [if_pos ((hLS v).1 hsp _ (coe_ne_zero K v ha'))]
  have e1 : chiF K (Ideal.span {a}) =
      ∏ v ∈ U, if IsInertP K v then (-1 : ℂ) ^ vcount K v (Ideal.span {a}) else 1 := by
    rw [chiF_eq]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    refine Finset.mem_coe.2 (Finset.mem_union_left _ (hT.mem_toFinset.2 ?_))
    by_cases hin : IsInertP K v
    · rw [if_pos hin] at hv
      intro hn
      exact hv ((inert_norm_iff_even K hLS hin ha).1 hn).neg_one_pow
    · rw [if_neg hin] at hv; exact absurd rfl hv
  have e2 : etaJ K Rf (a : K.F) = ∏ v ∈ U, if v ∈ Rf then eta K v (a : K.F) else 1 := by
    unfold etaJ
    rw [Finset.prod_ite_mem, hU, Finset.union_inter_cancel_right]
  have e3 : ∏ v ∈ U, eta K v (a : K.F) = (-1 : ℂ) ^ T.ncard := by
    rw [Set.ncard_eq_toFinset_card T hT, ← Finset.prod_const, hU]
    have hsub : hT.toFinset ⊆ hT.toFinset ∪ Rf := Finset.subset_union_left
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun v hv => ?_
      unfold eta
      rw [if_neg (hT.mem_toFinset.1 hv)]
    · intro v _ hv
      have : IsLocalNorm K v (((a : 𝓞 K.F) : K.F) : v.adicCompletion K.F) := by
        by_contra h; exact hv (hT.mem_toFinset.2 h)
      unfold eta
      rw [if_pos this]
  rw [e1, e2, ← Finset.prod_mul_distrib, ← e3]
  exact Finset.prod_congr rfl fun v _ => (key v).symm

/-- **Lemma `nc:lem:hasse`(b)**: `χ((ν)) = η_Ram(ν) sgn_E(ν)` if `ν` is a unit at `Ram`. -/
theorem hasseB (hLS : LocalSymbols K) (hP : SymbolProductFormula K) : LemHasseB K := by
  intro Rf hRf a ha _
  have ha' : ((a : 𝓞 K.F) : K.F) ≠ 0 := by exact_mod_cast ha
  have h1 := chiF_mul_etaJ K hLS hP hRf ha
  have h2 := (hP _ ha').2
  have h3 : chiF K (Ideal.span {a}) * etaJ K Rf (a : K.F) * sgnE K (a : K.F) = 1 := by
    rw [h1]; unfold sgnE; rw [← pow_add]; exact h2.neg_one_pow
  calc chiF K (Ideal.span {a})
      = chiF K (Ideal.span {a}) * etaJ K Rf (a : K.F) * sgnE K (a : K.F) *
          (etaJ K Rf (a : K.F) * sgnE K (a : K.F)) := by
        have e1 := etaJ_mul_self K Rf (a : K.F)
        have e2 := sgnE_mul_self K (a : K.F)
        linear_combination (-(chiF K (Ideal.span {a})) * etaJ K Rf (a : K.F) *
          etaJ K Rf (a : K.F)) * e2 - chiF K (Ideal.span {a}) * e1
    _ = etaJ K Rf (a : K.F) * sgnE K (a : K.F) := by rw [h3, one_mul]

/-- **Lemma `nc:lem:hasse`(c)**, first half: if `r = 0`, then `χ((ν)) = sgn_E(ν)`, `sgn_E` is
trivial on the units, and `e` is even. -/
theorem hasseC1 (hLS : LocalSymbols K) (hP : SymbolProductFormula K) (h0 : Ram K = ∅) :
    (∀ a : 𝓞 K.F, a ≠ 0 → chiF K (Ideal.span {a}) = sgnE K (a : K.F)) ∧
    (∀ u : (𝓞 K.F)ˣ, sgnE K ((u : 𝓞 K.F) : K.F) = 1) ∧ Even (numE K) := by
  have hb := hasseB K hLS hP
  have c1 : ∀ a : 𝓞 K.F, a ≠ 0 → chiF K (Ideal.span {a}) = sgnE K (a : K.F) := by
    intro a ha
    have := hb ∅ (by rw [h0]; simp) a ha (by simp)
    rw [this]; unfold etaJ; simp
  have c2 : ∀ u : (𝓞 K.F)ˣ, sgnE K ((u : 𝓞 K.F) : K.F) = 1 := by
    intro u
    rw [← c1 u u.ne_zero, chiF_eq]
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    have hnot : (u : 𝓞 K.F) ∉ v.asIdeal := fun h =>
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)
    rw [vcount_eq_zero K v hnot]; simp
  refine ⟨c1, c2, ?_⟩
  have h1 := c2 (-1)
  have hset : {ρ : InfinitePlace K.F | ¬ IsNormAtInf K ρ (((-1 : (𝓞 K.F)ˣ) : 𝓞 K.F) : K.F)} =
      {ρ | IsEuclidean K ρ} := by
    ext ρ
    simp only [Set.mem_setOf_eq, IsNormAtInf, not_forall, not_lt]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h
      refine ⟨h, ?_⟩
      have : (mixedEmbedding K.F (((-1 : (𝓞 K.F)ˣ) : 𝓞 K.F) : K.F)).1 ⟨ρ, h.1⟩ = -1 := by
        simp
      rw [this]; norm_num
  unfold sgnE at h1
  rw [hset] at h1
  have h2 : ({ρ : InfinitePlace K.F | IsEuclidean K ρ}).ncard = numE K := by
    unfold numE; rw [← Nat.card_coe_set_eq]; rfl
  rw [h2] at h1
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h1

end
end EQO
end PartIV
end ArithmeticRigidity
