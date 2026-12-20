/-
# Part IV: `NormClassCount K` proved; Theorem `nc:thm:NKinf` without hypotheses on the norms

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(a) (= `nc:lem:localnorms`, measures), upper
half, and `hexagon/part4.tex`, Theorem `nc:thm:NKinf`.

`Adl.NormClassCount K` (`AdlCount.lean`) was the last hypothesis of `Adl.nkinfAdelicStep`: for
every rational prime `p` and `ε > 0` there is `j` with
`#N(𝒪_K/p^j) ≤ (∏_{𝔭 ∣ p} d_𝔭 + ε) #(𝒪_F/p^j)`. Here:

* `rN K I`: the number of norm classes modulo an ideal `I` of `𝒪_F`;
  `rN_mul_le`, `rN_prod_le`: submultiplicative over coprime factors (Chinese remainder theorem
  in `𝒪_F`);
* `count_level`: for every `M ≠ 0` and `ε > 0` there is `j` with
  `#N(𝒪_K/M^j) ≤ (densityM K M + ε) #(𝒪_F/M^j)` (`M^j 𝒪_F = ∏ 𝔭^{e_𝔭 j}` and
  `NCC.localCount` of `NCCLocal.lean` at each `𝔭 ∣ M`);
* **`normClassCount (K : CField) : Adl.NormClassCount K`** (no hypothesis);
* **`nkinfAdelicStep : 𝔞 ≠ 0 → NKinfAdelicStep K 𝔞`**,
  **`normKneserInf : 𝔞 ≠ 0 → NormKneserInf K 𝔞`** (Theorem `nc:thm:NKinf`), `nkinfStep`,
  `normDensityLe`: the corollaries of `AdlFinal.lean` without the hypothesis `hC`
  (and without `NormKneserLevel K`, which is `NKLevel.normKneserLevel K` of `WildMain.lean`).

## ISSUES

1. No error found in the paper. The ramified case of Lemma `cm:lem:local`(a) quotes (LC)
   (`[𝒪_v^× : N 𝒪_{K,v}^×] = 2`); both inequalities are now proved at finite level for every
   ramified prime, tame or wild (`≤ 2`: `WildMain.lean`; `≥ 2`: `NCCWild.lean`, `NCCLocal.lean`),
   so (LC) is no longer used as a hypothesis anywhere in Theorem `nc:thm:NKinf`.
2. The field `normClassCount` of the structure of remaining hypotheses in `Asm2Main.lean` can now
   be filled with `NCC.normClassCount K` (that file was not edited).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.NCCLocal
import ArithmeticRigidity.PartIV.AdlFinal

open NumberField IsDedekindDomain

namespace ArithmeticRigidity
namespace PartIV
namespace NCC

open PartIII PartII.NormKneser NKLevel Arch

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- The number of classes modulo `I` that are norms from `𝒪_K/I𝒪_K`. -/
def rN (I : Ideal (𝓞 K.F)) : ℕ := (Set.range (normModI K I)).ncard

theorem rN_mul_le (I J : Ideal (𝓞 K.F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hco : IsCoprime I J) :
    rN K (I * J) ≤ rN K I * rN K J := by
  have := finite_quotF K hI
  have := finite_quotF K hJ
  obtain ⟨eT0, heT0⟩ : ∃ eT0 : (𝓞 K.F ⧸ I * J) ≃+* (𝓞 K.F ⧸ I) × (𝓞 K.F ⧸ J),
      ∀ x : 𝓞 K.F, eT0 (Ideal.Quotient.mk _ x) = (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) :=
    ⟨Ideal.quotientMulEquivQuotientProd I J hco, fun x => rfl⟩
  have hsub : eT0 '' Set.range (normModI K (I * J))
      ⊆ Set.range (normModI K I) ×ˢ Set.range (normModI K J) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [normModI_mk, heT0]
    exact ⟨⟨Ideal.Quotient.mk _ z, rfl⟩, ⟨Ideal.Quotient.mk _ z, rfl⟩⟩
  calc rN K (I * J) = (eT0 '' Set.range (normModI K (I * J))).ncard :=
        (Set.ncard_image_of_injective _ eT0.injective).symm
    _ ≤ (Set.range (normModI K I) ×ˢ Set.range (normModI K J)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = _ := Set.ncard_prod

theorem rN_prod_le (k : PrimeF K → ℕ) (s : Finset (PrimeF K)) :
    rN K (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭) ≤ ∏ 𝔭 ∈ s, rN K (𝔭.asIdeal ^ k 𝔭) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    have : Subsingleton (𝓞 K.F ⧸ (1 : Ideal (𝓞 K.F))) := Ideal.Quotient.subsingleton_iff.2 Ideal.one_eq_top
    exact Set.ncard_le_one_of_subsingleton _
  | insert 𝔮 s hq ih =>
    have hco : IsCoprime (𝔮.asIdeal ^ k 𝔮) (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭) := by
      refine IsCoprime.prod_right fun 𝔭 hp => IsCoprime.pow ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      refine Ideal.IsMaximal.coprime_of_ne 𝔮.isMaximal 𝔭.isMaximal ?_
      intro heq
      exact hq (HeightOneSpectrum.ext heq ▸ hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    exact (rN_mul_le K _ _ (pow_ne_zero _ 𝔮.ne_bot) (prod_pow_ne_bot K s k) hco).trans
      (Nat.mul_le_mul_left _ ih)

theorem card_quot_eq_absNorm (I : Ideal (𝓞 K.F)) : Nat.card (𝓞 K.F ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem card_quot_prod (k : PrimeF K → ℕ) (s : Finset (PrimeF K)) :
    Nat.card (𝓞 K.F ⧸ ∏ 𝔭 ∈ s, 𝔭.asIdeal ^ k 𝔭) = ∏ 𝔭 ∈ s, Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k 𝔭) := by
  rw [card_quot_eq_absNorm, map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ => (card_quot_eq_absNorm K _).symm

theorem exists_eps {ι : Type*} (s : Finset ι) (d : ι → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∏ i ∈ s, (d i + ε') ≤ ∏ i ∈ s, d i + ε := by
  have hc : Continuous fun x : ℝ => ∏ i ∈ s, (d i + x) :=
    continuous_finsetProd _ fun i _ => continuous_const.add continuous_id
  have h0 : (fun x : ℝ => ∏ i ∈ s, (d i + x)) 0 < ∏ i ∈ s, d i + ε := by simp [hε]
  have hev := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by positivity, (h ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

theorem range_normModM (M : ℕ) :
    Set.range (normModM K M) = Set.range (normModI K (levelIdealF K M)) := by
  ext s
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩

/-- **The count of norm classes at the levels `M^j`.** -/
theorem count_level {M : ℕ} (hM : M ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, (rN K (levelIdealF K (M ^ j)) : ℝ) ≤
      (densityM K M + ε) * Nat.card (𝓞 K.F ⧸ levelIdealF K (M ^ j)) := by
  classical
  have hI : levelIdealF K M ≠ ⊥ := levelIdealF_ne_bot K hM
  have hI0 : levelIdealF K M ≠ 0 := hI
  set s : Finset (PrimeF K) := (Ideal.finite_factors hI0).toFinset with hs
  have hmem : ∀ 𝔭 : PrimeF K, 𝔭 ∈ s ↔ (M : 𝓞 K.F) ∈ 𝔭.asIdeal := by
    intro 𝔭
    rw [hs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, levelIdealF, Ideal.dvd_span_singleton]
  set e : PrimeF K → ℕ := fun 𝔭 => multiplicity 𝔭.asIdeal (levelIdealF K M) with he
  have hfm : ∀ 𝔭 : PrimeF K, FiniteMultiplicity 𝔭.asIdeal (levelIdealF K M) := fun 𝔭 =>
    FiniteMultiplicity.of_prime_left 𝔭.prime hI0
  have hepos : ∀ 𝔭 ∈ s, 0 < e 𝔭 := by
    intro 𝔭 hp
    rw [hs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact multiplicity_pos_of_dvd hp (hfm 𝔭)
  have hprod : ∏ 𝔭 ∈ s, 𝔭.asIdeal ^ e 𝔭 = levelIdealF K M := by
    have h1 := Ideal.finprod_heightOneSpectrum_factorization hI0
    refine Eq.trans (Eq.symm ?_) h1
    refine (finprod_eq_prod_of_mulSupport_subset
      (fun v : PrimeF K => v.maxPowDividing (levelIdealF K M)) (s := s) ?_).trans
        (Finset.prod_congr rfl fun 𝔭 _ => rfl)
    intro 𝔭 hp
    rw [Function.mem_mulSupport] at hp
    rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hnd
    apply hp
    have : e 𝔭 = 0 := multiplicity_eq_zero_of_not_dvd hnd
    show 𝔭.asIdeal ^ e 𝔭 = 1
    rw [this, pow_zero]
  have hdens : ∏ 𝔭 ∈ s, localDensity K 𝔭 = densityM K M := by
    rw [densityM]
    symm
    have : ∀ 𝔭 : PrimeF K, (M : 𝓞 K.F) ∈ 𝔭.asIdeal ↔ 𝔭 ∈ (s : Set (PrimeF K)) := fun 𝔭 =>
      (hmem 𝔭).symm
    simp_rw [this]
    exact finprod_mem_coe_finset _ _
  obtain ⟨ε', hε', hprodε⟩ := exists_eps s (localDensity K) ε hε
  choose k0 hk0 using fun 𝔭 : PrimeF K => localCount K 𝔭 ε' hε'
  refine ⟨s.sup k0, ?_⟩
  set j := s.sup k0 with hj
  have hlev : levelIdealF K (M ^ j) = ∏ 𝔭 ∈ s, 𝔭.asIdeal ^ (e 𝔭 * j) := by
    have h1 : levelIdealF K (M ^ j) = levelIdealF K M ^ j := by
      rw [levelIdealF, levelIdealF, Nat.cast_pow, Ideal.span_singleton_pow]
    rw [h1, ← hprod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun 𝔭 _ => (pow_mul _ _ _).symm
  rw [hlev, card_quot_prod, ← hdens]
  have hle : ∀ 𝔭 ∈ s, (rN K (𝔭.asIdeal ^ (e 𝔭 * j)) : ℝ) ≤
      (localDensity K 𝔭 + ε') * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ (e 𝔭 * j)) := by
    intro 𝔭 hp
    refine hk0 𝔭 _ ?_
    calc k0 𝔭 ≤ j := Finset.le_sup hp
      _ ≤ e 𝔭 * j := Nat.le_mul_of_pos_left _ (hepos 𝔭 hp)
  calc (rN K (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ (e 𝔭 * j)) : ℝ)
      ≤ ((∏ 𝔭 ∈ s, rN K (𝔭.asIdeal ^ (e 𝔭 * j)) : ℕ) : ℝ) := by
        exact_mod_cast rN_prod_le K (fun 𝔭 => e 𝔭 * j) s
    _ = ∏ 𝔭 ∈ s, (rN K (𝔭.asIdeal ^ (e 𝔭 * j)) : ℝ) := by push_cast; rfl
    _ ≤ ∏ 𝔭 ∈ s, ((localDensity K 𝔭 + ε') * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ (e 𝔭 * j))) :=
        Finset.prod_le_prod₀ (fun 𝔭 _ => Nat.cast_nonneg _) hle
    _ = (∏ 𝔭 ∈ s, (localDensity K 𝔭 + ε')) *
          ((∏ 𝔭 ∈ s, Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ (e 𝔭 * j)) : ℕ) : ℝ) := by
        rw [Finset.prod_mul_distrib]; push_cast; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hprodε (Nat.cast_nonneg _)

/-- **`NormClassCount K` holds for every `K`**: Lemma `cm:lem:local`(a) = `nc:lem:localnorms`
(measures), upper half, at finite level. -/
theorem normClassCount : Adl.NormClassCount K := by
  intro p ε hε
  obtain ⟨j, hj⟩ := count_level K p.2.ne_zero ε hε
  refine ⟨j, ?_⟩
  have e := range_normModM K ((p : ℕ) ^ j)
  have e' : (Set.range (normModM K ((p : ℕ) ^ j))).ncard = rN K (levelIdealF K ((p : ℕ) ^ j)) :=
    congrArg Set.ncard e
  exact (le_of_eq (congrArg (fun n : ℕ => (n : ℝ)) e')).trans hj

variable {K} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- The local norms have density at most `∏_{v ∣ p} d_v` (`NormDensityLe` of `AdlMain.lean`). -/
theorem normDensityLe (h𝔞 : 𝔞 ≠ 0) : Adl.NormDensityLe K 𝔞 :=
  Adl.normDensityLe_of_count h𝔞 (normClassCount K)

/-- **The adelic step of Theorem `nc:thm:NKinf`**, for every `𝔞 ≠ 0`, without hypotheses. -/
theorem nkinfAdelicStep (h𝔞 : 𝔞 ≠ 0) : NKinfAdelicStep K 𝔞 :=
  Adl.nkinfAdelicStep h𝔞 (normClassCount K)

/-- **Theorem `nc:thm:NKinf`** (the norm Kneser inequality in the limit), for every `K/F` and
every `𝔞 ≠ 0`, without hypotheses. -/
theorem normKneserInf (h𝔞 : 𝔞 ≠ 0) : NormKneserInf K 𝔞 :=
  Adl.normKneserInf h𝔞 (normClassCount K) (NKLevel.normKneserLevel K)

/-- The step `NKinfStep` of `SettingMain.lean`, without hypotheses. -/
theorem nkinfStep (h𝔞 : 𝔞 ≠ 0) : NKinfStep K 𝔞 :=
  Adl.nkinfStep h𝔞 (normClassCount K)

end

end NCC
end PartIV
end ArithmeticRigidity
