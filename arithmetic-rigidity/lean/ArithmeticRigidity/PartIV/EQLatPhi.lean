/-
# Euler's function for the ring of integers of a number field

Part of the package `EQLat*` (see `EQLatMeasure.lean`); pure algebra, no project definitions.

* `EQL.card_units_quotient_prod`: `#(R/∏ I_i)^× = ∏ #(R/I_i)^×` for pairwise coprime ideals
  (Chinese remainder theorem).
* `EQL.isUnit_mk_pow_iff`, `card_units_quotient_pow`: modulo `P^k` (`P` maximal, `k ≥ 1`) the
  units are the classes outside `P`, and `#(R/P^k)^× · #(R/P) = #(R/P^k) (#(R/P) - 1)`.
* `EQL.card_units_quotient`: for a nonzero ideal `I` of `𝒪_F`,
  `#(𝒪_F/I)^× = N(I) ∏_{v ⊇ I} (1 - 1/N(v))`.

No hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open IsDedekindDomain NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace EQL

noncomputable section

variable {R : Type*} [CommRing R]

/-- Units of a product over a finite set of coprime ideals (Chinese remainder theorem). -/
theorem card_units_quotient_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (I : ι → Ideal R)
    (hI : Set.Pairwise (↑s) fun i j => IsCoprime (I i) (I j)) :
    Nat.card (R ⧸ ∏ i ∈ s, I i)ˣ = ∏ i ∈ s, Nat.card (R ⧸ I i)ˣ := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (∏ i ∈ (∅ : Finset ι), I i) = ⊤ := by simp
    rw [Nat.card_congr (Units.mapEquiv (Ideal.quotEquivOfEq h).toMulEquiv).toEquiv,
      Finset.prod_empty]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.2 rfl
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨1⟩⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : IsCoprime (I a) (∏ i ∈ s, I i) := by
      refine IsCoprime.prod_right fun i hi => ?_
      exact hI (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have e := Ideal.quotientMulEquivQuotientProd (I a) (∏ i ∈ s, I i) hcop
    rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,
      Nat.card_congr MulEquiv.prodUnits.toEquiv, Nat.card_prod,
      ih (hI.mono (by simp))]

/-- Modulo a power of a maximal ideal `P`, the units are the classes outside `P`. -/
theorem isUnit_mk_pow_iff (P : Ideal R) [hP : P.IsMaximal] {k : ℕ} (hk : 0 < k) (r : R) :
    IsUnit (Ideal.Quotient.mk (P ^ k) r) ↔ r ∉ P := by
  constructor
  · intro hu hr
    have h0 : (Ideal.Quotient.mk (P ^ k) r) ^ k = 0 := by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hr k)
    have hu0 : IsUnit (0 : R ⧸ P ^ k) := h0 ▸ hu.pow k
    have h1 : (0 : R ⧸ P ^ k) = 1 := isUnit_zero_iff.1 hu0
    have h2 : (1 : R) ∈ P ^ k := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h1.symm
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self hk.ne' h2))
  · intro hr
    obtain ⟨y, i, hi, hyi⟩ := hP.exists_inv hr
    have hnil : IsNilpotent (Ideal.Quotient.mk (P ^ k) i) :=
      ⟨k, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hi k)⟩
    have h1 : Ideal.Quotient.mk (P ^ k) y * Ideal.Quotient.mk (P ^ k) r =
        1 - Ideal.Quotient.mk (P ^ k) i := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (P ^ k)), ← map_sub]
      congr 1
      rw [← hyi]; ring
    have h2 : IsUnit (Ideal.Quotient.mk (P ^ k) y * Ideal.Quotient.mk (P ^ k) r) := by
      rw [h1]; exact hnil.isUnit_one_sub
    exact isUnit_of_mul_isUnit_right h2

/-- `#(R/P^k)^× · #(R/P) = #(R/P^k) · (#(R/P) - 1)` for a maximal ideal `P` and `k ≥ 1`. -/
theorem card_units_quotient_pow (P : Ideal R) [hP : P.IsMaximal] {k : ℕ} (hk : 0 < k)
    [Finite (R ⧸ P ^ k)] :
    Nat.card (R ⧸ P ^ k)ˣ * Nat.card (R ⧸ P) =
      Nat.card (R ⧸ P ^ k) * (Nat.card (R ⧸ P) - 1) := by
  set f : R ⧸ P ^ k →+* R ⧸ P := Ideal.Quotient.factor (Ideal.pow_le_self hk.ne') with hf
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective _
  have hunit : ∀ x : R ⧸ P ^ k, IsUnit x ↔ f x ≠ 0 := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [isUnit_mk_pow_iff P hk, hf, Ideal.Quotient.factor_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]
  set S : Set (R ⧸ P ^ k) := {x | f x = 0} with hS
  have hU : Nat.card (R ⧸ P ^ k)ˣ = Sᶜ.ncard := by
    have e : (R ⧸ P ^ k)ˣ ≃ {x : R ⧸ P ^ k // IsUnit x} :=
      ⟨fun u => ⟨u, u.isUnit⟩, fun x => x.2.unit, fun u => Units.ext rfl, fun x => Subtype.ext rfl⟩
    rw [Nat.card_congr e, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    simp only [hS, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact hunit x
  have hadd : S.ncard + Sᶜ.ncard = Nat.card (R ⧸ P ^ k) := Set.ncard_add_ncard_compl S
  have hker : S.ncard * Nat.card (R ⧸ P) = Nat.card (R ⧸ P ^ k) := by
    have h1 := AddSubgroup.card_mul_index (f.toAddMonoidHom.ker)
    have h2 : (f.toAddMonoidHom.ker).index = Nat.card (R ⧸ P) := by
      have hr : f.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.2 hsurj
      rw [AddSubgroup.index_ker, hr]
      exact Nat.card_congr (Equiv.Set.univ _)
    rw [h2] at h1
    rw [← h1, ← Nat.card_coe_set_eq]
    rfl
  rw [hU]
  have hq : 0 < Nat.card (R ⧸ P) := by
    have : Finite (R ⧸ P) := Finite.of_surjective f hsurj
    exact Nat.card_pos
  obtain ⟨q', hq'⟩ : ∃ q', Nat.card (R ⧸ P) = q' + 1 := ⟨Nat.card (R ⧸ P) - 1, by omega⟩
  rw [hq'] at hker ⊢
  have h3 : Sᶜ.ncard = S.ncard * q' := by
    have : S.ncard + Sᶜ.ncard = S.ncard * q' + S.ncard := by rw [hadd, ← hker]; ring
    omega
  rw [h3, ← hker]
  simp only [Nat.add_sub_cancel]
  ring

/-! ## The number of units modulo an ideal of a ring of integers -/

section NF

variable (F : Type*) [Field F] [NumberField F]

/-- `I = ∏_{v ∣ I} v^{m_v}` over the finite set of the primes dividing `I`. -/
theorem ideal_eq_prod {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    I = ∏ v ∈ (Ideal.finite_factors hI).toFinset, v.asIdeal ^ multiplicity v.asIdeal I := by
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
  refine finprod_eq_prod_of_mulSupport_subset _ ?_
  intro v hv
  rw [Set.Finite.coe_toFinset]
  by_contra hnd
  apply hv
  show v.asIdeal ^ multiplicity v.asIdeal I = 1
  rw [multiplicity_eq_zero_of_not_dvd hnd, pow_zero]

/-- **Euler's function for a ring of integers**:
`#(𝒪_F/I)^× = N(I) ∏_{v ⊇ I} (1 - 1/N(v))`. -/
theorem card_units_quotient {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (Nat.card ((𝓞 F) ⧸ I)ˣ : ℝ) = (Ideal.absNorm I : ℝ) *
      ∏ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : I ≤ v.asIdeal),
        (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹) := by
  classical
  set s := (Ideal.finite_factors hI).toFinset with hs
  have hmem : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ s ↔ I ≤ v.asIdeal := fun v => by
    rw [hs, Set.Finite.mem_toFinset]; exact Ideal.dvd_iff_le
  have hprod := ideal_eq_prod F hI
  have hpos : ∀ v ∈ s, 0 < multiplicity v.asIdeal I := fun v hv =>
    multiplicity_pos_of_dvd (Ideal.dvd_iff_le.2 ((hmem v).1 hv))
      (FiniteMultiplicity.of_prime_left v.prime hI)
  have hcop : Set.Pairwise (↑s : Set (HeightOneSpectrum (𝓞 F))) fun v w =>
      IsCoprime (v.asIdeal ^ multiplicity v.asIdeal I) (w.asIdeal ^ multiplicity w.asIdeal I) := by
    intro v _ w _ hvw
    have hne' : v.asIdeal ≠ w.asIdeal := fun h => hvw (HeightOneSpectrum.ext h)
    have := v.isMaximal
    have := w.isMaximal
    exact (Ideal.isCoprime_of_isMaximal hne').pow
  have hfin : (∏ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : I ≤ v.asIdeal),
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹)) =
      ∏ v ∈ s, (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹) := by
    refine (finprod_mem_eq_finite_toFinset_prod
      (s := {v : HeightOneSpectrum (𝓞 F) | I ≤ v.asIdeal}) _
      ((Ideal.finite_factors hI).subset fun v hv => Ideal.dvd_iff_le.2 hv)).trans ?_
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext v
    rw [Set.Finite.mem_toFinset, hmem]; rfl
  have key : ∀ J : Ideal (𝓞 F), J = I → Nat.card ((𝓞 F) ⧸ J)ˣ = Nat.card ((𝓞 F) ⧸ I)ˣ := by
    rintro _ rfl; rfl
  have hnorm : (Ideal.absNorm I : ℝ) =
      ∏ v ∈ s, ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ multiplicity v.asIdeal I := by
    conv_lhs => rw [hprod]
    rw [map_prod]
    push_cast
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow]; push_cast; rfl
  rw [← key _ hprod.symm, card_units_quotient_prod s _ hcop, hfin, hnorm, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun v hv => ?_
  have := v.isMaximal
  have hk := hpos v hv
  have hne : v.asIdeal ^ multiplicity v.asIdeal I ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have : Finite ((𝓞 F) ⧸ v.asIdeal ^ multiplicity v.asIdeal I) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hne
  have h := card_units_quotient_pow v.asIdeal hk
  have hq : Nat.card ((𝓞 F) ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hqk : Nat.card ((𝓞 F) ⧸ v.asIdeal ^ multiplicity v.asIdeal I) =
      Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal I := by
    rw [← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hq, hqk] at h
  have hq1 : 1 ≤ Ideal.absNorm v.asIdeal := by
    rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h' : (Nat.card ((𝓞 F) ⧸ v.asIdeal ^ multiplicity v.asIdeal I)ˣ : ℝ) *
      (Ideal.absNorm v.asIdeal : ℝ) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I *
        ((Ideal.absNorm v.asIdeal : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one] at this
    exact this
  have hq0 : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hq1
    linarith
  field_simp
  linarith

end NF

end

end EQL
end PartIV
end ArithmeticRigidity
