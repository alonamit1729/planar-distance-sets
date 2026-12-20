/-
# Part IV, Lemma `nc:lem:fibre`(a) and (b): Hilbert 90, the groups `𝒥`, `𝒫¹`, `𝒢`, and the
fibre as a box of exponents

Paper: `hexagon/part4.tex`, Section `nc:sec:alg`, lines 1322-1363. `FibAlgebra.lean` has the
first half of (b) (`Φ_ν` is stable under `U¹`, the action is free, orbits correspond injectively
to ideals, `r_*(ν) < ∞`). This file adds (a) and the surjectivity half of (b). Pure algebra; no
hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound`.

## (a)

* `hilbert90 : relNorm K s = 1 ↔ ∃ u ≠ 0, s = τu/u` (`K¹ = {τu/u}`).
* `τ` on fractional ideals: `tauI` (`mem_tauI : x ∈ τ𝔠 ↔ τx ∈ 𝔠`), with `tauI_mul`, `tauI_add`,
  `tauI_one`, `tauI_spanSingleton`; as a homomorphism `tauIHom`, on units `tauU`.
  (Mathlib's `FractionalIdeal.map` needs an `𝒪_K`-linear map; `τ` is only semilinear.)
* `JGrp K` (`𝒥`): the invertible fractional ideals with `𝔍 · τ𝔍 = (1)`; `K1 K` (`K¹`);
  `P1 K` (`𝒫¹`), `P1_le_JGrp`; `GGrp K = 𝒥/𝒫¹` (`𝒢`).
* `ideal_hilbert90`, `tauDiv_surjective`: `𝔠 ↦ τ𝔠/𝔠` maps the group of fractional ideals onto
  `𝒥`; explicitly `𝔍 = τ𝔠/𝔠` with `𝔠 = 𝒪_K + τ𝔍` (no factorisation into primes is needed).
* `finite_GGrp`, `card_GGrp_le : Nat.card (GGrp K) ≤ classNumber K.K` (`|𝒢| ≤ h_K`): via
  `exists_classGroup_surjection`.
* `tauPrime` (`τ𝔓`), `tauPrime_eq_iff : τ𝔓 = 𝔓 ↔ IsConjStablePrime K 𝔓`,
  `count_tauI : v_𝔓(τ𝔠) = v_{τ𝔓}(𝔠)`.
* `count_add_count_tau`, `count_eq_zero_of_stable`, `count_tau_of_relNorm_one`: for `𝔍 ∈ 𝒥`
  (in particular `𝔍 = (s)`, `s ∈ K¹`) the exponents at `𝔓` and `τ𝔓` are opposite, and `0` if
  `τ𝔓 = 𝔓`: "`(s) = ∏_{𝔭 split} (τ𝔓/𝔓)^{k_𝔭}`".
* `exists_J_of_exps`, `eq_of_count_eq`: every finitely supported family of exponents with
  `k_{τ𝔓} = -k_𝔓` comes from exactly one `𝔍 ∈ 𝒥`: "`𝒥` is free abelian on the `τ𝔓/𝔓`".

## (b)

* `le_iff_count`, `mem_iff_count`: `x ∈ 𝔞 ↔ ∀ 𝔓, v_𝔓(𝔞) ≤ v_𝔓(x)`.
* `fibre_subset`: every `d ∈ Φ_ν` is `d₀ s` with `s = d/d₀ ∈ K¹`.
* `fibre_box`: for `d₀ ∈ Φ_ν`, `s ∈ K¹`: `d₀ s ∈ Φ_ν ↔ k_𝔓 ≤ a_𝔓` at all `𝔓` with `τ𝔓 ≠ 𝔓`,
  where `a_𝔓 = v_𝔓((d₀)𝔞⁻¹)` and `k_𝔓 = v_{τ𝔓}(s)`; this is `-b_𝔭 ≤ k_𝔭 ≤ a_𝔭` of the paper.
* `fibre_surjective`: the surjectivity half of (b). With `FibAlg.orbitU1_injective` this is the
  bijection `Φ_ν/U¹ → {𝔍 ∈ 𝒫¹ in the box}`.

## ISSUES

1. The paper defines `𝒥` by `N_{K/F}𝔍 = (1)`. Here `𝒥 = {𝔍 : 𝔍·τ𝔍 = (1)}`; the two agree since
   `N_{K/F}(𝔍)𝒪_K = 𝔍·τ𝔍` and extension of ideals from `F` to `K` is injective (not proved
   here; the definition by `τ` is the one all arguments use).
2. The bound `r_*(ν) ≤ ∏(v_𝔭(𝔪_ν)+1)` of (b) and (c) (Lemma G) are not proved here.
3. No error found in the paper's proof of (a), (b).
-/
import ArithmeticRigidity.PartIV.FibAlgebra
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization

open NumberField
open scoped nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace PF

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- The fractional ideals of `K`. -/
abbrev FI : Type := FractionalIdeal (𝓞 K.K)⁰ K.K

/-! ## Hilbert 90 for `K/F` (Lemma `nc:lem:fibre`(a), first statement) -/

theorem relNorm_div (z w : K.K) : relNorm K (z / w) = relNorm K z / relNorm K w := by
  by_cases hw : w = 0
  · rw [hw, div_zero, relNorm_zero, div_zero]
  · have hN : relNorm K w ≠ 0 := fun h => hw ((relNorm_eq_zero K).1 h)
    rw [eq_div_iff hN, ← relNorm_mul, div_mul_cancel₀ _ hw]

/-- An element `δ ≠ 0` of `K` with `τ δ = -δ`. -/
theorem exists_tau_eq_neg : ∃ δ : K.K, δ ≠ 0 ∧ tau K δ = -δ := by
  obtain ⟨z, hz, hzim⟩ := K.not_real
  refine ⟨(⟨z, hz⟩ : K.K) - tau K ⟨z, hz⟩, ?_, by simp⟩
  intro h
  apply hzim
  have h2 : (starRingEnd ℂ) z = z := by
    have := congrArg (fun x : K.K => (x : ℂ)) h
    simp only [AddSubgroupClass.coe_sub, coe_tau, ZeroMemClass.coe_zero] at this
    linear_combination -this
  exact Complex.conj_eq_iff_im.1 h2

/-- **Hilbert 90 for `K/F`** (`nc:lem:fibre`(a)): `K¹ = {τu/u : u ∈ K^×}`. -/
theorem hilbert90 (s : K.K) : relNorm K s = 1 ↔ ∃ u : K.K, u ≠ 0 ∧ s = tau K u / u := by
  constructor
  · intro hs
    have hs' : s * tau K s = 1 := by
      have := congrArg (incl K) hs
      rwa [incl_relNorm, map_one] at this
    by_cases h : 1 + tau K s = 0
    · obtain ⟨δ, hδ, hτ⟩ := exists_tau_eq_neg K
      have hs1 : s = -1 := by
        have h1 : tau K s = -1 := by linear_combination h
        have := congrArg (tau K) h1
        simpa using this
      exact ⟨δ, hδ, by rw [hτ, hs1, neg_div, div_self hδ]⟩
    · refine ⟨1 + tau K s, h, ?_⟩
      rw [eq_div_iff h, map_add, map_one, tau_tau]
      linear_combination hs'
  · rintro ⟨u, hu, rfl⟩
    have hN : relNorm K u ≠ 0 := fun h => hu ((relNorm_eq_zero K).1 h)
    rw [relNorm_div, relNorm_tau, div_self hN]

/-! ## `τ` on fractional ideals -/

instance : RingHomSurjective (tauO K) :=
  ⟨fun a => ⟨tauO K a, RingOfIntegers.ext (tau_tau K a)⟩⟩

theorem coe_tauO (a : 𝓞 K.K) : ((tauO K a : 𝓞 K.K) : K.K) = tau K a := rfl

/-- `τ` as a `τ`-semilinear map of `𝒪_K`-modules. -/
def tauSL : K.K →ₛₗ[tauO K] K.K where
  toFun := tau K
  map_add' := map_add _
  map_smul' a x := by
    simp only [Algebra.smul_def, map_mul]
    rfl

/-- `τ𝔠`, for a fractional ideal `𝔠` of `K`. -/
def tauI (I : FI K) : FI K :=
  ⟨Submodule.map (tauSL K) (I : Submodule (𝓞 K.K) K.K), by
    obtain ⟨a, ha, h⟩ := I.isFractional
    refine ⟨tauO K a, ?_, ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
      intro h0
      apply ha
      have := congrArg (tauO K) h0
      rw [map_zero] at this
      exact RingOfIntegers.ext (by simpa [coe_tauO] using congrArg (fun x : 𝓞 K.K => (x : K.K)) this)
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc⟩ := h b hb
      refine ⟨tauO K c, ?_⟩
      have : (c : K.K) = (a : K.K) * b := by rw [Algebra.smul_def] at hc; exact hc
      show ((tauO K c : 𝓞 K.K) : K.K) = tauO K a • tau K b
      rw [Algebra.smul_def, coe_tauO, this, map_mul]; rfl⟩

variable {K}

theorem mem_tauI {I : FI K} {x : K.K} : x ∈ tauI K I ↔ tau K x ∈ I := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show tau K (tau K y) ∈ I
    rw [tau_tau]; exact hy
  · intro h
    exact ⟨tau K x, h, tau_tau K x⟩

@[simp] theorem tauI_tauI (I : FI K) : tauI K (tauI K I) = I := by
  ext x; rw [mem_tauI, mem_tauI, tau_tau]

theorem tauI_mono {I J : FI K} (h : I ≤ J) : tauI K I ≤ tauI K J :=
  fun _ hx => mem_tauI.2 (h (mem_tauI.1 hx))

@[simp] theorem tauI_one : tauI K 1 = 1 := by
  ext x
  rw [mem_tauI, FractionalIdeal.mem_one_iff, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨tauO K a, by rw [← tau_tau K x, ← ha]; rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨tauO K a, by rw [← ha]; rfl⟩

@[simp] theorem tauI_zero : tauI K 0 = 0 := by
  ext x
  rw [mem_tauI, FractionalIdeal.mem_zero_iff, FractionalIdeal.mem_zero_iff]
  exact ⟨fun h => by simpa using congrArg (tau K) h, fun h => by rw [h, map_zero]⟩

theorem tauI_add (I J : FI K) : tauI K (I + J) = tauI K I + tauI K J := by
  ext x
  rw [mem_tauI, FractionalIdeal.mem_add, FractionalIdeal.mem_add]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨tau K i, mem_tauI.2 (by rwa [tau_tau]), tau K j, mem_tauI.2 (by rwa [tau_tau]),
      by rw [← map_add, h, tau_tau]⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨tau K i, mem_tauI.1 hi, tau K j, mem_tauI.1 hj, (map_add _ _ _).symm⟩

theorem tauI_mul_le (I J : FI K) : tauI K (I * J) ≤ tauI K I * tauI K J := by
  intro x hx
  have hx' := mem_tauI.1 hx
  have key : tau K (tau K x) ∈ tauI K I * tauI K J := by
    refine FractionalIdeal.mul_induction_on (C := fun y => tau K y ∈ tauI K I * tauI K J) hx'
      (fun i hi j hj => ?_) (fun a b ha hb => ?_)
    · rw [map_mul]
      exact FractionalIdeal.mul_mem_mul (mem_tauI.2 (by rwa [tau_tau])) (mem_tauI.2 (by rwa [tau_tau]))
    · rw [map_add]
      exact Submodule.add_mem (↑(tauI K I * tauI K J) : Submodule (𝓞 K.K) K.K) ha hb
  rwa [tau_tau] at key

theorem tauI_mul (I J : FI K) : tauI K (I * J) = tauI K I * tauI K J := by
  refine le_antisymm (tauI_mul_le I J) ?_
  have h := tauI_mono (tauI_mul_le (tauI K I) (tauI K J))
  rwa [tauI_tauI, tauI_tauI, tauI_tauI] at h

theorem tauI_spanSingleton (x : K.K) :
    tauI K (FractionalIdeal.spanSingleton _ x) = FractionalIdeal.spanSingleton _ (tau K x) := by
  ext y
  rw [mem_tauI, FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨tauO K z, ?_⟩
    rw [Algebra.smul_def] at hz ⊢
    have := congrArg (tau K) hz
    rw [tau_tau, map_mul] at this
    exact this
  · rintro ⟨z, rfl⟩
    refine ⟨tauO K z, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, tau_tau]; rfl

variable (K)

/-- `τ` as an automorphism of the monoid of fractional ideals. -/
def tauIHom : FI K →*₀ FI K where
  toFun := tauI K
  map_zero' := tauI_zero
  map_one' := tauI_one
  map_mul' := tauI_mul

/-! ## Hilbert 90 for ideals, the groups `𝒥`, `𝒫¹`, `𝒢` -/

variable {K}

/-- **Hilbert 90 for ideals**: if `𝔍 · τ𝔍 = (1)` then `𝔍 = τ𝔠 / 𝔠` with `𝔠 = 𝒪_K + τ𝔍`
(`nc:lem:fibre`(a): "the homomorphism `𝔠 ↦ τ𝔠/𝔠` onto `𝒥` is surjective"). -/
theorem ideal_hilbert90 {J : FI K} (h : J * tauI K J = 1) :
    (1 + tauI K J) ≠ 0 ∧ tauI K (1 + tauI K J) = J * (1 + tauI K J) := by
  constructor
  · intro h0
    have : (1 : K.K) ∈ (1 + tauI K J : FI K) :=
      (FractionalIdeal.mem_add _ _ _).2 ⟨1, FractionalIdeal.one_mem_one _, 0,
        Submodule.zero_mem (↑(tauI K J) : Submodule (𝓞 K.K) K.K), add_zero 1⟩
    rw [h0, FractionalIdeal.mem_zero_iff] at this
    exact one_ne_zero this
  · rw [tauI_add, tauI_one, tauI_tauI, mul_add, mul_one, h, add_comm]


variable (K)

/-- `τ` on the group of invertible fractional ideals. -/
def tauU : (FI K)ˣ →* (FI K)ˣ := Units.map (tauIHom K : FI K →* FI K)

@[simp] theorem coe_tauU (I : (FI K)ˣ) : ((tauU K I : (FI K)ˣ) : FI K) = tauI K I := rfl

@[simp] theorem tauU_tauU (I : (FI K)ˣ) : tauU K (tauU K I) = I :=
  Units.ext (tauI_tauI _)

/-- `𝒥`: the group of fractional ideals `𝔍` of `K` with `𝔍 · τ𝔍 = (1)`, i.e. with
`N_{K/F} 𝔍 = (1)` (as `N_{K/F}(𝔍) 𝒪_K = 𝔍 · τ𝔍`). -/
def JGrp : Subgroup (FI K)ˣ := (MonoidHom.id (FI K)ˣ * tauU K).ker

theorem mem_JGrp {J : (FI K)ˣ} : J ∈ JGrp K ↔ J * tauU K J = 1 := Iff.rfl

/-- `K¹ = {s ∈ K^× : s · τs = 1}`. -/
def K1 : Subgroup K.Kˣ := (Units.map (relNormHom K)).ker

theorem mem_K1 {s : K.Kˣ} : s ∈ K1 K ↔ relNorm K (s : K.K) = 1 := by
  unfold K1
  rw [MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- `𝒫¹ = {(s) : s ∈ K¹}`. -/
def P1 : Subgroup (FI K)ˣ := (K1 K).map (toPrincipalIdeal (𝓞 K.K) K.K)

theorem tauU_toPrincipalIdeal (s : K.Kˣ) :
    ((tauU K (toPrincipalIdeal (𝓞 K.K) K.K s) : (FI K)ˣ) : FI K)
      = FractionalIdeal.spanSingleton _ (tau K (s : K.K)) := by
  rw [coe_tauU, coe_toPrincipalIdeal, tauI_spanSingleton]

theorem P1_le_JGrp : P1 K ≤ JGrp K := by
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_JGrp, Units.ext_iff, Units.val_mul, tauU_toPrincipalIdeal, coe_toPrincipalIdeal,
    ← map_mul, ← incl_relNorm, (mem_K1 K).1 hs, map_one, Units.val_one, map_one]

/-- `𝔠 ↦ τ𝔠 / 𝔠`. -/
def tauDiv : (FI K)ˣ →* (FI K)ˣ := tauU K / MonoidHom.id _

theorem tauDiv_mem (I : (FI K)ˣ) : tauDiv K I ∈ JGrp K := by
  rw [mem_JGrp]
  show tauU K I / I * tauU K (tauU K I / I) = 1
  rw [map_div, tauU_tauU]
  exact div_mul_div_cancel _ _ _ |>.trans (div_self' _)

/-- `𝔠 ↦ τ𝔠 / 𝔠` maps the group of fractional ideals onto `𝒥` (`nc:lem:fibre`(a)). -/
theorem tauDiv_surjective {J : (FI K)ˣ} (hJ : J ∈ JGrp K) : ∃ I : (FI K)ˣ, tauDiv K I = J := by
  have h : (J : FI K) * tauI K J = 1 := by
    have := congrArg (fun u : (FI K)ˣ => (u : FI K)) ((mem_JGrp K).1 hJ)
    simpa using this
  obtain ⟨h0, h1⟩ := ideal_hilbert90 h
  refine ⟨Units.mk0 _ h0, ?_⟩
  show tauU K (Units.mk0 _ h0) / Units.mk0 _ h0 = J
  rw [div_eq_iff_eq_mul]
  exact Units.ext h1

/-- `τ𝔠/𝔠 ∈ 𝒫¹` for a principal ideal `𝔠`. -/
theorem tauDiv_principal (x : K.Kˣ) : tauDiv K (toPrincipalIdeal (𝓞 K.K) K.K x) ∈ P1 K := by
  have hx : (x : K.K) ≠ 0 := x.ne_zero
  have hτ : tau K (x : K.K) ≠ 0 := fun h => hx (by simpa using congrArg (tau K) h)
  refine ⟨Units.mk0 (tau K (x : K.K) / x) (div_ne_zero hτ hx), ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_K1]
    exact (hilbert90 K _).2 ⟨x, hx, rfl⟩
  · show _ = tauU K _ / _
    rw [eq_div_iff_mul_eq']
    apply Units.ext
    rw [Units.val_mul, tauU_toPrincipalIdeal, coe_toPrincipalIdeal, MonoidHom.id_apply,
      coe_toPrincipalIdeal, ← map_mul, Units.val_mk0, div_mul_cancel₀ _ hx]

/-- `𝒢 = 𝒥 / 𝒫¹`. -/
abbrev GGrp : Type := JGrp K ⧸ (P1 K).subgroupOf (JGrp K)

/-- The class of `τ𝔠/𝔠` in `𝒢`. -/
def tauDivClass (I : (FI K)ˣ) : GGrp K := QuotientGroup.mk ⟨tauDiv K I, tauDiv_mem K I⟩

theorem tauDivClass_surjective : Function.Surjective (tauDivClass K) := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H J =>
    obtain ⟨I, hI⟩ := tauDiv_surjective K J.2
    exact ⟨I, congrArg QuotientGroup.mk (Subtype.ext hI)⟩

theorem tauDivClass_eq_of_mk_eq {I I' : (FI K)ˣ}
    (h : ClassGroup.mk K.K I = ClassGroup.mk K.K I') : tauDivClass K I = tauDivClass K I' := by
  have h1 : ClassGroup.mk K.K (I'⁻¹ * I) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [ClassGroup.mk_eq_one_iff] at h1
  obtain ⟨x, hx⟩ := h1
  have hsp : ((I'⁻¹ * I : (FI K)ˣ) : FI K) = FractionalIdeal.spanSingleton _ x := by
    apply FractionalIdeal.coeToSubmodule_injective
    show (((I'⁻¹ * I : (FI K)ˣ) : FI K) : Submodule (𝓞 K.K) K.K) = _
    rw [hx]
    exact (FractionalIdeal.coeToSubmodule_spanSingleton _ x).symm
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hsp
    exact (I'⁻¹ * I).ne_zero hsp
  have hI : I = I' * toPrincipalIdeal (𝓞 K.K) K.K (Units.mk0 x hx0) := by
    rw [← inv_mul_eq_iff_eq_mul]
    apply Units.ext
    rw [hsp, coe_toPrincipalIdeal, Units.val_mk0]
  unfold tauDivClass
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have : (((⟨tauDiv K I, tauDiv_mem K I⟩ : JGrp K)⁻¹ * ⟨tauDiv K I', tauDiv_mem K I'⟩ : JGrp K) :
      (FI K)ˣ) = (tauDiv K (toPrincipalIdeal (𝓞 K.K) K.K (Units.mk0 x hx0)))⁻¹ := by
    show (tauDiv K I)⁻¹ * tauDiv K I' = _
    rw [hI, map_mul]; group
  rw [this]
  exact (P1 K).inv_mem (tauDiv_principal K _)

/-- **`𝒢` is finite and `|𝒢| ≤ h_K`** (`nc:lem:fibre`(a)): `𝒢` is a quotient of the class group
of `K`. -/
theorem exists_classGroup_surjection :
    ∃ f : ClassGroup (𝓞 K.K) → GGrp K, Function.Surjective f := by
  have hsurj : ∀ c : ClassGroup (𝓞 K.K), ∃ I : (FI K)ˣ, ClassGroup.mk K.K I = c := fun c =>
    ClassGroup.induction (K := K.K) (P := fun c => ∃ I : (FI K)ˣ, ClassGroup.mk K.K I = c)
      (fun I => ⟨I, rfl⟩) c
  choose r hr using hsurj
  refine ⟨fun c => tauDivClass K (r c), fun g => ?_⟩
  obtain ⟨I, rfl⟩ := tauDivClass_surjective K g
  exact ⟨ClassGroup.mk K.K I, tauDivClass_eq_of_mk_eq K (hr _)⟩

instance finite_GGrp : Finite (GGrp K) := by
  obtain ⟨f, hf⟩ := exists_classGroup_surjection K
  exact Finite.of_surjective f hf

theorem card_GGrp_le : Nat.card (GGrp K) ≤ classNumber K.K := by
  obtain ⟨f, hf⟩ := exists_classGroup_surjection K
  unfold classNumber
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective f hf


/-! ## `τ` on the primes of `K`, valuations -/

open IsDedekindDomain HeightOneSpectrum FractionalIdeal

/-- `τ𝔓`, for a prime `𝔓` of `K`. -/
def tauPrime (𝔓 : PrimeK K) : PrimeK K where
  asIdeal := Ideal.comap (tauO K) 𝔓.asIdeal
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔓.ne_bot
    have hmem : tauO K x ∈ Ideal.comap (tauO K) 𝔓.asIdeal := by
      rw [Ideal.mem_comap]
      have : tauO K (tauO K x) = x := RingOfIntegers.ext (tau_tau K x)
      rwa [this]
    rw [h, Ideal.mem_bot] at hmem
    apply hx0
    have := congrArg (tauO K) hmem
    rw [map_zero] at this
    rw [← this]
    exact (RingOfIntegers.ext (tau_tau K x)).symm

theorem mem_tauPrime {𝔓 : PrimeK K} {x : 𝓞 K.K} :
    x ∈ (tauPrime K 𝔓).asIdeal ↔ tauO K x ∈ 𝔓.asIdeal := Iff.rfl

@[simp] theorem tauPrime_tauPrime (𝔓 : PrimeK K) : tauPrime K (tauPrime K 𝔓) = 𝔓 := by
  apply HeightOneSpectrum.ext
  ext x
  rw [mem_tauPrime, mem_tauPrime]
  have : tauO K (tauO K x) = x := RingOfIntegers.ext (tau_tau K x)
  rw [this]

/-- `τ` as a permutation of the primes of `K`. -/
def tauPrimeEquiv : PrimeK K ≃ PrimeK K where
  toFun := tauPrime K
  invFun := tauPrime K
  left_inv := tauPrime_tauPrime K
  right_inv := tauPrime_tauPrime K

theorem coe_tauPrime (𝔓 : PrimeK K) :
    ((tauPrime K 𝔓).asIdeal : FI K) = tauI K (𝔓.asIdeal : FI K) := by
  ext x
  rw [mem_tauI, FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨tauO K a, ha, rfl⟩
  · rintro ⟨b, hb, hbx⟩
    refine ⟨tauO K b, ?_, ?_⟩
    · rw [mem_tauPrime]
      have : tauO K (tauO K b) = b := RingOfIntegers.ext (tau_tau K b)
      rwa [this]
    · show tau K (b : K.K) = x
      have hb' : ((b : 𝓞 K.K) : K.K) = tau K x := hbx
      rw [hb', tau_tau]

theorem tauIHom_injective : Function.Injective (tauIHom K) := fun I J h => by
  have := congrArg (tauI K) (show tauI K I = tauI K J from h)
  rwa [tauI_tauI, tauI_tauI] at this

/-- **Valuations and `τ`**: `v_𝔓(τ𝔠) = v_{τ𝔓}(𝔠)`. -/
theorem count_tauI (𝔓 : PrimeK K) {I : FI K} (hI : I ≠ 0) :
    count K.K 𝔓 (tauI K I) = count K.K (tauPrime K 𝔓) I := by
  have h1 := finprod_heightOneSpectrum_factorization' (K := K.K) hI
  have h2 : tauI K I = ∏ᶠ v : PrimeK K,
      ((v.asIdeal : FI K)) ^ (count K.K (tauPrime K v) I) := by
    conv_lhs => rw [← h1]
    have := (tauIHom K : FI K →* FI K).map_finprod_of_injective (tauIHom_injective K)
      (fun v : PrimeK K => (v.asIdeal : FI K) ^ (count K.K v I))
    rw [show tauI K (∏ᶠ v : PrimeK K, (v.asIdeal : FI K) ^ count K.K v I) = _ from this]
    rw [← finprod_comp_equiv (tauPrimeEquiv K)]
    refine finprod_congr fun v => ?_
    show tauIHom K (((tauPrime K v).asIdeal : FI K) ^ count K.K (tauPrime K v) I) = _
    rw [map_zpow₀]
    show (tauI K ((tauPrime K v).asIdeal : FI K)) ^ _ = _
    rw [coe_tauPrime, tauI_tauI]
  rw [h2]
  refine count_finprod K.K 𝔓 (fun v => count K.K (tauPrime K v) I) ?_
  have hfin := finite_factors (K := K.K) I
  rw [Filter.eventually_cofinite] at hfin ⊢
  refine (hfin.preimage (tauPrimeEquiv K).injective.injOn).subset ?_
  intro v hv
  exact hv

theorem tauI_ne_zero {I : FI K} (hI : I ≠ 0) : tauI K I ≠ 0 := fun h =>
  hI (by simpa using congrArg (tauI K) h)

/-- **`nc:lem:fibre`(a)**: for `𝔍 ∈ 𝒥` the exponents at `𝔓` and `τ𝔓` are opposite. -/
theorem count_add_count_tau {J : FI K} (h : J * tauI K J = 1) (𝔓 : PrimeK K) :
    count K.K 𝔓 J + count K.K (tauPrime K 𝔓) J = 0 := by
  have hJ : J ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  have := congrArg (count K.K 𝔓) h
  rwa [count_mul K.K 𝔓 hJ (tauI_ne_zero K hJ), count_one, count_tauI K 𝔓 hJ] at this

/-- **`nc:lem:fibre`(a)**: for `𝔍 ∈ 𝒥` the exponent at a prime with `τ𝔓 = 𝔓` (above an inert or
ramified prime of `F`) is `0`. -/
theorem count_eq_zero_of_stable {J : FI K} (h : J * tauI K J = 1) {𝔓 : PrimeK K}
    (h𝔓 : tauPrime K 𝔓 = 𝔓) : count K.K 𝔓 J = 0 := by
  have := count_add_count_tau K h 𝔓
  rw [h𝔓] at this
  omega

/-- For `s ∈ K¹`: `v_{τ𝔓}(s) = -v_𝔓(s)`. -/
theorem count_tau_of_relNorm_one {s : K.K} (hs : relNorm K s = 1) (𝔓 : PrimeK K) :
    count K.K (tauPrime K 𝔓) (spanSingleton _ s) = -count K.K 𝔓 (spanSingleton _ s) := by
  have h : (spanSingleton (𝓞 K.K)⁰ s : FI K) * tauI K (spanSingleton _ s) = 1 := by
    rw [tauI_spanSingleton, ← map_mul, ← incl_relNorm, hs, map_one, map_one]
  have := count_add_count_tau K h 𝔓
  omega

/-- A nonzero fractional ideal all of whose exponents are `≥ 0` is integral. -/
theorem le_one_of_count_nonneg {Q : FI K} (hQ : Q ≠ 0) (h : ∀ v : PrimeK K, 0 ≤ count K.K v Q) :
    Q ≤ 1 := by
  rw [← finprod_heightOneSpectrum_factorization' (K := K.K) hQ]
  refine finprod_induction (fun J : FI K => J ≤ 1) le_rfl (fun x y hx hy => ?_) fun v => ?_
  · calc x * y ≤ 1 * 1 := mul_le_mul' hx hy
      _ = 1 := one_mul 1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (h v)
    rw [hn, zpow_natCast, ← FractionalIdeal.coeIdeal_pow]
    exact FractionalIdeal.coeIdeal_le_one

/-- `I ≤ J` iff `v(J) ≤ v(I)` at every prime, for nonzero fractional ideals. -/
theorem le_iff_count {I J : FI K} (hI : I ≠ 0) (hJ : J ≠ 0) :
    I ≤ J ↔ ∀ v : PrimeK K, count K.K v J ≤ count K.K v I := by
  refine ⟨fun h v => count_mono K.K v hI h, fun h => ?_⟩
  have hQ : I * J⁻¹ ≠ 0 := mul_ne_zero hI (inv_ne_zero hJ)
  have h1 : I * J⁻¹ ≤ 1 := le_one_of_count_nonneg K hQ fun v => by
    rw [count_mul K.K v hI (inv_ne_zero hJ), count_inv]
    linarith [h v]
  calc I = I * J⁻¹ * J := by rw [mul_assoc, inv_mul_cancel₀ hJ, mul_one]
    _ ≤ 1 * J := mul_le_mul' h1 le_rfl
    _ = J := one_mul J

/-- `τ𝔓 = 𝔓` iff `𝔓` is stable under conjugation (`IsConjStablePrime` of Part III), i.e. iff `𝔓`
lies above an inert or ramified prime of `F`; `IsSplitPrime K 𝔭` asks for a prime above `𝔭`
that is not stable. -/
theorem tauPrime_eq_iff (𝔓 : PrimeK K) : tauPrime K 𝔓 = 𝔓 ↔ IsConjStablePrime K 𝔓 := by
  constructor
  · intro h x hx
    refine ⟨tauO K x, ?_, rfl⟩
    have hx' : x ∈ (tauPrime K 𝔓).asIdeal := by rw [h]; exact hx
    exact (mem_tauPrime K).1 hx'
  · intro h
    apply HeightOneSpectrum.ext
    have hle : 𝔓.asIdeal ≤ (tauPrime K 𝔓).asIdeal := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := h x hx
      rw [mem_tauPrime]
      have : y = tauO K x := RingOfIntegers.ext (Subtype.ext hyx)
      rwa [← this]
    exact (𝔓.isMaximal.eq_of_le (tauPrime K 𝔓).isPrime.ne_top hle).symm

/-- A nonzero fractional ideal is determined by its exponents. -/
theorem eq_of_count_eq {I J : FI K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v : PrimeK K, count K.K v I = count K.K v J) : I = J := by
  rw [← finprod_heightOneSpectrum_factorization' (K := K.K) hI,
    ← finprod_heightOneSpectrum_factorization' (K := K.K) hJ]
  exact finprod_congr fun v => by rw [h v]

/-- **`𝒥` is free abelian on the ideals `τ𝔓/𝔓`** (`nc:lem:fibre`(a)), existence part: for every
family of exponents `k` of finite support with `k_{τ𝔓} = -k_𝔓` (so `k_𝔓 = 0` if `τ𝔓 = 𝔓`), the
ideal `𝔍 = ∏ 𝔓^{k_𝔓}` (which is `∏_{𝔭 split} (τ𝔓/𝔓)^{k_{τ𝔓}}`) lies in `𝒥` and has these
exponents. With `count_add_count_tau` and `eq_of_count_eq`, `𝔍 ↦ (v_𝔓(𝔍))_𝔓` is a bijection
from `𝒥` onto the group of such families. -/
theorem exists_J_of_exps (k : PrimeK K → ℤ) (hfin : ∀ᶠ v in Filter.cofinite, k v = 0)
    (hanti : ∀ 𝔓, k (tauPrime K 𝔓) = -k 𝔓) :
    ∃ J : FI K, J * tauI K J = 1 ∧ ∀ 𝔓, count K.K 𝔓 J = k 𝔓 := by
  set J : FI K := ∏ᶠ v : PrimeK K, (v.asIdeal : FI K) ^ k v with hJdef
  have hJ0 : J ≠ 0 := by
    refine finprod_induction (fun I : FI K => I ≠ 0) one_ne_zero (fun x y => mul_ne_zero)
      fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)
  have hτ : tauI K J = J⁻¹ := by
    have := (tauIHom K : FI K →* FI K).map_finprod_of_injective (tauIHom_injective K)
      (fun v : PrimeK K => (v.asIdeal : FI K) ^ k v)
    rw [show tauI K J = _ from this, hJdef, ← finprod_inv_distrib,
      ← finprod_comp_equiv (tauPrimeEquiv K)]
    refine finprod_congr fun v => ?_
    show tauIHom K (((tauPrime K v).asIdeal : FI K) ^ k (tauPrime K v)) = _
    rw [map_zpow₀]
    show (tauI K ((tauPrime K v).asIdeal : FI K)) ^ _ = _
    rw [coe_tauPrime, tauI_tauI, hanti, zpow_neg]
  exact ⟨J, by rw [hτ, mul_inv_cancel₀ hJ0], fun 𝔓 => count_finprod K.K 𝔓 k hfin⟩

/-! ## Lemma `nc:lem:fibre`(b): the fibre as a box of exponents -/

variable {K} (𝔞 : FI K)

theorem mem_iff_count {x : K.K} (hx : x ≠ 0) (h𝔞 : 𝔞 ≠ 0) :
    x ∈ 𝔞 ↔ ∀ v : PrimeK K, count K.K v 𝔞 ≤ count K.K v (spanSingleton _ x) := by
  rw [← le_iff_count K (spanSingleton_ne_zero_iff.2 hx) h𝔞, spanSingleton_le_iff_mem]

/-- Every element of `Φ_ν` is `d₀ s` with `s ∈ K¹`. -/
theorem fibre_subset {ν : K.F} (hν : ν ≠ 0) {d₀ d : K.K} (hd₀ : d₀ ∈ fibre K 𝔞 ν)
    (hd : d ∈ fibre K 𝔞 ν) : relNorm K (d / d₀) = 1 ∧ d = d₀ * (d / d₀) := by
  have h0 : d₀ ≠ 0 := fun h => hν (by rw [← hd₀.2, h, relNorm_zero])
  refine ⟨?_, by field_simp⟩
  rw [relNorm_div, hd.2, hd₀.2, div_self hν]

/-- **Lemma `nc:lem:fibre`(b), the fibre as a box of exponents.** Let `d₀ ∈ Φ_ν` and `s ∈ K¹`,
and write `a_𝔓 = v_𝔓((d₀)𝔞⁻¹)`, `k_𝔓 = v_{τ𝔓}(s) = -v_𝔓(s)`. Then `d₀ s ∈ Φ_ν` if and only if
`k_𝔓 ≤ a_𝔓` at every prime `𝔓` with `τ𝔓 ≠ 𝔓` (i.e. `-b_𝔭 ≤ k_𝔭 ≤ a_𝔭` at each split `𝔭`,
with `b_𝔭 = a_{τ𝔓}`). -/
theorem fibre_box {ν : K.F} (hν : ν ≠ 0) {d₀ s : K.K} (hd₀ : d₀ ∈ fibre K 𝔞 ν)
    (hs : relNorm K s = 1) :
    d₀ * s ∈ fibre K 𝔞 ν ↔ ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 →
      count K.K (tauPrime K 𝔓) (spanSingleton _ s)
        ≤ count K.K 𝔓 (spanSingleton _ d₀) - count K.K 𝔓 𝔞 := by
  have h0 : d₀ ≠ 0 := fun h => hν (by rw [← hd₀.2, h, relNorm_zero])
  have hs0 : s ≠ 0 := fun h => by rw [h, relNorm_zero] at hs; exact zero_ne_one hs
  have h𝔞 : 𝔞 ≠ 0 := fun h => h0 (by
    have := hd₀.1; rwa [h, FractionalIdeal.mem_zero_iff] at this)
  have hN : relNorm K (d₀ * s) = ν := by rw [relNorm_mul, hs, mul_one, hd₀.2]
  have hcnt : ∀ v : PrimeK K, count K.K v (spanSingleton (𝓞 K.K)⁰ (d₀ * s))
      = count K.K v (spanSingleton _ d₀) + count K.K v (spanSingleton _ s) := fun v => by
    rw [map_mul, count_mul K.K v (spanSingleton_ne_zero_iff.2 h0) (spanSingleton_ne_zero_iff.2 hs0)]
  have hd₀' := (mem_iff_count 𝔞 h0 h𝔞).1 hd₀.1
  constructor
  · rintro ⟨hmem, -⟩ 𝔓 -
    have := (mem_iff_count 𝔞 (mul_ne_zero h0 hs0) h𝔞).1 hmem 𝔓
    rw [hcnt, ← neg_neg (count K.K 𝔓 (spanSingleton _ s)), ← count_tau_of_relNorm_one K hs] at this
    linarith
  · intro h
    refine ⟨(mem_iff_count 𝔞 (mul_ne_zero h0 hs0) h𝔞).2 fun 𝔓 => ?_, hN⟩
    rw [hcnt]
    by_cases h𝔓 : tauPrime K 𝔓 = 𝔓
    · have h1 := count_tau_of_relNorm_one K hs 𝔓
      rw [h𝔓] at h1
      have h2 := hd₀' 𝔓
      omega
    · have h1 := h 𝔓 h𝔓
      rw [count_tau_of_relNorm_one K hs] at h1
      linarith

/-- **Lemma `nc:lem:fibre`(b), surjectivity**: every ideal `𝔍 = (s) ∈ 𝒫¹` in the box of
exponents is `(d/d₀)` for an element `d` of `Φ_ν`, namely `d = d₀ s`. -/
theorem fibre_surjective {ν : K.F} (hν : ν ≠ 0) {d₀ : K.K} (hd₀ : d₀ ∈ fibre K 𝔞 ν)
    {J : FI K} (s : K.K) (hs : relNorm K s = 1) (hJ : J = spanSingleton _ s)
    (hbox : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 →
      count K.K (tauPrime K 𝔓) J ≤ count K.K 𝔓 (spanSingleton _ d₀) - count K.K 𝔓 𝔞) :
    ∃ d ∈ fibre K 𝔞 ν, spanSingleton (𝓞 K.K)⁰ (d / d₀) = J := by
  have h0 : d₀ ≠ 0 := fun h => hν (by rw [← hd₀.2, h, relNorm_zero])
  refine ⟨d₀ * s, (fibre_box 𝔞 hν hd₀ hs).2 (by rwa [hJ] at hbox), ?_⟩
  rw [hJ, mul_div_cancel_left₀ _ h0]

end
end PF
end PartIV
end ArithmeticRigidity
