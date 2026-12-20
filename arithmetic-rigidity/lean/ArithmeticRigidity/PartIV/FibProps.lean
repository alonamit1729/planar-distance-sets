/-
# Part IV, Lemma `nc:lem:fibreprops`(c), and Proposition N assembled (general `K : CField`)

Paper: `hexagon/part4.tex`, Section 8.3 (`nc:lem:fibreprops`), Section 8.4 (`nc:prop:N`).

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `levelFn_congr`: a function of level `M` does not depend on the components at `p ∤ M`.
* `Psi_eq_pi`: for `H` continuous of level `M`, `Ψ_H(t, δ)` is the integral of a function on
  `K_ℝ × ∏_{p ∣ M} 𝔞_p` against `σ_{∞,t} × ∏_{p ∣ M} σ_{p,δ_p}`.
* `psi_congr_of_level`: Lemma `nc:lem:fibreprops`(c), first statement (no hypothesis).
* `psi_eq_of_locMap`: local constancy of `Ψ_H` in `(δ_p)_{p ∣ M}` from `SigmaLocMap`.
* **`fibrePropsC_of : NormSetOpen K 𝔞 → SigmaLocMap K 𝔞 → PsiContT K 𝔞 → FibrePropsC K 𝔞`**.
* **`propositionN_final`**: `PropositionN K 𝔞` from `NormKneserInf K 𝔞`, `HaarOneNeZero K`,
  `FibrePropsAFin K 𝔞`, `RegularAE K 𝔞`.

## Hypotheses (P)

* `NormSetOpen K 𝔞`: `N(𝔞_p) ∖ {δ : some δ_v = 0}` is open in `𝔫_{0,p}` (Lemma `cm:lem:local`;
  used for "`Ω_M` is relatively open", which the paper asserts in `nc:lem:fibreprops`(c) through
  `cm:lem:fibreprops`(c)).
* `SigmaLocMap K 𝔞`: the local step of the proof of Lemma `cm:lem:fibreprops`(c) (part3.tex,
  lines 1274-1281): for `p ∣ M` and `δ'` near `δ` in `N(𝔞_p)`, `δ'/δ = N(u)` with
  `u ∈ 1 + M𝒪_{K,p}`, and multiplication by `u` carries `σ_{p,δ}` to `σ_{p,δ'}` and is the
  identity on `𝔞_p/M𝔞_p`.
* `PsiContT K 𝔞` (now PROVED: `FibS.psiContT` in `FibSection.lean`; see also
  `FibS.fibrePropsC_final`): `t ↦ Ψ_H(t, δ)` is continuous on `F_ℝ^•` for `H` continuous with compact
  support (part4.tex, proof of `nc:lem:fibreprops`(c), "For the dependence on `t`").

## ISSUES

1. `FibrePropsC` of `SettingStatements.lean` states "`Ω_M` is relatively open in
   `F_ℝ^• × 𝔫̂_{0,M}`" as `Ω_M = U ∩ {t ∈ F_ℝ^•}` with `U` open; the paper's statement
   (`nc:lem:fibreprops`(c)) only says "continuous on `Ω_M`", the openness is in
   `cm:lem:fibreprops`(c). Faithful.
2. Paper, proof of `nc:lem:fibreprops`(c) (part4.tex, "the function is jointly continuous and
   vanishes unless `η/c ≤ |x_ρ|, |u_ρ| ≤ c`"): with the parametrisation `(x_ρ, t_ρ/x_ρ)` the
   condition `w_t ∈ 𝔅_c` is `|x_ρ| ≤ c` and `|t_ρ|/|x_ρ| ≤ c`, i.e. `|t_ρ|/c ≤ |x_ρ| ≤ c`; for
   `|t_ρ| > 2η - η = η` (t near `t₀`) this gives `η/c ≤ |x_ρ| ≤ c` as claimed. Correct.
-/
import ArithmeticRigidity.PartIV.FibMeasure

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace FibP

open PartIII PartII.Fibres FibAlg FibM

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## Functions of level `M` -/

/-- The finite set of primes dividing `M`. -/
def primesDvd (M : ℕ) (hM : 1 ≤ M) : Finset Nat.Primes :=
  (Set.Finite.subset (s := (fun p : Nat.Primes => (p : ℕ)) ⁻¹' (↑(Nat.divisors M) : Set ℕ))
    ((Nat.divisors M).finite_toSet.preimage (Nat.Primes.coe_nat_injective.injOn))
    (fun p (hp : p ∈ {p : Nat.Primes | (p : ℕ) ∣ M}) => by
      simpa using ⟨hp, Nat.one_le_iff_ne_zero.1 hM⟩)).toFinset

theorem mem_primesDvd {M : ℕ} (hM : 1 ≤ M) (p : Nat.Primes) :
    p ∈ primesDvd M hM ↔ (p : ℕ) ∣ M := by
  simp [primesDvd]

/-- A function of level `M` is invariant under translations by `M 𝔞̂`, componentwise. -/
theorem levelFn_congr' {M : ℕ} {H : G K 𝔞 → ℝ} (hH : LevelFn K 𝔞 M H) (w : mixedSpace K.K)
    (y y' : AHat K 𝔞) (h : ∀ p : Nat.Primes, ∃ d : AHatP K 𝔞 p, y p = y' p + M • d) :
    H (w, y) = H (w, y') := by
  choose d hd using h
  have : y = y' + M • d := by
    funext p; simpa using hd p
  rw [this, hH]

/-- A function of level `M` does not depend on the components at the primes not dividing `M`. -/
theorem levelFn_congr {M : ℕ} {H : G K 𝔞 → ℝ} (hH : LevelFn K 𝔞 M H) (w : mixedSpace K.K)
    (y y' : AHat K 𝔞) (h : ∀ p : Nat.Primes, (p : ℕ) ∣ M → y p = y' p) : H (w, y) = H (w, y') := by
  refine levelFn_congr' hH w y y' fun p => ?_
  by_cases hp : (p : ℕ) ∣ M
  · exact ⟨0, by simp [h p hp]⟩
  · have hu : IsUnit ((M : ℕ) : ℤ_[(p : ℕ)]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd p.2).2 hp
    obtain ⟨u, hu⟩ := hu
    refine ⟨fun i => (↑u⁻¹ : ℤ_[(p : ℕ)]) * (y p i - y' p i), ?_⟩
    funext i
    have aux : ∀ a a' : ℤ_[(p : ℕ)],
        a = a' + (M : ℤ_[(p : ℕ)]) * ((↑u⁻¹ : ℤ_[(p : ℕ)]) * (a - a')) := by
      intro a a'
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]; ring
    simpa using aux _ _

/-- Extension by zero of a point of `∏_{p ∈ I} 𝔞_p`. -/
def extI (I : Finset Nat.Primes) (z : ∀ p : I, AHatP K 𝔞 (p : Nat.Primes)) : AHat K 𝔞 :=
  fun p => if hp : p ∈ I then z ⟨p, hp⟩ else 0

theorem continuous_extI (I : Finset Nat.Primes) : Continuous (extI (K := K) (𝔞 := 𝔞) I) := by
  refine continuous_pi fun p => ?_
  unfold extI
  by_cases hp : p ∈ I
  · simp only [hp, dite_true]; exact continuous_apply _
  · simp only [hp, dite_false]; exact continuous_const

theorem extI_restrict (I : Finset Nat.Primes) (y : AHat K 𝔞) (p : Nat.Primes) (hp : p ∈ I) :
    extI I (I.restrict y) p = y p := by
  simp [extI, hp]

/-- `σ_{∞,t}` is s-finite. -/
instance instSFiniteSigmaInf (t : mixedSpace K.F) : SFinite (sigmaInf K t) := by
  rcases haarOne_spec K with hH | h0
  · have hfc : IsFiniteMeasureOnCompacts (haarOne K) := ⟨fun C hC => hH.2.2.1 C hC⟩
    have hsf : SigmaFinite (haarOne K) := inferInstance
    unfold sigmaInf
    split_ifs
    · infer_instance
    · infer_instance
  · unfold sigmaInf
    split_ifs
    · rw [h0, Measure.map_zero]; infer_instance
    · infer_instance

/-- For `H` continuous of level `M`, `Ψ_H(t, δ)` is an integral over
`K_ℝ × ∏_{p ∣ M} 𝔞_p`. -/
theorem Psi_eq_pi {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hH : LevelFn K 𝔞 M H) (x : mixedSpace K.F × NHat K 𝔞) :
    Psi K 𝔞 H x = ∫ q, H (q.1, extI (primesDvd M hM) q.2)
      ∂((sigmaInf K x.1).prod
        (Measure.pi fun p : primesDvd M hM => sigmaP K 𝔞 (p : Nat.Primes) (x.2 p))) := by
  have h1 : ∀ q : G K 𝔞, H q
      = H (q.1, extI (primesDvd M hM) ((primesDvd M hM).restrict q.2)) :=
    fun q => levelFn_congr hH q.1 _ _ fun p hp =>
      (extI_restrict _ q.2 p ((mem_primesDvd hM p).2 hp)).symm
  have h2 := Measure.infinitePi_map_restrict
    (μ := fun p : Nat.Primes => sigmaP K 𝔞 p (x.2 p)) (I := primesDvd M hM)
  have h3 : (sigmaInf K x.1).prod
        (Measure.pi fun p : primesDvd M hM => sigmaP K 𝔞 (p : Nat.Primes) (x.2 p))
      = (sigma K 𝔞 x).map (Prod.map id (primesDvd M hM).restrict) := by
    unfold sigma sigmaFin
    rw [← Measure.map_prod_map _ _ measurable_id (Finset.measurable_restrict _), Measure.map_id,
      h2]
  rw [h3, integral_map]
  · unfold Psi
    exact integral_congr_ae (ae_of_all _ h1)
  · exact (measurable_id.prodMap (Finset.measurable_restrict _)).aemeasurable
  · exact (hc.measurable.comp (measurable_fst.prodMk
      ((continuous_extI _).measurable.comp measurable_snd))).aestronglyMeasurable

/-- **Lemma `nc:lem:fibreprops`(c), first statement**: for `H` continuous of level `M`,
`Ψ_H(t, δ)` depends only on `t` and `(δ_p)_{p ∣ M}`. -/
theorem psi_congr_of_level {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hH : LevelFn K 𝔞 M H) (t : mixedSpace K.F) (δ δ' : NHat K 𝔞)
    (h : ∀ p : Nat.Primes, (p : ℕ) ∣ M → δ p = δ' p) :
    Psi K 𝔞 H (t, δ) = Psi K 𝔞 H (t, δ') := by
  have : (fun p : primesDvd M hM => sigmaP K 𝔞 (p : Nat.Primes) (δ p))
      = fun p : primesDvd M hM => sigmaP K 𝔞 (p : Nat.Primes) (δ' p) := by
    funext p; rw [h p ((mem_primesDvd hM p).1 p.2)]
  rw [Psi_eq_pi hM hc hH, Psi_eq_pi hM hc hH]
  simp only [this]

/-! ## The hypotheses of Lemma `nc:lem:fibreprops`(c) -/

variable (K 𝔞)

/-- **(P), Lemma `cm:lem:local`**: `N(𝔞_p) ∖ {δ : some δ_v = 0}` is open in `𝔫_{0,p}`. -/
def NormSetOpen : Prop := ∀ p : Nat.Primes, IsOpen (normSetP K 𝔞 p)

/-- **(P), the local step of Lemma `cm:lem:fibreprops`(c)** (part3.tex, lines 1274-1281): for
`p ∣ M` and `δ₀ ∈ N(𝔞_p)` with all components nonzero, every `δ` near `δ₀` is `N(u) δ₀` with
`u ∈ 1 + M𝒪_{K,p}`; multiplication by `u` (the map `s`) is the identity modulo `M𝔞_p` and
carries `σ_{p,δ₀}` to `σ_{p,δ}`. -/
def SigmaLocMap : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ p : Nat.Primes, (p : ℕ) ∣ M → ∀ δ₀ ∈ normSetP K 𝔞 p,
    ∃ W : Set (NHatP K 𝔞 p), IsOpen W ∧ δ₀ ∈ W ∧ ∀ δ ∈ W,
      ∃ s : AHatP K 𝔞 p → AHatP K 𝔞 p, Measurable s ∧ (∀ x, ∃ y, s x = x + M • y) ∧
        sigmaP K 𝔞 p δ = (sigmaP K 𝔞 p δ₀).map s

/-- **Lemma `nc:lem:fibreprops`(c), dependence on `t`** (part4.tex, proof of (c), "For the
dependence on `t`"): `t ↦ Ψ_H(t, δ)` is continuous on `F_ℝ^•`. Proved in `FibSection.lean`
(`FibS.psiContT`). -/
def PsiContT : Prop :=
  ∀ H : G K 𝔞 → ℝ, Continuous H → HasCompactSupport H → ∀ δ : NHat K 𝔞,
    ContinuousOn (fun t : mixedSpace K.F => Psi K 𝔞 H (t, δ)) (FRbullet K)

variable {K 𝔞}

/-- Local constancy of `Ψ_H` in `(δ_p)_{p ∣ M}`. -/
theorem psi_eq_of_locMap {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hH : LevelFn K 𝔞 M H) (t : mixedSpace K.F) (δ δ₀ : NHat K 𝔞)
    (h : ∀ p ∈ primesDvd M hM, ∃ s : AHatP K 𝔞 p → AHatP K 𝔞 p, Measurable s ∧
      (∀ x, ∃ y, s x = x + M • y) ∧ sigmaP K 𝔞 p (δ p) = (sigmaP K 𝔞 p (δ₀ p)).map s) :
    Psi K 𝔞 H (t, δ) = Psi K 𝔞 H (t, δ₀) := by
  rw [Psi_eq_pi hM hc hH, Psi_eq_pi hM hc hH]
  choose s hs1 hs2 hs3 using fun p : primesDvd M hM => h p p.2
  have hmeas : (fun p : primesDvd M hM => sigmaP K 𝔞 (p : Nat.Primes) (δ p))
      = fun p : primesDvd M hM => (sigmaP K 𝔞 (p : Nat.Primes) (δ₀ p)).map (s p) := by
    funext p; exact hs3 p
  have hprob : ∀ p : primesDvd M hM,
      IsProbabilityMeasure ((sigmaP K 𝔞 (p : Nat.Primes) (δ₀ p)).map (s p)) := fun p =>
    (Measure.isProbabilityMeasure_map_iff (hs1 p).aemeasurable).2 inferInstance
  have hS : Measurable (fun (z : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) =>
      fun p : primesDvd M hM => s p (z p)) :=
    measurable_pi_iff.2 fun p => (hs1 p).comp (measurable_pi_apply p)
  show ∫ q, H (q.1, extI (primesDvd M hM) q.2)
      ∂((sigmaInf K t).prod (Measure.pi fun p : primesDvd M hM =>
        sigmaP K 𝔞 (p : Nat.Primes) (δ p))) = _
  rw [hmeas, ← Measure.pi_map_pi (fun p => (hs1 p).aemeasurable)]
  have h3 : (sigmaInf K t).prod ((Measure.pi fun p : primesDvd M hM =>
        sigmaP K 𝔞 (p : Nat.Primes) (δ₀ p)).map fun z p => s p (z p))
      = ((sigmaInf K t).prod (Measure.pi fun p : primesDvd M hM =>
        sigmaP K 𝔞 (p : Nat.Primes) (δ₀ p))).map (Prod.map id fun z p => s p (z p)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id]
  rw [h3, integral_map]
  · refine integral_congr_ae (ae_of_all _ fun q => ?_)
    refine levelFn_congr' hH q.1 _ _ fun r => ?_
    by_cases hr : r ∈ primesDvd M hM
    · obtain ⟨y, hy⟩ := hs2 ⟨r, hr⟩ (q.2 ⟨r, hr⟩)
      refine ⟨y, ?_⟩
      simp only [extI, hr, dite_true, Prod.map_snd]
      exact hy
    · exact ⟨0, by simp [extI, hr]⟩
  · exact (measurable_id.prodMap hS).aemeasurable
  · exact (hc.measurable.comp (measurable_fst.prodMk
      ((continuous_extI _).measurable.comp measurable_snd))).aestronglyMeasurable

theorem OmegaM_eq (M : ℕ) (hM : 1 ≤ M) :
    OmegaM K 𝔞 M = (⋂ p ∈ primesDvd M hM,
        {x : mixedSpace K.F × NHat K 𝔞 | x.2 p ∈ normSetP K 𝔞 p})
      ∩ {x | x.1 ∈ FRbullet K} := by
  ext x
  simp only [OmegaM, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_primesDvd]
  tauto

/-- **Lemma `nc:lem:fibreprops`(c)**, from the local facts `NormSetOpen`, `SigmaLocMap` and the
continuity in `t`. -/
theorem fibrePropsC_of (hopen : NormSetOpen K 𝔞) (hloc : SigmaLocMap K 𝔞) (hT : PsiContT K 𝔞) :
    FibrePropsC K 𝔞 := by
  intro M hM
  refine ⟨⟨_, ?_, OmegaM_eq M hM⟩, fun H hc hcs hH => ⟨?_, ?_⟩⟩
  · exact isOpen_biInter_finset fun p _ =>
      (hopen p).preimage ((continuous_apply p).comp continuous_snd)
  · exact fun t δ δ' h => psi_congr_of_level hM hc hH t δ δ' h
  · intro x0 hx0
    have hW : ∀ p : primesDvd M hM, ∃ W : Set (NHatP K 𝔞 (p : Nat.Primes)), IsOpen W ∧
        x0.2 p ∈ W ∧ ∀ δ ∈ W, ∃ s : AHatP K 𝔞 (p : Nat.Primes) → AHatP K 𝔞 (p : Nat.Primes),
          Measurable s ∧ (∀ x, ∃ y, s x = x + M • y) ∧
          sigmaP K 𝔞 (p : Nat.Primes) δ = (sigmaP K 𝔞 (p : Nat.Primes) (x0.2 p)).map s :=
      fun p => hloc M hM p ((mem_primesDvd hM p).1 p.2) _ (hx0.2 p ((mem_primesDvd hM p).1 p.2))
    choose W hWo hW0 hWs using hW
    let 𝒲 : Set (mixedSpace K.F × NHat K 𝔞) := ⋂ p : primesDvd M hM, {x | x.2 p ∈ W p}
    have h𝒲o : IsOpen 𝒲 := isOpen_iInter_of_finite fun p =>
      (hWo p).preimage ((continuous_apply (p : Nat.Primes)).comp continuous_snd)
    have hx0𝒲 : x0 ∈ 𝒲 := Set.mem_iInter.2 fun p => hW0 p
    have heq : ∀ x ∈ 𝒲, Psi K 𝔞 H (x.1, x0.2) = Psi K 𝔞 H x := by
      intro x hx
      exact (psi_eq_of_locMap hM hc hH x.1 x.2 x0.2 fun p hp =>
        hWs ⟨p, hp⟩ _ (Set.mem_iInter.1 hx ⟨p, hp⟩)).symm
    have hcont : ContinuousWithinAt (fun x : mixedSpace K.F × NHat K 𝔞 => Psi K 𝔞 H (x.1, x0.2))
        (OmegaM K 𝔞 M) x0 :=
      ((hT H hc hcs x0.2) x0.1 hx0.1).comp continuous_fst.continuousWithinAt
        (fun x hx => hx.1)
    refine hcont.congr_of_eventuallyEq ?_ (heq x0 hx0𝒲).symm
    exact Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (h𝒲o.mem_nhds hx0𝒲))
      fun x hx => (heq x hx).symm

/-! ## Proposition N, assembled -/

/-- **Proposition `nc:prop:N`** (Proposition N) from Theorem `nc:thm:NKinf`, the existence of
`Haar¹`, and the two local facts at the finite places: Lemma `cm:lem:fibreprops`(a)
(`FibrePropsAFin`) and Lemma `cm:lem:local`(d) (`RegularAE`). -/
theorem propositionN_final (hNK : NormKneserInf K 𝔞) (hne : HaarOneNeZero K)
    (hfin : FibrePropsAFin K 𝔞) (hreg : FibN.RegularAE K 𝔞) : PropositionN K 𝔞 :=
  FibN.propositionN_of (fun w ρ h => euclidNonneg K w ρ h) hNK (fibrePropsA_of hne hfin) hreg
    (sigmaBoxFinite K 𝔞)

/-- **The step `PropNStep`** of `SettingMain.lean`, from the local fact `RegularAE` alone. -/
theorem propNStep (hreg : FibN.RegularAE K 𝔞) : PropNStep K 𝔞 :=
  FibN.propNStep_of (fun w ρ h => euclidNonneg K w ρ h) hreg (sigmaBoxFinite K 𝔞)

end

end FibP
end PartIV
end ArithmeticRigidity
