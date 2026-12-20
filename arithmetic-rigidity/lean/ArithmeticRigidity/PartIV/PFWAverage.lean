/-
# Part IV, Proposition `nc:prop:F`, Step 6, second half: `PF.PatternAverage`

Paper: `hexagon/part4.tex`, lines 2745-2754 ("This is the integral of `H` with respect to the
product of `σ_{∞,t}` and … the invariant probability measures on the orbits `d_π 𝒪¹_{K,v}` … the
patterns correspond bijectively to the choices of one orbit at each split `v ∣ M` … Therefore
the average of the `I_π` over all patterns, with equal weights, is `Ψ_H(t, ν)`. Moreover
`|I_π| ≤ Λ_3(η₀) ‖H‖_∞` by `nc:eq:sigmabox`.")

## Main result (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`patternAverage_of : OrbitsOccur K 𝔞 → PF.PatternAverage K 𝔞`**, with
  `Λ = Λ_3(η₀) ‖H‖_∞` (`Lam3`, the constant of `FibM.fibrePropsB`).

Proved from the constructed measures:
* `orbitInt_eq`: `I_π = Iorb(t, (d_π)_{p ∣ M})`, an integral over `K_ℝ × ∏_{p ∣ M} 𝔞_p` against
  `σ_{∞,t} × ∏_{p ∣ M} (orbit measure of d_π at p)` (`H` has level `M`; `integral_level`);
* `Iorb_congr` and `PFW.pat_eq_iff_orbitP`: `I_π` depends only on the pattern;
* `level_integral_bound`: `|I_π| ≤ Λ_3(η₀) ‖H‖_∞` and integrability (`nc:eq:sigmabox`);
* `sigmaP_eq_avg`, `Psi_eq_sum`: `Ψ_H(t_R(ν), ν)` is the equal-weight average of `Iorb` over
  the families of orbits `(o_p)_{p ∣ M}` in the fibres over `ν` (`Loc.sigmaP_apply`,
  `Loc.orbitsP_finite`; `ν ≠ 0` is regular at every `p`: `isRegularP_diagNP`);
* generic: `pi_smul_sum` (a product of averages of measures is the average of the products),
  `prod_smul_sum`, `integral_prod_pi_smul_sum`, `integral_prod_bound`.

## Hypothesis

* **(P) `OrbitsOccur K 𝔞`**: for `M ≥ 1` there are finitely many thick sets and `k₁` such that
  for every typical `ν ∈ 𝒩_𝔞`, every family of orbits of `𝒪¹_{K,p}` in `N⁻¹(ν) ∩ 𝔞_p`, `p ∣ M`,
  is the family of orbits of some `d ∈ Φ_ν`. Paper: Step 5, "In particular every pattern occurs"
  (line 2715, from `nc:eq:patterns`), together with the count of the local orbits
  (Lemma `cm:lem:local`(e), used in lines 2749-2752).

## ISSUES

1. **`PF.PatternAverage` (and the remark in `PFTypical.lean`) is not "a statement about the
   fibre measures only".** Its last clause, `∑_{π occurring} I_π = #{π occurring} · Ψ_H`, is
   false for a `ν` for which some family of local orbits is not hit by `Φ_ν` (then the left side
   omits orbit families that `Ψ_H` averages over). It needs the global statement
   `OrbitsOccur`, which holds only for typical `ν`. The statement `PatternAverage` itself is
   correct (it has the thick sets and `k₁`); it is proved here from `OrbitsOccur`.
2. **`PF.PatternCount` is weaker than `nc:eq:patterns`**: it uses the number of patterns that
   occur in place of `n_π = ∏_{𝔭 ∣ M split}(e_𝔭 + 1)`, so "every pattern of the box occurs"
   cannot be recovered from it, and `OrbitsOccur` does not follow from `PatternCount` plus local
   theory. A statement with the box count (all `π` with `v_𝔓(𝔞) ≤ π_𝔓`,
   `π_𝔓 + π_{τ𝔓} = v_𝔓(ν)` at the `𝔓 ∣ M`) would give both.
3. No error found in the paper in lines 2745-2754.
-/
import ArithmeticRigidity.PartIV.PFWOrbit
import ArithmeticRigidity.PartIV.HaarFinal

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal

namespace ArithmeticRigidity
namespace PartIV
namespace PFW

open PartIII PF

noncomputable section

/-! ## Generic measure theory: products of averages -/

section Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `σ × (c ∑_o ν_o) = c ∑_o (σ × ν_o)`. -/
theorem prod_smul_sum {L : Type*} (σ : Measure X) [SFinite σ] (c : ℝ≥0) (s : Finset L)
    (ν : L → Measure Y) [∀ o, IsFiniteMeasure (ν o)] :
    σ.prod (c • ∑ o ∈ s, ν o) = c • ∑ o ∈ s, σ.prod (ν o) := by
  ext S hS
  rw [Measure.prod_apply hS]
  simp only [smul_apply, Loc.measure_finset_sum_apply', smul_eq_mul, ENNReal.smul_def]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun o _ => measurable_measure_prodMk_left hS),
    lintegral_finsetSum _ fun o _ => measurable_measure_prodMk_left hS]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Measure.prod_apply hS]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
  {L : ι → Type*} [∀ i, Fintype (L i)]

/-- A product of weighted sums of measures is the weighted sum of the products. -/
theorem pi_smul_sum (c : ι → ℝ≥0) (μ : ∀ i, L i → Measure (Z i))
    [∀ i o, IsFiniteMeasure (μ i o)] :
    Measure.pi (fun i => c i • ∑ o, μ i o)
      = (∏ i, c i) • ∑ o : ∀ i, L i, Measure.pi fun i => μ i (o i) := by
  refine Measure.pi_eq fun s hs => ?_
  simp only [smul_apply, Loc.measure_finset_sum_apply', smul_eq_mul, ENNReal.smul_def,
    Measure.pi_pi]
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum]
  push_cast
  rfl

/-- The integral against `σ × ∏_i (c_i ∑_o μ_{i,o})`. -/
theorem integral_prod_pi_smul_sum (σ : Measure X) [SFinite σ] (c : ι → ℝ≥0)
    (μ : ∀ i, L i → Measure (Z i)) [∀ i o, IsFiniteMeasure (μ i o)]
    (f : X × (∀ i, Z i) → ℝ)
    (hf : ∀ o : ∀ i, L i, Integrable f (σ.prod (Measure.pi fun i => μ i (o i)))) :
    ∫ q, f q ∂(σ.prod (Measure.pi fun i => c i • ∑ o, μ i o))
      = ((∏ i, c i : ℝ≥0) : ℝ) *
        ∑ o : ∀ i, L i, ∫ q, f q ∂(σ.prod (Measure.pi fun i => μ i (o i))) := by
  rw [pi_smul_sum, prod_smul_sum, ENNReal.smul_def, integral_smul_measure,
    integral_finsetSum_measure fun o _ => hf o]
  rfl

/-- A bounded function that vanishes outside `B × Y`, `σ(B) ≤ Λ < ∞`, has integral at most
`Λ C` against `σ × ν`, `ν` a probability measure. -/
theorem integral_prod_bound (σ : Measure X) [SFinite σ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hfm : AEStronglyMeasurable f (σ.prod ν)) {B : Set X} (hB : MeasurableSet B)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ q, |f q| ≤ C) (hsupp : ∀ q : X × Y, q.1 ∉ B → f q = 0)
    {Λ : ℝ≥0∞} (hΛ : σ B ≤ Λ) (hΛt : Λ < ⊤) :
    Integrable f (σ.prod ν) ∧ |∫ q, f q ∂(σ.prod ν)| ≤ Λ.toReal * C := by
  set S : Set (X × Y) := B ×ˢ (Set.univ : Set Y) with hS
  have hSm : MeasurableSet S := hB.prod MeasurableSet.univ
  have hσS : σ.prod ν S = σ B := by rw [hS, Measure.prod_prod, measure_univ, mul_one]
  have hfin : σ.prod ν S < ⊤ := by rw [hσS]; exact lt_of_le_of_lt hΛ hΛt
  have hsub : Function.support f ⊆ S := by
    intro y hy
    refine ⟨?_, trivial⟩
    by_contra hb
    exact hy (hsupp y hb)
  have hint : Integrable f (σ.prod ν) := by
    rw [← integrableOn_iff_integrable_of_support_subset hsub]
    exact Measure.integrableOn_of_bounded hfin.ne hfm (ae_of_all _ fun z => by simpa using hC z)
  refine ⟨hint, ?_⟩
  have hind : Integrable (S.indicator fun _ : X × Y => C) (σ.prod ν) :=
    (integrable_indicator_iff hSm).2 (integrableOn_const hfin.ne)
  have h1 := norm_integral_le_of_norm_le hind (f := f)
    (ae_of_all _ fun y => by
      by_cases hy : y.1 ∈ B
      · have : y ∈ S := ⟨hy, trivial⟩
        simpa [Set.indicator, this] using hC y
      · have : y ∉ S := fun h => hy h.1
        simp [Set.indicator, this, hsupp y hy])
  rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [Measure.real, hσS]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hΛt.ne hΛ) hC0

end Generic

attribute [local instance] numberField_K numberField_F

open FibP FibM Loc PartII.Fibres

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## Functions of level `M` against `σ × ∏_p μ_p` -/

/-- `Psi_eq_pi` for arbitrary probability measures at the finite places. -/
theorem integral_level {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hH : LevelFn K 𝔞 M H) (σ : Measure (mixedSpace K.K)) [SFinite σ]
    (μ : ∀ p : Nat.Primes, Measure (AHatP K 𝔞 p)) [∀ p, IsProbabilityMeasure (μ p)] :
    ∫ y, H y ∂(σ.prod (Measure.infinitePi μ))
      = ∫ q, H (q.1, extI (primesDvd M hM) q.2)
        ∂(σ.prod (Measure.pi fun p : primesDvd M hM => μ p)) := by
  have h1 : ∀ q : G K 𝔞, H q
      = H (q.1, extI (primesDvd M hM) ((primesDvd M hM).restrict q.2)) :=
    fun q => levelFn_congr hH q.1 _ _ fun p hp =>
      (extI_restrict _ q.2 p ((mem_primesDvd hM p).2 hp)).symm
  have h2 := Measure.infinitePi_map_restrict (μ := μ) (I := primesDvd M hM)
  have h3 : σ.prod (Measure.pi fun p : primesDvd M hM => μ p)
      = (σ.prod (Measure.infinitePi μ)).map (Prod.map id (primesDvd M hM).restrict) := by
    rw [← Measure.map_prod_map _ _ measurable_id (Finset.measurable_restrict _), Measure.map_id,
      h2]
  rw [h3, integral_map]
  · exact integral_congr_ae (ae_of_all _ h1)
  · exact (measurable_id.prodMap (Finset.measurable_restrict _)).aemeasurable
  · exact (hc.measurable.comp (measurable_fst.prodMk
      ((continuous_extI _).measurable.comp measurable_snd))).aestronglyMeasurable

instance instProbOrbitHaar (p : ℕ) [Fact p.Prime] (x : AHatP K 𝔞 p) :
    IsProbabilityMeasure (orbitHaar K 𝔞 p x) := (isInvProbP_orbitHaar x).1

theorem toProb_orbitMeasureP (p : ℕ) [Fact p.Prime] (x : AHatP K 𝔞 p) :
    toProb (orbitMeasureP K 𝔞 p (orbitP K 𝔞 p x)) = orbitHaar K 𝔞 p x := by
  rw [orbitMeasureP_orbitP]
  unfold toProb
  rw [ite_eq_left (instProbOrbitHaar p x)]

/-- The integral of `H` against `σ_{∞,t}` times the orbit measures of the points `x_p`, `p ∣ M`
(`I_π` of Step 6, as a function of the local orbits). -/
def Iorb (M : ℕ) (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (t : mixedSpace K.F)
    (x : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) : ℝ :=
  ∫ q, H (q.1, extI (primesDvd M hM) q.2)
    ∂((sigmaInf K t).prod
      (Measure.pi fun p : primesDvd M hM => orbitHaar K 𝔞 (p : Nat.Primes) (x p)))

/-- `I_π` is `Iorb` at the diagonal images of `d_π`. -/
theorem orbitInt_eq {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hH : LevelFn K 𝔞 M H) (R : (K.K →+* ℂ) → ℝ) (d : 𝔞) :
    orbitInt K 𝔞 H R d
      = Iorb M hM H (typeAt K R (relNorm K (d : K.K))) fun p => diagAP K 𝔞 (p : Nat.Primes) d := by
  unfold orbitInt orbitSigma Iorb
  have : (fun p : Nat.Primes => toProb (orbitMeasureP K 𝔞 p (orbitP K 𝔞 p (diagAP K 𝔞 p d))))
      = fun p : Nat.Primes => orbitHaar K 𝔞 p (diagAP K 𝔞 p d) :=
    funext fun p => toProb_orbitMeasureP (p : ℕ) _
  rw [this]
  exact integral_level hM hc hH _ _

/-- `Iorb` depends only on the orbits. -/
theorem Iorb_congr {M : ℕ} (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (t : mixedSpace K.F)
    {x x' : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)}
    (h : ∀ p : primesDvd M hM,
      orbitP K 𝔞 (p : Nat.Primes) (x p) = orbitP K 𝔞 (p : Nat.Primes) (x' p)) :
    Iorb M hM H t x = Iorb M hM H t x' := by
  unfold Iorb
  have : (fun p : primesDvd M hM => orbitHaar K 𝔞 (p : Nat.Primes) (x p))
      = fun p : primesDvd M hM => orbitHaar K 𝔞 (p : Nat.Primes) (x' p) := by
    funext p
    rw [← orbitMeasureP_orbitP, ← orbitMeasureP_orbitP, h p]
  rw [this]

/-- The constant `Λ_3(η₀)` of Lemma `nc:lem:fibreprops`(b) (see `FibM.fibrePropsB`). -/
def Lam3 (K : CField) (η₀ : ℝ) : ℝ := (haarOne K (K1Rbox K (max 1 (9 / η₀)))).toReal

theorem sigmaInf_box3_le {η₀ : ℝ} (hη₀ : 0 < η₀) {t : mixedSpace K.F}
    (ht : t ∈ typeBoxAway K 9 η₀) :
    sigmaInf K t (boxC K 3) ≤ haarOne K (K1Rbox K (max 1 (9 / η₀))) := by
  have htb : t ∈ FRbullet K := ⟨ht.1.2, fun ρ hρ h0 => by
    have := ht.2 ρ hρ
    rw [h0] at this
    linarith⟩
  refine sigmaInf_box_le (HaarOne.isHaarOne_haarOne K) htb (le_max_left _ _) fun ρ hρ => ?_
  set B : ℝ := max 1 (9 / η₀)
  have h1 : 9 / η₀ ≤ B := le_max_right _ _
  have h2 : (9 : ℝ) ≤ B * η₀ := by
    have := mul_le_mul_of_nonneg_right h1 hη₀.le
    rwa [div_mul_cancel₀ _ hη₀.ne'] at this
  have hB0 : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  calc (3 : ℝ) ^ 2 = 9 := by norm_num
    _ ≤ B * η₀ := h2
    _ ≤ B * normAtPlace ρ t := mul_le_mul_of_nonneg_left (ht.2 ρ hρ) hB0

/-- Integrability and the bound `Λ_3(η₀) ‖H‖_∞` (`nc:eq:sigmabox`) for the integral of `H`
against `σ_{∞,t}` times any probability measure on `∏_{p ∣ M} 𝔞_p`. -/
theorem level_integral_bound {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hs : SuppInBox K 𝔞 3 H) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |H x| ≤ C) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {t : mixedSpace K.F} (ht : t ∈ typeBoxAway K 9 η₀)
    (ν : Measure (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes))) [IsProbabilityMeasure ν] :
    Integrable (fun q : mixedSpace K.K × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) =>
        H (q.1, extI (primesDvd M hM) q.2)) ((sigmaInf K t).prod ν) ∧
      |∫ q, H (q.1, extI (primesDvd M hM) q.2) ∂((sigmaInf K t).prod ν)| ≤ Lam3 K η₀ * C := by
  refine integral_prod_bound (sigmaInf K t) ν ?_ (isClosed_boxC 3).measurableSet hC0
    (fun q => hC _) (fun q hq => hs _ hq) (sigmaInf_box3_le hη₀ ht)
    ((HaarOne.isHaarOne_haarOne K).2.2.1 _ (isCompact_K1Rbox _))
  exact (hc.measurable.comp (measurable_fst.prodMk
    ((continuous_extI _).measurable.comp measurable_snd))).aestronglyMeasurable

instance instProbOrbitMeasure (p : ℕ) [Fact p.Prime] (δ : NHatP K 𝔞 p)
    (o : ↥(orbitsP K 𝔞 p δ)) : IsProbabilityMeasure (orbitMeasureP K 𝔞 p o.1) := by
  obtain ⟨x, -, hx⟩ := o.2
  rw [hx, orbitMeasureP_orbitP]
  infer_instance

/-- `σ_{p,δ}` as a measure, for regular `δ ∈ N(𝔞_p)`: the average over the orbits. -/
theorem sigmaP_eq_avg (p : ℕ) [Fact p.Prime] {δ : NHatP K 𝔞 p} (hreg : IsRegularP K 𝔞 p δ)
    (hr : δ ∈ Set.range (normHatP K 𝔞 p)) [Fintype ↥(orbitsP K 𝔞 p δ)] :
    sigmaP K 𝔞 p δ = ((Fintype.card ↥(orbitsP K 𝔞 p δ) : ℝ≥0)⁻¹) •
      ∑ o : ↥(orbitsP K 𝔞 p δ), orbitMeasureP K 𝔞 p o.1 := by
  have hne : Fintype.card ↥(orbitsP K 𝔞 p δ) ≠ 0 := by
    obtain ⟨x, hx⟩ := hr
    haveI : Nonempty ↥(orbitsP K 𝔞 p δ) := ⟨⟨orbitP K 𝔞 p x, x, hx, rfl⟩⟩
    exact Fintype.card_ne_zero
  ext S _
  rw [sigmaP_apply hreg hr, smul_apply, measure_finset_sum_apply', ENNReal.smul_def, smul_eq_mul]
  have hsum : ∀ f : Set (AHatP K 𝔞 p) → ℝ≥0∞, ∑ o ∈ (orbitsP_finite hreg).toFinset, f o
      = ∑ o : ↥(orbitsP K 𝔞 p δ), f o.1 :=
    fun f => Finset.sum_subtype _ (fun x => (orbitsP_finite hreg).mem_toFinset) f
  have hcard : ((orbitsP_finite hreg).toFinset.card : ℝ≥0∞)
      = (Fintype.card ↥(orbitsP K 𝔞 p δ) : ℝ≥0∞) := by
    simp
  rw [hsum, hcard, ENNReal.coe_inv (by exact_mod_cast hne), ENNReal.coe_natCast]

variable (K 𝔞)

/-- **(P) Every choice of local orbits occurs** (Step 5, "in particular every pattern occurs",
line 2715, with Step 6, lines 2749-2752, "the patterns correspond bijectively to the choices of
one orbit at each split `v ∣ M`; at inert and ramified `v` there is one orbit", i.e.
Lemma `cm:lem:local`(e) with the count of orbits): for `M ≥ 1` there are finitely many thick
sets and `k₁` such that for every typical `ν ∈ 𝒩_𝔞` every family of orbits of `𝒪¹_{K,p}` in
`N⁻¹(ν) ∩ 𝔞_p`, `p ∣ M`, is the family of orbits of some `d ∈ Φ_ν`. -/
def OrbitsOccur : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M), ∃ (Ps : Finset (Set (PrimeF K))) (k₁ : ℕ),
    (∀ P ∈ Ps, FibF.IsThick K P) ∧
    ∀ ν : n0 K 𝔞, (ν : K.F) ∈ normSetA K 𝔞 → Typical K 𝔞 Ps k₁ ν →
      ∀ x : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes),
        (∀ p : primesDvd M hM,
          normHatP K 𝔞 (p : Nat.Primes) (x p) = diagNP K 𝔞 (p : Nat.Primes) ν) →
        ∃ d : 𝔞, (d : K.K) ∈ fibre K 𝔞 ν ∧ ∀ p : primesDvd M hM,
          diagAP K 𝔞 (p : Nat.Primes) d ∈ orbitP K 𝔞 (p : Nat.Primes) (x p)

variable {K 𝔞}

theorem isRegularP_diagNP (p : ℕ) [Fact p.Prime] (ν : n0 K 𝔞) (hν : (ν : K.F) ≠ 0) :
    IsRegularP K 𝔞 p (diagNP K 𝔞 p ν) :=
  isRegularP_dg K 𝔞 p ν hν

/-- `Ψ_H(t_R(ν), ν)` is the average, over the families of orbits at the primes `p ∣ M`, of the
integrals of `H` against `σ_{∞,t}` times the orbit measures. -/
theorem Psi_eq_sum {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hH : LevelFn K 𝔞 M H) (hs : SuppInBox K 𝔞 3 H) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (R : (K.K →+* ℂ) → ℝ) (ν : n0 K 𝔞) (hν : (ν : K.F) ∈ normSetA K 𝔞)
    (ht : typeAt K R ν ∈ typeBoxAway K 9 η₀)
    [∀ p : primesDvd M hM, Fintype ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν))] :
    Psi K 𝔞 H (typeOf K 𝔞 R ν)
      = (∏ p : primesDvd M hM,
          (Fintype.card ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)) : ℝ))⁻¹ *
        ∑ o : ∀ p : primesDvd M hM,
            ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)),
          ∫ q, H (q.1, extI (primesDvd M hM) q.2)
            ∂((sigmaInf K (typeAt K R ν)).prod (Measure.pi fun p : primesDvd M hM =>
              orbitMeasureP K 𝔞 (p : Nat.Primes) (o p).1)) := by
  have hν0 : (ν : K.F) ≠ 0 := by
    obtain ⟨y, -, hy0, hy⟩ := hν
    rw [← hy]
    exact fun h => hy0 ((relNorm_eq_zero K).1 h)
  obtain ⟨C, hC⟩ := exists_bound_of_suppInBox K 𝔞 hc hs
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Psi_eq_pi hM hc hH]
  have hσ : (fun p : primesDvd M hM => sigmaP K 𝔞 (p : Nat.Primes) ((typeOf K 𝔞 R ν).2 p))
      = fun p : primesDvd M hM =>
        ((Fintype.card ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)) : ℝ≥0)⁻¹) •
          ∑ o : ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)),
            orbitMeasureP K 𝔞 (p : Nat.Primes) o.1 := by
    funext p
    exact sigmaP_eq_avg (p : Nat.Primes) (isRegularP_diagNP _ ν hν0)
      (FibAd.diagNP_mem_range K 𝔞 _ ν hν)
  rw [hσ]
  have hmain := integral_prod_pi_smul_sum (sigmaInf K (typeOf K 𝔞 R ν).1)
    (fun p : primesDvd M hM =>
      ((Fintype.card ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)) : ℝ≥0)⁻¹))
    (fun (p : primesDvd M hM)
      (o : ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν))) =>
      orbitMeasureP K 𝔞 (p : Nat.Primes) o.1)
    (fun q : mixedSpace K.K × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) =>
      H (q.1, extI (primesDvd M hM) q.2))
    (fun o => (level_integral_bound hM hc hs hC0 hC hη₀ ht _).1)
  rw [hmain]
  congr 1
  push_cast
  rw [Finset.prod_inv_distrib]

variable (K 𝔞)

/-- **Step 6, second half** (lines 2745-2754), from the constructed measures: if every family
of local orbits occurs (`OrbitsOccur`), then `I_π` depends only on the pattern,
`|I_π| ≤ Λ_3(η₀) ‖H‖_∞`, and the `I_π` average to `Ψ_H(t_R(ν), ν)`. -/
theorem patternAverage_of (hO : OrbitsOccur K 𝔞) : PatternAverage K 𝔞 := by
  intro M H η₀ hM hc hlev hs hη₀ _
  obtain ⟨C, hC⟩ := exists_bound_of_suppInBox K 𝔞 hc hs
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨Ps, k₁, hthick, hocc⟩ := hO M hM
  refine ⟨Lam3 K η₀ * C, Ps, k₁, mul_nonneg ENNReal.toReal_nonneg hC0, hthick, ?_⟩
  intro R ν hR hν htyp ht
  have hν0 : (ν : K.F) ≠ 0 := by
    obtain ⟨y, -, hy0, hy⟩ := hν
    rw [← hy]
    exact fun h => hy0 ((relNorm_eq_zero K).1 h)
  have h𝔞 : 𝔞 ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy, hy0, -⟩ := hν
    exact hy0 ((FractionalIdeal.mem_zero_iff _).1 hy)
  -- patterns and orbits
  have key : ∀ d d' : 𝔞, (d : K.K) ∈ fibre K 𝔞 ν → (d' : K.K) ∈ fibre K 𝔞 ν →
      (pat K M (d : K.K) = pat K M (d' : K.K) ↔ ∀ p : primesDvd M hM,
        orbitP K 𝔞 (p : Nat.Primes) (diagAP K 𝔞 (p : Nat.Primes) d)
          = orbitP K 𝔞 (p : Nat.Primes) (diagAP K 𝔞 (p : Nat.Primes) d')) := by
    intro d d' hd hd'
    have hd0 : (d : K.K) ≠ 0 := fun h0 => hν0 (by rw [← hd.2, h0, relNorm_zero])
    rw [pat_eq_iff_orbitP K 𝔞 h𝔞 M hM d d' hd0 (hd.2.trans hd'.2.symm)]
    exact ⟨fun h p => h p ((mem_primesDvd hM p).1 p.2),
      fun h p hp => h ⟨p, (mem_primesDvd hM p).2 hp⟩⟩
  set t := typeAt K R (ν : K.F) with htdef
  let J : (PrimeK K → ℤ) → ℝ := fun π =>
    if h : π ∈ pats K 𝔞 M (ν : K.F) then
      Iorb M hM H t fun p => diagAP K 𝔞 (p : Nat.Primes) ⟨h.choose, h.choose_spec.1.1⟩
    else 0
  have hJ : ∀ (π : PrimeK K → ℤ) (h : π ∈ pats K 𝔞 M (ν : K.F)),
      J π = Iorb M hM H t fun p => diagAP K 𝔞 (p : Nat.Primes) ⟨h.choose, h.choose_spec.1.1⟩ :=
    fun π h => dite_eq_left h
  have hbound : ∀ x : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes),
      |Iorb M hM H t x| ≤ Lam3 K η₀ * C := fun x =>
    (level_integral_bound hM hc hs hC0 hC hη₀ ht _).2
  refine ⟨J, ?_, ?_, ?_⟩
  · intro d₀ hd₀
    have hmem : pat K M (d₀ : K.K) ∈ pats K 𝔞 M (ν : K.F) := ⟨_, hd₀, rfl⟩
    rw [orbitInt_eq hM hc hlev, hd₀.2, hJ _ hmem]
    refine Iorb_congr hM H t ((key d₀ ⟨hmem.choose, hmem.choose_spec.1.1⟩ hd₀
      hmem.choose_spec.1).1 hmem.choose_spec.2.symm)
  · intro π
    by_cases h : π ∈ pats K 𝔞 M (ν : K.F)
    · rw [hJ π h]; exact hbound _
    · show |dite _ _ _| ≤ _
      rw [dite_eq_right h, abs_zero]
      exact mul_nonneg ENNReal.toReal_nonneg hC0
  · have hfin := finite_pats (𝔞 := 𝔞) M (ν : K.F)
    set Pt := hfin.toFinset with hPt
    haveI : ∀ p : primesDvd M hM,
        Fintype ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)) :=
      fun p => (orbitsP_finite (isRegularP_diagNP (p : Nat.Primes) ν hν0)).fintype
    have hmemP : ∀ π : ↥Pt, (π : PrimeK K → ℤ) ∈ pats K 𝔞 M (ν : K.F) :=
      fun π => hfin.mem_toFinset.1 π.2
    let rep : ↥Pt → 𝔞 := fun π => ⟨(hmemP π).choose, (hmemP π).choose_spec.1.1⟩
    have hrep : ∀ π : ↥Pt, ((rep π : 𝔞) : K.K) ∈ fibre K 𝔞 ν ∧ pat K M ((rep π : 𝔞) : K.K) = π :=
      fun π => (hmemP π).choose_spec
    let e : ↥Pt → ∀ p : primesDvd M hM,
        ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)) := fun π p =>
      ⟨orbitP K 𝔞 (p : Nat.Primes) (diagAP K 𝔞 (p : Nat.Primes) (rep π)),
        diagAP K 𝔞 (p : Nat.Primes) (rep π),
        (FibAd.normHatP_spec K 𝔞 (p : Nat.Primes)).2 (rep π) ν (hrep π).1.2.symm, rfl⟩
    have he : Function.Bijective e := by
      constructor
      · intro π π' h
        apply Subtype.ext
        rw [← (hrep π).2, ← (hrep π').2]
        exact (key (rep π) (rep π') (hrep π).1 (hrep π').1).2 fun p =>
          congrArg Subtype.val (congrFun h p)
      · intro o
        have hx : ∀ p : primesDvd M hM, ∃ x : AHatP K 𝔞 (p : Nat.Primes),
            normHatP K 𝔞 (p : Nat.Primes) x = diagNP K 𝔞 (p : Nat.Primes) ν ∧
              (o p).1 = orbitP K 𝔞 (p : Nat.Primes) x := fun p => (o p).2
        choose x hx1 hx2 using hx
        obtain ⟨d, hd, hdx⟩ := hocc ν hν htyp x hx1
        have hπ : pat K M (d : K.K) ∈ Pt := hfin.mem_toFinset.2 ⟨_, hd, rfl⟩
        refine ⟨⟨_, hπ⟩, funext fun p => Subtype.ext ?_⟩
        show orbitP K 𝔞 (p : Nat.Primes) (diagAP K 𝔞 (p : Nat.Primes) (rep ⟨_, hπ⟩)) = (o p).1
        rw [hx2 p, ← orbitP_eq_of_mem (hdx p)]
        exact (key (rep ⟨_, hπ⟩) d (hrep ⟨_, hπ⟩).1 hd).1 (hrep ⟨_, hπ⟩).2 p
    have hcard : ((pats K 𝔞 M (ν : K.F)).ncard : ℝ) = ∏ p : primesDvd M hM,
        (Fintype.card ↥(orbitsP K 𝔞 (p : Nat.Primes) (diagNP K 𝔞 (p : Nat.Primes) ν)) : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hfin, ← hPt, ← Fintype.card_coe,
        Fintype.card_of_bijective he, Fintype.card_pi]
      push_cast
      rfl
    have hne : ((pats K 𝔞 M (ν : K.F)).ncard : ℝ) ≠ 0 := by
      rw [Set.ncard_eq_toFinset_card _ hfin, ← hPt]
      obtain ⟨y, hy, -, hyν⟩ := hν
      have : pat K M y ∈ Pt := hfin.mem_toFinset.2 ⟨y, ⟨hy, hyν⟩, rfl⟩
      exact_mod_cast (Finset.card_pos.2 ⟨_, this⟩).ne'
    rw [Psi_eq_sum hM hc hlev hs hη₀ R ν hν ht, ← hcard, mul_inv_cancel_left₀ hne,
      finsum_mem_eq_finite_toFinset_sum _ hfin, ← hPt, ← Finset.sum_coe_sort Pt,
      ← he.sum_comp]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hJ _ (hmemP π)]
    unfold Iorb
    have : (fun p : primesDvd M hM => orbitHaar K 𝔞 (p : Nat.Primes)
          (diagAP K 𝔞 (p : Nat.Primes) ⟨(hmemP π).choose, (hmemP π).choose_spec.1.1⟩))
        = fun p : primesDvd M hM => orbitMeasureP K 𝔞 (p : Nat.Primes) (e π p).1 := by
      funext p
      exact (orbitMeasureP_orbitP _).symm
    rw [this]

end
end PFW
end PartIV
end ArithmeticRigidity
