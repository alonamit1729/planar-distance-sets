/-
# Part IV, Theorem `nc:thm:NKinf`: the norm Kneser inequality with places of all kinds

Paper: `part4.tex`, Section `nc:sec:NK`, subsection "The inequality".

## Results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `kneserOne_mixedSpace`, `thm_NKinf_level`: **Theorem `nc:thm:NKinf` for the set of all
  infinite places, at a finite level.** For every `K : CField`, every finite norm factor `L`
  (`PartII.NormKneser.NormFactor`) with the one-set property, and every nonempty compact
  `X ⊆ K_ℝ × Λ`:
  `𝐍(X - X)` is compact and
  `(Leb_{F_ℝ} × ν)(𝐍(X - X)) ≥ (4/π)^e (6/π)^s (Leb_{K_ℝ} × Haar)(X)`,
  where `K_ℝ = mixedSpace K`, `𝐍 = normInf K × L.N`, and `e = numE K`, `s = numS K`.
  A compact subset of `K_ℝ × Λ` (`Λ` finite, discrete) is exactly a set
  `⋃_a W_a × {a}` with compact windows `W_a`. This is the analogue of
  `PartII.NormKneser.thm_NKinf_level` (one factor `ℂ`) for an arbitrary signature.
* `thm_NKinf_level_measurable`: the same for measurable `X` (outer measure on the right):
  the "compact exhaustion" step of Proposition `nc:prop:N`.
* `nkinfFiniteLevel : NormKneserLevel K → NKinfFiniteLevel K`: with `L = levelFactor K M`.
* `nkinfStep_of_adelic : NKinfAdelicStep K 𝔞 → NKinfStep K 𝔞`: the step `NKinfStep` of
  `SettingMain.lean` is reduced to `NKinfAdelicStep` (below). The three two-set hypotheses of
  `NKinfStep` are not needed (they are theorems: `twoSetEuclidean`, `twoSetLorentzian`,
  `twoSetComplex`).
* `ncMainAt_of_sections''`: `ncMainAt_of_sections'` of `SettingMain.lean` with the hypotheses
  `SignatureAgrees`, `TwoSetLorentzian`, `TwoSetComplex` removed and `NKinfStep` replaced by
  `NKinfAdelicStep`.

## Remaining hypothesis

(P) `NKinfAdelicStep K 𝔞 : NKinfFiniteLevel K → NormKneserInf K 𝔞`: the passage from the
finite levels `𝒪_K/M` (uniform weights `1/(density · |𝒪_F/M|)`) to the compact groups `𝔞̂`,
`𝔫̂₀` of `SettingAdelic.lean` with the measures `Haar`, `𝗇`. It is the part of the proof of
`nc:thm:NKinf` that concerns the finite places only, and it is more than bookkeeping:
(i) the transport from `𝒪_K` to `𝔞` (locally `𝔞_v = α_v 𝒪_{K,v}`);
(ii) the identification of `𝔞̂/M𝔞̂` with `𝒪_K/M` and of sets of level `M` with subsets of
`K_ℝ × 𝒪_K/M`, and `Haar` of a class;
(iii) the limit over the levels `M^j`: `𝗇` of the compact set `𝐍(X - X)` is the infimum of
the weights of its neighbourhoods of level `M^j`. This uses the structure of the local norm
sets (Lemma `cm:lem:local`, `nc:lem:localnorms`: away from `0` the set `N(𝔞_v)` is a union of
classes of a fixed level and has the density of `localDensity`), as in `PartII/Assembly.lean`
(`haarZp_range_inter_cls`, `level_ineq`, `normKneserCompact_of_BM`).
It cannot be proved before the objects of `SettingAdelic.lean` that are only characterised
(`normHatP`: "the continuous extension of the norm, `0` if there is none") are constructed and
the local norm theory at the primes of `F` is available.

## ISSUES

1. See `ArchLayerCake.lean`, ISSUES, for the paper's proof of `nc:thm:NKinf`: it is correct.
2. `NormKneserInf` (`SettingStatements.lean`) asserts `IsCompact (normHat '' (X - X))`. In the
   model this is free of content at the finite places: `normHatP` is continuous by its
   definition (a chosen continuous extension, or `0`). The archimedean part is
   `continuous_normInf`. The inequality of `NormKneserInf`, on the other hand, is false if the
   continuous extension of the norm does not exist (`normHatP = 0`), so its proof has to
   start with the existence (which needs `𝒩_𝔞 ⊆ 𝔫₀`, `SettingAdelic.lean`, ISSUES 3).
3. `NKinfStep` has the three two-set statements as hypotheses; they are now theorems, so the
   step is equivalent to `NormKneserLevel K → NormKneserInf K 𝔞`.
4. `levelFactor K M` puts the weight `1/(density · |𝒪_F/M|)` on *every* class of `𝒪_F/M`,
   also on classes that contain no norm. So `nuM (levelFactor K M)` is an upper bound for the
   measure `𝗇_M` of the paper on sets of level `M`, with equality only in the limit over the
   levels; `NKinfFiniteLevel` is therefore (correctly) weaker than `nc:thm:NKinf`, and step
   (iii) above is needed, as in Part II.
5. (Not checked in Lean; for the port of Proposition `nc:prop:N`.) `PropNStep`
   (`SettingMain.lean`) is `NormKneserInf → FibrePropsA → PropositionN`. The paper's proof
   uses two more facts that are not among these hypotheses: `Ψ_H(t, δ) = ∫ H dσ_{t,δ}` must
   be an integral of an integrable function (`σ_{∞,t}` is an infinite measure when `U¹` is
   infinite; `nc:eq:sigmabox` gives `σ_{t,δ}(𝔅_c × 𝔞̂) < ∞`; in Lean `Psi` is a Bochner
   integral, which is `0` for a non-integrable `H`), and the set of `(t, δ) ∈ 𝐍(Z - Z)`
   outside `𝒟_Ψ` must be a null set for `Leb × 𝗇` ("this excludes a null set"). Both are
   properties of the characterised objects `haarOne`, `snP`; `PropNStep` will need them as
   hypotheses or as lemmas about the constructed objects.
-/
import ArithmeticRigidity.PartIV.ArchMixed
import ArithmeticRigidity.PartIV.SettingMain

open MeasureTheory Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

open scoped Classical Pointwise ENNReal NNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Arch

open PartIII PartII.NormKneser

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## The inequality on `Λ × K_ℝ` -/

section Level

variable (L : NormFactor)

/-- `Λ × K_ℝ ≃ ((Λ × (ℝ²)^l) × ℂ^e) × (ℂ²)^s`. -/
noncomputable def toModelK : L.Λ × mixedSpace K.K ≃ᵐ ModelK L (IdxL K) (IdxE K) (IdxS K) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (mixedCoord K)).trans
    (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodAssoc.symm)

theorem toModelK_apply (p : L.Λ × mixedSpace K.K) :
    toModelK K L p = (((p.1, (mixedCoord K p.2).1), (mixedCoord K p.2).2.1),
      (mixedCoord K p.2).2.2) := rfl

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem measurePreserving_toModelK :
    MeasurePreserving (toModelK K L) ((haarM L).prod (volume : Measure (mixedSpace K.K)))
      (modelMeasureK L (IdxL K) (IdxE K) (IdxS K)) := by
  unfold toModelK modelMeasureK
  refine MeasurePreserving.trans
    ((MeasurePreserving.id _).prod (measurePreserving_mixedCoord K)) ?_
  exact (measurePreserving_prodAssoc (haarM L) (volume : Measure (IdxL K → ℝ × ℝ))
      ((volume : Measure (IdxE K → ℂ)).prod (volume : Measure (IdxS K → ℂ × ℂ)))).symm.trans
    (measurePreserving_prodAssoc ((haarM L).prod (volume : Measure (IdxL K → ℝ × ℝ)))
      (volume : Measure (IdxE K → ℂ)) (volume : Measure (IdxS K → ℂ × ℂ))).symm

/-- `((T × ℝ^l) × ℝ^e) × ℂ^s ≃ T × F_ℝ`. -/
noncomputable def ofModelF : ModelF L (IdxL K) (IdxE K) (IdxS K) ≃ᵐ L.T × mixedSpace K.F :=
  (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.prodAssoc.symm.trans (targetCoord K)))

theorem ofModelF_apply (t : ModelF L (IdxL K) (IdxE K) (IdxS K)) :
    ofModelF K L t = (t.1.1.1, targetCoord K ((t.1.1.2, t.1.2), t.2)) := rfl

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem measurePreserving_ofModelF :
    MeasurePreserving (ofModelF K L) (modelMeasureF L (IdxL K) (IdxE K) (IdxS K))
      ((nuM L).prod (volume : Measure (mixedSpace K.F))) := by
  unfold ofModelF modelMeasureF
  refine MeasurePreserving.trans
    ((measurePreserving_prodAssoc ((nuM L).prod (volume : Measure (IdxL K → ℝ)))
      (volume : Measure (IdxE K → ℝ)) (volume : Measure (IdxS K → ℂ))).trans
    (measurePreserving_prodAssoc (nuM L) (volume : Measure (IdxL K → ℝ))
      ((volume : Measure (IdxE K → ℝ)).prod (volume : Measure (IdxS K → ℂ))))) ?_
  refine (MeasurePreserving.id _).prod ?_
  exact (measurePreserving_prodAssoc (volume : Measure (IdxL K → ℝ))
    (volume : Measure (IdxE K → ℝ)) (volume : Measure (IdxS K → ℂ))).symm.trans
    (measurePreserving_targetCoord K)

/-- **Theorem `nc:thm:NKinf`, all infinite places, finite level** (finite factor first). -/
theorem kneserOne_mixedSpace (hL : L.OneSet) :
    KneserOne ((haarM L).prod (volume : Measure (mixedSpace K.K)))
      ((nuM L).prod (volume : Measure (mixedSpace K.F))) (Prod.map L.N (normInf K))
      (cE ^ numE K * cS ^ numS K) := by
  have h := kneserOne_model L (IdxL K) (IdxE K) (IdxS K) hL
  rw [← numE_eq, ← numS_eq] at h
  refine h.of_equiv (toModelK K L) ?_ (fun a b => ?_) (measurePreserving_toModelK K L)
    (ofModelF K L) (measurePreserving_ofModelF K L) (fun y => ?_)
  · have hc := continuous_mixedCoord K
    show Continuous fun p : L.Λ × mixedSpace K.K =>
      (((p.1, (mixedCoord K p.2).1), (mixedCoord K p.2).2.1), (mixedCoord K p.2).2.2)
    fun_prop
  · rw [toModelK_apply, toModelK_apply, toModelK_apply]
    show (((_, (mixedCoord K (a.2 - b.2)).1), (mixedCoord K (a.2 - b.2)).2.1),
      (mixedCoord K (a.2 - b.2)).2.2) = _
    rw [mixedCoord_sub]
    rfl
  · refine Prod.ext rfl ?_
    show normInf K y.2 = _
    rw [normInf_eq]
    rfl

/-- `(4/π)^e (6/π)^s`, as an element of `ℝ≥0`, is `c_∞ = cInf K`. -/
theorem coe_const : ((cE ^ numE K * cS ^ numS K : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (cInf K) := by
  have h : (cE ^ numE K * cS ^ numS K : ℝ≥0) = Real.toNNReal (cInf K) := by
    unfold cInf cE cS
    rw [Real.toNNReal_mul (by positivity), Real.toNNReal_pow (by positivity),
      Real.toNNReal_pow (by positivity)]
  rw [h]
  rfl

/-- The same with `K_ℝ` first, as in `G = K_ℝ × 𝔞̂`. -/
theorem kneserOne_mixedSpace' (hL : L.OneSet) :
    KneserOne ((volume : Measure (mixedSpace K.K)).prod (haarM L))
      ((volume : Measure (mixedSpace K.F)).prod (nuM L)) (Prod.map (normInf K) L.N)
      (cE ^ numE K * cS ^ numS K) :=
  (kneserOne_mixedSpace K L hL).of_equiv MeasurableEquiv.prodComm continuous_swap
    (fun _ _ => rfl) Measure.measurePreserving_swap MeasurableEquiv.prodComm
    Measure.measurePreserving_swap (fun _ => rfl)

/-- **Theorem `nc:thm:NKinf` (norm Kneser inequality with places of all kinds), for the set of
all infinite places of `F` and a finite level.** Let `L` be a finite norm factor with the
one-set property (Theorem `cm:thm:NK` at one level) and `X ⊆ K_ℝ × Λ` nonempty and compact
(`X = ⋃_a W_a × {a}` with compact windows). Then `𝐍(X - X)` is compact and
`(Leb × ν)(𝐍(X - X)) ≥ (4/π)^e (6/π)^s (Leb × Haar)(X)`. -/
theorem thm_NKinf_level (hL : L.OneSet) (X : Set (mixedSpace K.K × L.Λ)) (hX : IsCompact X)
    (hne : X.Nonempty) :
    IsCompact (Prod.map (normInf K) L.N '' (X - X)) ∧
    ENNReal.ofReal (cInf K) * ((volume : Measure (mixedSpace K.K)).prod (haarM L)) X
      ≤ ((volume : Measure (mixedSpace K.F)).prod (nuM L))
          (Prod.map (normInf K) L.N '' (X - X)) :=
  ⟨isCompact_normDiff (continuous_normInf K) continuous_of_discreteTopology hX, by
    rw [← coe_const]
    exact kneserOne_mixedSpace' K L hL X hX hne⟩

/-- **The same for measurable sets** (outer measure on the right; `𝐍(A - A)` need not be
measurable): the form in which Theorem `nc:thm:NKinf` enters the proof of Proposition
`nc:prop:N` after the compact exhaustion. -/
theorem thm_NKinf_level_measurable (hL : L.OneSet) (A : Set (mixedSpace K.K × L.Λ))
    (hA : MeasurableSet A)
    (hfin : ((volume : Measure (mixedSpace K.K)).prod (haarM L)) A ≠ ⊤) :
    ENNReal.ofReal (cInf K) * ((volume : Measure (mixedSpace K.K)).prod (haarM L)) A
      ≤ ((volume : Measure (mixedSpace K.F)).prod (nuM L))
          (Prod.map (normInf K) L.N '' (A - A)) := by
  rw [← coe_const]
  exact (kneserOne_mixedSpace' K L hL).measurableSet hA hfin

end Level

/-! ## The finite levels of `K/F` -/

/-- Theorem `nc:thm:NKinf` at every finite level `M` of `K/F` (for `𝔞 = 𝒪_K`): the statement
`thm_NKinf_level` for the factors `levelFactor K M`. -/
def NKinfFiniteLevel : Prop :=
  ∀ (M : ℕ) (hM : M ≠ 0) (X : Set (mixedSpace K.K × (levelFactor K M hM).Λ)),
    IsCompact X → X.Nonempty →
    IsCompact (Prod.map (normInf K) (levelFactor K M hM).N '' (X - X)) ∧
    ENNReal.ofReal (cInf K) *
        ((volume : Measure (mixedSpace K.K)).prod (haarM (levelFactor K M hM))) X
      ≤ ((volume : Measure (mixedSpace K.F)).prod (nuM (levelFactor K M hM)))
          (Prod.map (normInf K) (levelFactor K M hM).N '' (X - X))

/-- From the norm Kneser inequality at the finite places (`cm:thm:NK`, level by level) to the
inequality with all infinite places, level by level. -/
theorem nkinfFiniteLevel (h : NormKneserLevel K) : NKinfFiniteLevel K :=
  fun M hM X hX hne => thm_NKinf_level K (levelFactor K M hM) (h M hM) X hX hne

variable (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P) The adelic assembly** for Theorem `nc:thm:NKinf`: from the finite levels of `𝒪_K`
to `G = K_ℝ × 𝔞̂` with `Leb × Haar` and `Leb × 𝗇` (transport from `𝒪_K` to `𝔞`, sets of level
`M`, limit over the levels). See the header. To be ported from `PartII/Assembly.lean`. -/
def NKinfAdelicStep : Prop := NKinfFiniteLevel K → NormKneserInf K 𝔞

/-- The step `NKinfStep` of `SettingMain.lean`, from the adelic assembly alone. -/
theorem nkinfStep_of_adelic (h : NKinfAdelicStep K 𝔞) : NKinfStep K 𝔞 :=
  fun _ _ _ hNK => h (nkinfFiniteLevel K hNK)

/-- `ncMainAt_of_sections'` (`SettingMain.lean`) without the hypotheses `SignatureAgrees`,
`TwoSetLorentzian`, `TwoSetComplex` (now theorems) and with `NKinfStep` replaced by the adelic
assembly `NKinfAdelicStep`. -/
theorem ncMainAt_of_sections'' {c : ℝ} (hbal : Balancing K c) (hNK : NormKneserLevel K)
    (hbox : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → BoxCount K 𝔞 c)
    (h0 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → Step0 K 𝔞 c)
    (hE : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremE K 𝔞)
    (hF : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionF K 𝔞)
    (hEQ : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremEQ K 𝔞 c)
    (hred : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → ReductionLemma K 𝔞)
    (horb : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → OrbitCount K 𝔞)
    (hA : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsA K 𝔞)
    (hB : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsB K 𝔞)
    (hC : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsC K 𝔞)
    (hstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LimitStep K 𝔞 c)
    (hTstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LemmaTStep K 𝔞 c)
    (hNstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropNStep K 𝔞)
    (hAd : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → NKinfAdelicStep K 𝔞) :
    NcMainAt K :=
  ncMainAt_of_sections' K (signatureAgrees K) hbal twoSetLorentzian twoSetComplex hNK hbox h0 hE
    hF hEQ hred horb hA hB hC hstep hTstep hNstep
    (fun 𝔞 h𝔞 => nkinfStep_of_adelic K 𝔞 (hAd 𝔞 h𝔞))

end Arch
end PartIV
end ArithmeticRigidity
