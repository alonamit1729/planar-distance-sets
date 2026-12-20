/-
# Part IV, Section `nc:sec:NK`: the induction step of Theorem `nc:thm:NKinf` for measure spaces

Paper: `part4.tex`, subsection "The inequality" (Theorem `nc:thm:NKinf` and its proof).

The proof of Theorem `nc:thm:NKinf` adds one infinite place `ρ` of `F` at a time to
`Y = K_{P'} × 𝔞̂_M`. Its step is a statement about two measure spaces with "norm maps":

* `Y` with a measure `μ_Y`, a map `N₁ : Y → S` and a measure `ν_S` on `S`, satisfying the
  **one-set** inequality `c₁ μ_Y(A) ≤ ν_S(N₁(A - A))` for nonempty compact `A` (`KneserOne`);
* `Z = K_ρ` with `μ_Z`, `N₂ : Z → T`, `ν_T`, satisfying the **two-set** inequality in the
  `min` form, `c₂ min(μ_Z(W), μ_Z(W')) ≤ ν_T(N₂(W - W'))` for nonempty compact `W, W'`
  (`KneserTwo`; Theorem `nc:lem:twoset`).

Then `Y × Z` satisfies the one-set inequality with constant `c₁ c₂` (`KneserOne.prod`).
This file proves that step (`PartII.NormKneser.NormFactor.layerCake` is the case of a finite
`Y`), the transport of `KneserOne` along measure-preserving isomorphisms
(`KneserOne.transport`, `KneserOne.of_equiv`), the iteration over `n` copies of `Z`
(`KneserOne.prod_pi`, `KneserOne.prod_pi_fintype`), and the extension from compact to
measurable sets of finite measure (`KneserOne.measurableSet`).

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## ISSUES (the paper's proof of `nc:thm:NKinf`, lines "This is the induction of Theorem
`cm:thm:NKinf`" to "`= m(X)`" of `part4.tex`)

1. **The tensorization is correct, and it is not a tensorization of `min`-inequalities.**
   What is multiplied is a *one-set* inequality on `Y` (for `A_τ - A_τ`) with a *two-set*
   `min`-inequality on the new factor `K_ρ`; the result is a one-set inequality. The two-set
   `min` form is needed at the new place because the two sections `X_y`, `X_{y'}` are
   different sets; it is not needed (and not claimed) on `Y`. A product of two two-set
   `min`-inequalities would *not* follow by this argument: the level sets `A_τ`, `A'_τ` of two
   different sets `X`, `X'` have measures whose minimum does not integrate to
   `min(m(X), m(X'))`. The paper does not claim it (Proposition `nc:prop:geomean` says
   explicitly that it "concerns the local inequalities only").
2. The function `h(s) = sup{τ : s ∈ 𝐍₁(A_τ - A_τ)}` of the paper is not needed: with
   `g(s)` the measure of the section of `𝐍(X - X)` over `s` (measurable, because `𝐍(X - X)`
   is compact), `{g ≥ c_ρ τ} ⊇ 𝐍₁(A_τ - A_τ)`, and the layer cake formula is applied to `g`
   itself. The paper's sentence "so `h` is measurable" is true but its reason is incomplete
   as written (a decreasing family of compact sets `C_τ` gives
   `{h ≥ τ} = ⋂_{τ' < τ} C_{τ'}`, which is what makes `h` measurable; `{h ≥ τ} ⊇ C_τ` alone
   does not). Nothing depends on it.
3. "For a compact set `W_a` the function `w' ↦ |(W_a)_{w'}|` is upper semicontinuous": proved
   here (`isCompact_section_ge`) from outer regularity of the measure on `K_ρ`.
4. The two-set theorem is applied to `X_y`, `X_{y'}` with `y, y' ∈ A_τ`, `τ > 0`; they are
   nonempty because their measure is `≥ τ > 0`. The paper says "and `X_y, X_{y'} ≠ ∅`"; this
   is automatic.
-/
import Mathlib

open MeasureTheory Set

open scoped Pointwise ENNReal NNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Arch

/-- **One-set norm Kneser inequality with constant `c`** for a measured group `(Y, μ)` with
"norm" `N : Y → S` and a measure `ν` on `S`: `c μ(X) ≤ ν(N(X - X))` for every nonempty compact
`X ⊆ Y`. (For non-measurable `N(X - X)` the right-hand side is the outer measure; in the
applications `N` is continuous and `N(X - X)` is compact.) -/
def KneserOne {Y S : Type*} [Sub Y] [TopologicalSpace Y] [MeasurableSpace Y] [MeasurableSpace S]
    (μ : Measure Y) (ν : Measure S) (N : Y → S) (c : ℝ≥0) : Prop :=
  ∀ X : Set Y, IsCompact X → X.Nonempty → c * μ X ≤ ν (N '' (X - X))

/-- **Two-set norm Kneser inequality (`min` form) with constant `c`**:
`c min(μ(W), μ(W')) ≤ ν(N(W - W'))` for nonempty compact `W, W'`
(the form of Theorem `nc:lem:twoset`). -/
def KneserTwo {Z T : Type*} [Sub Z] [TopologicalSpace Z] [MeasurableSpace Z] [MeasurableSpace T]
    (μ : Measure Z) (ν : Measure T) (N : Z → T) (c : ℝ≥0) : Prop :=
  ∀ W W' : Set Z, IsCompact W → IsCompact W' → W.Nonempty → W'.Nonempty →
    c * min (μ W) (μ W') ≤ ν (N '' (W - W'))

theorem KneserTwo.kneserOne {Z T : Type*} [Sub Z] [TopologicalSpace Z] [MeasurableSpace Z]
    [MeasurableSpace T] {μ : Measure Z} {ν : Measure T} {N : Z → T} {c : ℝ≥0}
    (h : KneserTwo μ ν N c) : KneserOne μ ν N c := fun X hX hne => by
  simpa using h X X hX hX hne hne

/-! ## Sections of a compact set -/

section Section

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem isCompact_section {X : Set (Y × Z)} (hX : IsCompact X) [T2Space Y] (y : Y) :
    IsCompact (Prod.mk y ⁻¹' X) := by
  have h1 : IsCompact (X ∩ (Prod.fst ⁻¹' {y})) :=
    hX.inter_right (isClosed_singleton.preimage continuous_fst)
  have h2 : Prod.mk y ⁻¹' X = Prod.snd '' (X ∩ (Prod.fst ⁻¹' {y})) := by
    ext z
    constructor
    · intro hz
      exact ⟨(y, z), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨y', z'⟩, ⟨hz, hy⟩, rfl⟩
      have : y' = y := hy
      subst this
      exact hz
  rw [h2]
  exact h1.image continuous_snd

omit [TopologicalSpace Y] [TopologicalSpace Z] in
theorem section_subset_snd_image (X : Set (Y × Z)) (y : Y) :
    Prod.mk y ⁻¹' X ⊆ Prod.snd '' X := fun z hz => ⟨(y, z), hz, rfl⟩

variable [MeasurableSpace Z]

/-- **Upper semicontinuity of the measure of the sections of a compact set** (used in the
proof of Theorem `nc:thm:NKinf`: "`W^τ_a` is compact"): for compact `X ⊆ Y × Z` and `τ > 0` the
set `A_τ = {y : |X_y| ≥ τ}` is compact. -/
theorem isCompact_section_ge [T2Space Y] (μ : Measure Z) [μ.OuterRegular]
    [IsFiniteMeasureOnCompacts μ] {X : Set (Y × Z)}
    (hX : IsCompact X) {τ : ℝ} (hτ : 0 < τ) :
    IsCompact {y : Y | τ ≤ (μ (Prod.mk y ⁻¹' X)).toReal} := by
  have hsub : {y : Y | τ ≤ (μ (Prod.mk y ⁻¹' X)).toReal} ⊆ Prod.fst '' X := by
    intro y hy
    have hne : (Prod.mk y ⁻¹' X).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hy' : τ ≤ (μ (Prod.mk y ⁻¹' X)).toReal := hy
      rw [h] at hy'
      simp at hy'
      linarith
    obtain ⟨z, hz⟩ := hne
    exact ⟨(y, z), hz, rfl⟩
  refine (hX.image continuous_fst).of_isClosed_subset ?_ hsub
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  have hy' : (μ (Prod.mk y ⁻¹' X)).toReal < τ := not_le.1 hy
  have htop : μ (Prod.mk y ⁻¹' X) ≠ ⊤ := (isCompact_section hX y).measure_lt_top.ne
  have hlt : μ (Prod.mk y ⁻¹' X) < ENNReal.ofReal τ := by
    rwa [ENNReal.lt_ofReal_iff_toReal_lt htop]
  obtain ⟨U, hU, hUo, hUlt⟩ := (Prod.mk y ⁻¹' X).exists_isOpen_lt_of_lt _ hlt
  refine ⟨(Prod.fst '' (X \ (Prod.snd ⁻¹' U)))ᶜ, ?_, ?_, ?_⟩
  · intro y' hy'' hge
    apply hy''
    by_contra hno
    have hsubU : Prod.mk y' ⁻¹' X ⊆ U := by
      intro z hz
      by_contra hzU
      exact hno ⟨(y', z), ⟨hz, hzU⟩, rfl⟩
    have h1 : μ (Prod.mk y' ⁻¹' X) < ENNReal.ofReal τ := lt_of_le_of_lt (measure_mono hsubU) hUlt
    have h2 : (μ (Prod.mk y' ⁻¹' X)).toReal < τ := by
      rwa [← ENNReal.lt_ofReal_iff_toReal_lt h1.ne_top]
    exact absurd hge (not_le.2 h2)
  · rw [isOpen_compl_iff]
    exact ((hX.diff (hUo.preimage continuous_snd)).image continuous_fst).isClosed
  · rintro ⟨⟨y', z⟩, ⟨hz, hzU⟩, rfl⟩
    exact hzU (hU hz)

end Section

/-! ## The induction step -/

section Step

variable {Y S Z T : Type*}
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [T2Space Z]
  [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] [MeasurableSpace T]
  [OpensMeasurableSpace T]

/-- `X - X` is compact. -/
theorem isCompact_sub_self {G : Type*} [AddGroup G] [TopologicalSpace G] [ContinuousSub G]
    {X : Set G} (hX : IsCompact X) : IsCompact (X - X) := by
  have h : X - X = (fun p : G × G => p.1 - p.2) '' (X ×ˢ X) := by
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  rw [h]
  exact (hX.prod hX).image (by fun_prop)

omit [T2Space Y] [OpensMeasurableSpace Y] [T2Space Z]
  [SecondCountableTopology Z] [OpensMeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace S] [MeasurableSpace T] [OpensMeasurableSpace S] [OpensMeasurableSpace T]
  [T2Space S] [T2Space T] [SecondCountableTopology T] in
/-- `𝐍(X - X)` is compact (Theorem `nc:thm:NKinf`, "Compactness is clear"). -/
theorem isCompact_normDiff {N₁ : Y → S} {N₂ : Z → T} (hN₁ : Continuous N₁)
    (hN₂ : Continuous N₂) {X : Set (Y × Z)} (hX : IsCompact X) :
    IsCompact (Prod.map N₁ N₂ '' (X - X)) :=
  (isCompact_sub_self hX).image (hN₁.prodMap hN₂)

/-- **The induction step of Theorem `nc:thm:NKinf`** (one place added): if `(Y, μ_Y, N₁, ν_S)`
satisfies the one-set inequality with constant `c₁` and `(Z, μ_Z, N₂, ν_T)` the two-set
`min`-inequality with constant `c₂`, then `(Y × Z, μ_Y × μ_Z, N₁ × N₂, ν_S × ν_T)` satisfies the
one-set inequality with constant `c₁ c₂`.

Proof (the paper's): for compact `X ⊆ Y × Z` let `f(y) = μ_Z(X_y)`, `A_τ = {f ≥ τ}` (compact),
and `g(s) = ν_T` of the section of `E = 𝐍(X - X)` over `s`. For `y, y' ∈ A_τ` the section of
`E` over `N₁(y - y')` contains `N₂(X_y - X_{y'})`, of measure `≥ c₂ τ`. So
`{g ≥ c₂ τ} ⊇ N₁(A_τ - A_τ)`, whose measure is `≥ c₁ μ_Y(A_τ)`; integrate over `τ`
(Fubini and the layer cake formula on both sides). -/
theorem KneserOne.prod {μY : Measure Y} {νS : Measure S} {μZ : Measure Z} {νT : Measure T}
    [SFinite μZ] [SFinite νT] [IsFiniteMeasureOnCompacts μZ] [μZ.OuterRegular]
    [IsFiniteMeasureOnCompacts νT]
    {N₁ : Y → S} {N₂ : Z → T} (hN₁ : Continuous N₁) (hN₂ : Continuous N₂) {c₁ c₂ : ℝ≥0}
    (h1 : KneserOne μY νS N₁ c₁) (h2 : KneserTwo μZ νT N₂ c₂) :
    KneserOne (μY.prod μZ) (νS.prod νT) (Prod.map N₁ N₂) (c₁ * c₂) := by
  intro X hX _
  rcases eq_or_ne c₂ 0 with rfl | hc₂
  · simp
  have hc₂pos : (0 : ℝ) < c₂ := by positivity
  set E : Set (S × T) := Prod.map N₁ N₂ '' (X - X) with hE
  have hEc : IsCompact E := isCompact_normDiff hN₁ hN₂ hX
  have hEm : MeasurableSet E := hEc.measurableSet
  have hXm : MeasurableSet X := hX.measurableSet
  -- the two section functions
  set f : Y → ℝ := fun y => (μZ (Prod.mk y ⁻¹' X)).toReal with hf
  set g : S → ℝ := fun s => (νT (Prod.mk s ⁻¹' E)).toReal / c₂ with hg
  have hffin : ∀ y, μZ (Prod.mk y ⁻¹' X) ≠ ⊤ := fun y =>
    (isCompact_section hX y).measure_lt_top.ne
  have hgfin : ∀ s, νT (Prod.mk s ⁻¹' E) ≠ ⊤ := fun s =>
    (isCompact_section hEc s).measure_lt_top.ne
  have hfm : Measurable f := (measurable_measure_prodMk_left hXm).ennreal_toReal
  have hgm : Measurable g := (measurable_measure_prodMk_left hEm).ennreal_toReal.div_const _
  -- Fubini
  have hX_eq : (μY.prod μZ) X = ∫⁻ y, ENNReal.ofReal (f y) ∂μY := by
    rw [Measure.prod_apply hXm]
    refine lintegral_congr fun y => ?_
    rw [hf, ENNReal.ofReal_toReal (hffin y)]
  have hE_eq : (νS.prod νT) E = (c₂ : ℝ≥0∞) * ∫⁻ s, ENNReal.ofReal (g s) ∂νS := by
    rw [Measure.prod_apply hEm, ← lintegral_const_mul _ hgm.ennreal_ofReal]
    refine lintegral_congr fun s => ?_
    simp only [hg]
    rw [ENNReal.ofReal_div_of_pos hc₂pos, ENNReal.ofReal_toReal (hgfin s),
      ENNReal.ofReal_coe_nnreal, ENNReal.mul_div_cancel (by simpa using hc₂) (by simp)]
  -- layer cake
  have hLf := lintegral_eq_lintegral_meas_le μY (Filter.Eventually.of_forall fun y =>
    (ENNReal.toReal_nonneg : (0 : ℝ) ≤ f y)) hfm.aemeasurable
  have hLg := lintegral_eq_lintegral_meas_le νS (Filter.Eventually.of_forall fun s =>
    (div_nonneg ENNReal.toReal_nonneg hc₂pos.le : (0 : ℝ) ≤ g s)) hgm.aemeasurable
  -- the pointwise inequality between the level sets
  have key : ∀ τ ∈ Ioi (0 : ℝ), (c₁ : ℝ≥0∞) * μY {y | τ ≤ f y} ≤ νS {s | τ ≤ g s} := by
    intro τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    rcases ({y | τ ≤ f y} : Set Y).eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    have hAc : IsCompact {y | τ ≤ f y} := isCompact_section_ge μZ hX hτ'
    refine le_trans (h1 _ hAc hne) (measure_mono ?_)
    rintro _ ⟨_, ⟨y, hy, y', hy', rfl⟩, rfl⟩
    have hy1 : τ ≤ (μZ (Prod.mk y ⁻¹' X)).toReal := hy
    have hy1' : τ ≤ (μZ (Prod.mk y' ⁻¹' X)).toReal := hy'
    have hWne : ∀ y₀ : Y, τ ≤ (μZ (Prod.mk y₀ ⁻¹' X)).toReal → (Prod.mk y₀ ⁻¹' X).Nonempty := by
      intro y₀ h₀
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at h₀
      simp at h₀
      linarith
    have h3 := h2 _ _ (isCompact_section hX y) (isCompact_section hX y') (hWne y hy1)
      (hWne y' hy1')
    have hsub : N₂ '' (Prod.mk y ⁻¹' X - Prod.mk y' ⁻¹' X) ⊆ Prod.mk (N₁ (y - y')) ⁻¹' E := by
      rintro _ ⟨_, ⟨z, hz, z', hz', rfl⟩, rfl⟩
      exact ⟨(y, z) - (y', z'), ⟨(y, z), hz, (y', z'), hz', rfl⟩, rfl⟩
    have h4 : (c₂ : ℝ≥0∞) * ENNReal.ofReal τ ≤ νT (Prod.mk (N₁ (y - y')) ⁻¹' E) := by
      refine le_trans ?_ (le_trans h3 (measure_mono hsub))
      gcongr
      exact le_min ((ENNReal.ofReal_le_iff_le_toReal (hffin y)).2 hy1)
        ((ENNReal.ofReal_le_iff_le_toReal (hffin y')).2 hy1')
    show τ ≤ (νT (Prod.mk (N₁ (y - y')) ⁻¹' E)).toReal / c₂
    rw [le_div_iff₀ hc₂pos, mul_comm]
    have h5 := ENNReal.toReal_mono (hgfin _) h4
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hτ'.le] at h5
  have hmeasA : Measurable fun τ : ℝ => νS {s | τ ≤ g s} :=
    (Antitone.measurable fun a b hab => measure_mono fun s hs => le_trans hab hs)
  calc ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) * (μY.prod μZ) X
      = (c₂ : ℝ≥0∞) * ((c₁ : ℝ≥0∞) * ∫⁻ τ in Ioi (0 : ℝ), μY {y | τ ≤ f y}) := by
        rw [hX_eq, hLf]; push_cast; ring
    _ ≤ (c₂ : ℝ≥0∞) * ∫⁻ τ in Ioi (0 : ℝ), νS {s | τ ≤ g s} := by
        gcongr
        rw [← lintegral_const_mul' _ _ (by simp)]
        exact setLIntegral_mono hmeasA key
    _ = (νS.prod νT) E := by rw [hE_eq, hLg]

end Step

/-! ## Transport -/

section Transport

variable {Y S Y' S' : Type*} [AddGroup Y] [TopologicalSpace Y] [MeasurableSpace Y]
  [MeasurableSpace S] [AddGroup Y'] [TopologicalSpace Y'] [MeasurableSpace Y']
  [MeasurableSpace S']

/-- Transport of the one-set inequality along a continuous additive map `e : Y' → Y` and a map
`ψ : S → S'` with `N' = ψ ∘ N ∘ e` that do not decrease measure. -/
theorem KneserOne.transport {μ : Measure Y} {ν : Measure S} {N : Y → S} {c : ℝ≥0}
    {μ' : Measure Y'} {ν' : Measure S'} {N' : Y' → S'} (h : KneserOne μ ν N c)
    (e : Y' → Y) (he : Continuous e) (hsub : ∀ a b, e (a - b) = e a - e b)
    (ψ : S → S') (hN : ∀ y, N' y = ψ (N (e y)))
    (hμ : ∀ X, IsCompact X → μ' X ≤ μ (e '' X)) (hν : ∀ B, ν B ≤ ν' (ψ '' B)) :
    KneserOne μ' ν' N' c := by
  intro X hX hne
  have hset : ψ '' (N '' (e '' X - e '' X)) = N' '' (X - X) := by
    ext t
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by rw [hN, hsub]⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, by rw [hN, hsub]⟩
  calc (c : ℝ≥0∞) * μ' X ≤ c * μ (e '' X) := by gcongr; exact hμ X hX
    _ ≤ ν (N '' (e '' X - e '' X)) := h _ (hX.image he) (hne.image e)
    _ ≤ ν' (ψ '' (N '' (e '' X - e '' X))) := hν _
    _ = ν' (N' '' (X - X)) := by rw [hset]

/-- Transport along measure-preserving measurable equivalences. -/
theorem KneserOne.of_equiv {μ : Measure Y} {ν : Measure S} {N : Y → S} {c : ℝ≥0}
    {μ' : Measure Y'} {ν' : Measure S'} {N' : Y' → S'} (h : KneserOne μ ν N c)
    (e : Y' ≃ᵐ Y) (he : Continuous e) (hsub : ∀ a b, e (a - b) = e a - e b)
    (heμ : MeasurePreserving e μ' μ)
    (ψ : S ≃ᵐ S') (hψ : MeasurePreserving ψ ν ν') (hN : ∀ y, N' y = ψ (N (e y))) :
    KneserOne μ' ν' N' c := by
  refine h.transport e he hsub ψ hN (fun X _ => ?_) (fun B => ?_)
  · rw [e.image_eq_preimage_symm, (heμ.symm e).measure_preimage_equiv]
  · rw [ψ.image_eq_preimage_symm, (hψ.symm ψ).measure_preimage_equiv]

/-- The one-set inequality for **measurable** sets of finite measure, with the outer measure
of `N(A - A)` on the right: the "compact exhaustion" step of the proof of Proposition
`nc:prop:N` (`m(Z) ≥ m(A) - τ` for a compact `Z ⊆ A`, and `N(Z - Z) ⊆ N(A - A)`). -/
theorem KneserOne.measurableSet {Y S : Type*} [Sub Y] [TopologicalSpace Y] [MeasurableSpace Y]
    [MeasurableSpace S] {μ : Measure Y} {ν : Measure S} {N : Y → S} {c : ℝ≥0}
    [μ.InnerRegularCompactLTTop] (h : KneserOne μ ν N c) {A : Set Y} (hA : MeasurableSet A)
    (hfin : μ A ≠ ⊤) : c * μ A ≤ ν (N '' (A - A)) := by
  rw [hA.measure_eq_iSup_isCompact_of_ne_top hfin, ENNReal.mul_iSup]
  refine iSup_le fun Z => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hZA => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hZ => ?_
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (h Z hZ hne).trans (measure_mono (image_mono (sub_subset_sub hZA hZA)))

end Transport

/-! ## Several places of the same kind -/

section Power

variable {Y S Z T : Type*}
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [T2Space Z]
  [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] [MeasurableSpace T]
  [OpensMeasurableSpace T]

/-- The rearrangement `Y × Z^{n+1} ≃ (Y × Zⁿ) × Z`. -/
def splitLast (Y Z : Type*) [MeasurableSpace Y] [MeasurableSpace Z] (n : ℕ) :
    Y × (Fin (n + 1) → Z) ≃ᵐ (Y × (Fin n → Z)) × Z :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y)
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Z) 0).trans
      MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm

omit [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
  [OpensMeasurableSpace Y] [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [T2Space Z] [SecondCountableTopology Z] [OpensMeasurableSpace Z] in
theorem splitLast_apply (n : ℕ) (p : Y × (Fin (n + 1) → Z)) :
    splitLast Y Z n p = ((p.1, fun j => p.2 j.succ), p.2 0) := rfl

omit [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
  [OpensMeasurableSpace Y] [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [T2Space Z] [SecondCountableTopology Z] [OpensMeasurableSpace Z] in
theorem measurePreserving_splitLast (μY : Measure Y) (μZ : Measure Z) [SigmaFinite μY]
    [SigmaFinite μZ] (n : ℕ) :
    MeasurePreserving (splitLast Y Z n) (μY.prod (Measure.pi fun _ : Fin (n + 1) => μZ))
      ((μY.prod (Measure.pi fun _ : Fin n => μZ)).prod μZ) := by
  unfold splitLast
  refine MeasurePreserving.trans ?_ (measurePreserving_prodAssoc μY _ μZ).symm
  refine (MeasurePreserving.id μY).prod ?_
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μZ) 0).trans
    Measure.measurePreserving_swap

/-- **`n` places of the same kind added**: one-set on `Y`, two-set (`min` form) on `Z` give
one-set on `Y × Zⁿ` with constant `c₁ c₂ⁿ`. -/
theorem KneserOne.prod_pi {μY : Measure Y} {νS : Measure S} {μZ : Measure Z} {νT : Measure T}
    [SigmaFinite μY] [SigmaFinite νS] [SigmaFinite μZ] [SigmaFinite νT]
    [IsFiniteMeasureOnCompacts μZ] [μZ.OuterRegular] [IsFiniteMeasureOnCompacts νT]
    {N₁ : Y → S} {N₂ : Z → T} (hN₁ : Continuous N₁) (hN₂ : Continuous N₂) {c₁ c₂ : ℝ≥0}
    (h1 : KneserOne μY νS N₁ c₁) (h2 : KneserTwo μZ νT N₂ c₂) (n : ℕ) :
    KneserOne (μY.prod (Measure.pi fun _ : Fin n => μZ))
      (νS.prod (Measure.pi fun _ : Fin n => νT))
      (Prod.map N₁ fun (w : Fin n → Z) i => N₂ (w i)) (c₁ * c₂ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    refine h1.transport Prod.fst continuous_fst (fun _ _ => rfl) (fun s => (s, fun _ => N₂ 0))
      (fun y => Prod.ext rfl (funext fun i => i.elim0)) (fun X _ => ?_) (fun B => ?_)
    · calc (μY.prod (Measure.pi fun _ : Fin 0 => μZ)) X
          ≤ (μY.prod (Measure.pi fun _ : Fin 0 => μZ)) ((Prod.fst '' X) ×ˢ univ) :=
            measure_mono fun p hp => ⟨⟨p, hp, rfl⟩, trivial⟩
        _ = μY (Prod.fst '' X) := by
            rw [Measure.prod_prod, Measure.pi_of_empty]; simp
    · have : (fun s : S => (s, fun _ : Fin 0 => N₂ 0)) '' B = B ×ˢ univ := by
        ext ⟨s, w⟩
        constructor
        · rintro ⟨s', hs', h⟩
          obtain ⟨rfl, -⟩ := Prod.mk.inj h
          exact ⟨hs', trivial⟩
        · rintro ⟨hs, -⟩
          exact ⟨s, hs, Prod.ext rfl (funext fun i => i.elim0)⟩
      rw [this, Measure.prod_prod, Measure.pi_of_empty]; simp
  | succ n ih =>
    have hstep := KneserOne.prod (hN₁.prodMap (show Continuous fun (w : Fin n → Z) i => N₂ (w i)
      from by fun_prop)) hN₂ ih h2
    have hc : c₁ * c₂ ^ (n + 1) = c₁ * c₂ ^ n * c₂ := by ring
    rw [hc]
    refine hstep.of_equiv (splitLast Y Z n) ?_ (fun a b => rfl)
      (measurePreserving_splitLast μY μZ n) (splitLast S T n).symm
      (measurePreserving_splitLast νS νT n).symm (fun y => ?_)
    · show Continuous fun p : Y × (Fin (n + 1) → Z) => ((p.1, fun j : Fin n => p.2 j.succ), p.2 0)
      fun_prop
    · rw [MeasurableEquiv.eq_symm_apply]
      rfl

/-- The same for an arbitrary finite index type `ι` in place of `Fin n`. -/
theorem KneserOne.prod_pi_fintype {μY : Measure Y} {νS : Measure S} {μZ : Measure Z}
    {νT : Measure T}
    [SigmaFinite μY] [SigmaFinite νS] [SigmaFinite μZ] [SigmaFinite νT]
    [IsFiniteMeasureOnCompacts μZ] [μZ.OuterRegular] [IsFiniteMeasureOnCompacts νT]
    {N₁ : Y → S} {N₂ : Z → T} (hN₁ : Continuous N₁) (hN₂ : Continuous N₂) {c₁ c₂ : ℝ≥0}
    (h1 : KneserOne μY νS N₁ c₁) (h2 : KneserTwo μZ νT N₂ c₂) (ι : Type*) [Fintype ι] :
    KneserOne (μY.prod (Measure.pi fun _ : ι => μZ))
      (νS.prod (Measure.pi fun _ : ι => νT))
      (Prod.map N₁ fun (w : ι → Z) i => N₂ (w i)) (c₁ * c₂ ^ Fintype.card ι) := by
  have h := KneserOne.prod_pi hN₁ hN₂ h1 h2 (Fintype.card ι)
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine h.of_equiv
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y)
      (MeasurableEquiv.piCongrLeft (fun _ : ι => Z) f).symm) ?_ (fun a b => rfl) ?_
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl S)
      (MeasurableEquiv.piCongrLeft (fun _ : ι => T) f)) ?_ (fun y => ?_)
  · show Continuous fun p : Y × (ι → Z) =>
      (p.1, (MeasurableEquiv.piCongrLeft (fun _ : ι => Z) f).symm p.2)
    have : ∀ w : ι → Z, (MeasurableEquiv.piCongrLeft (fun _ : ι => Z) f).symm w
        = fun j => w (f j) := fun w => rfl
    simp only [this]
    fun_prop
  · exact (MeasurePreserving.id μY).prod
      (measurePreserving_piCongrLeft (fun _ : ι => μZ) f).symm
  · exact (MeasurePreserving.id νS).prod (measurePreserving_piCongrLeft (fun _ : ι => νT) f)
  · refine Prod.ext rfl ?_
    show (fun i => N₂ (y.2 i)) = (MeasurableEquiv.piCongrLeft (fun _ : ι => T) f)
      (fun j => N₂ ((MeasurableEquiv.piCongrLeft (fun _ : ι => Z) f).symm y.2 j))
    funext i
    show N₂ (y.2 i) = (MeasurableEquiv.piCongrLeft (fun _ : ι => T) f)
      (fun j => N₂ (y.2 (f j))) i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => T) (e := f)
      (x := fun j => N₂ (y.2 (f j))) (i := f.symm i)
    simpa using this.symm

end Power

end Arch
end PartIV
end ArithmeticRigidity
