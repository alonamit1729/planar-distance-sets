/-
# Part IV: the measure `Haar¹` on `K¹_ℝ` exists (`HaarOneNeZero`)

Paper: `hexagon/part4.tex`, Lemma `nc:lem:U1`(b) (Section `nc:sub:units`: `U¹` is a discrete
subgroup of `K¹_ℝ` with compact quotient) and Section `nc:sub:fibre`, "The measure on the norm
one group" (`Haar¹` gives mass `1` to a fundamental domain of `U¹` in `K¹_ℝ`).

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `G1 K`: `K¹_ℝ = {γ ∈ K_ℝ : 𝐍(γ) = 1}` as a type, a commutative locally compact topological
  group, closed in `K_ℝ` (`isClosedEmbedding_val`); `iota K : U¹ →* K¹_ℝ` (injective), with
  image `Gam K`.
* `mem_U1_iff`: the two definitions of `U¹` (`PartIV.U1`, `PartIII.Reg.U1`) agree.
* **`exists_nhd`** (Lemma `nc:lem:U1`(b), discreteness): there is `ε > 0` such that `u ∈ U¹`,
  `|x_φ - 1| < ε` and `|(ux)_φ - 1| < ε` for all embeddings `φ` force `u = 1`.
* **`exists_cocompact`** (Lemma `nc:lem:U1`(b), compact quotient): there is `R` such that every
  `γ ∈ K¹_ℝ` has a translate `uγ`, `u ∈ U¹`, in the compact set `K¹_ℝ ∩ 𝔅_{e^R}`. From
  `Reg.isZLattice_posLattice` (Lemma `nc:lem:U1`(a)).
* **`exists_U1Domain`**: there is a measurable `D ⊆ K¹_ℝ ∩ 𝔅_B` with exactly one point of every
  orbit of `U¹` in `K¹_ℝ` (`IsU1Domain`, the condition in the last clause of `IsHaarOne`).
* **`exists_isHaarOne : ∃ μ, IsHaarOne K μ`**: the image in `K_ℝ` of the Haar measure of the
  group `K¹_ℝ`, divided by its (finite, positive) value on the fundamental domain. All
  measurable fundamental domains have the same measure (`HaarAbs.measure_fundDomain_eq`).
* `IsHaarOne.ne_zero`, **`isHaarOne_haarOne : IsHaarOne K (haarOne K)`**,
  **`haarOneNeZero : HaarOneNeZero K`**.
* `fibrePropsA : FibrePropsAFin K 𝔞 → FibrePropsA K 𝔞` and `sigmaInf_eq'`:
  the results of `FibMeasure.lean` without the hypothesis on `Haar¹`.
  (`propositionN` is in `HaarFinal.lean`.)

## Remarks / ISSUES

1. The measure is constructed as the Haar measure of the abstract group `K¹_ℝ` (Mathlib's
   `Measure.haar`), not as the paper's product `ℛ⁻¹ ∏_ρ h_ρ`; the formula
   `ℛ = 2^l (2π)^s covol(Λ) / w_K` is not proved (and not used anywhere in the Lean development).
2. `IsHaarOne` determines the measure (uniqueness of Haar measures), but uniqueness is not
   proved here; nothing uses it: `haarOne K` is a choice of a measure satisfying `IsHaarOne`,
   and every later statement uses only `IsHaarOne K (haarOne K)`.
3. `Setting.lean` defines `PartIV.U1` (`relNorm u = 1`) and `PartIII/RegUnits.lean` defines
   `Reg.U1` (kernel of `normKF`); with both namespaces open `U1` is ambiguous. They agree
   (`mem_U1_iff`).
4. No issue found in the paper for these statements. In the proof of Lemma `nc:lem:U1`(b) the
   paper's "compact kernel of `pos` on `K¹_ℝ`" is here the box `K¹_ℝ ∩ 𝔅_{e^R}`.
-/
import ArithmeticRigidity.PartIV.HaarAbstract
import ArithmeticRigidity.PartIV.FibMeasure
import ArithmeticRigidity.PartIII.RegUnits

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding Set
open scoped ENNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace HaarOne

open PartIII PartIII.Reg FibM

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## The group `K¹_ℝ` -/

/-- `K¹_ℝ` as a type. -/
abbrev G1 : Type := {γ : mixedSpace K.K // γ ∈ K1R K}

instance : CommGroup (G1 K) where
  mul a b := ⟨a.1 * b.1, K1R_mul a.2 b.2⟩
  one := ⟨1, one_mem_K1R⟩
  inv a := ⟨a.1⁻¹, K1R_inv a.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  inv_mul_cancel a := Subtype.ext (K1R_inv_mul a.2)

variable {K}

@[simp] theorem coe_mul (a b : G1 K) : ((a * b : G1 K) : mixedSpace K.K) = a.1 * b.1 := rfl
@[simp] theorem coe_one : ((1 : G1 K) : mixedSpace K.K) = 1 := rfl
@[simp] theorem coe_inv (a : G1 K) : ((a⁻¹ : G1 K) : mixedSpace K.K) = a.1⁻¹ := rfl

theorem real_coord_ne_zero (a : G1 K) (w : {w : InfinitePlace K.K // IsReal w}) :
    a.1.1 w ≠ 0 := by
  have h := evalAt_ne_zero_of_K1R a.2 w.1.embedding
  rw [evalAt_embedding_real K.K a.1 w.2] at h
  exact fun h0 => h (by rw [h0]; rfl)

theorem complex_coord_ne_zero (a : G1 K) (w : {w : InfinitePlace K.K // IsComplex w}) :
    a.1.2 w ≠ 0 := by
  have h := evalAt_ne_zero_of_K1R a.2 w.1.embedding
  rwa [evalAt_embedding_complex K.K a.1 w.2] at h

instance : IsTopologicalGroup (G1 K) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)) _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
    · exact Continuous.inv₀ ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))
        fun a => real_coord_ne_zero a w
    · exact Continuous.inv₀ ((continuous_apply w).comp (continuous_snd.comp continuous_subtypeVal))
        fun a => complex_coord_ne_zero a w

theorem isClosedEmbedding_val : IsClosedEmbedding (Subtype.val : G1 K → mixedSpace K.K) :=
  isClosed_K1R.isClosedEmbedding_subtypeVal

instance : LocallyCompactSpace (G1 K) := isClosedEmbedding_val.locallyCompactSpace

/-! ## `U¹` inside `K¹_ℝ` -/

/-- The two definitions of `U¹` (`Setting.lean` and `PartIII/RegUnits.lean`) agree. -/
theorem mem_U1_iff {u : (𝓞 K.K)ˣ} : u ∈ PartIV.U1 K ↔ u ∈ Reg.U1 K := by
  rw [Reg.mem_U1]
  show relNorm K ((u : 𝓞 K.K) : K.K) = 1 ↔ _
  constructor
  · intro h
    exact congrArg (fun x : K.F => (x : ℂ)) h
  · intro h
    exact Subtype.ext h

theorem mixedEmbedding_mem_K1R {u : (𝓞 K.K)ˣ} (hu : u ∈ PartIV.U1 K) :
    mixedEmbedding K.K ((u : 𝓞 K.K) : K.K) ∈ K1R K := by
  show normInf K _ = 1
  rw [← normInf_one K]
  refine normInf_eq_of_ppE_eq K fun φ => ?_
  rw [ppE_one]
  unfold ppE
  rw [evalAt_mixedEmbedding, evalAt_mixedEmbedding, RingHom.comp_apply, ← map_mul]
  have h := mul_conjK_of_mem_U1 (mem_U1_iff.1 hu)
  have h' : ((u : 𝓞 K.K) : K.K) * (tau K).toRingHom ((u : 𝓞 K.K) : K.K) = 1 := h
  rw [h', map_one]

variable (K) in
/-- `U¹ → K¹_ℝ`. -/
def iota : PartIV.U1 K →* G1 K where
  toFun u := ⟨mixedEmbedding K.K (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K), mixedEmbedding_mem_K1R u.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

theorem iota_injective : Function.Injective (iota K) := fun a b h => by
  have h1 : mixedEmbedding K.K (((a : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)
      = mixedEmbedding K.K (((b : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) := congrArg Subtype.val h
  exact Subtype.ext (Units.ext (RingOfIntegers.ext (mixedEmbedding_injective K.K h1)))

variable (K) in
/-- The image of `U¹` in `K¹_ℝ`. -/
def Gam : Subgroup (G1 K) := (iota K).range

instance : Countable (𝓞 K.K)ˣ := by
  have h1 : Countable K.K :=
    (Module.finBasis ℚ K.K).equivFun.toEquiv.countable_iff.2 inferInstance
  have h2 : Countable (𝓞 K.K) := Function.Injective.countable RingOfIntegers.coe_injective
  exact Function.Injective.countable Units.val_injective

instance : Countable (Gam K) := by
  have : Countable (PartIV.U1 K) := inferInstance
  exact (Set.countable_range (iota K)).to_subtype

/-! ## `U¹` is discrete in `K¹_ℝ` -/

/-- Only finitely many units are bounded by `3` at all embeddings; a positive lower bound for
`|u - 1|`, `u ≠ 1`, among them. -/
theorem exists_sep : ∃ m : ℝ, 0 < m ∧ ∀ u : (𝓞 K.K)ˣ, u ≠ 1 →
    (∀ φ : K.K →+* ℂ, ‖φ ((u : 𝓞 K.K) : K.K)‖ ≤ 3) →
      m ≤ ‖algebraMap K.K ℂ ((u : 𝓞 K.K) : K.K) - 1‖ := by
  have hfin := Embeddings.finite_of_norm_le K.K ℂ 3
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image
    (insert (2 : K.K) ({x : K.K | IsIntegral ℤ x ∧ ∀ φ : K.K →+* ℂ, ‖φ x‖ ≤ 3} \ {1}))
    (fun x => ‖algebraMap K.K ℂ x - 1‖) ((hfin.sdiff).insert _) (Set.insert_nonempty _ _)
  have ha1 : a ≠ 1 := by
    rcases ha with rfl | ha
    · norm_num
    · exact ha.2
  refine ⟨‖algebraMap K.K ℂ a - 1‖, norm_pos_iff.2 fun h => ha1 ?_, fun u hu hb => ?_⟩
  · exact (algebraMap K.K ℂ).injective (by rw [map_one]; exact sub_eq_zero.1 h)
  · refine hmin _ (Or.inr ⟨⟨RingOfIntegers.isIntegral_coe _, hb⟩, fun h => hu ?_⟩)
    exact Units.ext (RingOfIntegers.ext h)

/-- The neighbourhood `{γ : |γ_φ - 1| < ε for all φ}` of `1` in `K¹_ℝ`. -/
def nhd (K : CField) (ε : ℝ) : Set (G1 K) := {γ | ∀ φ : K.K →+* ℂ, ‖evalAt K.K γ.1 φ - 1‖ < ε}

theorem isOpen_nhd (ε : ℝ) : IsOpen (nhd K ε) := by
  have : nhd K ε = ⋂ φ : K.K →+* ℂ, {γ : G1 K | ‖evalAt K.K γ.1 φ - 1‖ < ε} := by
    ext γ; simp [nhd]
  rw [this]
  exact isOpen_iInter_of_finite fun φ => isOpen_lt
    ((((FibN.continuous_evalAt K.K φ).comp continuous_subtypeVal).sub continuous_const).norm)
    continuous_const

theorem one_mem_nhd {ε : ℝ} (hε : 0 < ε) : (1 : G1 K) ∈ nhd K ε := fun φ => by
  rw [coe_one, evalAt_one, sub_self, norm_zero]; exact hε

/-- **`U¹` is discrete in `K¹_ℝ`** (Lemma `nc:lem:U1`). -/
theorem exists_nhd : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Gam K, ∀ x ∈ nhd K ε, u * x ∈ nhd K ε → u = 1 := by
  obtain ⟨m, hm, hsep⟩ := exists_sep (K := K)
  refine ⟨min (1 / 2) (m / 4), lt_min (by norm_num) (by positivity), ?_⟩
  rintro _ ⟨u, rfl⟩ x hx hux
  by_contra hne
  have hu1 : (u : (𝓞 K.K)ˣ) ≠ 1 := fun h => hne (by
    have : u = 1 := Subtype.ext h
    rw [this, map_one])
  set ε := min (1 / 2 : ℝ) (m / 4) with hε
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hε4 : 4 * ε ≤ m := by have := min_le_right (1 / 2 : ℝ) (m / 4); linarith
  have key : ∀ φ : K.K →+* ℂ, ‖φ (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) - 1‖ < 4 * ε ∧
      ‖φ (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)‖ ≤ 3 := by
    intro φ
    have h1 := hx φ
    have h2 := hux φ
    rw [coe_mul, evalAt_mul] at h2
    have hι : evalAt K.K (iota K u).1 φ = φ (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) :=
      evalAt_mixedEmbedding K.K _ φ
    rw [hι] at h2
    set z := evalAt K.K x.1 φ
    set a := φ (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)
    have hz : 1 / 2 < ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - z)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
      linarith
    have h3 : ‖(a - 1) * z‖ < 2 * ε := by
      have : (a - 1) * z = (a * z - 1) - (z - 1) := by ring
      rw [this]
      exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
    rw [norm_mul] at h3
    have h4 : ‖a - 1‖ < 4 * ε := by
      by_contra hcon
      have : 4 * ε * (1 / 2) ≤ ‖a - 1‖ * ‖z‖ :=
        mul_le_mul (not_lt.1 hcon) hz.le (by norm_num) (norm_nonneg _)
      linarith
    refine ⟨h4, ?_⟩
    have := norm_sub_norm_le a 1
    rw [norm_one] at this
    linarith
  have := hsep _ hu1 fun φ => (key φ).2
  linarith [(key (algebraMap K.K ℂ)).1]

/-! ## `U¹` is cocompact in `K¹_ℝ` -/

theorem normAtPlace_pos' (γ : G1 K) (w : InfinitePlace K.K) : 0 < normAtPlace w γ.1 := by
  rw [normAtPlace_eq_norm_evalAt]
  exact norm_pos_iff.2 (evalAt_ne_zero_of_K1R γ.2 _)

/-- `|γ_w| |γ_{wτ}| = 1` on `K¹_ℝ`. -/
theorem normAtPlace_mul_tw (γ : G1 K) (w : InfinitePlace K.K) :
    normAtPlace w γ.1 * normAtPlace (tw w) γ.1 = 1 := by
  have h := congrArg norm (ppE_K1R γ.2 w.embedding)
  unfold ppE at h
  rw [norm_mul, norm_evalAt, norm_evalAt, mk_embedding, ← comap_mk, mk_embedding, norm_one] at h
  exact h

/-- The logarithms `(n_σ log|γ_σ|)_{σ ∈ S}` of a point of `K¹_ℝ`. -/
def logv (γ : G1 K) : SPl K → ℝ := fun σ => mult σ.1 * Real.log (normAtPlace σ.1 γ.1)

theorem logv_iota_mul (u : PartIV.U1 K) (γ : G1 K) :
    logv (iota K u * γ) = pos K (Additive.ofMul (u : (𝓞 K.K)ˣ)) + logv γ := by
  funext σ
  have h0 : (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) ≠ 0 :=
    (RingOfIntegers.coe_ne_zero_iff).2 (Units.ne_zero _)
  have h1 : σ.1 (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) ≠ 0 := (map_ne_zero _).2 h0
  show mult σ.1 * Real.log (normAtPlace σ.1 (mixedEmbedding K.K _ * γ.1)) = _
  rw [map_mul, normAtPlace_apply, Real.log_mul h1 (normAtPlace_pos' γ σ.1).ne', mul_add]
  rfl

/-- If the logarithms of `γ ∈ K¹_ℝ` at the places of `S` are bounded by `R`, then `γ ∈ 𝔅_{e^R}`. -/
theorem mem_box_of_logv {γ : G1 K} {R : ℝ} (hR : 0 ≤ R) (h : ∀ σ : SPl K, |logv γ σ| ≤ R) :
    γ.1 ∈ K1Rbox K (Real.exp R) := by
  have hS : ∀ w : InfinitePlace K.K, InS w → |Real.log (normAtPlace w γ.1)| ≤ R := by
    intro w hw
    have h1 := h ⟨w, hw⟩
    unfold logv at h1
    rw [abs_mul] at h1
    have hm : (1 : ℝ) ≤ |(mult w : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast mult_pos
    nlinarith [abs_nonneg (Real.log (normAtPlace w γ.1))]
  refine ⟨γ.2, fun w => ?_⟩
  have hpos := normAtPlace_pos' γ w
  by_cases h1 : InS w
  · have := (abs_le.1 (hS w h1)).2
    calc normAtPlace w γ.1 = Real.exp (Real.log (normAtPlace w γ.1)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp R := Real.exp_le_exp.2 this
  by_cases h2 : InS (tw w)
  · have h3 := (abs_le.1 (hS _ h2)).1
    have hpos' := normAtPlace_pos' γ (tw w)
    have h4 : normAtPlace w γ.1 = (normAtPlace (tw w) γ.1)⁻¹ :=
      eq_inv_of_mul_eq_one_left (normAtPlace_mul_tw γ w)
    rw [h4, ← Real.exp_log (inv_pos.2 hpos'), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  · have hfix : tw w = w := isFix_of_not_inS h1 h2
    have h3 := normAtPlace_mul_tw γ w
    rw [hfix] at h3
    have h4 : normAtPlace w γ.1 = 1 := by nlinarith
    rw [h4]; exact Real.one_le_exp hR

/-- **`U¹` is cocompact in `K¹_ℝ`** (Lemma `nc:lem:U1`: the logarithms of `U¹` form a lattice of
full rank `l + s`, `isZLattice_posLattice`): a compact set meeting every orbit. -/
theorem exists_cocompact : ∃ R : ℝ, 0 ≤ R ∧
    ∀ γ : G1 K, ∃ u ∈ Gam K, ((u * γ : G1 K) : mixedSpace K.K) ∈ K1Rbox K (Real.exp R) := by
  set b : Module.Basis (SPl K) ℝ (SPl K → ℝ) :=
    (posBasis K).ofZLatticeBasis ℝ with hb
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun γ => ?_⟩
  have hmem : ((ZSpan.floor b (logv γ) : Submodule.span ℤ (Set.range b)) : SPl K → ℝ)
      ∈ posLattice K := by
    have h2 : Submodule.span ℤ (Set.range b) = posLattice K :=
      Module.Basis.ofZLatticeBasis_span ℝ (posLattice K) (posBasis K)
    exact h2 ▸ (ZSpan.floor b (logv γ)).2
  obtain ⟨u, hu, hpu⟩ := mem_posLattice.1 hmem
  let u' : PartIV.U1 K := ⟨u, mem_U1_iff.2 hu⟩
  refine ⟨iota K u'⁻¹, ⟨u'⁻¹, rfl⟩, mem_box_of_logv (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun σ => ?_⟩
  have h1 : logv (iota K u'⁻¹ * γ) = ZSpan.fract b (logv γ) := by
    rw [logv_iota_mul, ZSpan.fract_apply, ← hpu]
    have : pos K (Additive.ofMul ((u'⁻¹ : PartIV.U1 K) : (𝓞 K.K)ˣ))
        = - pos K (Additive.ofMul u) := by
      rw [← map_neg]; rfl
    rw [this]; abel
  rw [h1]
  exact le_trans (norm_le_pi_norm (ZSpan.fract b (logv γ)) σ) (ZSpan.norm_fract_le b _)

/-! ## Fundamental domains of `U¹` in `K¹_ℝ` -/

open HaarAbs

/-- The property of `D` in the last clause of `IsHaarOne`: `D` contains exactly one point of
every orbit of `U¹` in `K¹_ℝ`. -/
def IsU1Domain (K : CField) (D : Set (mixedSpace K.K)) : Prop :=
  ∀ γ ∈ K1R K, ∃! u : PartIV.U1 K,
    mixedEmbedding K.K (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * γ ∈ D

theorem isExactDomain_preimage {D : Set (mixedSpace K.K)} (h : IsU1Domain K D) :
    IsExactDomain (Gam K) (Subtype.val ⁻¹' D) := by
  intro g
  obtain ⟨u, hu, huniq⟩ := h g.1 g.2
  refine ⟨⟨iota K u, ⟨u, rfl⟩⟩, hu, ?_⟩
  rintro ⟨_, ⟨u', rfl⟩⟩ hu'
  have := huniq u' hu'
  subst this
  rfl

theorem isU1Domain_image {D : Set (G1 K)} (h : IsExactDomain (Gam K) D) :
    IsU1Domain K (Subtype.val '' D) := by
  intro γ hγ
  obtain ⟨⟨_, ⟨u, rfl⟩⟩, hu, huniq⟩ := h ⟨γ, hγ⟩
  refine ⟨u, ⟨_, hu, rfl⟩, ?_⟩
  rintro u' ⟨x, hx, hxe⟩
  have h1 : iota K u' * ⟨γ, hγ⟩ = x := Subtype.ext hxe.symm
  have h2 := huniq ⟨iota K u', ⟨u', rfl⟩⟩ (by show iota K u' * ⟨γ, hγ⟩ ∈ D; rw [h1]; exact hx)
  exact iota_injective (congrArg Subtype.val h2)

variable (K) in
/-- **Lemma `nc:lem:U1`, measure-theoretic form**: `U¹` has a measurable fundamental domain in
`K¹_ℝ` with compact closure (contained in a box `K¹_ℝ ∩ 𝔅_B`). -/
theorem exists_exactDomain : ∃ (B : ℝ) (D : Set (G1 K)), MeasurableSet D ∧
    D ⊆ Subtype.val ⁻¹' K1Rbox K B ∧ IsExactDomain (Gam K) D := by
  obtain ⟨ε, hε, hV⟩ := exists_nhd (K := K)
  obtain ⟨R, -, hR⟩ := exists_cocompact (K := K)
  obtain ⟨D, hDm, hDC, hD⟩ := exists_fundDomain (Gam K) (isOpen_nhd ε) (one_mem_nhd hε) hV
    (isClosedEmbedding_val.isCompact_preimage (isCompact_K1Rbox (K := K) (Real.exp R))) hR
  exact ⟨_, D, hDm, hDC, hD⟩

variable (K) in
/-- A measurable fundamental domain of `U¹` in `K¹_ℝ`, as a subset of `K_ℝ`. -/
theorem exists_U1Domain : ∃ (B : ℝ) (D : Set (mixedSpace K.K)), MeasurableSet D ∧
    D ⊆ K1Rbox K B ∧ IsU1Domain K D := by
  obtain ⟨B, D, hDm, hDC, hD⟩ := exists_exactDomain K
  refine ⟨B, Subtype.val '' D,
    (MeasurableEmbedding.subtypeVal isClosed_K1R.measurableSet).measurableSet_image.2 hDm, ?_,
    isU1Domain_image hD⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hDC hx

/-! ## The measure `Haar¹` -/

variable (K) in
/-- **Existence of `Haar¹`** (Definition `nc:def:fibre`): the image in `K_ℝ` of the Haar measure
of the group `K¹_ℝ`, normalised to mass `1` on a fundamental domain of `U¹`. -/
theorem exists_isHaarOne : ∃ μ : Measure (mixedSpace K.K), IsHaarOne K μ := by
  obtain ⟨B, D₀, hDm, hDC, hD⟩ := exists_exactDomain K
  set ν : Measure (G1 K) := Measure.haar with hν
  have hν0 : ν ≠ 0 := fun h0 => by
    have := isOpen_univ.measure_pos ν (univ_nonempty (α := G1 K))
    rw [h0] at this
    simp at this
  have hc0 : ν D₀ ≠ 0 := (measure_fundDomain_pos (Gam K) ν hν0 hDm hD).ne'
  have hctop : ν D₀ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hDC)
    (isClosedEmbedding_val.isCompact_preimage (isCompact_K1Rbox (K := K) B)).measure_lt_top)
  have me : MeasurableEmbedding (Subtype.val : G1 K → mixedSpace K.K) :=
    MeasurableEmbedding.subtypeVal isClosed_K1R.measurableSet
  refine ⟨(ν D₀)⁻¹ • ν.map Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [_root_.smul_apply, me.map_apply]
    have : (Subtype.val : G1 K → mixedSpace K.K) ⁻¹' (K1R K)ᶜ = ∅ := by
      ext x; simp
    rw [this, measure_empty, smul_zero]
  · intro γ hγ
    have hcomp : (fun w : mixedSpace K.K => γ * w) ∘ (Subtype.val : G1 K → mixedSpace K.K)
        = Subtype.val ∘ fun x : G1 K => (⟨γ, hγ⟩ : G1 K) * x := rfl
    rw [Measure.map_smul, Measure.map_map (measurable_mulLeft K γ) measurable_subtypeVal, hcomp,
      ← Measure.map_map measurable_subtypeVal (measurable_const_mul _), map_mul_left_eq_self]
    exact (measurable_mulLeft K γ).aemeasurable
  · intro C hC
    rw [_root_.smul_apply, me.map_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc0))
      (isClosedEmbedding_val.isCompact_preimage hC).measure_lt_top
  · intro D hDm' _ hD'
    rw [_root_.smul_apply, me.map_apply, smul_eq_mul,
      measure_fundDomain_eq (Gam K) ν (measurable_subtypeVal hDm') (isExactDomain_preimage hD')
        hDm hD]
    exact ENNReal.inv_mul_cancel hc0 hctop

variable (K) in
/-- A measure with the properties of `Haar¹` is not zero. -/
theorem IsHaarOne.ne_zero {μ : Measure (mixedSpace K.K)} (h : IsHaarOne K μ) : μ ≠ 0 := by
  obtain ⟨B, D, hDm, hDC, hD⟩ := exists_U1Domain K
  intro h0
  have := h.2.2.2 D hDm (fun x hx => (hDC hx).1) hD
  rw [h0] at this
  simp at this

variable (K) in
/-- `haarOne K` has the properties of `Haar¹`. -/
theorem isHaarOne_haarOne : IsHaarOne K (haarOne K) := by
  unfold haarOne
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (exists_isHaarOne K) h

variable (K) in
/-- **`Haar¹` exists**: the hypothesis `HaarOneNeZero` of `FibMeasure.lean` holds. -/
theorem haarOneNeZero : HaarOneNeZero K := IsHaarOne.ne_zero K (isHaarOne_haarOne K)

/-! ## Consequences in `FibMeasure.lean` without hypothesis -/

variable (K) in
/-- `σ_{∞,t}` is the image of `Haar¹` under `γ ↦ wγ` for every `w` with `𝐍(w) = t`. -/
theorem sigmaInf_eq' {t : mixedSpace K.F} (ht : t ∈ FRbullet K) {w : mixedSpace K.K}
    (hw : normInf K w = t) : sigmaInf K t = (haarOne K).map (fun γ => w * γ) :=
  sigmaInf_eq (isHaarOne_haarOne K) ht hw

/-- **Lemma `nc:lem:fibreprops`(a)** from the statement at the finite places alone. -/
theorem fibrePropsA {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}
    (hfin : FibrePropsAFin K 𝔞) : FibrePropsA K 𝔞 :=
  fibrePropsA_of (haarOneNeZero K) hfin

end

end HaarOne
end PartIV
end ArithmeticRigidity
