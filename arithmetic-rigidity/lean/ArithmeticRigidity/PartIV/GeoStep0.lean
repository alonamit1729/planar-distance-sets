/-
# Part IV: Step 0 of the proof of Proposition `nc:prop:limit` (the limit object)

`step0 K h𝔞 c : Step0 K 𝔞 c` for every nonzero fractional ideal `𝔞` and every `c`: for balanced
radii `R^{(i)}` with `x(R^{(i)}) → ∞` and `S_i ⊆ M(𝔞, R^{(i)})`, a subsequence of the measures
`λ_i = W_i⁻¹ ∑_{z ∈ S_i} δ_{(z/R^{(i)}, z)}` converges weakly to `F dm` with `F : G → [0,1]`
measurable and zero outside `𝔅_1 × 𝔞̂`.

The proof is the port of `PartII/MainProof.lean` (Step 0):

* `step0_compact`: weak compactness (Prokhorov, after completing `λ_i` to a probability measure
  by a point mass far away); the masses are bounded by `BoxCount` (`GeoBoxCount.lean`);
* `limit_supp`: the limit is carried by `𝔅_1 × 𝔞̂`;
* `step0_le`: `λ ≤ m`, from the box count `nc:eq:boxcount` in the form `lam_le_integral`
  (`GeoStep0Count.lean`);
* `exists_density`: Radon–Nikodym.

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## ISSUES

1. `Step0 K 𝔞 c` is proved for `𝔞 ≠ 0` (as it is used). For `𝔞 = 0` it is false or
   meaningless (`W_R = 0`).
2. The paper proves `λ(𝒰) ≤ m(𝒰)` for products of open boxes and cosets with an error
   `O_M(ϱ_i⁻¹)`. Here, as in Part II: for continuous `g ≥ 0` with compact support,
   `∫ g dλ_i ≤ ∫ g dm + ε |S_i|/W_i` once `g` varies by at most `ε` over translates of the cell
   `U_{M,R} = R⁻¹(M D) × M𝔞̂`; the translates of `U_{M,R}` by the points `(z/R, z)` are disjoint
   and `m(U_{M,R}) ≥ 1/W_R` exactly, so there is no error term. Only "all `R_σ → ∞`" is used
   of balancedness (and the bound for the masses).
-/
import ArithmeticRigidity.PartIV.GeoStep0Count
import ArithmeticRigidity.PartII.MainProof

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace ArithmeticRigidity
namespace PartIV
namespace Geo

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

/-! ## Instances on `G` that instance search does not find by itself -/

instance instMetrizableProbG : TopologicalSpace.MetrizableSpace (ProbabilityMeasure (G K 𝔞)) :=
  @instMetrizableSpaceProbabilityMeasure (G K 𝔞) _ _ _ _ _

instance instRegularMG : (mG K 𝔞).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-! ## The points `(z/R, z)` lie in `𝔅_1 × 𝔞̂`; the masses are bounded -/

theorem norm_le_iff_normAtPlace {x : mixedSpace K.K} {r : ℝ} :
    ‖x‖ ≤ r ↔ ∀ w, normAtPlace w x ≤ r := by
  rw [norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
  exact ⟨fun h w => h w (Finset.mem_univ w), fun h w _ => h w⟩

theorem norm_emb_le_one {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {z : Lat K 𝔞}
    (hz : mixedEmbedding K.K (z : K.K) ∈ box K R) : ‖(emb K 𝔞 R z).1‖ ≤ 1 := by
  show ‖divR K R (mixedEmbedding K.K (z : K.K))‖ ≤ 1
  rw [norm_le_iff_normAtPlace]
  intro w
  rw [normAtPlace_divR hR, div_le_one (hR.1 _)]
  exact hz w

include h𝔞 in
theorem WR_pos {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) : 0 < WR K 𝔞 R :=
  div_pos (xR_pos K hR) (covolA_pos K h𝔞)

include h𝔞 in
/-- `|S| ≤ |M(𝔞, R)|` for `S ⊆ M(𝔞, R)`. -/
theorem card_le_ncard_modelSetK {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (S : Finset (Lat K 𝔞)) (hS : ∀ z ∈ S, mixedEmbedding K.K (z : K.K) ∈ box K R) :
    S.card ≤ (modelSetK K 𝔞 R).ncard := by
  have hfin := modelSetK_finite K h𝔞 hR
  have h1 : ((S.image fun z : Lat K 𝔞 => (z : K.K) : Finset K.K) : Set K.K) ⊆ modelSetK K 𝔞 R := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact ⟨z.2, hS z hz⟩
  have h2 := Set.ncard_le_ncard h1 hfin
  rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective] at h2

/-! ## Radon–Nikodym -/

/-- A finite measure `μ ≤ m` carried by `𝔅_1 × 𝔞̂` is `F dm` with `F : G → [0,1]` measurable,
`F = 0` outside `𝔅_1 × 𝔞̂`. -/
theorem exists_density {μ : Measure (G K 𝔞)} [IsFiniteMeasure μ] (hle : μ ≤ mG K 𝔞)
    (hK : μ {x : G K 𝔞 | 1 < ‖x.1‖} = 0) :
    ∃ F : G K 𝔞 → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ 1) ∧
      (∀ x : G K 𝔞, 1 < ‖x.1‖ → F x = 0) ∧
      ∀ g : G K 𝔞 → ℝ, ∫ x, g x ∂μ = ∫ x, g x * F x ∂(mG K 𝔞) := by
  have : SigmaFinite (mG K 𝔞) := by unfold mG; infer_instance
  have hac : μ ≪ mG K 𝔞 := Measure.absolutelyContinuous_of_le hle
  have hE : MeasurableSet {x : G K 𝔞 | 1 < ‖x.1‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hρm := Measure.measurable_rnDeriv μ (mG K 𝔞)
  have h1 : μ.rnDeriv (mG K 𝔞) ≤ᵐ[mG K 𝔞] 1 := Measure.rnDeriv_le_one_of_le hle
  have h2 : ∀ᵐ x ∂(mG K 𝔞), x ∈ {x : G K 𝔞 | 1 < ‖x.1‖} → μ.rnDeriv (mG K 𝔞) x = 0 := by
    have h3 : ∫⁻ x in {x : G K 𝔞 | 1 < ‖x.1‖}, μ.rnDeriv (mG K 𝔞) x ∂(mG K 𝔞) = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, hK]
    rw [lintegral_eq_zero_iff hρm] at h3
    exact (ae_restrict_iff' hE).mp h3
  refine ⟨fun x => if 1 < ‖x.1‖ then 0 else min (μ.rnDeriv (mG K 𝔞) x).toReal 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite hE measurable_const (hρm.ennreal_toReal.min measurable_const)
  · intro x; dsimp only; split_ifs
    · exact le_rfl
    · exact le_min ENNReal.toReal_nonneg zero_le_one
  · intro x; dsimp only; split_ifs
    · exact zero_le_one
    · exact min_le_right _ _
  · intro x hx; simp [hx]
  · intro g
    rw [← integral_rnDeriv_smul hac]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    by_cases hx : 1 < ‖x.1‖
    · simp [hx, hx2 hx]
    · have h4 : (μ.rnDeriv (mG K 𝔞) x).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx1)
      simp [hx, min_eq_left h4, mul_comm]

/-! ## The limit is carried by `𝔅_1 × 𝔞̂` -/

theorem limit_supp {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset (Lat K 𝔞)}
    (hrad : ∀ j, IsRadii K.K (R j))
    (hS : ∀ j, ∀ z ∈ S j, mixedEmbedding K.K (z : K.K) ∈ box K (R j))
    {μ : Measure (G K 𝔞)} [IsFiniteMeasure μ]
    (hμ : ∀ g : G K 𝔞 → ℝ, Continuous g →
      Tendsto (fun j => lam K 𝔞 (R j) (S j) g) atTop (𝓝 (∫ x, g x ∂μ))) :
    μ {x : G K 𝔞 | 1 < ‖x.1‖} = 0 := by
  set g : G K 𝔞 → ℝ := fun x => min 1 (max 0 (‖x.1‖ - 1)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_min zero_le_one (le_max_left _ _)
  have hev : ∀ j, lam K 𝔞 (R j) (S j) g = 0 := by
    intro j
    unfold lam
    rw [Finset.sum_eq_zero, mul_zero]
    intro z hz
    have h1 := norm_emb_le_one K (hrad j) (hS j z hz)
    show min 1 (max 0 (‖(emb K 𝔞 (R j) z).1‖ - 1)) = 0
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hint0 : ∫ x, g x ∂μ = 0 :=
    tendsto_nhds_unique (hμ g hgc) (tendsto_const_nhds.congr fun j => (hev j).symm)
  have hgi : Integrable g μ :=
    Integrable.of_bound hgc.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hg0 x)]; exact min_le_left _ _)
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).mp hint0
  refine measure_mono_null (fun x hx => ?_) hae
  show g x ≠ 0
  have hx' : (1 : ℝ) < ‖x.1‖ := hx
  have : 0 < g x := lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
  exact this.ne'

/-! ## Weak compactness -/

include h𝔞 in
/-- Step 0, compactness: if the masses `|S_j| / W_j` are bounded, a subsequence of the measures
`λ_j` converges weakly to a finite measure on `G`. -/
theorem step0_compact {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset (Lat K 𝔞)}
    (hrad : ∀ j, IsRadii K.K (R j))
    (hS : ∀ j, ∀ z ∈ S j, mixedEmbedding K.K (z : K.K) ∈ box K (R j))
    {Cm : ℝ} (hmass : ∀ j, (WR K 𝔞 (R j))⁻¹ * (S j).card ≤ Cm) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (G K 𝔞), IsFiniteMeasure μ ∧
      ∀ g : G K 𝔞 → ℝ, Continuous g →
        Tendsto (fun j => lam K 𝔞 (R (φ j)) (S (φ j)) g) atTop (𝓝 (∫ x, g x ∂μ)) := by
  classical
  obtain ⟨x₅, hx₅⟩ := NormedSpace.exists_lt_norm ℝ (mixedSpace K.K) 3
  set r₅ : ℝ := ‖x₅‖ with hr₅
  set x0 : G K 𝔞 := (x₅, 0) with hx0
  set a : ℕ → ℝ := fun j => (WR K 𝔞 (R j))⁻¹ with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => (inv_pos.2 (WR_pos K h𝔞 (hrad j))).le
  set m : ℕ → ℝ := fun j => a j * (S j).card with hm
  have hm0 : ∀ j, 0 ≤ m j := fun j => mul_nonneg (ha0 j) (Nat.cast_nonneg _)
  have hCm : 0 ≤ Cm := (hm0 0).trans (hmass 0)
  set T : ℝ := Cm + 1 with hT
  have hT0 : 0 < T := by linarith
  have hmT : ∀ j, m j ≤ T - 1 := fun j => by have := hmass j; simp only [hm, ha, hT]; linarith
  have hemb : ∀ j, ∀ z ∈ S j, ‖(emb K 𝔞 (R j) z).1‖ ≤ 1 :=
    fun j z hz => norm_emb_le_one K (hrad j) (hS j z hz)
  set ν0 : ℕ → Measure (G K 𝔞) := fun j =>
    ENNReal.ofReal (1 / T) • ((∑ z ∈ S j, ENNReal.ofReal (a j) • Measure.dirac (emb K 𝔞 (R j) z))
      + ENNReal.ofReal (T - m j) • Measure.dirac x0) with hν0
  have hprob : ∀ j, IsProbabilityMeasure (ν0 j) := by
    intro j
    refine ⟨?_⟩
    simp only [hν0, _root_.smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      measure_univ, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (ha0 j)) (by linarith [hmT j]),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    show 1 / T * (((S j).card : ℝ) * a j + (T - a j * (S j).card)) = 1
    field_simp
    ring
  -- integrals against `ν0 j`
  have hint : ∀ j (f : G K 𝔞 → ℝ), ∫ x, f x ∂(ν0 j)
      = 1 / T * (lam K 𝔞 (R j) (S j) f + (T - m j) * f x0) := by
    intro j f
    have hd : ∀ y : G K 𝔞, Integrable f (Measure.dirac y) :=
      fun y => integrable_dirac eNorm_lt_top
    have h1 : Integrable f (∑ z ∈ S j, ENNReal.ofReal (a j) • Measure.dirac (emb K 𝔞 (R j) z)) :=
      integrable_finsetSum_measure.mpr fun z _ => (hd _).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal (T - m j) • Measure.dirac x0) :=
      (hd _).smul_measure ENNReal.ofReal_ne_top
    simp only [hν0]
    rw [integral_smul_measure, integral_add_measure h1 h2, integral_smul_measure,
      integral_finsetSum_measure (fun z _ => (hd _).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (ha0 j),
      ENNReal.toReal_ofReal (by linarith [hmT j]), ← Finset.mul_sum]
    rfl
  -- tightness and a convergent subsequence
  set ν : ℕ → ProbabilityMeasure (G K 𝔞) := fun j => ⟨ν0 j, hprob j⟩ with hν
  have hK : IsCompact (Metric.closedBall (0 : mixedSpace K.K) r₅ ×ˢ (Set.univ : Set (AHat K 𝔞))) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (G K 𝔞)) : Measure (G K 𝔞)) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨_, hK, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hx0K : x0 ∈ Metric.closedBall (0 : mixedSpace K.K) r₅ ×ˢ (Set.univ : Set (AHat K 𝔞)) :=
      ⟨by simp [hx0, hr₅], trivial⟩
    have hzK : ∀ z ∈ S j, emb K 𝔞 (R j) z
        ∈ Metric.closedBall (0 : mixedSpace K.K) r₅ ×ˢ (Set.univ : Set (AHat K 𝔞)) :=
      fun z hz => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hemb j z hz], trivial⟩
    have h0 : ν0 j (Metric.closedBall (0 : mixedSpace K.K) r₅ ×ˢ (Set.univ : Set (AHat K 𝔞)))ᶜ
        = 0 := by
      simp only [hν0, _root_.smul_apply, add_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ hK.isClosed.measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx0K), mul_zero, add_zero,
        Finset.sum_eq_zero, mul_zero]
      intro z hz
      rw [Measure.dirac_apply' _ hK.isClosed.measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hzK z hz)), mul_zero]
    show ν0 j _ ≤ ε
    rw [h0]; exact zero_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨νL, -, ψ, hψ, hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  -- the cut-off
  set χr : G K 𝔞 → ℝ := fun x => max 0 (min 1 (3 - ‖x.1‖)) with hχr
  have hχc : Continuous χr := by fun_prop
  have hχ0 : ∀ x, 0 ≤ χr x := fun x => le_max_left _ _
  have hχ1 : ∀ x, χr x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  set χ : G K 𝔞 → ℝ≥0 := fun x => (χr x).toNNReal with hχ
  have hχm : Measurable χ := hχc.measurable.real_toNNReal
  set μ : Measure (G K 𝔞) :=
    (ENNReal.ofReal T • (νL : Measure (G K 𝔞))).withDensity (fun x => (χ x : ℝ≥0∞)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun x => ?_) ?_)
    · show ((χ x : ℝ≥0) : ℝ≥0∞) ≤ 1
      exact_mod_cast (Real.toNNReal_le_one.2 (hχ1 x))
    · simp
  refine ⟨ψ, hψ, μ, hμfin, fun g hg => ?_⟩
  -- the bounded continuous function `χ g`
  have hcs : HasCompactSupport fun x => χr x * g x := by
    refine HasCompactSupport.intro
      (K := Metric.closedBall (0 : mixedSpace K.K) 3 ×ˢ (Set.univ : Set (AHat K 𝔞)))
      ((isCompact_closedBall _ _).prod isCompact_univ) fun x hx => ?_
    have h3 : 3 < ‖x.1‖ := by
      by_contra h
      exact hx ⟨by rw [Metric.mem_closedBall, dist_zero_right]; push Not at h; exact h, trivial⟩
    have : χr x = 0 := by
      show max 0 (min 1 (3 - ‖x.1‖)) = 0
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [this, zero_mul]
  obtain ⟨C, hC⟩ := (hχc.mul hg).bounded_above_of_compact_support hcs
  set f : G K 𝔞 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => χr x * g x)
    (hχc.mul hg) C hC with hf
  have h1 := (hlim f).const_mul T
  have hμg : ∫ x, g x ∂μ = T * ∫ x, f x ∂(νL : Measure (G K 𝔞)) := by
    rw [hμ, integral_withDensity_eq_integral_smul hχm, integral_smul_measure]
    simp only [ENNReal.toReal_ofReal hT0.le, smul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (χ x : ℝ≥0) • g x = χr x * g x
    rw [NNReal.smul_def, smul_eq_mul, hχ]
    simp [Real.coe_toNNReal _ (hχ0 x)]
  rw [hμg]
  refine h1.congr fun j => ?_
  show T * ∫ x, f x ∂(ν0 (ψ j)) = _
  rw [hint]
  have hfx0 : f x0 = 0 := by
    show χr x0 * g x0 = 0
    have : χr x0 = 0 := by
      show max 0 (min 1 (3 - ‖x₅‖)) = 0
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [this, zero_mul]
  have hlam : lam K 𝔞 (R (ψ j)) (S (ψ j)) f = lam K 𝔞 (R (ψ j)) (S (ψ j)) g := by
    unfold lam
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    show χr _ * g _ = g _
    have : χr (emb K 𝔞 (R (ψ j)) z) = 1 := by
      show max 0 (min 1 (3 - ‖(emb K 𝔞 (R (ψ j)) z).1‖)) = 1
      rw [min_eq_left (by linarith [hemb (ψ j) z hz]), max_eq_right zero_le_one]
    rw [this, one_mul]
  rw [hfx0, hlam]
  field_simp
  ring

/-! ## `λ ≤ m` -/

include h𝔞 in
/-- Step 0, `λ ≤ m`: if all radii tend to infinity and the masses are bounded, a weak limit of
the measures `λ_j` is at most the Haar measure. -/
theorem step0_le {R : ℕ → (K.K →+* ℂ) → ℝ} {S : ℕ → Finset (Lat K 𝔞)}
    (hrad : ∀ j, IsRadii K.K (R j))
    (hbig : ∀ ρ₀ : ℝ, ∀ᶠ j in atTop, ∀ σ, ρ₀ ≤ R j σ)
    {Cm : ℝ} (hmass : ∀ j, (WR K 𝔞 (R j))⁻¹ * (S j).card ≤ Cm)
    {μ : Measure (G K 𝔞)} [IsFiniteMeasure μ]
    (hμ : ∀ g : G K 𝔞 → ℝ, Continuous g →
      Tendsto (fun j => lam K 𝔞 (R j) (S j) g) atTop (𝓝 (∫ x, g x ∂μ))) : μ ≤ mG K 𝔞 := by
  classical
  have hCm : 0 ≤ Cm :=
    (mul_nonneg (inv_pos.2 (WR_pos K h𝔞 (hrad 0))).le (Nat.cast_nonneg _)).trans (hmass 0)
  -- `∫ g dλ ≤ ∫ g dm` for continuous `g ≥ 0` with compact support
  have c1 : ∀ g : G K 𝔞 → ℝ, Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∫ x, g x ∂μ ≤ ∫ x, g x ∂(mG K 𝔞) := by
    intro g hgc hgs hg0
    have hgi : Integrable g (mG K 𝔞) := hgc.integrable_of_hasCompactSupport hgs
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (Cm + 1) := by positivity
    have huc := hgs.uniformContinuous_of_continuous hgc
    have h1 : {p : G K 𝔞 × G K 𝔞 | dist (g p.1) (g p.2) < ε / (Cm + 1)} ∈ uniformity (G K 𝔞) :=
      huc (Metric.dist_mem_uniformity hε')
    rw [uniformity_eq_comap_nhds_zero (G K 𝔞)] at h1
    obtain ⟨W, hW, hWs⟩ := Filter.mem_comap.mp h1
    obtain ⟨M, hM, ρ₀, hρ₀⟩ := cellG_subset K h𝔞 hW
    have hev : ∀ᶠ j in atTop, lam K 𝔞 (R j) (S j) g ≤ ∫ x, g x ∂(mG K 𝔞) + ε := by
      filter_upwards [hbig ρ₀] with j hj
      have hsub := hρ₀ (R j) (hrad j) hj
      have hk : ∀ x, ∀ u ∈ cellG K h𝔞 M (R j), g x ≤ g (x + u) + ε / (Cm + 1) := by
        intro x u hu
        have h2 : (x, x + u) ∈ {p : G K 𝔞 × G K 𝔞 | dist (g p.1) (g p.2) < ε / (Cm + 1)} :=
          hWs (by simpa using hsub hu)
        have h3 : |g x - g (x + u)| < ε / (Cm + 1) := by simpa [Real.dist_eq] using h2
        linarith [(abs_lt.mp h3).2]
      have h4 := lam_le_integral K h𝔞 hM (hrad j) (S j) hg0 hgi hk
      have h5 : ε / (Cm + 1) * ((WR K 𝔞 (R j))⁻¹ * (S j).card) ≤ ε / (Cm + 1) * (Cm + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hmass j]) hε'.le
      have h6 : ε / (Cm + 1) * (Cm + 1) = ε := by field_simp
      linarith
    exact le_of_tendsto (hμ g hgc) hev
  -- compact sets
  have c2 : ∀ K' : Set (G K 𝔞), IsCompact K' → μ K' ≤ mG K 𝔞 K' := by
    intro K' hK
    rw [Set.measure_eq_iInf_isOpen K' (mG K 𝔞)]
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
    obtain ⟨f, hf1, hf0, hfs, hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hKU)
    have hfi : Integrable f (mG K 𝔞) := f.continuous.integrable_of_hasCompactSupport hfs
    have hfμ : Integrable f μ := f.continuous.integrable_of_hasCompactSupport hfs
    have h1 := c1 f f.continuous hfs (fun x => (hf01 x).1)
    calc μ K' = ∫⁻ x, K'.indicator 1 x ∂μ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := lintegral_mono fun x => by
          by_cases hx : x ∈ K'
          · simp [hx, hf1 hx]
          · simp [hx]
      _ = ENNReal.ofReal (∫ x, f x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hfμ (ae_of_all _ fun x => (hf01 x).1)).symm
      _ ≤ ENNReal.ofReal (∫ x, f x ∂(mG K 𝔞)) := ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂(mG K 𝔞) :=
          ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x => (hf01 x).1)
      _ ≤ ∫⁻ x, U.indicator 1 x ∂(mG K 𝔞) := lintegral_mono fun x => by
          by_cases hx : x ∈ U
          · simpa [hx] using (hf01 x).2
          · simp [hx, hf0 hx]
      _ = mG K 𝔞 U := lintegral_indicator_one hU.measurableSet
  rw [Measure.le_iff]
  intro s hs
  rw [hs.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ s)]
  exact iSup_le fun K' => iSup_le fun hKs => iSup_le fun hK => (c2 K' hK).trans (measure_mono hKs)

/-! ## Step 0 -/

include h𝔞 in
/-- **Step 0 of Proposition `nc:prop:limit`** (`cm:sub:compact` for `K`): a sequence of subsets
of balanced boxes with `x(R_i) → ∞` has a subsequence with a limit object `F`. -/
theorem step0 (c : ℝ) : Step0 K 𝔞 c := by
  intro R S hseq
  obtain ⟨hRB, hx, hS⟩ := hseq
  have hrad : ∀ j, IsRadii K.K (R j) := fun j => (hRB j).1
  have hc : 0 < c := balanced_pos K (hRB 0).1 (hRB 0).2
  have hcov := covolA_pos K h𝔞
  obtain ⟨C, hC⟩ := (boxCount K h𝔞 c).1
  have hW : Tendsto (fun j => WR K 𝔞 (R j)) atTop atTop := by
    have : (fun j => WR K 𝔞 (R j)) = fun j => xR K (R j) / covolA K 𝔞 := rfl
    rw [this]
    exact hx.atTop_div_const hcov
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hW.eventually_ge_atTop 1)
  set R' : ℕ → (K.K →+* ℂ) → ℝ := fun j => R (j + J) with hR'
  set S' : ℕ → Finset (Lat K 𝔞) := fun j => S (j + J) with hS'
  have hrad' : ∀ j, IsRadii K.K (R' j) := fun j => hrad _
  have hSb : ∀ j, ∀ z ∈ S' j, mixedEmbedding K.K (z : K.K) ∈ box K (R' j) := fun j => hS _
  have hmass : ∀ j, (WR K 𝔞 (R' j))⁻¹ * (S' j).card ≤ 2 * C := by
    intro j
    have hW1 : 1 ≤ WR K 𝔞 (R' j) := hJ _ (by omega)
    have h1 := (hC (R' j) (hRB _).1 (hRB _).2).2
    have h2 : ((S' j).card : ℝ) ≤ ((modelSetK K 𝔞 (R' j)).ncard : ℝ) := by
      exact_mod_cast card_le_ncard_modelSetK K h𝔞 (hrad' j) (S' j) (hSb j)
    have hC0 : 0 ≤ C := by
      by_contra h
      have : C * (1 + WR K 𝔞 (R' j)) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by linarith)
      have h3 : (0 : ℝ) ≤ ((modelSetK K 𝔞 (R' j)).ncard : ℝ) := Nat.cast_nonneg _
      linarith
    rw [inv_mul_le_iff₀ (by linarith)]
    nlinarith
  have hbig : ∀ ρ₀ : ℝ, ∀ᶠ j in atTop, ∀ σ, ρ₀ ≤ R' j σ := by
    intro ρ₀
    have hd : (0 : ℝ) < 1 / (K.degree : ℝ) := by
      have := degree_pos K
      positivity
    have ht : Tendsto (fun j => c⁻¹ * xR K (R' j) ^ (1 / (K.degree : ℝ))) atTop atTop :=
      ((tendsto_rpow_atTop hd).comp (hx.comp (tendsto_add_atTop_nat J))).const_mul_atTop
        (inv_pos.2 hc)
    filter_upwards [ht.eventually_ge_atTop ρ₀] with j hj σ
    exact hj.trans ((hRB (j + J)).2 σ).1
  obtain ⟨φ, hφ, μ, hfin, hμ⟩ := step0_compact K h𝔞 hrad' hSb hmass
  have hle : μ ≤ mG K 𝔞 :=
    step0_le K h𝔞 (fun j => hrad' (φ j)) (fun ρ₀ => hφ.tendsto_atTop.eventually (hbig ρ₀))
      (fun j => hmass (φ j)) hμ
  have hsupp := limit_supp K (fun j => hrad' (φ j)) (fun j => hSb (φ j)) hμ
  obtain ⟨F, hFm, hF0, hF1, hFs, hFint⟩ := exists_density K hle hsupp
  refine ⟨fun j => φ j + J, F, fun i j h => Nat.add_lt_add_right (hφ h) J, hFm,
    fun x => ⟨hF0 x, hF1 x⟩, fun x hx => hFs x ?_, fun g hg => ?_⟩
  · by_contra h
    exact hx ((norm_le_iff_normAtPlace K).1 (not_lt.1 h))
  · rw [← hFint g]; exact hμ g hg

end

end Geo
end PartIV
end ArithmeticRigidity
