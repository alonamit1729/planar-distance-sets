/-
# Part IV: `EQW.WeakTrunc` from the equidistribution of `S_a` on continuous functions

Package `EQT*`; see the header of `EQTFinal.lean`. Paper: `hexagon/part4.tex`, Lemma
`nc:lem:G0`(b), the last paragraph of the proof of Lemma `nc:lem:weak`, Step 3 of the proof of
Proposition `nc:prop:onecell`.

## Result (axioms `propext`, `Classical.choice`, `Quot.sound`)

`weakTrunc_of_core : Core K 𝔞 → EQW.WeakTrunc K 𝔞`, where `Core K 𝔞` is Lemma `nc:lem:weak`(i),
(iii) for continuous functions of compact support in `F_ℝ^×`, in the form of a comparison: for
continuous `φ : F_ℝ → ℝ` with bounded support on which `|N| ≥ a₀ > 0`,

`(√(log x)/x) ∑_{ν ∈ 𝔫₀, 𝔪_ν ∈ S_a} φ(ν/λ) - (d_a b_K/ρ_F) (1/x) ∑_{ν ∈ 𝔫₀ ∖ 0} φ(ν/λ) σ(ν/λ) → 0`,

`σ = 1 + 1[r = 0] sgn_E` (the density `1 + 1[r = 0] sgn_E(ϑ)` of Lemma `nc:lem:weak`(i) against
that of (iii)).

Proved here, with no hypothesis:
* `volume_norm_eq`: the level sets `{|N| = ζ}`, `ζ > 0`, of the norm of `F_ℝ` are null;
* `truncSet_frontier`: a truncated cell `{t ∈ 𝒟 : |N t| ≥ ζ}` is bounded, measurable, with null
  frontier (Lemma `nc:lem:G0`(b) for `G_1 1[ζ ≥ ζ₀]`, in `F_ℝ`);
* `count_jordan`: `#(𝔫₀ ∩ λT)/λ^g → Leb(T)/covol(𝔫₀)` for every bounded measurable `T` with null
  frontier (from `EQL.idealLattice_count`);
* the sandwich: `T ⊇ E ⊇ S` Jordan measurable with `Leb(T ∖ S) ≤ 2η`, and continuous
  `1_S ≤ φ₁ ≤ 1_E ≤ φ₂ ≤ 1_T` (`EQTJordan.lean`); a cell lies in `{sgn_E = 1}`, so `σ = 1 + 1[r=0]`
  on `E`.

So in `WeakTrunc` one can take `c = 1` and `I(ζ) = h Leb(𝒟_{≥ζ})/(ρ_F covol 𝔫₀)`; the limit of
the count of all lattice points needs no characters.
-/
import ArithmeticRigidity.PartIV.EQTGroup
import ArithmeticRigidity.PartIV.EQTJordan
import ArithmeticRigidity.PartIV.EQLatCount
import ArithmeticRigidity.PartIV.EQLatMeasure
import ArithmeticRigidity.PartIV.EQXChar

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding Metric Bornology
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQT

open PartIII EQ EQS EQO EQW

noncomputable section

/-! ## 1. The level sets of the norm are null -/

section General

variable (k : Type*) [Field k] [NumberField k]

theorem volume_norm_eq {ζ : ℝ} (hζ : 0 < ζ) :
    volume {t : mixedSpace k | mixedEmbedding.norm t = ζ} = 0 := by
  by_contra h
  have hpos : 0 < volume {t : mixedSpace k | mixedEmbedding.norm t = ζ} := pos_iff_ne_zero.2 h
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := (volume : Measure (mixedSpace k)))
    (As := fun l : ℝ => {t : mixedSpace k | mixedEmbedding.norm t = Real.exp l})
    (fun l => (isClosed_eq (mixedEmbedding.continuous_norm k) continuous_const).measurableSet)
    (fun l l' hll => Set.disjoint_left.2 fun t (h1 : _ = _) (h2 : _ = _) =>
      hll (Real.exp_injective (h1.symm.trans h2)))
  apply Cardinal.not_countable_real
  refine hc.mono fun l _ => ?_
  have hg : 0 < Module.finrank ℚ k := Module.finrank_pos
  have hg' : (Module.finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  set c : ℝ := (Real.exp l / ζ) ^ (1 / (Module.finrank ℚ k : ℝ)) with hcdef
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos (Real.exp_pos l) hζ) _
  have hcg : c ^ Module.finrank ℚ k = Real.exp l / ζ := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos (Real.exp_pos l) hζ).le,
      one_div_mul_cancel hg', Real.rpow_one]
  have hset : {t : mixedSpace k | mixedEmbedding.norm t = Real.exp l} =
      c • {t : mixedSpace k | mixedEmbedding.norm t = ζ} := by
    ext t
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc0.ne']
    simp only [Set.mem_ofPred_eq]
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.2 hc0), inv_pow, hcg]
    have hne : Real.exp l / ζ ≠ 0 := (div_pos (Real.exp_pos l) hζ).ne'
    constructor
    · intro h1; rw [h1]; field_simp
    · intro h1
      rw [inv_mul_eq_iff_eq_mul₀ hne] at h1
      rw [h1]; field_simp
  show 0 < volume {t : mixedSpace k | mixedEmbedding.norm t = Real.exp l}
  rw [hset, Measure.addHaar_smul_of_nonneg _ hc0.le]
  exact ENNReal.mul_pos (by simpa using pow_pos hc0 _) hpos.ne'

theorem normAtPlace_le_norm' (w : InfinitePlace k) (t : mixedSpace k) : normAtPlace w t ≤ ‖t‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w t) (Finset.mem_univ w)

end General

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 2. Sums over the elements of `𝔫₀` -/

/-- `ν/λ ∈ F_ℝ`, `λ = x^{1/g}`. -/
def pt (x : ℝ) (ν : K.F) : mixedSpace K.F := dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F ν)

/-- `∑_{ν ∈ 𝔫₀, 𝔪_ν ∈ 𝒜} f(ν/λ)`. -/
def nuSum (𝒜 : Set (Ideal (𝓞 K.F))) (x : ℝ) (f : mixedSpace K.F → ℝ) : ℝ :=
  ∑ᶠ ν ∈ withIdeal K 𝔞 𝒜, f (pt K x ν)

/-- `σ = 1 + 1[r = 0] sgn_E`. -/
def sigR (t : mixedSpace K.F) : ℝ := 1 + if Ram K = ∅ then (sgnEinf K t).re else 0

/-- `1 + 1[r = 0]`. -/
def epsR : ℝ := if Ram K = ∅ then 2 else 1

/-- **Lemma `nc:lem:weak`(i), (iii) for continuous functions of compact support in `F_ℝ^×`**
(comparison form; see the header). -/
def Core : Prop :=
  𝔞 ≠ 0 → ∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (φ : mixedSpace K.F → ℝ), Continuous φ →
    (∃ R a₀ : ℝ, 0 < a₀ ∧ ∀ t, φ t ≠ 0 → ‖t‖ ≤ R ∧ a₀ ≤ mixedEmbedding.norm t) →
    Tendsto (fun x : ℝ => nuSum K 𝔞 (Sa K V a) x φ * (Real.sqrt (Real.log x) / x) -
      dProd K V a * bK K / residueF K *
        (nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ t * sigR K t) / x)) atTop (𝓝 0)

variable {K 𝔞}

theorem pt_eq (x : ℝ) (ν : K.F) : pt K x ν = (EQ.lam K x)⁻¹ • mixedEmbedding K.F ν :=
  EQL.dv_const K _ _

theorem dilSet_withIdeal (𝒜 : Set (Ideal (𝓞 K.F))) (x : ℝ) (T : Set (mixedSpace K.F)) :
    dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x T Set.univ = {ν | ν ∈ withIdeal K 𝔞 𝒜 ∧ pt K x ν ∈ T} := by
  ext ν
  constructor
  · rintro ⟨h1, ν', h2, h3, -⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    obtain ⟨𝔪, h𝔪, h⟩ := h1
    exact ⟨⟨𝔪, h𝔪, h⟩, ⟨ν, mem_n0_of_mIdeal h⟩, rfl, h3, trivial⟩

theorem dilSet_univ_eq (h𝔞 : 𝔞 ≠ 0) {x : ℝ} (_hx : 0 < x) {T : Set (mixedSpace K.F)}
    (hT : ∀ t ∈ T, mixedEmbedding.norm t ≠ 0) :
    dilSet K 𝔞 Set.univ x T Set.univ = dilSet K 𝔞 (withIdeal K 𝔞 {𝔪 | 𝔪 ≠ ⊥}) x T Set.univ := by
  ext ν
  constructor
  · rintro ⟨-, ν', rfl, h3, -⟩
    refine ⟨?_, ν', rfl, h3, trivial⟩
    have hν0 : (ν' : K.F) ≠ 0 := by
      intro h0
      apply hT _ h3
      show mixedEmbedding.norm (pt K x (ν' : K.F)) = 0
      rw [pt_eq, h0, map_zero, smul_zero, map_zero]
    obtain ⟨𝔪, h𝔪⟩ := EQS.exists_mIdeal K 𝔞 h𝔞 ν'.2
    refine ⟨𝔪, ?_, h𝔪⟩
    rintro rfl
    apply hν0
    have : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ (ν' : K.F) = 0 := by
      rw [← h𝔪]; simp
    exact FractionalIdeal.spanSingleton_eq_zero_iff.1 this
  · rintro ⟨-, h⟩
    exact ⟨trivial, h⟩

theorem placeBounded_of_bounded {T : Set (mixedSpace K.F)} (hT : IsBounded T) :
    PlaceBounded K T := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hT
  exact ⟨C, fun t ht ρ => (normAtPlace_le_norm' K.F ρ t).trans (hC t ht)⟩

theorem nuSum_eq_sum (𝒜 : Set (Ideal (𝓞 K.F))) {x : ℝ} (hx : 0 < x) {f : mixedSpace K.F → ℝ}
    {T : Set (mixedSpace K.F)} (hT : PlaceBounded K T) (hfT : ∀ t, f t ≠ 0 → t ∈ T) :
    nuSum K 𝔞 𝒜 x f = ∑ ν ∈ (dilSet_finite K 𝔞 (withIdeal K 𝔞 𝒜) hx Set.univ hT).toFinset,
      f (pt K x ν) := by
  unfold nuSum
  have hset : withIdeal K 𝔞 𝒜 ∩ Function.support (fun ν => f (pt K x ν)) =
      dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x T Set.univ ∩ Function.support (fun ν => f (pt K x ν)) := by
    ext ν
    rw [dilSet_withIdeal]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, hfT _ h2⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
  rw [← finsum_mem_inter_support, hset, finsum_mem_inter_support,
    finsum_mem_eq_finite_toFinset_sum]

/-- `∑ f(ν/λ) ≤ c #{ν : ν/λ ∈ T}` if `f ≤ c 1_T`. -/
theorem nuSum_le_ncard (𝒜 : Set (Ideal (𝓞 K.F))) {x : ℝ} (hx : 0 < x) {f : mixedSpace K.F → ℝ}
    {T : Set (mixedSpace K.F)} (hT : PlaceBounded K T) (hfT : ∀ t, f t ≠ 0 → t ∈ T) {c : ℝ}
    (hfc : ∀ t, f t ≤ c) :
    nuSum K 𝔞 𝒜 x f ≤ c * ((dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x T Set.univ).ncard : ℝ) := by
  rw [nuSum_eq_sum 𝒜 hx hT hfT, Set.ncard_eq_toFinset_card _
    (dilSet_finite K 𝔞 (withIdeal K 𝔞 𝒜) hx Set.univ hT), mul_comm, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun ν _ => hfc _

/-- `c #{ν : ν/λ ∈ S} ≤ ∑ f(ν/λ)` if `f ≥ c 1_S`, `f ≥ 0`. -/
theorem ncard_le_nuSum (𝒜 : Set (Ideal (𝓞 K.F))) {x : ℝ} (hx : 0 < x) {f : mixedSpace K.F → ℝ}
    {B S : Set (mixedSpace K.F)} (hB : PlaceBounded K B) (hfB : ∀ t, f t ≠ 0 → t ∈ B)
    (hSB : S ⊆ B) (hf0 : ∀ t, 0 ≤ f t) {c : ℝ} (hS : ∀ t ∈ S, c ≤ f t) :
    c * ((dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x S Set.univ).ncard : ℝ) ≤ nuSum K 𝔞 𝒜 x f := by
  have hSb : PlaceBounded K S := placeBounded_mono hSB hB
  rw [nuSum_eq_sum 𝒜 hx hB hfB, Set.ncard_eq_toFinset_card _
    (dilSet_finite K 𝔞 (withIdeal K 𝔞 𝒜) hx Set.univ hSb), mul_comm, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine (Finset.sum_le_sum fun ν hν => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun ν _ _ => hf0 _)
  · rw [Set.Finite.mem_toFinset, dilSet_withIdeal] at hν
    exact hS _ hν.2
  · intro ν hν
    rw [Set.Finite.mem_toFinset] at hν ⊢
    exact dilSet_mono K 𝔞 _ x Set.univ hSB hν

/-! ## 3. Lattice points in dilates of Jordan measurable sets -/

theorem covolN_pos (h𝔞 : 𝔞 ≠ 0) : 0 < covolN K 𝔞 := by
  rw [← EQL.covolume_n0 K 𝔞 h𝔞]
  exact ZLattice.covolume_pos _ _

theorem count_jordan (h𝔞 : 𝔞 ≠ 0) {T : Set (mixedSpace K.F)} (hb : IsBounded T)
    (hm : MeasurableSet T) (hf : volume (frontier T) = 0) :
    Tendsto (fun x : ℝ => ((dilSet K 𝔞 Set.univ x T Set.univ).ncard : ℝ) / x) atTop
      (𝓝 (volume.real T / covolN K 𝔞)) := by
  have h := (EQL.idealLattice_count K.F (EQL.n0U K 𝔞 h𝔞) hb hm hf).comp (EQL.tendsto_lam K)
  rw [EQL.covolume_n0, ← div_eq_mul_inv] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, EQL.lam_pow K hx, ← EQL.image_dilSet K 𝔞 h𝔞,
    Set.ncard_image_of_injective _ (mixedEmbedding_injective K.F)]

/-! ## 4. Truncated cells -/

theorem truncSet_eq (𝒟 : Set (mixedSpace K.F)) (ζ : ℝ) :
    truncSet K 𝒟 ζ = 𝒟 ∩ {t | ζ ≤ mixedEmbedding.norm t} := rfl

theorem truncSet_bounded {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) (ζ : ℝ) :
    IsBounded (truncSet K 𝒟 ζ) := (EQL.isCell_bounded h).subset fun _ ht => ht.1

theorem truncSet_measurable {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) (ζ : ℝ) :
    MeasurableSet (truncSet K 𝒟 ζ) := by
  rw [truncSet_eq]
  exact (EQL.isCell_measurable h).inter
    (isClosed_le continuous_const (mixedEmbedding.continuous_norm K.F)).measurableSet

/-- **A truncated cell has null frontier** (Lemma `nc:lem:G0`(b) for `G_1 1[ζ ≥ ζ₀]`). -/
theorem truncSet_frontier {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) {ζ : ℝ} (hζ : 0 < ζ) :
    volume (frontier (truncSet K 𝒟 ζ)) = 0 := by
  rw [truncSet_eq]
  refine measure_mono_null ((frontier_inter_subset _ _).trans (Set.union_subset_union
    Set.inter_subset_left Set.inter_subset_right)) (measure_union_null (EQL.isCell_frontier h) ?_)
  refine measure_mono_null (frontier_le_subset_eq continuous_const
    (mixedEmbedding.continuous_norm K.F)) ?_
  have : {t : mixedSpace K.F | ζ = mixedEmbedding.norm t} =
      {t : mixedSpace K.F | mixedEmbedding.norm t = ζ} := by
    ext t; exact eq_comm
  rw [this]
  exact volume_norm_eq K.F hζ

/-! ## 5. `sgn_E` on a cell; constants -/

theorem norm_sgnEinf_le (t : mixedSpace K.F) : ‖sgnEinf K t‖ ≤ 1 := by
  rw [EQX.sgnEinf_eq, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ρ _ => ?_
  by_cases hρ : IsEuclidean K ρ.1
  · simp only [hρ, ↓reduceIte]
    rcases SignType.sign (t.1 ρ) with _ | _ | _ <;> simp
  · simp [hρ]

theorem sgnEinf_cell {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) {t : mixedSpace K.F}
    (ht : t ∈ 𝒟) : sgnEinf K t = 1 := by
  obtain ⟨I, P, hI, hP, rfl⟩ := h
  rw [EQX.sgnEinf_eq]
  refine Finset.prod_eq_one fun ρ _ => ?_
  by_cases hρ : IsEuclidean K ρ.1
  · simp only [hρ, ↓reduceIte]
    have h1 := ht.1 ρ
    rcases (hI ρ).2.2 with h5 | h5
    · rw [sign_pos (Set.mem_Ioi.1 (h5 h1))]; simp
    · exact absurd h5.1 hρ.2
  · simp [hρ]

theorem sigR_nonneg (t : mixedSpace K.F) : 0 ≤ sigR K t := by
  unfold sigR
  have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_sgnEinf_le (K := K) t))).1
  split_ifs <;> linarith

theorem sigR_le (t : mixedSpace K.F) : sigR K t ≤ epsR K := by
  unfold sigR epsR
  have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_sgnEinf_le (K := K) t))).2
  split_ifs <;> linarith

theorem sigR_cell {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) {t : mixedSpace K.F}
    (ht : t ∈ 𝒟) : sigR K t = epsR K := by
  unfold sigR epsR
  rw [sgnEinf_cell h ht]
  split_ifs <;> norm_num

theorem epsR_pos : 0 < epsR K := by
  unfold epsR; split_ifs <;> norm_num

theorem dLoc_nonneg (v : PrimeF K) (j : ℕ) : 0 ≤ dLoc K v j := by
  have hq := EQL.qv_two_le v
  have h1 : (0 : ℝ) ≤ 1 - (qv K v : ℝ)⁻¹ := by
    have : (qv K v : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h2 : (0 : ℝ) ≤ 1 - ((qv K v : ℝ) ^ 2)⁻¹ := by
    have : ((qv K v : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  unfold dLoc
  split_ifs <;> positivity

theorem dProd_nonneg (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) : 0 ≤ dProd K V a :=
  Finset.prod_nonneg fun v _ => dLoc_nonneg v _

/-! ## 6. `WeakTrunc` from `Core` -/

/-- **`EQW.WeakTrunc` from Lemma `nc:lem:weak` on continuous functions** (`Core`): the sandwich
of the indicator function of a truncated cell. -/
theorem weakTrunc_of_core (hC : Core K 𝔞) : WeakTrunc K 𝔞 := by
  intro h𝔞 V a 𝒟 h𝒟
  refine ⟨1, one_pos, fun ζ hζ => ?_⟩
  set E : Set (mixedSpace K.F) := truncSet K 𝒟 ζ with hE
  have hEb : IsBounded E := truncSet_bounded h𝒟 ζ
  have hEm : MeasurableSet E := truncSet_measurable h𝒟 ζ
  have hEf : volume (frontier E) = 0 := truncSet_frontier h𝒟 hζ
  have hρF : 0 < residueF K := NumberField.dedekindZeta_residue_pos K.F
  have hh : (0 : ℝ) < (classNumber K.F : ℝ) := Nat.cast_pos.2 (classNumber_pos K.F)
  have hcov : 0 < covolN K 𝔞 := covolN_pos h𝔞
  have hE0 : ∀ t ∈ E, mixedEmbedding.norm t ≠ 0 := fun t ht => by
    have := ht.2; intro h0; rw [h0] at this; linarith
  set κ : ℝ := dProd K V a * bK K / residueF K with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (dProd_nonneg V a) (Real.sqrt_nonneg _)) hρF.le
  have hε := epsR_pos (K := K)
  refine ⟨(classNumber K.F : ℝ) * volume.real E / (residueF K * covolN K 𝔞), ?_, ?_⟩
  swap
  · simp only [one_mul]
    have := count_jordan h𝔞 hEb hEm hEf
    convert this using 2
    field_simp
  simp only [one_mul]
  have key : Tendsto (fun x : ℝ =>
      ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x E Set.univ).ncard : ℝ) *
        (Real.sqrt (Real.log x) / x)) atTop (𝓝 (κ * epsR K * (volume.real E / covolN K 𝔞))) := by
    refine tendsto_of_squeeze (C := κ * epsR K / covolN K 𝔞) fun η hη => ?_
    -- the outer set
    obtain ⟨ρ, hρ0, hρsub⟩ : ∃ ρ : ℝ, 0 < ρ ∧
        thickening ρ E ⊆ {t | ζ / 2 < mixedEmbedding.norm t} := by
      have hcl : IsCompact (closure E) := hEb.isCompact_closure
      have hop : IsOpen {t : mixedSpace K.F | ζ / 2 < mixedEmbedding.norm t} :=
        isOpen_lt continuous_const (mixedEmbedding.continuous_norm K.F)
      have hsub : closure E ⊆ {t : mixedSpace K.F | ζ / 2 < mixedEmbedding.norm t} := by
        have h1 : closure E ⊆ {t : mixedSpace K.F | ζ ≤ mixedEmbedding.norm t} :=
          closure_minimal (fun t ht => ht.2)
            (isClosed_le continuous_const (mixedEmbedding.continuous_norm K.F))
        intro t ht
        have := h1 ht
        simp only [Set.mem_ofPred_eq] at this ⊢
        linarith
      obtain ⟨δ, hδ, hδs⟩ := hcl.exists_thickening_subset_open hop hsub
      exact ⟨δ, hδ, (thickening_subset_of_subset δ subset_closure).trans hδs⟩
    obtain ⟨r, hr0, hrρ, hTf, hTv⟩ := exists_outer volume hEb hEf hη hρ0
    obtain ⟨φ₂, hc₂, h01₂, h1₂, hs₂⟩ := exists_bump E hr0
    obtain ⟨r', hr'0, hSf, hSv⟩ := exists_inner volume hEb hEm hEf hη
    obtain ⟨φ₁, hc₁, h01₁, h1₁, hs₁⟩ := exists_dip E hr'0
    set T : Set (mixedSpace K.F) := thickening r E with hT
    set S : Set (mixedSpace K.F) := (thickening r' Eᶜ)ᶜ with hS
    have hTb : IsBounded T := hEb.thickening
    have hSE : S ⊆ E := fun y hy => by
      by_contra hys
      exact hy (self_subset_thickening hr'0 _ hys)
    have hSb : IsBounded S := hEb.subset hSE
    have hTρ : T ⊆ {t | ζ / 2 < mixedEmbedding.norm t} :=
      (thickening_mono hrρ.le E).trans hρsub
    have hT0 : ∀ t ∈ T, mixedEmbedding.norm t ≠ 0 := fun t ht => by
      have := hTρ ht
      simp only [Set.mem_ofPred_eq] at this
      intro h0; rw [h0] at this; linarith
    have hS0 : ∀ t ∈ S, mixedEmbedding.norm t ≠ 0 := fun t ht => hE0 t (hSE ht)
    have hcT := count_jordan h𝔞 hTb isOpen_thickening.measurableSet hTf
    have hcS := count_jordan h𝔞 hSb isOpen_thickening.measurableSet.compl hSf
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hTb
    have hET : E ⊆ T := self_subset_thickening hr0 E
    have hD₂ := hC h𝔞 V a φ₂ hc₂ ⟨R, ζ / 2, by positivity, fun t ht =>
      ⟨hR t (hs₂ t ht), le_of_lt (hTρ (hs₂ t ht))⟩⟩
    have hD₁ := hC h𝔞 V a φ₁ hc₁ ⟨R, ζ, hζ, fun t ht =>
      ⟨hR t (hET (hs₁ t ht)), (hs₁ t ht).2⟩⟩
    have hTpb := placeBounded_of_bounded hTb
    have hEpb := placeBounded_of_bounded hEb
    refine ⟨fun x => (nuSum K 𝔞 (Sa K V a) x φ₁ * (Real.sqrt (Real.log x) / x) -
        κ * (nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ₁ t * sigR K t) / x)) +
          κ * epsR K * (((dilSet K 𝔞 Set.univ x S Set.univ).ncard : ℝ) / x),
      fun x => (nuSum K 𝔞 (Sa K V a) x φ₂ * (Real.sqrt (Real.log x) / x) -
        κ * (nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ₂ t * sigR K t) / x)) +
          κ * epsR K * (((dilSet K 𝔞 Set.univ x T Set.univ).ncard : ℝ) / x),
      κ * epsR K * (volume.real S / covolN K 𝔞), κ * epsR K * (volume.real T / covolN K 𝔞),
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hD₁.add (hcS.const_mul (κ * epsR K))
    · simpa using hD₂.add (hcT.const_mul (κ * epsR K))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hw : 0 ≤ Real.sqrt (Real.log x) / x := div_nonneg (Real.sqrt_nonneg _) hx0.le
      constructor
      · -- lower bound
        have h1 : nuSum K 𝔞 (Sa K V a) x φ₁ ≤
            1 * ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x E Set.univ).ncard : ℝ) :=
          nuSum_le_ncard _ hx0 hEpb hs₁ fun t => (h01₁ t).2
        have h2 : epsR K * ((dilSet K 𝔞 (withIdeal K 𝔞 {𝔪 | 𝔪 ≠ ⊥}) x S Set.univ).ncard : ℝ) ≤
            nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ₁ t * sigR K t) := by
          refine ncard_le_nuSum _ hx0 hEpb (fun t ht => hs₁ t (left_ne_zero_of_mul ht)) hSE
            (fun t => mul_nonneg (h01₁ t).1 (sigR_nonneg t)) fun t ht => ?_
          rw [h1₁ t (fun h => ht h), one_mul, sigR_cell h𝒟 (hSE ht).1]
        rw [← dilSet_univ_eq h𝔞 hx0 hS0] at h2
        have h3 : κ * (epsR K * ((dilSet K 𝔞 Set.univ x S Set.univ).ncard : ℝ) / x) ≤
            κ * (nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ₁ t * sigR K t) / x) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hx0.le) hκ0
        have h4 := mul_le_mul_of_nonneg_right h1 hw
        rw [one_mul] at h4
        have e : κ * epsR K * (((dilSet K 𝔞 Set.univ x S Set.univ).ncard : ℝ) / x) =
            κ * (epsR K * ((dilSet K 𝔞 Set.univ x S Set.univ).ncard : ℝ) / x) := by ring
        linarith
      · -- upper bound
        have h1 : 1 * ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x E Set.univ).ncard : ℝ) ≤
            nuSum K 𝔞 (Sa K V a) x φ₂ :=
          ncard_le_nuSum _ hx0 hTpb hs₂ hET (fun t => (h01₂ t).1) fun t ht => (h1₂ t ht).ge
        have h2 : nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ₂ t * sigR K t) ≤
            epsR K * ((dilSet K 𝔞 (withIdeal K 𝔞 {𝔪 | 𝔪 ≠ ⊥}) x T Set.univ).ncard : ℝ) := by
          refine nuSum_le_ncard _ hx0 hTpb (fun t ht => hs₂ t (left_ne_zero_of_mul ht)) fun t => ?_
          calc φ₂ t * sigR K t ≤ 1 * epsR K :=
                mul_le_mul (h01₂ t).2 (sigR_le t) (sigR_nonneg t) zero_le_one
            _ = epsR K := one_mul _
        rw [← dilSet_univ_eq h𝔞 hx0 hT0] at h2
        have h3 : κ * (nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ₂ t * sigR K t) / x) ≤
            κ * (epsR K * ((dilSet K 𝔞 Set.univ x T Set.univ).ncard : ℝ) / x) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hx0.le) hκ0
        have h4 := mul_le_mul_of_nonneg_right h1 hw
        rw [one_mul] at h4
        have e : κ * epsR K * (((dilSet K 𝔞 Set.univ x T Set.univ).ncard : ℝ) / x) =
            κ * (epsR K * ((dilSet K 𝔞 Set.univ x T Set.univ).ncard : ℝ) / x) := by ring
        linarith
    · have h1 : κ * epsR K * ((volume.real E - η) / covolN K 𝔞) ≤
          κ * epsR K * (volume.real S / covolN K 𝔞) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSv hcov.le)
          (mul_nonneg hκ0 hε.le)
      have e : κ * epsR K * (volume.real E / covolN K 𝔞) - κ * epsR K / covolN K 𝔞 * η =
          κ * epsR K * ((volume.real E - η) / covolN K 𝔞) := by ring
      linarith
    · have h1 : κ * epsR K * (volume.real T / covolN K 𝔞) ≤
          κ * epsR K * ((volume.real E + η) / covolN K 𝔞) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTv hcov.le)
          (mul_nonneg hκ0 hε.le)
      have e : κ * epsR K * (volume.real E / covolN K 𝔞) + κ * epsR K / covolN K 𝔞 * η =
          κ * epsR K * ((volume.real E + η) / covolN K 𝔞) := by ring
      linarith
  convert key using 2
  rw [hκ]
  unfold epsR
  split_ifs <;> field_simp

end
end EQT
end PartIV
end ArithmeticRigidity
