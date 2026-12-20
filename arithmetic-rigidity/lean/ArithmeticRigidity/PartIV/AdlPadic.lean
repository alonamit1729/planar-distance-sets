/-
# Part IV, `nc:thm:NKinf`, adelic step: level sets in `ℤ_p^ι` and the local norm sets

Auxiliary file for `AdlLimit.lean` (see its header).

* `lvl p n = n · ℤ_p^ι`: open subgroup (`isOpen_lvl`), everything if `p ∤ n` (`lvl_eq_univ`),
  shrinking to `0` along `n = M^j` if `p ∣ M` (`tendsto_of_sub_mem_lvl`).
* `bad R n`: the union of the classes modulo `n` that meet `R` and are not contained in `R`.
  For closed `R` and a finite measure `μ` with `μ(R ∖ int R) = 0`: `μ(bad R (M^j)) → 0`
  (`tendsto_measure_bad`).
* `haar_range_pos`, `snP_eq`, `haar_frontier_range`: from the local hypotheses `NormSetOpen`
  and `RegularAE` (`FibProps.lean`, `FibPropN.lean`): `N(𝔞_p)` has positive Haar measure, `𝗇_p`
  is the normalised restriction of Haar measure to it, and `N(𝔞_p)` minus its interior is a
  null set.

No `sorry`.
-/
import ArithmeticRigidity.PartIV.FibProps
import ArithmeticRigidity.PartIV.FibAdelic

open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Adl

noncomputable section

set_option linter.unusedSectionVars false

section Generic

variable {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]

/-- `n · ℤ_p^ι`. -/
def lvl (n : ℕ) : Set (ι → ℤ_[p]) := {x | ∃ z : ι → ℤ_[p], x = n • z}

variable {p}

theorem dvd_iff_norm_le {n : ℕ} (hn : n ≠ 0) (y : ℤ_[p]) :
    (∃ z : ℤ_[p], y = n * z) ↔ ‖y‖ ≤ ‖(n : ℤ_[p])‖ := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one z)
  · intro h
    have hn' : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn
    have hnorm : ‖(y : ℚ_[p]) / (n : ℚ_[p])‖ ≤ 1 := by
      have e : ‖(n : ℚ_[p])‖ = ‖(n : ℤ_[p])‖ := by rw [PadicInt.norm_def, PadicInt.coe_natCast]
      rw [norm_div, div_le_one (norm_pos_iff.2 hn'), e]
      exact h
    let z : ℤ_[p] := ⟨(y : ℚ_[p]) / (n : ℚ_[p]), hnorm⟩
    have hz : (z : ℚ_[p]) = (y : ℚ_[p]) / (n : ℚ_[p]) := rfl
    refine ⟨z, ?_⟩
    have e : (y : ℚ_[p]) = (((n : ℤ_[p]) * z : ℤ_[p]) : ℚ_[p]) := by
      rw [PadicInt.coe_mul, PadicInt.coe_natCast, hz]
      field_simp
    exact Subtype.ext e

theorem mem_lvl_iff {n : ℕ} (hn : n ≠ 0) (x : ι → ℤ_[p]) :
    x ∈ lvl p n ↔ ∀ i, ‖x i‖ ≤ ‖(n : ℤ_[p])‖ := by
  constructor
  · rintro ⟨z, rfl⟩ i
    exact (dvd_iff_norm_le hn _).1 ⟨z i, by simp⟩
  · intro h
    choose z hz using fun i => (dvd_iff_norm_le hn (x i)).2 (h i)
    exact ⟨z, funext fun i => by simp [hz i]⟩

theorem isOpen_lvl {n : ℕ} (hn : n ≠ 0) : IsOpen (lvl (ι := ι) p n) := by
  have h : lvl (ι := ι) p n = ⋂ i, (fun x : ι → ℤ_[p] => x i) ⁻¹'
      Metric.closedBall (0 : ℤ_[p]) ‖(n : ℤ_[p])‖ := by
    ext x
    simp [mem_lvl_iff hn]
  rw [h]
  refine isOpen_iInter_of_finite fun i => IsOpen.preimage (continuous_apply i) ?_
  refine IsUltrametricDist.isOpen_closedBall _ ?_
  simpa using hn

theorem zero_mem_lvl (n : ℕ) : (0 : ι → ℤ_[p]) ∈ lvl p n := ⟨0, by simp⟩

theorem add_mem_lvl {n : ℕ} {x y : ι → ℤ_[p]} (hx : x ∈ lvl p n) (hy : y ∈ lvl p n) :
    x + y ∈ lvl p n := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by rw [smul_add]⟩

theorem neg_mem_lvl {n : ℕ} {x : ι → ℤ_[p]} (hx : x ∈ lvl p n) : -x ∈ lvl p n := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by rw [smul_neg]⟩

theorem sub_mem_lvl {n : ℕ} {x y : ι → ℤ_[p]} (hx : x ∈ lvl p n) (hy : y ∈ lvl p n) :
    x - y ∈ lvl p n := by
  rw [sub_eq_add_neg]
  exact add_mem_lvl hx (neg_mem_lvl hy)

theorem lvl_mul_subset (m n : ℕ) : lvl (ι := ι) p (m * n) ⊆ lvl p m := by
  rintro x ⟨z, rfl⟩
  exact ⟨n • z, by rw [mul_smul]⟩

theorem lvl_pow_succ_subset (M j : ℕ) : lvl (ι := ι) p (M ^ (j + 1)) ⊆ lvl p (M ^ j) := by
  rw [pow_succ]
  exact lvl_mul_subset _ _

theorem lvl_eq_univ {n : ℕ} (hn : ¬ p ∣ n) : lvl (ι := ι) p n = univ := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  refine eq_univ_of_forall fun x => (mem_lvl_iff hn0 x).2 fun i => ?_
  have h1 : ‖(n : ℤ_[p])‖ = 1 := by
    have := (PadicInt.norm_natCast_lt_one_iff (p := p) (n := n)).not.2 hn
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 this)
  rw [h1]
  exact PadicInt.norm_le_one _

theorem norm_le_of_mem_lvl {M : ℕ} (hpM : p ∣ M) (j : ℕ) {x : ι → ℤ_[p]}
    (hx : x ∈ lvl p (M ^ j)) (i : ι) : ‖x i‖ ≤ ((p : ℝ)⁻¹) ^ j := by
  obtain ⟨z, rfl⟩ := hx
  have h1 : ‖(M : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨c, rfl⟩ := hpM
    push_cast
    rw [norm_mul, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  calc ‖(M ^ j • z) i‖ = ‖(M : ℤ_[p])‖ ^ j * ‖z i‖ := by simp [norm_mul]
    _ ≤ ‖(M : ℤ_[p])‖ ^ j := mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h1 j

theorem tendsto_of_sub_mem_lvl {M : ℕ} (hpM : p ∣ M) (x : ℕ → ι → ℤ_[p]) (y : ι → ℤ_[p])
    (h : ∀ j, x j - y ∈ lvl p (M ^ j)) : Tendsto x atTop (𝓝 y) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : (p : ℝ)⁻¹ < 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_lt_one_of_one_lt₀ this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp)
  exact norm_le_of_mem_lvl hpM j (h j) i

/-! ### The classes that meet a set without being contained in it -/

/-- The union of the classes modulo `n` that meet `R` and are not contained in `R`. -/
def bad (R : Set (ι → ℤ_[p])) (n : ℕ) : Set (ι → ℤ_[p]) :=
  {x | (∃ z ∈ lvl p n, x + z ∈ R) ∧ ∃ z ∈ lvl p n, x + z ∉ R}

theorem add_mem_bad {R : Set (ι → ℤ_[p])} {n : ℕ} {x z : ι → ℤ_[p]} (hx : x ∈ bad R n)
    (hz : z ∈ lvl p n) : x + z ∈ bad R n := by
  obtain ⟨⟨a, ha, haR⟩, b, hb, hbR⟩ := hx
  exact ⟨⟨a - z, sub_mem_lvl ha hz, by simpa using haR⟩, b - z, sub_mem_lvl hb hz,
    by simpa using hbR⟩

theorem isOpen_bad (R : Set (ι → ℤ_[p])) {n : ℕ} (hn : n ≠ 0) : IsOpen (bad R n) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : (fun y : ι → ℤ_[p] => y - x) ⁻¹' lvl p n ∈ 𝓝 x := by
    refine ((isOpen_lvl hn).preimage (by fun_prop)).mem_nhds ?_
    simpa using zero_mem_lvl (ι := ι) (p := p) n
  refine mem_of_superset h1 fun y hy => ?_
  have := add_mem_bad hx hy
  simpa using this

theorem coset_subset_of_not_bad {R : Set (ι → ℤ_[p])} {n : ℕ} {x : ι → ℤ_[p]} (hx : x ∈ R)
    (hb : x ∉ bad R n) {z : ι → ℤ_[p]} (hz : z ∈ lvl p n) : x + z ∈ R := by
  by_contra h
  exact hb ⟨⟨0, zero_mem_lvl n, by simpa using hx⟩, z, hz, h⟩

theorem bad_antitone (R : Set (ι → ℤ_[p])) (M : ℕ) : Antitone fun j => bad R (M ^ j) := by
  refine antitone_nat_of_succ_le fun j x hx => ?_
  obtain ⟨⟨a, ha, haR⟩, b, hb, hbR⟩ := hx
  exact ⟨⟨a, lvl_pow_succ_subset M j ha, haR⟩, b, lvl_pow_succ_subset M j hb, hbR⟩

theorem iInter_bad_subset {R : Set (ι → ℤ_[p])} (hR : IsClosed R) {M : ℕ} (hpM : p ∣ M) :
    ⋂ j, bad R (M ^ j) ⊆ R \ interior R := by
  intro x hx
  rw [mem_iInter] at hx
  have ha : ∀ j, ∃ a ∈ lvl p (M ^ j), x + a ∈ R := fun j => (hx j).1
  have hb : ∀ j, ∃ b ∈ lvl p (M ^ j), x + b ∉ R := fun j => (hx j).2
  choose a ha haR using ha
  choose b hb hbR using hb
  have ta : Tendsto (fun j => x + a j) atTop (𝓝 x) :=
    tendsto_of_sub_mem_lvl hpM _ _ fun j => by simpa using ha j
  have tb : Tendsto (fun j => x + b j) atTop (𝓝 x) :=
    tendsto_of_sub_mem_lvl hpM _ _ fun j => by simpa using hb j
  refine ⟨hR.mem_of_tendsto ta (Eventually.of_forall haR), fun hint => ?_⟩
  have := tb.eventually (isOpen_interior.mem_nhds hint)
  obtain ⟨j, hj⟩ := this.exists
  exact hbR j (interior_subset hj)

theorem tendsto_measure_bad {R : Set (ι → ℤ_[p])} (hR : IsClosed R) {M : ℕ} (hM : M ≠ 0)
    (hpM : p ∣ M) (μ : Measure (ι → ℤ_[p])) [IsFiniteMeasure μ]
    (h0 : μ (R \ interior R) = 0) :
    Tendsto (fun j => μ (bad R (M ^ j))) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun j => bad R (M ^ j))
    (fun j => (isOpen_bad R (pow_ne_zero j hM)).measurableSet.nullMeasurableSet)
    (bad_antitone R M) ⟨0, measure_ne_top _ _⟩
  rwa [measure_mono_null (iInter_bad_subset hR hpM) h0] at h

end Generic

/-! ### The local norm sets -/

section Local

open PartIII PartII.Fibres NumberField

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (p : ℕ) [Fact p.Prime]

instance instHaarNP : (haarNP K 𝔞 p).IsAddHaarMeasure := by unfold haarNP; infer_instance

instance instHaarNPProb : IsProbabilityMeasure (haarNP K 𝔞 p) :=
  ⟨by unfold haarNP; exact Measure.addHaarMeasure_self⟩

/-- The normalised restriction of Haar measure to `N(𝔞_p)`. -/
def snRaw : Measure (NHatP K 𝔞 p) :=
  (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ •
    (haarNP K 𝔞 p).restrict (Set.range (normHatP K 𝔞 p))

theorem snP_def : snP K 𝔞 p = toProb (snRaw K 𝔞 p) := rfl

theorem measurableSet_range : MeasurableSet (Set.range (normHatP K 𝔞 p)) :=
  (FibAd.isClosed_range_normHatP K 𝔞 p).measurableSet

variable {K 𝔞 p}

theorem haar_range_pos (hO : IsOpen (normSetP K 𝔞 p))
    (hR : snP K 𝔞 p (normSetP K 𝔞 p)ᶜ = 0) :
    0 < haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) := by
  have hsub : normSetP K 𝔞 p ⊆ Set.range (normHatP K 𝔞 p) := fun δ h => h.1
  by_contra h0
  have h0' : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) = 0 := by simpa using h0
  have hraw : snRaw K 𝔞 p = 0 := by
    unfold snRaw
    rw [Measure.restrict_eq_zero.2 h0', smul_zero]
  have hnot : ¬ IsProbabilityMeasure (snRaw K 𝔞 p) := by
    rw [hraw]
    intro h
    have := h.measure_univ
    simp at this
  have hd : snP K 𝔞 p = Measure.dirac 0 := by
    rw [snP_def, toProb, if_neg hnot]
  rw [hd, Measure.dirac_apply' _ hO.measurableSet.compl] at hR
  have hmem : (0 : NHatP K 𝔞 p) ∈ normSetP K 𝔞 p := by
    by_contra hc
    simp [Set.indicator_of_mem (show (0 : NHatP K 𝔞 p) ∈ (normSetP K 𝔞 p)ᶜ from hc)] at hR
  have hpos : 0 < haarNP K 𝔞 p (normSetP K 𝔞 p) := hO.measure_pos _ ⟨0, hmem⟩
  exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne' h0'

theorem snP_eq (hO : IsOpen (normSetP K 𝔞 p)) (hR : snP K 𝔞 p (normSetP K 𝔞 p)ᶜ = 0) :
    snP K 𝔞 p = snRaw K 𝔞 p := by
  have hpos := haar_range_pos hO hR
  have hprob : IsProbabilityMeasure (snRaw K 𝔞 p) := by
    refine ⟨?_⟩
    unfold snRaw
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]
  rw [snP_def, toProb, if_pos hprob]

theorem snP_apply_of_subset (hO : IsOpen (normSetP K 𝔞 p))
    (hR : snP K 𝔞 p (normSetP K 𝔞 p)ᶜ = 0) {A : Set (NHatP K 𝔞 p)} (hA : MeasurableSet A)
    (hAR : A ⊆ Set.range (normHatP K 𝔞 p)) :
    snP K 𝔞 p A = (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ * haarNP K 𝔞 p A := by
  rw [snP_eq hO hR, snRaw, smul_apply, Measure.restrict_apply hA,
    Set.inter_eq_left.2 hAR, smul_eq_mul]

theorem snP_range_compl (hR : snP K 𝔞 p (normSetP K 𝔞 p)ᶜ = 0) :
    snP K 𝔞 p (Set.range (normHatP K 𝔞 p))ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.2 (show normSetP K 𝔞 p ⊆ Set.range (normHatP K 𝔞 p) from fun δ h => h.1)) hR

theorem haar_frontier_range (hO : IsOpen (normSetP K 𝔞 p))
    (hR : snP K 𝔞 p (normSetP K 𝔞 p)ᶜ = 0) :
    haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p) \ interior (Set.range (normHatP K 𝔞 p))) = 0 := by
  have hsub : normSetP K 𝔞 p ⊆ Set.range (normHatP K 𝔞 p) := fun δ h => h.1
  have hint : normSetP K 𝔞 p ⊆ interior (Set.range (normHatP K 𝔞 p)) :=
    interior_maximal hsub hO
  have hmeas : MeasurableSet (Set.range (normHatP K 𝔞 p) \ normSetP K 𝔞 p) :=
    (measurableSet_range K 𝔞 p).diff hO.measurableSet
  have h1 : snP K 𝔞 p (Set.range (normHatP K 𝔞 p) \ normSetP K 𝔞 p) = 0 :=
    measure_mono_null (fun δ h => h.2) hR
  rw [snP_apply_of_subset hO hR hmeas Set.sdiff_subset] at h1
  have h2 : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p) \ normSetP K 𝔞 p) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    · exact h
  exact measure_mono_null (Set.sdiff_subset_sdiff_right hint) h2

end Local

end

end Adl
end PartIV
end ArithmeticRigidity
