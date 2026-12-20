/-
# Part IV, Section `nc:sec:EQ`: geometry of cells

`cellScale : CellScale K` (for a positive vector `c`, `c𝒟` is a cell and
`Leb(c𝒟) = ∏_ρ c_ρ^{n_ρ} Leb(𝒟)`) and `cellApprox : CellApprox K` (the cells `𝒟⁻ ⊆ u𝒟 ⊆ 𝒟⁺` of
Step 3 of the proof of Theorem `nc:thm:EQ`, with `Leb(𝒟⁺) ≤ Leb(𝒟⁻) + ε`). The cells `𝒟^±` are
those of the paper with `e^{±ϱ'}` replaced by `1 ± η`; the outer interval is closed and the
inner one open, so that no case distinction on the end points is needed.
-/
import ArithmeticRigidity.PartIV.EQMain

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQ
open PartIII PartII.Fibres
noncomputable section
attribute [local instance] numberField_K numberField_F
variable (K : CField)

/-- The volume of a product set in `F_ℝ`. -/
theorem volume_box (A : {ρ : InfinitePlace K.F // IsReal ρ} → Set ℝ)
    (B : {ρ : InfinitePlace K.F // IsComplex ρ} → Set ℂ) :
    volume {t : mixedSpace K.F | (∀ ρ, t.1 ρ ∈ A ρ) ∧ ∀ ρ, t.2 ρ ∈ B ρ}
      = (∏ ρ, volume (A ρ)) * ∏ ρ, volume (B ρ) := by
  have : {t : mixedSpace K.F | (∀ ρ, t.1 ρ ∈ A ρ) ∧ ∀ ρ, t.2 ρ ∈ B ρ}
      = (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
    ext t; simp [Set.mem_pi]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]

theorem volume_preimage_div_real {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    volume ((fun t : ℝ => t / c) ⁻¹' s) = ENNReal.ofReal c * volume s := by
  have : (fun t : ℝ => t / c) = (· * c⁻¹) := by funext t; exact div_eq_mul_inv t c
  rw [this, Real.volume_preimage_mul_right (inv_ne_zero hc.ne'), inv_inv, abs_of_pos hc]

theorem volume_preimage_div_complex {c : ℝ} (hc : 0 < c) (s : Set ℂ) :
    volume ((fun v : ℂ => v / (c : ℂ)) ⁻¹' s) = ENNReal.ofReal (c ^ 2) * volume s := by
  have : (fun v : ℂ => v / (c : ℂ)) = ((c⁻¹ : ℝ) • ·) := by
    funext v; rw [Complex.real_smul, div_eq_inv_mul]; push_cast; rfl
  rw [this, Measure.addHaar_preimage_smul volume (inv_ne_zero hc.ne'), Complex.finrank_real_complex,
    inv_pow, inv_inv, abs_of_pos (by positivity)]

theorem ofReal_prod_mult (c : InfinitePlace K.F → ℝ) (hc : ∀ ρ, 0 < c ρ) :
    ENNReal.ofReal (∏ ρ, c ρ ^ ρ.mult) =
      (∏ ρ : {ρ : InfinitePlace K.F // IsReal ρ}, ENNReal.ofReal (c ρ.1)) *
        ∏ ρ : {ρ : InfinitePlace K.F // IsComplex ρ}, ENNReal.ofReal (c ρ.1 ^ 2) := by
  rw [ENNReal.ofReal_prod_of_nonneg (fun ρ _ => pow_nonneg (hc ρ).le _),
    prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ρ _ => ?_
    rw [mult, ite_eq_left ρ.2, pow_one]
  · refine Finset.prod_congr rfl fun ρ _ => ?_
    rw [mult, ite_eq_right (not_isReal_iff_isComplex.2 ρ.2)]

/-- **Section `nc:sec:EQ`, "Cells"**: `c𝒟` is a cell, and `Leb(c𝒟) = ∏ c_ρ^{n_ρ} Leb(𝒟)`. -/
theorem cellScale : CellScale K := by
  rintro 𝒟 ⟨I, P, hI, hP, rfl⟩ c hc
  have hset : mulSet K c {t : mixedSpace K.F | (∀ ρ, t.1 ρ ∈ I ρ) ∧ ∀ ρ, t.2 ρ ∈ P ρ}
      = {t : mixedSpace K.F | (∀ ρ, t.1 ρ ∈ (fun t : ℝ => t / c ρ.1) ⁻¹' I ρ) ∧
          ∀ ρ, t.2 ρ ∈ (fun v : ℂ => v / (c ρ.1 : ℂ)) ⁻¹' P ρ} := rfl
  refine ⟨⟨fun ρ => (fun t : ℝ => t / c ρ.1) ⁻¹' I ρ,
    fun ρ => (fun v : ℂ => v / (c ρ.1 : ℂ)) ⁻¹' P ρ, fun ρ => ⟨?_, ?_, ?_⟩, fun ρ => ?_, hset⟩, ?_⟩
  · exact ⟨fun a ha b hb t ht => (hI ρ).1.out ha hb
      ⟨div_le_div_of_nonneg_right ht.1 (hc _).le, div_le_div_of_nonneg_right ht.2 (hc _).le⟩⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hI ρ).2.1
    refine isBounded_iff_forall_norm_le.2 ⟨C * c ρ.1, fun t ht => ?_⟩
    have := hC _ ht
    rw [norm_div, Real.norm_of_nonneg (hc ρ.1).le, div_le_iff₀ (hc _)] at this
    exact this
  · rcases (hI ρ).2.2 with h | ⟨hL, h⟩
    · left
      intro t ht
      exact (div_pos_iff_of_pos_right (hc ρ.1)).1 (h ht)
    · right
      refine ⟨hL, fun t ht => ?_⟩
      have h1 : t / c ρ.1 < 0 := h ht
      by_contra h2
      exact absurd h1 (not_lt.2 (div_nonneg (not_lt.1 h2) (hc _).le))
  · obtain ⟨r₁, r₂, α₁, α₂, h0, h12, hα, hα2, hPρ⟩ := hP ρ
    have hcρ := hc ρ.1
    refine ⟨r₁ * c ρ.1, r₂ * c ρ.1, α₁, α₂, mul_nonneg h0 hcρ.le,
      mul_lt_mul_of_pos_right h12 hcρ, hα, hα2, ?_⟩
    ext v
    have hn : ‖v / (c ρ.1 : ℂ)‖ = ‖v‖ / c ρ.1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcρ.le]
    have hcC : (c ρ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcρ.ne'
    show v / (c ρ.1 : ℂ) ∈ P ρ ↔ _
    rw [hPρ]
    simp only [Set.mem_ofPred_eq, hn]
    rw [lt_div_iff₀ hcρ, div_le_iff₀ hcρ]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun θ =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [div_eq_iff hcC]
    push_cast
    constructor
    · intro h; exact h.trans (by field_simp)
    · intro h; exact h.trans (by field_simp)
  · rw [hset, volume_box, volume_box, ofReal_prod_mult K c hc]
    simp only [volume_preimage_div_real (hc _), volume_preimage_div_complex (hc _),
      Finset.prod_mul_distrib]
    ring

/-! ## The cells `𝒟^±` of Step 3 -/

theorem prod_squeeze {ι : Type*} [Fintype ι] (x : ι → ℝ) (xm xp : ℕ → ι → ℝ) (κ : ι → ℝ)
    (h1 : ∀ n i, xm n i ≤ x i) (h2 : ∀ n i, x i ≤ xp n i)
    (h3 : ∀ n i, xp n i ≤ xm n i + κ i * (1 / ((n : ℝ) + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∏ i, xp n i ≤ ∏ i, xm n i + ε := by
  have hκ : ∀ i, Tendsto (fun n : ℕ => κ i * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := fun i => by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (κ i)
  have hp : ∀ i, Tendsto (fun n => xp n i) atTop (𝓝 (x i)) := fun i => by
    have hu : Tendsto (fun n : ℕ => x i + κ i * (1 / ((n : ℝ) + 1))) atTop (𝓝 (x i)) := by
      have := (tendsto_const_nhds (x := x i)).add (hκ i)
      rwa [add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => h2 n i) (fun n => ?_)
    have a := h1 n i
    have b := h3 n i
    show xp n i ≤ x i + κ i * (1 / ((n : ℝ) + 1))
    linarith
  have hm : ∀ i, Tendsto (fun n => xm n i) atTop (𝓝 (x i)) := fun i => by
    have hl : Tendsto (fun n : ℕ => x i - κ i * (1 / ((n : ℝ) + 1))) atTop (𝓝 (x i)) := by
      have := (tendsto_const_nhds (x := x i)).sub (hκ i)
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => ?_) (fun n => h1 n i)
    have a := h2 n i
    have b := h3 n i
    show x i - κ i * (1 / ((n : ℝ) + 1)) ≤ xm n i
    linarith
  have hd : Tendsto (fun n => ∏ i, xp n i - ∏ i, xm n i) atTop (𝓝 0) := by
    simpa using (tendsto_finsetProd Finset.univ fun i _ => hp i).sub
      (tendsto_finsetProd Finset.univ fun i _ => hm i)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hd).2 ε hε).exists
  exact ⟨n, by linarith⟩

theorem mul_le_max {u η : ℝ} (hu : |u - 1| ≤ η) (a : ℝ) :
    min ((1 - η) * a) ((1 + η) * a) ≤ u * a ∧ u * a ≤ max ((1 - η) * a) ((1 + η) * a) := by
  rw [abs_le] at hu
  rcases le_total 0 a with h | h
  · exact ⟨(min_le_left _ _).trans (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith), le_max_of_le_left (by nlinarith)⟩

theorem max_min_bounds {η : ℝ} (hη : 0 ≤ η) (a : ℝ) :
    max ((1 - η) * a) ((1 + η) * a) = a + η * |a| ∧
      min ((1 - η) * a) ((1 + η) * a) = a - η * |a| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_right (by nlinarith), min_eq_left (by nlinarith)]
    constructor <;> ring
  · rw [abs_of_nonpos h, max_eq_left (by nlinarith), min_eq_right (by nlinarith)]
    constructor <;> ring

theorem Ioo_sInf_sSup_subset {I : Set ℝ} (hI : I.OrdConnected) (hb : Bornology.IsBounded I) :
    Set.Ioo (sInf I) (sSup I) ⊆ I := by
  intro t ht
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp at ht
  · obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hne ht.1
    obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht.2
    exact hI.out hx hy ⟨hxt.le, hty.le⟩

/-- The outer and inner intervals. -/
def Iout (I : Set ℝ) (η : ℝ) : Set ℝ :=
  Set.Icc (min ((1 - η) * sInf I) ((1 + η) * sInf I)) (max ((1 - η) * sSup I) ((1 + η) * sSup I))
    ∩ (if I ⊆ Set.Ioi 0 then Set.Ioi 0 else Set.Iio 0)

def Iin (I : Set ℝ) (η : ℝ) : Set ℝ :=
  Set.Ioo (max ((1 - η) * sInf I) ((1 + η) * sInf I)) (min ((1 - η) * sSup I) ((1 + η) * sSup I))

theorem volume_Iout_le (I : Set ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (volume (Iout I η)).toReal ≤ (volume (Iin I η)).toReal
      + 2 * (|sInf I| + |sSup I|) * η := by
  have h1 : (volume (Iout I η)).toReal ≤ (volume (Set.Icc
      (min ((1 - η) * sInf I) ((1 + η) * sInf I))
      (max ((1 - η) * sSup I) ((1 + η) * sSup I)))).toReal :=
    ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)
  rw [Real.volume_Icc, ENNReal.toReal_ofReal'] at h1
  rw [Iin, Real.volume_Ioo, ENNReal.toReal_ofReal']
  obtain ⟨e1, e2⟩ := max_min_bounds hη (sInf I)
  obtain ⟨e3, e4⟩ := max_min_bounds hη (sSup I)
  rw [e2, e3] at h1
  rw [e1, e4]
  have hm : 0 ≤ (|sInf I| + |sSup I|) * η := by positivity
  refine h1.trans (max_le ?_ ?_)
  · have := le_max_left (sSup I - η * |sSup I| - (sInf I + η * |sInf I|)) 0
    nlinarith
  · have := le_max_right (sSup I - η * |sSup I| - (sInf I + η * |sInf I|)) 0
    nlinarith

/-- The angular condition of a polar rectangle. -/
def Ang (α₁ α₂ : ℝ) (v : ℂ) : Prop :=
  ∃ θ : ℝ, α₁ < θ ∧ θ ≤ α₂ ∧ v = ‖v‖ * Complex.exp (θ * Complex.I)

theorem ang_div {α₁ α₂ : ℝ} {v : ℂ} {u : ℝ} (hu : 0 < u) :
    Ang α₁ α₂ (v / (u : ℂ)) ↔ Ang α₁ α₂ v := by
  have hn : ‖v / (u : ℂ)‖ = ‖v‖ / u := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le]
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  unfold Ang
  refine exists_congr fun θ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [hn, div_eq_iff huC]
  push_cast
  constructor
  · intro h; exact h.trans (by field_simp)
  · intro h; exact h.trans (by field_simp)

def Pout (r₁ r₂ α₁ α₂ η : ℝ) : Set ℂ :=
  {v | (1 - η) * r₁ < ‖v‖ ∧ ‖v‖ ≤ (1 + η) * r₂ ∧ Ang α₁ α₂ v}

def Pin (r₁ r₂ α₁ α₂ η : ℝ) : Set ℂ :=
  {v | (1 + η) * r₁ < ‖v‖ ∧ ‖v‖ ≤ (1 - η) * r₂ ∧ Ang α₁ α₂ v}

theorem volume_annulus {s S : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S) :
    volume (Metric.closedBall (0 : ℂ) S \ Metric.closedBall 0 s)
      = ENNReal.ofReal (Real.pi * (S ^ 2 - s ^ 2)) := by
  have hpi := Real.pi_pos
  have e : ∀ r : ℝ, 0 ≤ r → volume (Metric.closedBall (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro r hr
    rw [Complex.volume_closedBall, ENNReal.ofReal_mul hpi.le, ENNReal.ofReal_pow hr, mul_comm]
    congr 1
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [measure_sdiff (Metric.closedBall_subset_closedBall hsS)
    measurableSet_closedBall.nullMeasurableSet (by rw [e s hs]; exact ENNReal.ofReal_ne_top),
    e s hs, e S (hs.trans hsS), ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

theorem volume_Pout_le {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (α₁ α₂ : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1) :
    (volume (Pout r₁ r₂ α₁ α₂ η)).toReal ≤ (volume (Pin r₁ r₂ α₁ α₂ η)).toReal
      + 4 * Real.pi * (r₁ ^ 2 + r₂ ^ 2) * η := by
  have hsub : Pout r₁ r₂ α₁ α₂ η ⊆ Pin r₁ r₂ α₁ α₂ η ∪
      (Metric.closedBall (0 : ℂ) ((1 + η) * r₁) \ Metric.closedBall 0 ((1 - η) * r₁)) ∪
      (Metric.closedBall (0 : ℂ) ((1 + η) * r₂) \ Metric.closedBall 0 ((1 - η) * r₂)) := by
    rintro v ⟨h1, h2, h3⟩
    by_cases ha : ‖v‖ ≤ (1 + η) * r₁
    · left; right
      exact ⟨by simpa using ha, by simpa using h1⟩
    · by_cases hb : ‖v‖ ≤ (1 - η) * r₂
      · left; left
        exact ⟨not_le.1 ha, hb, h3⟩
      · right
        exact ⟨by simpa using h2, by simpa using hb⟩
  have hr2 : 0 ≤ r₂ := h0.trans h12
  have hfin : volume (Pin r₁ r₂ α₁ α₂ η) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Metric.closedBall (0 : ℂ) ((1 - η) * r₂))) ?_
      (measure_mono fun v hv => by simpa using hv.2.1)
    rw [Complex.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hle : volume (Pout r₁ r₂ α₁ α₂ η) ≤ volume (Pin r₁ r₂ α₁ α₂ η) +
      volume (Metric.closedBall (0 : ℂ) ((1 + η) * r₁) \ Metric.closedBall 0 ((1 - η) * r₁)) +
      volume (Metric.closedBall (0 : ℂ) ((1 + η) * r₂) \ Metric.closedBall 0 ((1 - η) * r₂)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  rw [volume_annulus (mul_nonneg (by linarith) h0) (by nlinarith),
    volume_annulus (mul_nonneg (by linarith) hr2) (by nlinarith)] at hle
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩)
    ENNReal.ofReal_ne_top, ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by have := Real.pi_pos; nlinarith [mul_nonneg hη (sq_nonneg r₁)]),
    ENNReal.toReal_ofReal (by have := Real.pi_pos; nlinarith [mul_nonneg hη (sq_nonneg r₂)])] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem Iin_div_mem {I : Set ℝ} (hI : I.OrdConnected) (hb : Bornology.IsBounded I) {η u : ℝ}
    (hu : |u - 1| ≤ η) (hu0 : 0 < u) {t : ℝ} (ht : t ∈ Iin I η) : t / u ∈ I := by
  refine Ioo_sInf_sSup_subset hI hb ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hu0, mul_comm]
    exact lt_of_le_of_lt (mul_le_max hu _).2 ht.1
  · rw [div_lt_iff₀ hu0, mul_comm]
    exact lt_of_lt_of_le ht.2 (mul_le_max hu _).1

theorem mem_Iout_of_div {I : Set ℝ} (hb : Bornology.IsBounded I)
    (hsign : I ⊆ Set.Ioi 0 ∨ I ⊆ Set.Iio 0) {η u : ℝ} (hu : |u - 1| ≤ η) (hu0 : 0 < u) {t : ℝ}
    (ht : t / u ∈ I) : t ∈ Iout I η := by
  have e : t = u * (t / u) := by field_simp
  have h1 : sInf I ≤ t / u := csInf_le hb.bddBelow ht
  have h2 : t / u ≤ sSup I := le_csSup hb.bddAbove ht
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e]
    exact (mul_le_max hu _).1.trans (mul_le_mul_of_nonneg_left h1 hu0.le)
  · rw [e]
    exact (mul_le_mul_of_nonneg_left h2 hu0.le).trans (mul_le_max hu _).2
  · by_cases h : I ⊆ Set.Ioi 0
    · rw [ite_eq_left h, e]
      exact mul_pos hu0 (h ht)
    · rw [ite_eq_right h, e]
      exact mul_neg_of_pos_of_neg hu0 ((hsign.resolve_left h) ht)

theorem Pin_div_mem {r₁ r₂ α₁ α₂ η u : ℝ} (h0 : 0 ≤ r₁) (hr2 : 0 ≤ r₂) (hu : |u - 1| ≤ η)
    (hu0 : 0 < u) {v : ℂ} (hv : v ∈ Pin r₁ r₂ α₁ α₂ η) :
    r₁ < ‖v / (u : ℂ)‖ ∧ ‖v / (u : ℂ)‖ ≤ r₂ ∧ Ang α₁ α₂ (v / (u : ℂ)) := by
  have hn : ‖v / (u : ℂ)‖ = ‖v‖ / u := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  rw [abs_le] at hu
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨?_, ?_, (ang_div hu0).2 h3⟩
  · rw [hn, lt_div_iff₀ hu0]; nlinarith
  · rw [hn, div_le_iff₀ hu0]; nlinarith

theorem mem_Pout_of_div {r₁ r₂ α₁ α₂ η u : ℝ} (h0 : 0 ≤ r₁) (hr2 : 0 ≤ r₂) (hu : |u - 1| ≤ η)
    (hu0 : 0 < u) {v : ℂ}
    (hv : r₁ < ‖v / (u : ℂ)‖ ∧ ‖v / (u : ℂ)‖ ≤ r₂ ∧ Ang α₁ α₂ (v / (u : ℂ))) :
    v ∈ Pout r₁ r₂ α₁ α₂ η := by
  have hn : ‖v / (u : ℂ)‖ = ‖v‖ / u := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  rw [abs_le] at hu
  obtain ⟨h1, h2, h3⟩ := hv
  rw [hn, lt_div_iff₀ hu0] at h1
  rw [hn, div_le_iff₀ hu0] at h2
  exact ⟨by nlinarith, by nlinarith, (ang_div hu0).1 h3⟩

theorem exists_pos_le {ι : Type*} [Finite ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ g i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min g
    exact ⟨g i₀, hg i₀, hi₀⟩

/-- **Step 3 of the proof of Theorem `nc:thm:EQ`, the cells `𝒟^±`**: the statement
`CellApprox`. -/
theorem cellApprox : CellApprox K := by
  rintro 𝒟 ⟨I, P, hI, hP, rfl⟩ ε hε
  choose r₁ r₂ α₁ α₂ h0 h12 hα hα2 hPρ using hP
  have hr2 : ∀ ρ, 0 < r₂ ρ := fun ρ => lt_of_le_of_lt (h0 ρ) (h12 ρ)
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le (fun ρ => (r₂ ρ - r₁ ρ) / (2 * (r₁ ρ + r₂ ρ)))
    (fun ρ => div_pos (by linarith [h12 ρ]) (by linarith [h0 ρ, hr2 ρ]))
  set η₀ : ℝ := min (1 / 2) δ with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by norm_num) hδ
  have hη₀half : η₀ ≤ 1 / 2 := min_le_left _ _
  have hgap : ∀ η : ℝ, 0 ≤ η → η ≤ η₀ → ∀ ρ, (1 + η) * r₁ ρ < (1 - η) * r₂ ρ := by
    intro η hη hηle ρ
    have h1 : η ≤ (r₂ ρ - r₁ ρ) / (2 * (r₁ ρ + r₂ ρ)) :=
      hηle.trans ((min_le_right _ _).trans (hδle ρ))
    rw [le_div_iff₀ (by linarith [h0 ρ, hr2 ρ])] at h1
    nlinarith [h12 ρ, h0 ρ]
  set ηn : ℕ → ℝ := fun n => η₀ * (1 / ((n : ℝ) + 1)) with hηn
  have hηnpos : ∀ n, 0 < ηn n := fun n => by positivity
  have hηnle : ∀ n, ηn n ≤ η₀ := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc ηn n ≤ η₀ * 1 := mul_le_mul_of_nonneg_left this hη₀pos.le
      _ = η₀ := mul_one _
  have hsign : ∀ ρ, I ρ ⊆ Set.Ioi 0 ∨ I ρ ⊆ Set.Iio 0 := fun ρ =>
    (hI ρ).2.2.imp id fun h => h.2
  have hone : ∀ η : ℝ, 0 ≤ η → |(1 : ℝ) - 1| ≤ η := fun η hη => by simpa using hη
  -- inclusions at `u = 1`
  have hIin : ∀ ρ (η : ℝ), 0 ≤ η → Iin (I ρ) η ⊆ I ρ := fun ρ η hη t ht => by
    have := Iin_div_mem (hI ρ).1 (hI ρ).2.1 (hone η hη) one_pos ht
    rwa [div_one] at this
  have hIout : ∀ ρ (η : ℝ), 0 ≤ η → I ρ ⊆ Iout (I ρ) η := fun ρ η hη t ht =>
    mem_Iout_of_div (hI ρ).2.1 (hsign ρ) (hone η hη) one_pos (by rwa [div_one])
  have hPin : ∀ ρ (η : ℝ), 0 ≤ η → Pin (r₁ ρ) (r₂ ρ) (α₁ ρ) (α₂ ρ) η ⊆ P ρ := fun ρ η hη v hv => by
    have := Pin_div_mem (h0 ρ) (hr2 ρ).le (hone η hη) one_pos hv
    rw [Complex.ofReal_one, div_one] at this
    rw [hPρ]; exact this
  have hPout : ∀ ρ (η : ℝ), 0 ≤ η → P ρ ⊆ Pout (r₁ ρ) (r₂ ρ) (α₁ ρ) (α₂ ρ) η := fun ρ η hη v hv => by
    rw [hPρ] at hv
    refine mem_Pout_of_div (h0 ρ) (hr2 ρ).le (hone η hη) one_pos ?_
    rw [Complex.ofReal_one, div_one]; exact hv
  have hIoutfin : ∀ ρ (η : ℝ), volume (Iout (I ρ) η) ≠ ⊤ := fun ρ η =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)
  have hPoutfin : ∀ ρ (η : ℝ), volume (Pout (r₁ ρ) (r₂ ρ) (α₁ ρ) (α₂ ρ) η) ≠ ⊤ := fun ρ η => by
    refine ne_top_of_le_ne_top (b := volume (Metric.closedBall (0 : ℂ) ((1 + η) * r₂ ρ))) ?_
      (measure_mono fun v hv => by simpa using hv.2.1)
    rw [Complex.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  obtain ⟨n, hn⟩ := prod_squeeze
    (ι := {ρ : InfinitePlace K.F // IsReal ρ} ⊕ {ρ : InfinitePlace K.F // IsComplex ρ})
    (Sum.elim (fun ρ => (volume (I ρ)).toReal) (fun ρ => (volume (P ρ)).toReal))
    (fun n => Sum.elim (fun ρ => (volume (Iin (I ρ) (ηn n))).toReal)
      (fun ρ => (volume (Pin (r₁ ρ) (r₂ ρ) (α₁ ρ) (α₂ ρ) (ηn n))).toReal))
    (fun n => Sum.elim (fun ρ => (volume (Iout (I ρ) (ηn n))).toReal)
      (fun ρ => (volume (Pout (r₁ ρ) (r₂ ρ) (α₁ ρ) (α₂ ρ) (ηn n))).toReal))
    (Sum.elim (fun ρ => 2 * (|sInf (I ρ)| + |sSup (I ρ)|) * η₀)
      (fun ρ => 4 * Real.pi * (r₁ ρ ^ 2 + r₂ ρ ^ 2) * η₀))
    (by
      rintro n (ρ | ρ)
      · exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hIoutfin ρ 0)
          (measure_mono (hIout ρ 0 le_rfl))) (measure_mono (hIin ρ _ (hηnpos n).le))
      · exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hPoutfin ρ 0)
          (measure_mono (hPout ρ 0 le_rfl))) (measure_mono (hPin ρ _ (hηnpos n).le)))
    (by
      rintro n (ρ | ρ)
      · exact ENNReal.toReal_mono (hIoutfin ρ _) (measure_mono (hIout ρ _ (hηnpos n).le))
      · exact ENNReal.toReal_mono (hPoutfin ρ _) (measure_mono (hPout ρ _ (hηnpos n).le)))
    (by
      rintro n (ρ | ρ)
      · refine (volume_Iout_le (I ρ) (hηnpos n).le).trans (le_of_eq ?_)
        simp only [Sum.elim_inl, hηn]; ring
      · refine (volume_Pout_le (h0 ρ) (h12 ρ).le (α₁ ρ) (α₂ ρ) (hηnpos n).le
          ((hηnle n).trans (by linarith))).trans (le_of_eq ?_)
        simp only [Sum.elim_inr, hηn]; ring) hε
  set η : ℝ := ηn n with hη
  have hηpos : 0 < η := hηnpos n
  have hηle : η ≤ η₀ := hηnle n
  have hupos : ∀ u : ℝ, |u - 1| ≤ η → 0 < u := fun u hu => by
    rw [abs_le] at hu; linarith
  refine ⟨η, {t | (∀ ρ, t.1 ρ ∈ Iin (I ρ) η) ∧ ∀ ρ, t.2 ρ ∈ Pin (r₁ ρ) (r₂ ρ) (α₁ ρ) (α₂ ρ) η},
    {t | (∀ ρ, t.1 ρ ∈ Iout (I ρ) η) ∧ ∀ ρ, t.2 ρ ∈ Pout (r₁ ρ) (r₂ ρ) (α₁ ρ) (α₂ ρ) η},
    hηpos, ?_, ?_, ?_, ?_⟩
  · -- the inner cell
    refine ⟨_, _, fun ρ => ⟨Set.ordConnected_Ioo, Metric.isBounded_Ioo _ _, ?_⟩, fun ρ => ?_, rfl⟩
    · obtain ⟨e1, -⟩ := max_min_bounds hηpos.le (sInf (I ρ))
      obtain ⟨-, e4⟩ := max_min_bounds hηpos.le (sSup (I ρ))
      rcases (hI ρ).2.2 with h | ⟨hL, h⟩
      · left
        intro t ht
        have h1 : 0 ≤ sInf (I ρ) := Real.sInf_nonneg fun x hx => (h hx).le
        have h2 := ht.1
        rw [e1] at h2
        exact lt_of_le_of_lt (by positivity) h2
      · right
        refine ⟨hL, fun t ht => ?_⟩
        have h1 : sSup (I ρ) ≤ 0 := Real.sSup_nonpos fun x hx => (h hx).le
        have h2 := ht.2
        rw [e4] at h2
        have h3 : 0 ≤ η * |sSup (I ρ)| := by positivity
        have h4 : sSup (I ρ) - η * |sSup (I ρ)| ≤ 0 := by linarith
        exact lt_of_lt_of_le h2 h4
    · exact ⟨(1 + η) * r₁ ρ, (1 - η) * r₂ ρ, α₁ ρ, α₂ ρ, mul_nonneg (by linarith) (h0 ρ),
        hgap η hηpos.le hηle ρ, hα ρ, hα2 ρ, rfl⟩
  · -- the outer cell
    refine ⟨_, _, fun ρ => ⟨?_, (Metric.isBounded_Icc _ _).subset Set.inter_subset_left, ?_⟩,
      fun ρ => ?_, rfl⟩
    · refine Set.OrdConnected.inter Set.ordConnected_Icc ?_
      split_ifs
      · exact Set.ordConnected_Ioi
      · exact Set.ordConnected_Iio
    · by_cases h : I ρ ⊆ Set.Ioi 0
      · left
        intro t ht
        have := ht.2
        rwa [ite_eq_left h] at this
      · right
        refine ⟨((hI ρ).2.2.resolve_left h).1, fun t ht => ?_⟩
        have := ht.2
        rwa [ite_eq_right h] at this
    · exact ⟨(1 - η) * r₁ ρ, (1 + η) * r₂ ρ, α₁ ρ, α₂ ρ, mul_nonneg (by linarith) (h0 ρ),
        by nlinarith [h12 ρ, h0 ρ, hr2 ρ], hα ρ, hα2 ρ, rfl⟩
  · -- the sandwich
    intro u hu
    constructor
    · rintro t ⟨ht1, ht2⟩
      refine ⟨fun ρ => Iin_div_mem (hI ρ).1 (hI ρ).2.1 (hu ρ.1) (hupos _ (hu ρ.1)) (ht1 ρ),
        fun ρ => ?_⟩
      show t.2 ρ / (u ρ.1 : ℂ) ∈ P ρ
      rw [hPρ]
      exact Pin_div_mem (h0 ρ) (hr2 ρ).le (hu ρ.1) (hupos _ (hu ρ.1)) (ht2 ρ)
    · rintro t ⟨ht1, ht2⟩
      refine ⟨fun ρ => mem_Iout_of_div (hI ρ).2.1 (hsign ρ) (hu ρ.1) (hupos _ (hu ρ.1)) (ht1 ρ),
        fun ρ => mem_Pout_of_div (h0 ρ) (hr2 ρ).le (hu ρ.1) (hupos _ (hu ρ.1)) ?_⟩
      have := ht2 ρ
      rw [hPρ] at this
      exact this
  · rw [volume_box, volume_box, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type] at hn
    exact hn

end
end EQ
end PartIV
end ArithmeticRigidity
