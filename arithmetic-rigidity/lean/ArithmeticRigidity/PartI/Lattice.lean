/-
Part I: lattice discs of `ℤ[ω]` and `ℤ[i]`, used in the proofs of Lemma `qr:lem:exactk`,
Theorem `qr:thm:goelmain` (sharpness), Corollary `qr:cor:sharpconstant` and
Corollary `qr:cor:exactk` (sharpness).

Proved here (no input): every point of the plane is within `2` of a lattice point; a set that
contains all lattice points of the disc of radius `ρ ≥ 2` has at least `π (ρ - 2)² / Im τ` points
(the paper uses `N(ρ) = (2π/√3) ρ² + O(ρ)`, resp. `π ρ² + O(ρ)`; only this lower bound is needed).

Inputs defined here: `BernaysTheorem` (the theorem of Bernays quoted before
Proposition `qr:prop:applies`); Landau's theorem is `PartII.Classical.LandauTheorem`.
-/
import ArithmeticRigidity.PartII.Classical
import ArithmeticRigidity.Constants

namespace ArithmeticRigidity

namespace PartI

open Complex PartII MeasureTheory Filter

/-- The lattice `ℤ + ℤ τ`. -/
def lat (τ : ℂ) : Set ℂ := {z | ∃ a b : ℤ, z = a + b * τ}

theorem lat_ω : lat ω = triLattice := rfl

theorem lat_I : lat I = gaussLattice := rfl

/-- **Bernays's theorem** (paper, Section `qr:sub:problem`, after `qr:eq:twoconstants`, and
Section `qr:sub:EF`; P. Bernays 1912, in the form of Moree and Osburn, (2.3) and Theorem 4): the
number `B(x)` of integers `1 ≤ m ≤ x` of the form `a² + ab + b²` is `(C₃ + o(1)) x / √(log x)`,
where `c_△ = (2√3/π) C₃`, that is `C₃ = (π / (2√3)) c_△`. The Loeschian numbers are the norms of
`ℤ[ω]` (`PartII.mem_normSet_tri`). Hypothesis, not proved here. -/
def BernaysTheorem : Prop :=
  Tendsto (fun X : ℝ => (normCount triLattice X : ℝ) * Real.sqrt (Real.log X) / X) atTop
    (nhds (Real.pi / (2 * Real.sqrt 3) * cTri))

/-- The upper bound contained in an asymptotic `𝒩(X) ∼ C X / √(log X)`. -/
theorem normCount_le_of_tendsto {L : Set ℂ} {C : ℝ}
    (h : Tendsto (fun X : ℝ => (normCount L X : ℝ) * Real.sqrt (Real.log X) / X) atTop (nhds C))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (normCount L X : ℝ) * Real.sqrt (Real.log X) ≤ (C + ε) * X := by
  have h1 := h.eventually (eventually_lt_nhds (show C < C + ε by linarith))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp h1
  refine ⟨max X₁ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun X hX => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) ((le_max_right X₁ 2).trans hX)
  have := hX₁ X ((le_max_left _ _).trans hX)
  rw [div_lt_iff₀ hX0] at this
  exact this.le

/-- Every point of the plane differs from a point of `ℤ + ℤ τ` by a point of the rectangle
`[0, 1] × [0, Im τ]`. -/
theorem exists_lat_rect {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    ∃ z ∈ lat τ, 0 ≤ (w - z).re ∧ (w - z).re ≤ 1 ∧ 0 ≤ (w - z).im ∧ (w - z).im ≤ τ.im := by
  set n : ℤ := ⌊w.im / τ.im⌋ with hn
  set m : ℤ := ⌊w.re - n * τ.re⌋ with hm
  refine ⟨m + n * τ, ⟨m, n, rfl⟩, ?_⟩
  have h1 : (n : ℝ) ≤ w.im / τ.im := Int.floor_le _
  have h2 : w.im / τ.im < n + 1 := Int.lt_floor_add_one _
  have h3 : (m : ℝ) ≤ w.re - n * τ.re := Int.floor_le _
  have h4 : w.re - n * τ.re < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hτ] at h1
  rw [div_lt_iff₀ hτ] at h2
  simp only [sub_re, add_re, mul_re, intCast_re, intCast_im, sub_im, add_im, mul_im, zero_mul,
    sub_zero, add_zero, zero_add]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every point of the plane is within `2` of a point of `ℤ + ℤ τ`, if `0 < Im τ ≤ 1`. -/
theorem exists_lat_near {τ : ℂ} (hτ : 0 < τ.im) (hτ1 : τ.im ≤ 1) (w : ℂ) :
    ∃ z ∈ lat τ, ‖w - z‖ ≤ 2 := by
  obtain ⟨z, hz, h1, h2, h3, h4⟩ := exists_lat_rect hτ w
  refine ⟨z, hz, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [abs_of_nonneg h1, abs_of_nonneg h3]
  linarith

/-- The volume of a rectangle of the plane. -/
theorem volume_rect (a b c d : ℝ) :
    volume {w : ℂ | w.re ∈ Set.Icc a b ∧ w.im ∈ Set.Icc c d}
      = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have h : {w : ℂ | w.re ∈ Set.Icc a b ∧ w.im ∈ Set.Icc c d}
      = measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) := by
    ext w; simp [measurableEquivRealProd_apply]; tauto
  rw [h, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

/-- A finite set that contains the lattice points of the disc of radius `ρ ≥ 2` has at least
`π (ρ - 2)² / Im τ` points (compare areas). -/
theorem card_ge_of_disc_subset {τ : ℂ} (hτ : 0 < τ.im) (hτ1 : τ.im ≤ 1) {ρ : ℝ} (hρ : 2 ≤ ρ)
    (S : Finset ℂ) (hS : latticeDisc (lat τ) ρ ⊆ S) :
    Real.pi * (ρ - 2) ^ 2 ≤ S.card * τ.im := by
  have hcover : Metric.closedBall (0 : ℂ) (ρ - 2) ⊆
      ⋃ z ∈ S, {w : ℂ | w.re ∈ Set.Icc z.re (z.re + 1) ∧ w.im ∈ Set.Icc z.im (z.im + τ.im)} := by
    intro w hw
    obtain ⟨z, hz, h1, h2, h3, h4⟩ := exists_lat_rect hτ w
    have hwz : ‖w - z‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg h1, abs_of_nonneg h3]; linarith
    have hw' : ‖w‖ ≤ ρ - 2 := by simpa using hw
    have hzn : ‖z‖ ≤ ρ := by
      have : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
        have := norm_sub_le w (w - z)
        simpa using this
      linarith
    have hzS : z ∈ S := hS ⟨hz, hzn⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc]
    simp only [sub_re, sub_im] at h1 h2 h3 h4
    exact ⟨z, hzS, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hvol := (measure_mono hcover).trans (measure_biUnion_finset_le (μ := volume) S _)
  simp only [volume_rect, add_sub_cancel_left, ENNReal.ofReal_one, one_mul, Finset.sum_const,
    nsmul_eq_mul, Complex.volume_closedBall] at hvol
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hpi, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast (S.card), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  linarith

/-! ### The two lattices -/

theorem ω_re : ω.re = -1 / 2 := rfl

theorem ω_im : ω.im = Real.sqrt 3 / 2 := rfl

theorem sqrt3_bounds : 1.7 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.8 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem ω_im_pos : 0 < ω.im := by rw [ω_im]; have := sqrt3_bounds.1; linarith

theorem ω_im_le : ω.im ≤ 1 := by rw [ω_im]; have := sqrt3_bounds.2; linarith

theorem norm_ω : ‖ω‖ = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : ‖ω‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ω_re, ω_im]; nlinarith
  have h0 := norm_nonneg ω
  nlinarith

theorem neg_mem_triLattice {z : ℂ} (hz : z ∈ triLattice) : -z ∈ triLattice := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨-a, -b, by push_cast; ring⟩

theorem add_mem_triLattice {z w : ℂ} (hz : z ∈ triLattice) (hw : w ∈ triLattice) :
    z + w ∈ triLattice := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem ω_mul_mem_triLattice {z : ℂ} (hz : z ∈ triLattice) : ω * z ∈ triLattice := by
  obtain ⟨a, b, rfl⟩ := hz
  refine ⟨-b, a - b, ?_⟩
  have := ω_sq
  push_cast
  linear_combination (b : ℂ) * this

theorem intCast_mem_triLattice (a : ℤ) : (a : ℂ) ∈ triLattice := ⟨a, 0, by simp⟩

end PartI

end ArithmeticRigidity
