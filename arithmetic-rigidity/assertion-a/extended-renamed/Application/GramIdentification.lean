module

public import Application.GramDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Uniformity from vanishing first variations at the determinant test

Average the signed kernel of (3.3) over the direction law. This gives a
bounded continuous function of the matrix. If that function were nonzero
somewhere, a smooth bump in a region of constant sign would give a nonzero
mean variation. Scaling the bump by half the determinant test at its center
keeps it admissible. This recovers (3.3) everywhere.
-/

public section

open MeasureTheory Real
open scoped ContDiff

namespace PriceEntropy

variable {K Ω : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "β" => (Module.finrank ℝ K : ℝ)

private noncomputable def gramKernel (u : V) (y : Y) : ℝ :=
  (1 + ‖offset u y‖^2) ^ (-β) - gramWeight y ^ (-β / 2)

private theorem continuous_gramKernel (K : Type*) [RCLike K] :
    Continuous (Function.uncurry (gramKernel (K := K))) := by
  have ho : Continuous (fun z : EuclideanSpace K (Fin 2) ×
      (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)) => offset z.1 z.2) := by
    unfold offset
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => K)).comp ?_
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  unfold Function.uncurry gramKernel
  exact ((continuous_const.add (ho.norm.pow 2)).rpow_const
    (fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))))).sub
    (((continuous_gramWeight K).comp continuous_snd).rpow_const
      (fun z => Or.inl (gramWeight_pos z.2).ne'))

private theorem gramKernel_bound (u : V) (y : Y) : ‖gramKernel u y‖ ≤ 1 := by
  have ha : (1 + ‖offset u y‖^2) ^ (-β) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by simp)
  have hb : gramWeight y ^ (-β / 2) ≤ 1 := by
    apply rpow_le_one_of_one_le_of_nonpos
    · unfold gramWeight
      exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two
  rw [Real.norm_eq_abs, gramKernel, abs_le]
  have ha' : 0 ≤ (1 + ‖offset u y‖^2) ^ (-β) := by positivity
  have hb' : 0 ≤ gramWeight y ^ (-β / 2) := rpow_nonneg (gramWeight_pos y).le _
  constructor <;> linarith

private theorem gram_separate {F : Y → ℝ} (hc : Continuous F)
    (h : ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ y, |φ y| ≤ gramTest y) →
      (∫ y, φ y * F y) = 0) (y : Y) : F y = 0 := by
  by_contra hy
  let c := gramTest y / 2
  have hp : 0 < c := half_pos (gramTest_pos y)
  have hf : 0 < F y * F y := mul_self_pos.mpr hy
  let S := {z | 0 < F y * F z} ∩ {z | c < gramTest z}
  have ho : IsOpen S := (isOpen_lt continuous_const (continuous_const.mul hc)).inter
    (isOpen_lt continuous_const (continuous_gramTest K))
  have hmem : y ∈ S := ⟨hf, half_lt_self (gramTest_pos y)⟩
  obtain ⟨f, hsub, hs, hd, hb, hfy⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hmem)
  let φ := fun z => c * f z
  have hdφ : ContDiff ℝ ∞ φ := contDiff_const.mul hd
  have hsφ : HasCompactSupport φ := hs.mul_left (f := fun _ => c)
  have hb' (z) : 0 ≤ f z ∧ f z ≤ 1 := hb ⟨z, rfl⟩
  have hn (z) : 0 ≤ φ z := mul_nonneg hp.le (hb' z).1
  have hbφ (z) : |φ z| ≤ gramTest z := by
    rw [abs_of_nonneg (hn z)]
    by_cases hz : f z = 0
    · rw [show φ z = 0 by simp [φ, hz]]
      exact (gramTest_pos z).le
    exact (mul_le_of_le_one_right hp.le (hb' z).2).trans
      (hsub (subset_tsupport f hz)).2.le
  let g := fun z => φ z * (F y * F z)
  have hg : Continuous g := hdφ.continuous.mul (continuous_const.mul hc)
  have hi : Integrable g := hg.integrable_of_hasCompactSupport
    (hsφ.mul_right (f' := fun z => F y * F z))
  have hgn : 0 ≤ g := by
    intro z
    by_cases hz : f z = 0
    · simp [g, φ, hz]
    exact mul_nonneg (hn z) (hsub (subset_tsupport f hz)).1.le
  have hgy : g y ≠ 0 := by
    rw [show g y = c * (F y * F y) by simp [g, φ, hfy]]
    exact (mul_pos hp hf).ne'
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hg hi hgn hgy
  have he : g = fun z => F y * (φ z * F z) := funext fun z => mul_left_comm _ _ _
  rw [he, integral_const_mul, h φ hdφ hsφ hbφ, mul_zero] at hpos
  exact lt_irrefl _ hpos

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem gram_pairing {U : Ω → V} (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    {φ : Y → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => sliceLinear (U x) φ - powerLinear φ) μ ∧
      (∫ x, sliceLinear (U x) φ - powerLinear φ ∂μ) =
        (∫ y, φ y * (∫ x, gramKernel (U x) y ∂μ)) / slicePower (gramTest (K := K)) := by
  let H := fun x : Ω => fun y : Y => φ y * gramKernel (U x) y
  have hmap : Measurable (fun z : Ω × Y => (U z.1, z.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have hk' : Measurable (Function.uncurry (gramKernel (K := K))) :=
    (continuous_gramKernel K).measurable
  have hk : Measurable (fun z : Ω × Y => gramKernel (U z.1) z.2) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hk'.comp hmap
  have hφ : Integrable φ := hc.integrable_of_hasCompactSupport hs
  have hi : Integrable (Function.uncurry H) (μ.prod volume) := by
    exact (hφ.comp_snd μ).mul_bdd (c := 1)
      hk.aestronglyMeasurable (ae_of_all _ fun z => gramKernel_bound (U z.1) z.2)
  have he (x : Ω) : sliceLinear (U x) φ - powerLinear φ =
      (∫ y, H x y) / slicePower (gramTest (K := K)) :=
    gram_linear_difference (hu x) hc hs
  simp_rw [he]
  constructor
  · have hj := hi.integral_prod_left.div_const (slicePower (gramTest (K := K)))
    simp only [Function.uncurry_apply_pair] at hj
    exact hj
  rw [integral_div, integral_integral_swap hi]
  simp only [H, integral_const_mul]

/-- Averaging the signed linear variation over an arbitrary measurable
law of unit representatives is legitimate for every compact test. -/
theorem integrable_sliceLinear_sub_powerLinear {U : Ω → V} (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    {φ : Y → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => sliceLinear (U x) φ - powerLinear φ) μ :=
  (gram_pairing hm hu hc hs).1

private theorem mean_gramKernel_zero {U : Ω → V} (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    (h : ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ y, |φ y| ≤ gramTest y) →
      (∫ x, sliceLinear (U x) φ - powerLinear φ ∂μ) = 0) (y : Y) :
    (∫ x, gramKernel (U x) y ∂μ) = 0 := by
  have hm' (z : Y) : Measurable (fun x => gramKernel (U x) z) :=
    by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (continuous_gramKernel K).measurable.comp (hm.prodMk (measurable_const (a := z)))
  have hb (z : Y) : ∀ᵐ x ∂μ, ‖gramKernel (U x) z‖ ≤ 1 :=
    ae_of_all _ fun x => gramKernel_bound (U x) z
  have hc : Continuous (fun z : Y => ∫ x, gramKernel (U x) z ∂μ) :=
    continuous_of_dominated (F := fun z x => gramKernel (U x) z)
      (fun z => (hm' z).aestronglyMeasurable) hb (integrable_const 1)
      (ae_of_all _ fun x => by
        simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
          (continuous_gramKernel K).comp ((continuous_const (y := U x)).prodMk continuous_id))
  refine gram_separate hc (fun φ hdφ hsφ hbφ => ?_) y
  have he := h φ hdφ hsφ hbφ
  rw [(gram_pairing hm hu hdφ.continuous hsφ).2, div_eq_zero_iff] at he
  exact he.resolve_right (slicePower_gramTest_pos K).ne'

/-- Vanishing of the mean linear variation against compactly supported smooth
perturbations dominated by the determinant test forces the direction law
to be uniform in Hopf coordinates. The probability space is arbitrary. -/
theorem uniform_of_sliceLinear_eq {U : Ω → V} (hm : Measurable U) (hu : ∀ x, ‖U x‖ = 1)
    (h : ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ y, |φ y| ≤ gramTest y) →
      (∫ x, sliceLinear (U x) φ - powerLinear φ ∂μ) = 0) :
    μ.map (sphereDirection hu) = Measure.unitSphereProbability (WithLp 2 (ℝ × K)) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  apply uniform_of_stationary_equation hm hu
  intro y
  dsimp only
  have he := mean_gramKernel_zero hm hu h y
  have hm' : Measurable (fun x => gramKernel (U x) y) :=
    by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (continuous_gramKernel K).measurable.comp (hm.prodMk (measurable_const (a := y)))
  have hi : Integrable (fun x => gramKernel (U x) y) μ :=
    Integrable.of_bound hm'.aestronglyMeasurable 1 (ae_of_all _ fun x => gramKernel_bound (U x) y)
  have hj : Integrable (fun x => (1 + ‖offset (U x) y‖^2) ^ (-β)) μ := by
    refine (hi.add (integrable_const (gramWeight y ^ (-β / 2)))).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, gramKernel, sub_add_cancel]
  unfold gramKernel at he
  rw [integral_sub hj (integrable_const _), sub_eq_zero, integral_const, probReal_univ,
    one_smul, show -β / 2 = -(1 / 2 * β) by ring, rpow_neg (gramWeight_pos y).le,
    rpow_mul_natCast (gramWeight_pos y).le, ← sqrt_eq_rpow, gramWeight_eq_det] at he
  have hk (x : Ω) : (1 + ‖offset (U x) y‖^2) ^ (-β) =
      ((1 + ‖offset (U x) y‖^2) ^ Module.finrank ℝ K)⁻¹ := by
    rw [rpow_neg (by positivity), rpow_natCast]
  simp_rw [hk] at he
  exact he

end PriceEntropy
