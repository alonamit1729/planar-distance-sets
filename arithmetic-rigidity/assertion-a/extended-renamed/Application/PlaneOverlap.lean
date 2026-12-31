module

public import Application.DirectionRouting
public import Reusable.MeasureTheory.SLColumns
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Block tests in autocorrelation form

The integral along differences in a rank-one subspace can be transformed
using the ambient and the tangent changes separately, without a normal
Jacobian or choice of normal representative.
-/

@[expose] public section

open MeasureTheory Matrix Real Finset InformationTheory

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Left multiplication on a pair of columns. -/
noncomputable def leftColumns (B : Mat) (y : V × V) : V × V :=
  (B.toEuclideanLin y.1, B.toEuclideanLin y.2)

/-- The two-column vector with columns proportional to the given direction. -/
noncomputable def alongDirection (u t : V) : V × V :=
  (t 0 • u, t 1 • u)

/-- The autocorrelation integrated over the specified rank-one subspace. -/
noncomputable def planeOverlap (u : V) (w : V × V → ℝ) : ℝ :=
  ∫ y, w y * (∫ t, w (y + alongDirection u t))

private theorem left_along (B : Mat) (y : V × V) (t u : V)
    (hn : 0 < ‖B.toEuclideanLin u‖) :
    leftColumns B (y + alongDirection u t) =
      leftColumns B y + alongDirection (directionImage B u) (‖B.toEuclideanLin u‖ • t) := by
  have h (i : Fin 2) : B.toEuclideanLin (t i • u) =
      (‖B.toEuclideanLin u‖ • t) i • directionImage B u := by
    rw [map_smul,directionImage,smul_smul]
    change _ = ((‖B.toEuclideanLin u‖ • t i) * _) • _
    rw [RCLike.real_smul_eq_coe_mul,mul_comm _ (t i),mul_inv_cancel_right₀
      (RCLike.ofReal_ne_zero.mpr hn.ne')]
  simp only [alongDirection,leftColumns,Prod.fst_add,Prod.snd_add,map_add,h]
  rfl

private theorem planeOverlap_map_aux (B : Mat) (w : V × V → ℝ) (u : V)
    (hn : 0 < ‖B.toEuclideanLin u‖)
    (hB : MeasurePreserving (leftColumns B) volume volume)
    (he : MeasurableEmbedding (leftColumns B)) :
    planeOverlap u (w ∘ leftColumns B) =
      (‖B.toEuclideanLin u‖ ^ (2 * Module.finrank ℝ K))⁻¹ * planeOverlap (directionImage B u) w := by
  have hr : Module.finrank ℝ V = 2 * Module.finrank ℝ K := by
    rw [← Module.finrank_mul_finrank ℝ K V,finrank_euclideanSpace_fin,mul_comm]
  let c := (‖B.toEuclideanLin u‖ ^ (2 * Module.finrank ℝ K))⁻¹
  let f := fun z : V × V => w z * (∫ t, w (z + alongDirection (directionImage B u) t))
  change _ = c * ∫ z, f z
  rw [← hB.integral_comp he f, ← integral_const_mul]
  unfold planeOverlap
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Function.comp_apply, left_along B y _ u hn]
  let g := fun t => w (leftColumns B y + alongDirection (directionImage B u) t)
  have h := Measure.integral_comp_smul_of_nonneg volume g _ (hR := hn.le)
  rw [hr,smul_eq_mul] at h
  change w (leftColumns B y) * (∫ t, g (‖B.toEuclideanLin u‖ • t)) =
    c * (w (leftColumns B y) * ∫ t, g t)
  rw [h,mul_left_comm]

/-- The exact change of variables (3.2) for the autocorrelation form.
Both sides use real Lebesgue volume, also in the complex case. -/
theorem planeOverlap_map {B : Mat} (hB : B.det = 1) (w : V × V → ℝ) {u : V}
    (hn : 0 < ‖B.toEuclideanLin u‖) :
    planeOverlap u (w ∘ leftColumns B) =
      (‖B.toEuclideanLin u‖ ^ (2 * Module.finrank ℝ K))⁻¹ * planeOverlap (directionImage B u) w := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  exact planeOverlap_map_aux B w u hn (volume_preserving_columns B hB)
    (measurableEmbedding_columns B hB)

variable {ι : Type*} [Fintype ι] {D : ℝ} {p x : ι → ℝ}

/-- Exact identity behind (3.5)–(3.6) for one test. Taking a maximum
over a finite list on the transformed side incurs no further error. -/
theorem DirectionRoute.test_identity {u : ι → V} {B : Mat} (h : DirectionRoute D u p x B)
    (w : V × V → ℝ) (hw : ∀ i, 0 < planeOverlap (directionImage B (u i)) w) :
    let γ := scaledPair p (directionKernel u) x
    pairValue D p (directionKernel u) γ +
      2 * (∑ i, p i * log (planeOverlap (u i) (w ∘ leftColumns B))) + 3 * exp (-2*D) =
    routingGap D u p γ B +
      2 * (∑ i, p i * log (planeOverlap (directionImage B (u i)) w)) -
      log ((Module.finrank ℝ K : ℝ) + 1) := by
  intro γ
  have hi (i : ι) : p i * log (planeOverlap (u i) (w ∘ leftColumns B)) =
      p i * log (planeOverlap (directionImage B (u i)) w) -
        (2 * (Module.finrank ℝ K:ℝ)) * (p i * log ‖B.toEuclideanLin (u i)‖) := by
    have hn := h.positive i
    rw [planeOverlap_map h.determinant w hn, log_mul (by positivity) (hw i).ne',
      log_inv,log_pow,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp_rw [hi]
  rw [sum_sub_distrib,← mul_sum]
  unfold routingGap
  dsimp only
  ring

end PriceEntropy
