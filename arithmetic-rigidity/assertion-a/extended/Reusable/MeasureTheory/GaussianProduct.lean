module

public import Reusable.Analysis.GaussianEntropy
public import Reusable.MeasureTheory.VolumePiLp
import Mathlib.Tactic.Ring

/-!
# Orthogonal products of paired Euclidean observations

Packing a finite history of pairs as a Hilbert sum preserves volume.
Its Gaussian density relative to this volume is the product of the
individual densities, including for the empty history.
-/

@[expose] public section

open MeasureTheory Module WithLp Real Finset

namespace WithLp

variable {ι : Type*} [Fintype ι] (E F : ι → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, FiniteDimensional ℝ (F i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

local notation "L" => PiLp 2 (fun i => WithLp 2 (E i × F i))

/-- Measurable change of coordinates from a finite product of pairs to
the corresponding Hilbert sum, preserving the order of the coordinates. -/
def piProdL2 : (∀ i, E i × F i) ≃ᵐ L :=
  (MeasurableEquiv.piCongrRight (fun i => MeasurableEquiv.toLp 2 (E i × F i))).trans
    (MeasurableEquiv.toLp 2 _)

/-- The measurable change of coordinates respects canonical real volume. -/
theorem volume_preserving_piProdL2 :
    MeasurePreserving (piProdL2 E F) volume volume := by
  have h := measurePreserving_pi (fun i => (volume : Measure (E i × F i)))
    (fun i => (volume : Measure (WithLp 2 (E i × F i))))
    (fun i => volume_preserving_toLp (E i) (F i))
  exact (PiLp.volume_preserving_toLp_pi _).comp h

omit [∀ i, BorelSpace (E i)] [∀ i, BorelSpace (F i)] in
/-- A Gaussian likelihood on the Hilbert sum splits as the product
of the two likelihoods at each index. -/
theorem radialGaussian_piProdL2 (x z : ∀ i, E i × F i) {σ : ℝ} (hs : 0 < σ) :
    let G := fun (n : ℕ) r => radialGaussian n ((2 * π) ^ (-(n : ℝ) / 2)) σ r
    G (finrank ℝ (L)) ‖piProdL2 E F x - piProdL2 E F z‖ =
      ∏ i, G (finrank ℝ (E i)) ‖(x i).1 - (z i).1‖ * G (finrank ℝ (F i)) ‖(x i).2 - (z i).2‖ := by
  intro G
  have hG (n r) : 0 < G n r := by unfold G radialGaussian; positivity
  have hd : finrank ℝ (L) = ∑ i, (finrank ℝ (E i) + finrank ℝ (F i)) := by
    rw [(WithLp.linearEquiv 2 ℝ (∀ i, WithLp 2 (E i × F i))).finrank_eq, finrank_pi_fintype]
    refine sum_congr rfl fun i _ => ?_
    rw [(WithLp.linearEquiv 2 ℝ (E i × F i)).finrank_eq, finrank_prod]
  have hn : ‖piProdL2 E F x - piProdL2 E F z‖ ^ 2 =
      ∑ i, (‖(x i).1 - (z i).1‖ ^ 2 + ‖(x i).2 - (z i).2‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl fun i _ => prod_norm_sq_eq_of_L2 _
  have hg (n : ℕ) (r : ℝ) : log (G n r) =
      -(n : ℝ) / 2 * log (2 * π) - n * log σ - r ^ 2 / σ ^ 2 / 2 := by
    rw [← div_pow]
    exact log_radialGaussian n hs r
  apply Real.log_injOn_pos (hG _ _) (prod_pos fun _ _ => mul_pos (hG _ _) (hG _ _))
  rw [hg, hd, hn, Real.log_prod (fun _ _ => (mul_pos (hG _ _) (hG _ _)).ne')]
  simp only [Real.log_mul (hG _ _).ne' (hG _ _).ne', hg, Nat.cast_sum, Nat.cast_add,
    ← sum_neg_distrib, sum_div, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end WithLp
