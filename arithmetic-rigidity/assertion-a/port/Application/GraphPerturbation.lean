module

public import Application.GraphBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Stability of the normalizer and noise law in §4

Compare orthogonal charts after identifying their tangent and normal coordinates.
At a fixed first output the test has bounded support and a Lipschitz bound.
A chart error costs only the support radius times the operator discrepancy,
even if one of the two arguments lies outside the support.
-/

public section

open MeasureTheory Real

namespace PriceEntropy

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

private theorem integral_diff_ball {f g : T → ℝ} {R B A : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hbf : ∀ x, ‖f x‖ ≤ A) (hbg : ∀ x, ‖g x‖ ≤ A)
    (hsf : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (hsg : ∀ x, g x ≠ 0 → ‖x‖ ≤ R)
    (hd : ∀ x, |f x - g x| ≤ B) :
    |(∫ x, f x) - (∫ x, g x)| ≤ volume.real (Metric.closedBall (0:T) R) * B := by
  let S := Metric.closedBall (0:T) R
  have hv : volume S < ⊤ := measure_closedBall_lt_top
  have hf' : IntegrableOn f S volume :=
    IntegrableOn.of_bound hv hf.aestronglyMeasurable A (ae_of_all _ hbf)
  have hg' : IntegrableOn g S volume :=
    IntegrableOn.of_bound hv hg.aestronglyMeasurable A (ae_of_all _ hbg)
  have hzero {p : T → ℝ} (h : ∀ x, p x ≠ 0 → ‖x‖ ≤ R) (x : T) (hx : x ∉ S) : p x = 0 := by
    by_contra he
    exact hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h x he))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero hsf),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero hsg),
    ← integral_sub hf' hg', ← Real.norm_eq_abs, mul_comm]
  exact norm_setIntegral_le_of_norm_le_const hv (fun x _ => by rw [Real.norm_eq_abs]; exact hd x)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {R M ε : ℝ} {W : X → ℝ} {e e' : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)}

omit [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem moved_value (hR : 0 ≤ R) (hM : 0 < M) (hε : 0 ≤ ε)
    (hs : ∀ x, W x ≠ 0 → ‖x‖ ≤ R) (hl : ∀ x y, |W x - W y| ≤ M * ‖x-y‖)
    (he : ∀ v, ‖e.symm v - e'.symm v‖ ≤ ε * ‖v‖) (u v : WithLp 2 (T × T)) :
    |W (e.symm u) - W (e'.symm v)| ≤ M * (‖u-v‖ + ε * R) := by
  have step (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (x y : WithLp 2 (T × T)) :
      ‖a.symm x - a.symm y‖ = ‖x-y‖ := by rw [← map_sub, a.symm.norm_map]
  by_cases hu : W (e.symm u) = 0
  · by_cases hv : W (e'.symm v) = 0
    · rw [hu, hv, sub_self, abs_zero]
      positivity
    have hvR : ‖v‖ ≤ R := (e'.symm.norm_map v).symm.le.trans (hs _ hv)
    refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (e.symm v) _).trans
      (add_le_add (step e _ _).le ((he v).trans (mul_le_mul_of_nonneg_left hvR hε)))
  have huR : ‖u‖ ≤ R := (e.symm.norm_map u).symm.le.trans (hs _ hu)
  refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (e'.symm u) _).trans
    (add_le_add ((he u).trans (mul_le_mul_of_nonneg_left huR hε)) (step e' _ _).le)

/-- Marginal stability under simultaneous change of chart and normal coordinate.
The coordinates themselves need not be bounded. -/
theorem graph_marginal_perturbation (hR : 0 ≤ R) (hM : 0 < M) (hε : 0 ≤ ε)
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x) (hu : ∀ x, W x ≤ M)
    (hs : ∀ x, W x ≠ 0 → ‖x‖ ≤ R) (hl : ∀ x y, |W x - W y| ≤ M * ‖x-y‖)
    (he : ∀ v, ‖e.symm v - e'.symm v‖ ≤ ε * ‖v‖) (s s' : T) :
    |(∫ t, W (e.symm (WithLp.toLp 2 (t,s)))) -
      (∫ t, W (e'.symm (WithLp.toLp 2 (t,s'))))| ≤
        volume.real (Metric.closedBall (0:T) R) * (M * (‖s-s'‖ + ε * R)) := by
  have hmeas (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (x : T) :
      Measurable (fun t => W (a.symm (WithLp.toLp 2 (t,x)))) :=
    hm.comp (a.symm.measurePreserving.measurable.comp ((WithLp.volume_preserving_toLp T T).measurable.comp
      (measurable_id.prodMk measurable_const)))
  have hb (x : X) : ‖W x‖ ≤ M := by rw [Real.norm_of_nonneg (hw _)]; exact hu x
  have ho (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (x t : T)
      (h : W (a.symm (WithLp.toLp 2 (t,x))) ≠ 0) : ‖t‖ ≤ R :=
    (WithLp.norm_fst_le T (WithLp.toLp 2 (t,x))).trans
      ((a.symm.norm_map _).symm.le.trans (hs _ h))
  refine integral_diff_ball (hmeas e s) (hmeas e' s') (fun _ => hb _) (fun _ => hb _)
    (ho e s) (ho e' s') (fun t => ?_)
  refine (moved_value hR hM hε hs hl he (WithLp.toLp 2 (t,s)) (WithLp.toLp 2 (t,s'))).trans_eq ?_
  rw [← WithLp.toLp_sub, show (t,s) - (t,s') = (0,s-s') by simp [Prod.mk_sub_mk],
    WithLp.norm_toLp_snd]

private theorem log_bound {a b K : ℝ} (hK : 0 < K) (ha : 1 / K ≤ a) (hb : 1 / K ≤ b) :
    |log a - log b| ≤ K * |a - b| := by
  have h (x y : ℝ) (hx : 1 / K ≤ x) (hy : 1 / K ≤ y) : log x - log y ≤ K * |x - y| := by
    have hx' := (one_div_pos.mpr hK).trans_le hx
    have hy' := (one_div_pos.mpr hK).trans_le hy
    rw [← log_div hx'.ne' hy'.ne']
    refine (log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [show (1:ℝ) = y / y from (div_self hy'.ne').symm]
    rw [← sub_div, div_le_iff₀ hy']
    have h' := (div_le_iff₀ hK).mp hy
    linarith only [le_abs_self (x-y), mul_le_mul_of_nonneg_right h' (abs_nonneg (x-y))]
  exact abs_sub_le_iff.mpr ⟨h _ _ ha hb, by rw [abs_sub_comm a]; exact h _ _ hb ha⟩

/-- Explicit stability for both (4.4) and its logarithm under a change of
orthogonal frame. No lower bound for the normalizer is assumed. -/
theorem graph_normalizer_perturbation (hR : 0 ≤ R) (hM : 0 < M) (hε : 0 ≤ ε)
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x) (hu : ∀ x, W x ≤ M)
    (hs : ∀ x, W x ≠ 0 → ‖x‖ ≤ R) (hl : ∀ x y, |W x - W y| ≤ M * ‖x-y‖)
    (h₁ : (∫ x, W x ^ (4 / 3 : ℝ)) = 1)
    (he : ∀ v, ‖e.symm v - e'.symm v‖ ≤ ε * ‖v‖) :
    let ρ := fun (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (s : T) =>
      ∫ t, W (a.symm (WithLp.toLp 2 (t,s)))
    let c := fun a => ∫ s, ρ a s ^ 2
    let V := volume.real (Metric.closedBall (0:T) R)
    let K := (M ^ (1 / 3 : ℝ)) ^ 2 * (V + 1)
    let E := 2 * V ^ 3 * M ^ 2 * (ε * R)
    |c e - c e'| ≤ E ∧ |log (c e) - log (c e')| ≤ K * E := by
  intro ρ c V K E
  have hV : 0 ≤ V := measureReal_nonneg
  have hK : 0 < K := by unfold K; positivity
  have hB (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) :
      (∀ s, ρ a s ≤ V*M) ∧ 1 / K ≤ c a :=
    (graph_factor_bounds hM a (fun u => W u.2) (hm.comp measurable_snd)
      (fun _ => hw _) (fun _ => hu _) (fun _ => hs _) (fun _ => h₁) 0).imp id And.left
  have hn (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (s : T) : 0 ≤ ρ a s :=
    integral_nonneg (fun _ => hw _)
  have hsq (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (s : T) : ‖ρ a s ^ 2‖ ≤ (V*M)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hn a s) ((hB a).1 s) 2
  have hmeas (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) : Measurable (fun s => ρ a s ^ 2) := by
    have h : Measurable (fun v : T × T => W (a.symm (WithLp.toLp 2 (v.2,v.1)))) :=
      hm.comp (a.symm.measurePreserving.measurable.comp
        ((WithLp.volume_preserving_toLp T T).measurable.comp measurable_swap))
    exact h.stronglyMeasurable.integral_prod_right'.measurable.pow_const _
  have ho (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (s : T) (h : ρ a s ^ 2 ≠ 0) : ‖s‖ ≤ R := by
    by_contra h'
    have hz (t : T) : W (a.symm (WithLp.toLp 2 (t,s))) = 0 := by
      by_contra h''
      exact h' ((WithLp.norm_snd_le T (WithLp.toLp 2 (t,s))).trans
        ((a.symm.norm_map _).symm.le.trans (hs _ h'')))
    apply h
    simp only [ρ, hz, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hc : |c e - c e'| ≤ E := by
    refine (integral_diff_ball (R := R) (B := V * (M * (ε*R)) * (2 * (V*M)))
      (hmeas e) (hmeas e') (hsq e) (hsq e') (ho e) (ho e') (fun s => ?_)).trans_eq ?_
    · have hr : |ρ e s - ρ e' s| ≤ V * (M * (ε*R)) := by
        simpa only [sub_self, norm_zero, zero_add] using
          graph_marginal_perturbation hR hM hε hm hw hu hs hl he s s
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hn e s) (hn e' s)), mul_comm (ρ e s + _)]
      exact mul_le_mul hr (by rw [two_mul]; exact add_le_add ((hB e).1 s) ((hB e').1 s))
        (add_nonneg (hn e s) (hn e' s)) (by positivity)
    · unfold E V
      ring
  exact ⟨hc, (log_bound hK (hB e).2 (hB e').2).trans (mul_le_mul_of_nonneg_left hc hK.le)⟩

private theorem quotient_diff {x y c d K E F A : ℝ}
    (hK : 0 < K) (hc : 1 / K ≤ c) (hd : 1 / K ≤ d)
    (he : |c - d| ≤ E) (hf : |x - y| ≤ F) (hy : |y| ≤ A) :
    |x / c - y / d| ≤ K * F + A * (K ^ 2 * E) := by
  have hc' := (one_div_pos.mpr hK).trans_le hc
  have hd' := (one_div_pos.mpr hK).trans_le hd
  have hci : 1 / c ≤ K := (div_le_iff₀ hc').mpr (by rw [mul_comm]; exact (div_le_iff₀ hK).mp hc)
  have hdi : 1 / d ≤ K := (div_le_iff₀ hd').mpr (by rw [mul_comm]; exact (div_le_iff₀ hK).mp hd)
  have hcd : |1 / c - 1 / d| ≤ K ^ 2 * E := by
    rw [show 1 / c - 1 / d = (1 / c * (1 / d)) * (d-c) by field_simp,
      abs_mul, abs_of_pos (by positivity : 0 < (1/c) * (1/d)), abs_sub_comm d, sq]
    exact mul_le_mul (mul_le_mul hci hdi (by positivity) hK.le) he (abs_nonneg _) (by positivity)
  refine (abs_sub_le _ (y / c) _).trans (add_le_add ?_ ?_)
  · rw [← sub_div, show (x-y) / c = (1/c) * (x-y) by ring, abs_mul, abs_of_pos
      (one_div_pos.mpr hc')]
    exact mul_le_mul hci hf (abs_nonneg _) hK.le
  · rw [show y / c - y / d = y * (1 / c - 1 / d) by ring, abs_mul]
    exact mul_le_mul hy hcd (abs_nonneg _) ((abs_nonneg _).trans hy)

/-- Joint stability of the normalized density in (4.4). The chart error
is measured in the coordinates of the inverse maps. There is no additive
floor, and the bound applies to displacements in the full ambient space. -/
theorem graph_noise_perturbation (hR : 0 ≤ R) (hM : 0 < M) (hε : 0 ≤ ε)
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x) (hu : ∀ x, W x ≤ M)
    (hs : ∀ x, W x ≠ 0 → ‖x‖ ≤ R) (hl : ∀ x y, |W x - W y| ≤ M * ‖x-y‖)
    (h₁ : (∫ x, W x ^ (4 / 3 : ℝ)) = 1)
    (he : ∀ v, ‖e.symm v - e'.symm v‖ ≤ ε * ‖v‖) (x y : X) :
    let ρ := fun (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (s : T) =>
      ∫ t, W (a.symm (WithLp.toLp 2 (t,s)))
    let c := fun a => ∫ s, ρ a s ^ 2
    let q := fun a z => W z * ρ a (a z).snd / c a
    let V := volume.real (Metric.closedBall (0:T) R)
    let K := (M ^ (1 / 3 : ℝ)) ^ 2 * (V + 1)
    |q e x - q e' y| ≤ (2 * V * M ^ 2 * K + 2 * V ^ 4 * M ^ 4 * K ^ 2) *
      (‖x-y‖ + ε * R) := by
  intro ρ c q V K
  have hV : 0 ≤ V := measureReal_nonneg
  have hK : 0 < K := by unfold K; positivity
  have hB (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) :
      (∀ s, ρ a s ≤ V*M) ∧ 1 / K ≤ c a :=
    (graph_factor_bounds hM a (fun u => W u.2) (hm.comp measurable_snd)
      (fun _ => hw _) (fun _ => hu _) (fun _ => hs _) (fun _ => h₁) 0).imp id And.left
  have hn (a : X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (s : T) : 0 ≤ ρ a s :=
    integral_nonneg (fun _ => hw _)
  have hρ : |W x * ρ e (e x).snd - W x * ρ e' (e' y).snd| ≤
      M * (V * (M * (‖x-y‖ + ε*R + ε*R))) := by
    by_cases hx : W x = 0
    · rw [hx, zero_mul, zero_mul, sub_self, abs_zero]
      positivity
    have hxy : ‖(e x).snd - (e' y).snd‖ ≤ ‖x-y‖ + ε * R := by
      rw [← WithLp.sub_snd]
      refine (WithLp.norm_snd_le _ _).trans ?_
      rw [← e'.symm.norm_map, map_sub, e'.symm_apply_apply, add_comm]
      have h := he (e x)
      rw [e.symm_apply_apply, e.norm_map, norm_sub_rev] at h
      exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
        (add_le_add_left (h.trans (mul_le_mul_of_nonneg_left (hs _ hx) hε)) _)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw _)]
    refine mul_le_mul (hu _) ?_ (abs_nonneg _) hM.le
    refine (graph_marginal_perturbation hR hM hε hm hw hu hs hl he _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left hxy _) hM.le) hV
  have hf : |W x * ρ e (e x).snd - W y * ρ e' (e' y).snd| ≤
      2 * V * M^2 * (‖x-y‖ + ε*R) := by
    refine (abs_sub_le _ (W x * ρ e' (e' y).snd) _).trans ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (hn _ _)]
    refine (add_le_add hρ (mul_le_mul (hl x y) ((hB e').1 _) (hn _ _) (by positivity))).trans_eq ?_
    ring
  have hy : |W y * ρ e' (e' y).snd| ≤ V * M^2 := by
    rw [abs_of_nonneg (mul_nonneg (hw _) (hn _ _))]
    exact (mul_le_mul (hu y) ((hB e').1 _) (hn _ _) hM.le).trans_eq (by ring)
  have hc : |c e - c e'| ≤ 2 * V ^ 3 * M ^ 2 * (‖x-y‖ + ε * R) :=
    (graph_normalizer_perturbation hR hM hε hm hw hu hs hl h₁ he).1.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
  exact (quotient_diff hK (hB e).2 (hB e').2 hc hf hy).trans_eq (by ring)

end PriceEntropy
