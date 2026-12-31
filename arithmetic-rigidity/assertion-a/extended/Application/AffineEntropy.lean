module

public import Application.GraphBounds
public import Application.GraphEntropy
public import Application.GaussianIncidence
public import Reusable.InformationTheory.ConditionalKL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An explicit affine-graph inequality at the scales of Proposition 4.1

From the collision hypothesis and the middle incidence geometry to the
smoothed entropy comparison. No grid assumption, limiting argument, test
regularity in the observed coordinate or nearby tangent approximation
enters this part of the proof.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

private theorem pos_log_bounds {a b x : ℝ} (ha : 0 < a) (h : a ≤ x) (h' : x ≤ b) :
    |log x| ≤ |log a| + |log b| := by
  rw [abs_le]
  constructor
  · linarith only [Real.log_le_log ha h, neg_le_abs (log a), abs_nonneg (log b)]
  · linarith only [Real.log_le_log (ha.trans_le h) h', le_abs_self (log b), abs_nonneg (log a)]

variable {Y G ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G]
    {M : G → Finset Y} {tr : Finset G} {n C A Q V J : ℝ}
    {s : Finset ι} {P : ι → ℝ} {g : ι → G} {z : ι → Y × Y} {S : Finset Y}
    {W : X × X → ℝ} {Z : Y → X}

/-- The joint entropy of the smoothed pair, divided by two, plus the
average log normalizer minus the first conditional entropy is bounded by
the explicit right hand side. The expression on the left is grouped to
make sense directly as two absolutely convergent integrals. The reference
contains both matches chosen independently, with replacement. Only the
first of the observed matches is smoothed. -/
theorem MiddleGeometry.affine_entropy
    (h : MiddleGeometry M tr n (exp (log (2 * n) ^ (3 / 20 : ℝ))) C)
    (hk : (8 * C) ^ 2 ≤ exp (log (2 * n) ^ (3 / 20 : ℝ)))
    (hQ : 4 ≤ Q) (hV : Q ^ 30 ≤ V) (hVL : V ≤ log (2 * n) ^ (2 / 25 : ℝ))
    (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hp₁ : ∑ i ∈ s, P i = 1)
    (hsq : ∑ i ∈ s, P i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (hz : ∀ i ∈ s, 0 < P i → z i ∈ (M (g i) ∩ S) ×ˢ (M (g i) ∩ S))
    (hi : ∀ i ∈ s, 0 < P i → ∀ j ∈ s, 0 < P j → g i = g j → z i = z j → i = j)
    (e : G → X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (b : G → T)
    (hZ : ∀ a ∈ S, ‖Z a‖ ≤ 2 * exp V)
    (hg : ∀ j, ∀ a ∈ M j ∩ S, (e j (Z a)).snd = b j)
    (hm : Measurable W) (hw : ∀ u, 0 ≤ W u) (hu : ∀ u, W u ≤ exp (Q ^ 11))
    (hs : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ exp (Q ^ 8))
    (h₁ : ∀ x, (∫ y, W (x,y) ^ (4 / 3 : ℝ)) = 1) :
    let σ := exp (J / 8)
    let v := fun j => M j ∩ S
    let m := fun j => ∑ i ∈ s with g i = j, P i
    let law := fun j a => (∑ i ∈ s with g i = j ∧ z i = a, P i) / m j
    let r := fun j x u => ∫ t, W (x, (e j).symm (WithLp.toLp 2 (t,u)))
    let c := fun j x => ∫ u, r j x u ^ 2
    let y := fun j => firstOutput (v j) (law j) σ Z
    let w := shiftedTest S Z W
    let ρ := fun j => normalFactor (e j) (b j) (r j)
    let p := fun j => matchOutput (v j) (law j) σ Z w (ρ j) (fun u => c j u.1)
    let L := fun u => ∑ j, m j * p j u
    let ν := (volume : Measure X).prod (volume : Measure X)
    let D := testConstant C (V ^ (3 / 2 : ℝ)) * (4 * exp (exp (-Q)) + 1)
    let U := exp (exp (-Q)) + exp (-Q)
    (∀ j x, 0 < c j x) ∧ Integrable (fun u => L u * log (L u)) ν ∧
    (∀ j, 0 < m j → Integrable (fun x => y j x * (log (y j x) + log (c j x))) volume) ∧
    (∑ j, m j * ∫ x, y j x * (log (y j x) + log (c j x))) -
      (∫ u, L u * log (L u) ∂ν) / 2 ≤
      2 * A + log (80 * C ^ 2) + log D + log U / 2 + exp (-Q) := by
  intro σ v m law r c y w ρ p L ν D U
  have hn : 0 < n := by linarith [h.size]
  have hl := one_le_log_twice h.size
  have hc := h.constant
  have hv : 0 < V := (pow_pos (by linarith : 0 < Q) 30).trans_le hV
  have hD : 0 < D := by unfold D testConstant; positivity
  have hU : 0 < U := by unfold U; positivity
  have hm₀ (j) : 0 ≤ m j := sum_nonneg fun i h => hp i (mem_filter.mp h).1
  have hm₁ : ∑ j, m j = 1 :=
    (sum_fiberwise_of_maps_to (t := univ) (s := s) (fun i _ => mem_univ (g i)) P).trans hp₁
  have hlaw (j a) (_ : a ∈ v j ×ˢ v j) : 0 ≤ law j a :=
    div_nonneg (sum_nonneg fun i h => hp i (mem_filter.mp h).1) (hm₀ j)
  have ht := paired_fiber_entropy_bounds (t := univ) (f := g) (z := z) (S := v)
    hp hp₁ (fun _ _ => mem_univ _) hz hi (by positivity) (exp_pos A) (by positivity)
    (h.sum_sq_le (fun _ => inter_subset_left)) hsq
  simp only [log_exp, mem_univ, forall_const] at ht
  obtain ⟨hpl, _, _, _, h₂, h₃⟩ := ht
  obtain ⟨ho,hBi,hBU,hti,htD⟩ := h.gaussian_incidence hk hQ hV hVL hJ hd hZ hm hw hu hs h₁
  let β := volume.real (Metric.closedBall (0 : T) (exp (Q ^ 8)))
  let F := exp (Q ^ 11)
  let l := 1 / ((F ^ (1/3 : ℝ)) ^ 2 * (β + 1))
  let u := β * (β * F) ^ 2
  have hβ : 0 ≤ β := measureReal_nonneg
  have hF : 0 < F := exp_pos _
  have hlow : 0 < l := by unfold l; positivity
  have hb (j x) := graph_factor_bounds hF (e j) W hm hw hu hs h₁ x
  have hcp (j x) : 0 < c j x := hlow.trans_le (hb j x).2.1
  have hlog (j x) : |log (c j x)| ≤ |log l| + |log u| :=
    pos_log_bounds hlow (hb j x).2.1 (hb j x).2.2
  have hH (j a) (ha : a ∈ v j) (x) : w x a * ρ j x / c j x.1 ≤ F * (β * F) / l := by
    rw [show w x a = W (x.1,x.2 - Z a) from ite_eq_left (mem_inter.mp ha).2]
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hlow (hb j x.1).2.1)
    apply div_le_div_of_nonneg_right _ (hcp j x.1).le
    exact mul_le_mul (hu _) ((hb j x.1).1 _) (integral_nonneg fun _ => hw _) hF.le
  obtain ⟨hiL,hiY,he⟩ := graph_entropy e b r h.size (exp_pos (J / 8)) (exp_pos (Q ^ 8)).le
    (exp_pos (-(V ^ (13 / 10 : ℝ)))) hm₀ hm₁ hlaw hpl h₃ h₂ (fun _ => inter_subset_right) hg
    hm hw hu hs (fun _ _ _ => rfl) (c := c) (fun _ _ => rfl) hcp hlog hD hU hH ho hBi hBU hti htD
  exact ⟨hcp, hiL, hiY, he.trans (add_le_add_right (tangentError_le hQ hJ hd) _)⟩

end PriceEntropy
