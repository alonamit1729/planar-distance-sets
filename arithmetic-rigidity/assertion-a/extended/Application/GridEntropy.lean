module

public import Application.GridAverage
public import Application.GridMarginal
public import Application.UniformCells
public import Application.GridEnvelope
public import Application.OutputIntegrability
public import Reusable.InformationTheory.UniformFiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A conditional entropy lower bound for the adaptive grid channel

Combine the uniform-cell comparison with a softened coarse box and average
over the original atoms. This gives the entropy difference used in (4.10)
directly, with an explicit finite loss.
-/

public section

open Real MeasureTheory Finset InformationTheory

namespace PriceEntropy

variable {A ι G X : Type*} [DecidableEq ι] [DecidableEq G]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {d : CellSampling A ι G X} {Q J σ B : ℝ}

omit [DecidableEq G] in
private theorem cell_kernel_mass (hs : 0 < σ)
    (hk : ∀ a ∈ d.atoms, Measurable (d.noise a))
    (hn : ∀ a ∈ d.atoms, ∀ u, 0 ≤ d.noise a u)
    (hk₁ : ∀ a ∈ d.atoms, ∀ x, (∫ y, d.noise a (x,y)) = 1) :
    (∀ i ∈ d.cells, ∀ u, 0 ≤ d.kernel σ i u) ∧
    (∀ i ∈ d.cells, (∫ u, d.kernel σ i u ∂volume.prod volume) = 1) := by
  let k (a : A) (u : X × X) := gaussianDifference σ (u.1, d.center a) * d.noise a u
  have hp (a) (ha : a ∈ d.atoms) (u) : 0 ≤ k a u :=
    mul_nonneg (gaussianDifference_nonneg hs _) (hn a ha u)
  have h₁ (a) (ha : a ∈ d.atoms) : (∫ u, k a u ∂volume.prod volume) = 1 := by
    have hm : Measurable (k a) := ((gaussianDifference_measurable σ).comp
      (measurable_fst.prodMk measurable_const)).mul (hk a ha)
    exact integral_prod_mul_of_integral_eq_one (k := fun x y => d.noise a (x,y))
      (integral_radialGaussian_sub (d.center a) hs)
      (ae_of_all _ (hk₁ a ha)) hm.aestronglyMeasurable (ae_of_all _ (hp a ha))
  constructor
  · intro i _ u
    refine sum_nonneg fun a ha => ?_
    have ha' := (mem_filter.mp ha).1
    exact mul_nonneg (d.nonneg a ha') (hp a ha' u)
  intro i hi
  let t := d.atoms.filter fun a => d.fine a = i
  have hI (a) (ha : a ∈ t) := (integrable_of_integral_eq_one
    (h₁ a (mem_filter.mp ha).1)).const_mul (d.weight a)
  refine (integral_finsetSum _ hI).trans (Eq.trans ?_ (d.norm i hi))
  refine sum_congr rfl fun a ha => ?_
  rw [integral_const_mul, h₁ a (mem_filter.mp ha).1, mul_one]

/-- Quantitative replacement for the combination of (4.3) and (4.6). For
D = 2d the entropy deficit is 4dJ minus conditional fine-label entropy.
The estimate allows arbitrary adaptive centered displacements subject
to the support, mass, height and perturbation assumptions. -/
theorem GridComparison.entropy [Fintype G] (h : GridComparison d Q J)
    (hQ : 32 ≤ Q) (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    {p : ι → ℝ} (hp : ∀ i ∈ d.cells, 0 ≤ p i) (hp₁ : ∑ i ∈ d.cells, p i = 1)
    (hm : ∀ j, 0 < ∑ i ∈ d.cells with d.group i = j, p i)
    (hk : ∀ a ∈ d.atoms, Measurable (d.noise a))
    (hb : ∀ a ∈ d.atoms, ∀ u, d.noise a u ≤ B)
    (hk₁ : ∀ a ∈ d.atoms, ∀ x, (∫ y, d.noise a (x,y)) = 1)
    {coords : X → Fin (Module.finrank ℝ X) → ℝ} {b : G → Fin (Module.finrank ℝ X) → ℝ}
    (he : MeasurePreserving coords volume volume)
    (hcoord : ∀ x z i, |coords x i - coords z i| ≤ ‖x - z‖)
    (hbox : ∀ a ∈ d.atoms, ∀ i, b (d.group (d.fine a)) i ≤ coords (d.center a) i ∧
      coords (d.center a) i ≤ b (d.group (d.fine a)) i + exp J) :
    let D := Module.finrank ℝ X
    let σ := exp (J/8)
    let H := (D : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
    let m := fun j => ∑ i ∈ d.cells with d.group i = j, p i
    let Hfine := -(∑ i ∈ d.cells, p i * log (p i / m (d.group i)))
    let w := fun a => p (d.fine a) * d.weight a
    let L := fun u : X × X => ∑ a ∈ d.atoms, w a *
      (gaussianDifference σ (u.1, d.center a) * d.noise a u)
    let Y := fun x => ∫ y, L (x,y)
    let ν := (volume : Measure X).prod (volume : Measure X)
    Integrable (fun u => L u * log (L u)) ν ∧ Integrable (fun x => Y x * log (Y x)) volume ∧
    (∀ x, Y x = ∑ a ∈ d.atoms, w a * gaussianDifference σ (x, d.center a)) ∧
    H - (2 * D * J - Hfine) - 2 * exp (-Q) ≤
      -(∫ u, L u * log (L u) ∂ν) + ∫ x, Y x * log (Y x) := by
  intro D σ H m Hfine w L Y ν
  let V := exp J ^ D
  let q := fun i => m (d.group i) / V^2
  have hV : 0 < V := by unfold V; positivity
  have hs : 0 < σ := exp_pos _
  have hw (a) (ha : a ∈ d.atoms) : 0 ≤ w a :=
    mul_nonneg (hp _ (d.maps a ha)) (d.nonneg a ha)
  have hw₁ : ∑ a ∈ d.atoms, w a = 1 := by
    simpa only [mul_one, w] using (d.flatten p (fun _ => 1)).symm.trans
      ((sum_congr rfl (fun i hi => by rw [show
        (∑ a ∈ d.atoms with d.fine a = i, d.weight a * 1) = 1 by
          simpa only [mul_one] using d.norm i hi, mul_one])).trans hp₁)
  have hL : Integrable (fun u => L u * log (L u)) ν :=
    integrable_output_mul_log hs hw hk h.noise_nonneg hb h.support hk₁
  obtain ⟨hy,hY⟩ := integrable_grid_marginal (Z := d.center) hs hw hk₁
  refine ⟨hL,hY,hy,?_⟩
  obtain ⟨hF,hav⟩ := gridScore_mixture hQ hJ hd hw hw₁ hk h.noise_nonneg hk₁ h.support
  obtain ⟨hn,h₁⟩ := cell_kernel_mass hs hk h.noise_nonneg hk₁
  obtain ⟨hq,hq₁,hqm,hcost⟩ := uniform_fiber_reference d.group (V^2) (by positivity)
    hp hp₁ hm h.count
  let r := fun u : X × X => exp (Q^8) + ‖u.1-u.2‖
  let f := gridExponent σ (exp (Q^8)) (exp (-Q)) (X := X)
  have ht := grid_conditional_entropy d.group b r f he (exp_pos J) (exp_pos (J/2))
    hp hp₁ hq hq₁ hn h₁ (fun u => add_nonneg (exp_pos _).le (norm_nonneg _))
  have hqk (j : G) (u : X × X) :
      (∑ i ∈ d.cells with d.group i = j, q i * d.kernel σ i u) ≤
      (∑ i ∈ d.cells with d.group i = j, q i) * (V⁻¹ * exp (f u)) := by
    rw [show (∑ i ∈ d.cells with d.group i = j, q i) = m j from hqm j]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (h.uniform_cells hQ hJ hd hs j u) (hm j).le)
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold q
    rw [(mem_filter.mp hi).2, div_eq_mul_inv, mul_assoc]
  have hl : mixtureDensity d.cells p (d.kernel σ) = L :=
    funext fun u => d.flatten p (fun a => gaussianDifference σ (u.1,d.center a) * d.noise a u)
  simp only [Fintype.card_fin, hl] at ht
  have hi := ht (d.overshoot hcoord hbox h.support) hqk hL hF hY
  have hh : (∑ i ∈ d.cells, p i * log (p i / q i)) = 2 * D * J - Hfine := by
    refine hcost.trans ?_
    rw [log_pow, Nat.cast_ofNat, show log V = D * J by unfold V; rw [log_pow,log_exp],
      mul_assoc]
  change -(∫ u, L u * gridScore Q J u ∂ν) - (∑ i ∈ d.cells, p i * log (p i / q i)) ≤ _ at hi
  rw [hh] at hi
  change (∫ u, L u * gridScore Q J u ∂ν) ≤ -H + 2 * exp (-Q) at hav
  exact le_trans (by linarith only [hav]) hi

end PriceEntropy
