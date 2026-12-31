module

public import Reusable.InformationTheory.ConditionalMixture
public import Reusable.MeasureTheory.BoxDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional entropy comparison without decoding a coarse grid label

Use a probability density on the first observation with exponential tails
around each coarse cube. Average these densities with the actual coarse
label weights. No boundary event occurs in the statement.
-/

public section

open MeasureTheory InformationTheory Real Finset

namespace PriceEntropy

variable {ι G X I : Type*} [Fintype G] [DecidableEq G] [Fintype I]
  [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {s : Finset ι} {p q : ι → ℝ} {k : ι → X × X → ℝ}
  {l a : ℝ} {coords : X → I → ℝ}

/-- Convert the uniform-cell bound, grouped by coarse and direction labels,
into a lower bound for joint entropy minus first-coordinate entropy. `l` is
the coarse side and `a` the tail length. `r` bounds the coordinate overshoot
of the first observation on the support of a reference group. The input
charge is the exact divergence of the two finite laws. -/
theorem grid_conditional_entropy (g : ι → G) (b : G → I → ℝ) (r f : X × X → ℝ)
    (he : MeasurePreserving coords μ volume) (hl : 0 < l) (ha : 0 < a)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 < q i) (hq₁ : ∑ i ∈ s, q i = 1)
    (hk : ∀ i ∈ s, ∀ u, 0 ≤ k i u) (hk₁ : ∀ i ∈ s, (∫ u, k i u ∂μ.prod μ) = 1)
    (hr : ∀ u, 0 ≤ r u) :
    let P := mixtureDensity s p k
    let L := fun x => ∫ y, P (x,y) ∂μ
    let m := fun j => ∑ i ∈ s with g i = j, q i
    let Q := fun j u => ∑ i ∈ s with g i = j, q i * k i u
    let F := fun u => f u + Fintype.card I * (log (1 + 2*a/l) + r u / a)
    (∀ j u, 0 < Q j u → ∀ d, b j d - r u ≤ coords u.1 d ∧
      coords u.1 d ≤ b j d + l + r u) →
    (∀ j u, Q j u ≤ m j * ((l ^ Fintype.card I)⁻¹ * exp (f u))) →
    Integrable (fun u => P u * log (P u)) (μ.prod μ) →
    Integrable (fun u => P u * F u) (μ.prod μ) →
    Integrable (fun x => L x * log (L x)) μ →
    -(∫ u, P u * F u ∂μ.prod μ) - (∑ i ∈ s, p i * log (p i / q i)) ≤
      -(∫ u, P u * log (P u) ∂μ.prod μ) + ∫ x, L x * log (L x) ∂μ := by
  intro P L m Q F hs hb hi hf hL
  let d := fun j x => boxDensity l a (b j) (coords x)
  let D := fun x => ∑ j, m j * d j x
  have hd (j x) : 0 < d j x := (boxDensity_spec hl ha (b j)).2.1 _
  have h₁ (j) : (∫ x, d j x ∂μ) = 1 := by
    have h := (boxDensity_spec hl ha (b j)).1
    have hi : Integrable (boxDensity l a (b j)) (Measure.map coords μ) := by
      rw [he.map_eq]
      exact integrable_of_integral_eq_one h
    rw [← integral_map he.aemeasurable hi.aestronglyMeasurable, he.map_eq]
    exact h
  have hm (j) : 0 ≤ m j := sum_nonneg fun i hi => (hq i (mem_filter.mp hi).1).le
  have hm₁ : ∑ j, m j = 1 := (sum_fiberwise_of_maps_to (t := univ) (s := s)
    (fun i _ => mem_univ (g i)) q).trans hq₁
  have hD (x) : 0 < D x := by
    have hpos : ∃ j, 0 < m j := by
      by_contra! h
      have ht := sum_nonpos (s := univ) (fun j _ => h j)
      rw [hm₁] at ht
      exact one_pos.not_ge ht
    obtain ⟨j,hp⟩ := hpos
    have hj := mem_univ j
    exact (mul_pos hp (hd j x)).trans_le (single_le_sum
      (f := fun j => m j * d j x) (fun j _ => mul_nonneg (hm j) (hd j x).le) hj)
  have hD₁ : (∫ x, D x ∂μ) = 1 := by
    have hid (j) (_ : j ∈ univ) := (integrable_of_integral_eq_one (h₁ j)).const_mul (m j)
    unfold D
    rw [integral_finsetSum _ hid]
    simpa only [integral_const_mul, h₁, mul_one] using hm₁
  refine conditional_entropy_mixture_ge hp hp₁ hq hk hk₁ hD hD₁ ?_ hi hf hL
  refine ae_of_all _ fun u _ => ?_
  have heq : mixtureDensity s q k u = ∑ j, Q j u :=
    (sum_fiberwise_of_maps_to (t := univ) (s := s) (fun i _ => mem_univ (g i))
      (fun i => q i * k i u)).symm
  rw [heq]
  unfold D
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases h : 0 < Q j u
  · have h' := (boxDensity_spec hl ha (b j)).2.2 (coords u.1) (r u) (hr u) (hs j u h)
    refine (hb j u).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hm j)
    refine (mul_le_mul_of_nonneg_right h' (exp_pos (f u)).le).trans_eq ?_
    unfold F d
    rw [exp_add, mul_assoc, mul_comm (exp _) (exp (f u))]
  · exact (not_lt.mp h).trans (mul_nonneg (mul_nonneg (hm j) (hd _ _).le) (exp_pos _).le)

end PriceEntropy
