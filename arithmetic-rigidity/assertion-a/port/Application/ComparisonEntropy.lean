module

public import Application.MiddleIncidence
public import Application.EntropyScale
public import Reusable.InformationTheory.ConditionalKL
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The finite comparison estimates in Price (2.5)

The comparison set may be any subset of the ordered pairs of matches in the
middle range. The conditional reference uses independent uniform matches in
any restricted match set containing the support, including the diagonal.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy
namespace MiddleGeometry

variable {G X Ω : Type*} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {M S : G → Finset (X × X)} {T : Finset G} {n K C A : ℝ}
  {s : Finset Ω} {P : Ω → ℝ} {motion : Ω → G} {a b : Ω → X × X}

/-- The mutual information and ambient entropy deficit of the first match.
The two cutoff assumptions eventually hold by `eventually_entropy_scale_conditions`. -/
theorem endpoint_entropy (h : MiddleGeometry M T n K C)
    (hi : Set.InjOn (fun i => (motion i, a i, b i)) s)
    (hm : ∀ i ∈ s, a i ∈ M (motion i) ∧ b i ∈ M (motion i))
    (hp : ∀ i ∈ s, 0 ≤ P i) (hp₁ : ∑ i ∈ s, P i = 1)
    (hsq : ∑ i ∈ s, P i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (ha : 1 ≤ A) (hA : A ≤ log K / 6) (hL : 12 * log (2 * log (2 * n)) ≤ log K) :
    let p := fun y => ∑ i ∈ s with a i = y, P i
    let deficit := ∑ y, p y * log (n ^ 2 * p y)
    finsetMutualInfo univ p ≤ deficit ∧
      deficit ≤ (4 + 2 * log (40 * C ^ 2) + √(40 * C ^ 2)) * A := by
  intro p deficit
  have hun (i) (_ : i ∈ s) : a i ∈ (univ : Finset (X × X)) := mem_univ _
  have hprod : (univ : Finset (X × X)) = (univ : Finset X) ×ˢ univ := by ext; simp
  have hsize : (((univ : Finset X) ×ˢ (univ : Finset X)).card : ℝ) = n ^ 2 := by
    rw [← hprod, card_univ, h.area]
  have hn : 0 < n := by linarith [h.size]
  have hK : 1 ≤ K := by linarith [h.cutoff]
  have hl := one_le_log_twice h.size
  have hd : 1 ≤ 40 * C ^ 2 := by nlinarith [h.constant]
  have hcd := one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (zero_le_one.trans ha)) hd
  constructor
  · have hpn : ∀ y ∈ univ, 0 ≤ p y :=
      fun y _ => sum_nonneg fun i hi' => hp i (mem_filter.mp hi').1
    have hpu : ∑ y, p y = 1 := (sum_fiberwise_of_maps_to hun P).trans hp₁
    have hh := finsetMutualInfo_le_sum_mul_log_mul hpn hpu hprod.subset
    rwa [hsize] at hh
  · apply le_trans _ (entropy_scale hd h.size hK ha hA hL)
    refine sum_fiberwise_mul_log_le_of_card_preimage_le hp hp₁ hun (by positivity)
      (by nlinarith [h.size]) hcd (by norm_num) (by positivity) hsq ?_
    intro E _
    rw [show (2 : ℝ) * (3 / 8) = 3 / 4 by norm_num]
    exact h.first_match_preimage_le hi hm E

/-- All of (2.5) with explicit constants under the two geometric incidence inputs.
Here `S g` may be obtained by intersecting the full matches with any endpoint square.
The full pair law is pushed forward to the match pair in each motion fibre. -/
theorem comparison_entropy (h : MiddleGeometry M T n K C)
    (hi : Set.InjOn (fun i => (motion i, a i, b i)) s)
    (hs : ∀ g, S g ⊆ M g)
    (hm : ∀ i ∈ s, a i ∈ S (motion i) ∧ b i ∈ S (motion i))
    (hp : ∀ i ∈ s, 0 ≤ P i) (hp₁ : ∑ i ∈ s, P i = 1)
    (hsq : ∑ i ∈ s, P i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (ha : 1 ≤ A) (hA : A ≤ log K / 6) (hL : 12 * log (2 * log (2 * n)) ≤ log K) :
    let B := n ^ 3 * log (2 * n)
    let m := fun g => ∑ i ∈ s with motion i = g, P i
    let law := fun g y => (∑ i ∈ s with motion i = g ∧ (a i, b i) = y, P i) / m g
    let marginal := ∑ g, m g * log (m g / (((S g).card : ℝ) ^ 2 / B))
    let cond := ∑ g, m g * ∑ y ∈ S g ×ˢ S g,
      law g y * log (law g y / (((S g).card : ℝ)⁻¹ * ((S g).card : ℝ)⁻¹))
    let p := fun y => ∑ i ∈ s with a i = y, P i
    let deficit := ∑ y, p y * log (n ^ 2 * p y)
    (∀ g, 0 < m g → ∑ y ∈ S g ×ˢ S g, law g y = 1) ∧
      -log (80 * C ^ 2) ≤ marginal ∧ marginal ≤ A ∧
      0 ≤ cond ∧ cond ≤ A + log (80 * C ^ 2) ∧ marginal + cond ≤ A ∧
      finsetMutualInfo univ p ≤ deficit ∧
      deficit ≤ (4 + 2 * log (40 * C ^ 2) + √(40 * C ^ 2)) * A := by
  have hn : 0 < n := by linarith [h.size]
  have hl := one_le_log_twice h.size
  have hc := h.constant
  have ht := paired_fiber_entropy_bounds (t := univ) (f := motion) (z := fun i => (a i, b i))
    hp hp₁ (fun _ _ => mem_univ _) (fun i hmem _ => mem_product.mpr (hm i hmem))
    (fun i hi' _ j hj' _ he he' => hi hi' hj' (Prod.ext he he'))
    (by positivity) (exp_pos A) (by positivity) (h.sum_sq_le hs) hsq
  simp only [log_exp, mem_univ, forall_const] at ht
  obtain ⟨hw, h₁, h₂, h₃, h₄, h₅⟩ := ht
  exact ⟨hw, h₁, h₂, h₃, h₄, h₅, h.endpoint_entropy hi
    (fun i hmem => ⟨hs _ (hm i hmem).1, hs _ (hm i hmem).2⟩) hp hp₁ hsq ha hA hL⟩

end MiddleGeometry
end PriceEntropy
