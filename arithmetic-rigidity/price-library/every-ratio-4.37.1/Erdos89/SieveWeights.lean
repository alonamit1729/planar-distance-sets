module

public import Erdos89.MediumMoments

@[expose] public section

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni
set_option maxHeartbeats 1000000

variable {P U V : Finset ℂ} {D : Finset Segment} {X : ℝ} {F : StableField}
    {S₀ T₀ : Finset (Place F.K)}

/-! ## Nonnegative weights for the high sieve

The first polynomial is an upper bound on passing the medium primes.
The second bounds its error. Both are nonnegative at every segment, so
we can apply the high sieve to each separately. -/

def topWeight (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :=
  upper (truncation X) 1 T (mark F s)

def tailWeight (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :=
  tail (truncation X) 1 T (mark F s)

theorem mark_range (F : StableField) (s : Segment) (p : Place F.K) :
    mark F s p ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark
  split <;> simp

theorem weights_point (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :
    0 ≤ value F 1 T s ∧ value F 1 T s ≤ topWeight F T X s ∧
    topWeight F T X s ≤ value F 1 T s + tailWeight F T X s :=
  upper_sandwich (fun p _ => mark_range F s p) zero_le_one le_rfl _

theorem weight_nonneg (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (s : Segment) :
    0 ≤ topWeight F T X s ∧ 0 ≤ tailWeight F T X s := by
  obtain ⟨h₀,h₁,h₂⟩ := weights_point F T X s
  exact ⟨h₀.trans h₁,by linarith only [h₁,h₂]⟩

theorem weights_sum (F : StableField) (T : Finset (Place F.K)) (X : ℝ) (D : Finset Segment) :
    (∑ s ∈ D, value F 1 T s) ≤ ∑ s ∈ D, topWeight F T X s ∧
    (∑ s ∈ D, topWeight F T X s) ≤
      (∑ s ∈ D, value F 1 T s) + ∑ s ∈ D, tailWeight F T X s := by
  rw [← sum_add_distrib]
  exact ⟨sum_le_sum fun s _ => (weights_point F T X s).2.1,
    sum_le_sum fun s _ => (weights_point F T X s).2.2⟩

structure Means (P U V : Finset ℂ) (F : StableField) (T : Finset (Place F.K)) (X : ℝ) : Prop where
  top : |(∑ s ∈ U ×ˢ V, topWeight F T X s) - (U.card:ℝ)*V.card*passingRate T| ≤
    7*lowCost P U V X
  tail : (∑ s ∈ U ×ˢ V, tailWeight F T X s) ≤ 2*lowCost P U V X

theorem low_means :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)} {U V : Finset ℂ}, Medium a₁ T₀ → U ⊆ P → V ⊆ P →
      Means P U V F T₀ X := by
  filter_upwards [low_moments,trunc_price,medium_rates]
    with X hh hp hr P F a₁ T₀ U V hm hu hv
  obtain ⟨h₁,h₂,h₃⟩ := hr hm
  have he : totalError (fun _ => 1) (mark F) ((U.card:ℝ)*V.card) chance
      (chunks (Wide.order (truncation X)+1) T₀) (U ×ˢ V) ≤ lowCost P U V X := by
    apply (hh a₁ hm (filter_subset _ _) (hp hm) hu hv).trans
    have := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ basicCost P U V by unfold basicCost; positivity)
    unfold WindowData.pointBill lowCost basicCost
    unfold basicCost at this
    linarith only [this]
  have hn : 0 ≤ (U.card:ℝ)*V.card := by positivity
  have h₄ := mul_le_mul h₂ (area_le hu V) hn (dust_pos 0.4 X).le
  have h₅ := mul_le_mul h₃ (area_le hu V) hn (dust_pos 0.4 X).le
  have hl := level_bound (fun _ _ => (chance_pos _).le) zero_le_one le_rfl hn he
  have ht : (∑ s ∈ U ×ˢ V, tailWeight F T₀ X s) ≤ 2*lowCost P U V X := by
    apply le_trans (by simpa only [one_mul,tailWeight,Wide.tail,volume] using hl :
      (∑ s ∈ U ×ˢ V, tailWeight F T₀ X s) ≤ (U.card:ℝ)*V.card*
        exp (exp 1*volume T₀ - Wide.order (truncation X)) + lowCost P U V X)
    unfold lowCost
    linarith only [h₄]
  have ht' := exponential_model (fun _ _ => chance_range _) zero_le_one le_rfl hn
    (fun _ _ => zero_le_one) (fun s _ p _ => mark_range F s p) he
  have hq : |(∑ s ∈ U ×ˢ V, value F 1 T₀ s) - (U.card:ℝ)*V.card*passingRate T₀| ≤
      5*lowCost P U V X := by
    simp only [one_mul] at ht'
    apply ht'.trans
    unfold volume at h₄
    unfold lowCost
    linarith only [h₄,h₅]
  obtain ⟨hs,hs'⟩ := weights_sum F T₀ X (U ×ˢ V)
  refine ⟨abs_le.mpr ?_,ht⟩
  have hc : 0 ≤ lowCost P U V X := mul_nonneg (dust_pos ..).le (hn.trans (area_le hu V))
  constructor <;> linarith only [hs,hs',ht,hc,(abs_le.mp hq).1,(abs_le.mp hq).2]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
