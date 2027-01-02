module

public import Erdos89.PrimitiveSheets
public import Erdos89.SieveWeights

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
    {H : ℝ} {a₁ : WindowData P F X}

/-! ## Simultaneous sieve on rectangles (§31.3) -/

theorem Means.mass (h : Means P U V F T₀ X) (hu : U ⊆ P) :
    (∑ s ∈ U ×ˢ V, topWeight F T₀ X s) ≤ 10*basicCost P U V ∧
    (∑ s ∈ U ×ˢ V, tailWeight F T₀ X s) ≤ 10*basicCost P U V := by
  have hp : 0 ≤ (U.card:ℝ)*V.card := by positivity
  have h₀ := area_le hu V
  have hr := (mul_le_of_le_one_right hp (omega_le T₀)).trans h₀
  have he : lowCost P U V X ≤ basicCost P U V :=
    mul_le_of_le_one_left (hp.trans h₀) (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
  constructor <;> linarith only [h₀,hp,hr,he,(abs_le.mp h.top).2,h.tail]

theorem regular_weights (rm : Room P F H) (hh : Ample P H)
    (ht : UnitDen rm (T₀ ∪ S₀)) (hd : Disjoint T₀ S₀) (hu : U ⊆ P) (hv : V ⊆ P)
    (hp : ∀ T ∈ chunks (Wide.order (truncation X)+1) T₀, price T ≤ L P.card/32)
    (hm : Means P U V F T₀ X) :
    let valid (w : Segment → ℝ) :=
      Wide.Regular (U ×ˢ V) (mark F) S₀ (L P.card/32)
        (allCost H P U V * exp (volume T₀)) w
    valid (topWeight F T₀ X) ∧ valid (tailWeight F T₀ X) := by
  have hf := flat_box rm hh ht hu hv
  have hc : 0 ≤ allCost H P U V := by unfold allCost sheetCost; positivity
  have he := (allCost_lower rm hh U V).trans
    (le_mul_of_one_le_right hc (one_le_exp_iff.mpr (volume_nonneg T₀)))
  have ht' (T) (hT : T ∈ chunks (Wide.order (truncation X)+1) T₀) :
      price T + L P.card/32 ≤ L P.card/16 := by linarith only [hp _ hT]
  refine ⟨⟨?_, fun s _ => (weight_nonneg F T₀ X s).1, (hm.mass hu).1.trans he,
    fun s _ p _ => mark_range _ _ _⟩,⟨?_,fun s _ => (weight_nonneg F T₀ X s).2,
    (hm.mass hu).2.trans he,fun s _ p _ => mark_range _ _ _⟩⟩
  · have h := hf.weigh hd hc (by norm_num : |-(1:ℝ)| ≤ 1)
      (filter_subset _ _ : chunks (Wide.order (truncation X)) T₀ ⊆ T₀.powerset)
      (fun T h => ht' T (mem_chunks.mpr ⟨(mem_chunks.mp h).1,
        (mem_chunks.mp h).2.trans (Nat.lt_succ_self _)⟩)) le_rfl
    have hw : topWeight F T₀ X = fun s =>
        poly (chunks (Wide.order (truncation X)) T₀) (Bonferroni.scale (-1) (mark F s)) :=
      funext fun s => upper_poly _ _ _ _
    rw [hw]
    simp only [one_mul] at h
    exact h
  · have h := hf.weigh hd hc (by norm_num : |(1:ℝ)| ≤ 1)
      (𝒟:=T₀.powersetCard (Wide.order (truncation X)))
      (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
      (fun T h => ht' T (mem_chunks.mpr ⟨(mem_powersetCard.mp h).1,
        by rw [(mem_powersetCard.mp h).2]; exact Nat.lt_succ_self _⟩)) le_rfl
    simp only [one_mul] at h
    exact h

theorem weight_estimates :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)} {U V : Finset ℂ},
      Half F (Main P F (old X)) S₀ → Medium a₁ T₀ → Disjoint T₀ S₀ →
      U ⊆ P → V ⊆ P → Means P U V F T₀ X →
      let estimated (w : Segment → ℝ) :=
        Estimate (∑ s ∈ U ×ˢ V, w s * value F 1 S₀ s)
          (∑ s ∈ U ×ˢ V, w s) (passingRate S₀) (lowCost P U V X)
      estimated (topWeight F T₀ X) ∧ estimated (tailWeight F T₀ X) := by
  have h₁ : ∀ᶠ X : ℝ in atTop, 32*exp (1100000*X) ≤ exp (10000000000000000*X) :=
    by rate_bound
  have h₂ : ∀ᶠ X : ℝ in atTop, 3*(2000000*X+exp (0.4*X)) ≤ exp (1000000*X) :=
    by rate_bound
  filter_upwards [old_top.eventually abundant,trunc_price,h₁,h₂]
    with X ha hp h₁ h₂ P F a₁ S₀ T₀ U V hs hm hd hu hv hl
  let rm := reducedRoom a₁
  let Y := exp (100*old X)
  have sc := (ha a₁.ctx).scale
  have hr := half_range (swap_range _ _ _) hs
  have hl₁ : exp (1100000*X) ≤ L P.card/32 := by
    have h := a₁.ctx.space
    rw [old,← mul_assoc,show (1000000000000:ℝ)*10000 = 10000000000000000 by norm_num] at h
    linarith only [h,h₁]
  have hh := regular_weights rm sc.ample (reduced_units hm sc.high hr) hd hu hv
    (fun T hT => (hp hm _ hT).trans hl₁) hl
  have ht : exp (-Y/3)*exp (volume T₀) ≤ dust 0.4 X := by
    rw [← exp_add,dust,exp_le_exp]
    unfold Y
    rw [high_eq,highMark]
    linarith only [h₂,hm.volume,a₁.large]
  have hcost : exp (-Y/2) * (allCost (exp (3*old X)) P U V * exp (volume T₀)) ≤
      lowCost P U V X := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (allCost_upper rm sc.ample sc.high U V) (exp_pos _).le).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ht (by unfold basicCost; positivity)
  have finish (w : Segment → ℝ)
      (h : Wide.Regular (U ×ˢ V) (mark F) S₀ (L P.card/32)
        (allCost (exp (3*old X)) P U V * exp (volume T₀)) w) :
      Estimate (∑ s ∈ U ×ˢ V, w s * value F 1 S₀ s)
          (∑ s ∈ U ×ˢ V, w s) (passingRate S₀) (lowCost P U V X) := by
    have h' := (h.sieve (rm.interval sc.high hr) a₁.ctx.Lpos.le zero_le_one le_rfl).weaken
      (model_pos ..).le hcost
    simpa only [measure,value,model,one_mul,passingRate] using h'
  exact ⟨finish _ hh.1,finish _ hh.2⟩

theorem joint_hits (hs : D ⊆ P ×ˢ P) :
    Passing.hits (joint F S₀ T₀ P) D =
      ∑ s ∈ D, value F 1 T₀ s * value F 1 S₀ s := by
  have hk : kept F T₀ D ⊆ P ×ˢ P := (filter_subset _ _).trans hs
  rw [Passing.hits,joint,inter_assoc,pass_inter hs,pass_inter hk,← value_sum,kept,sum_filter]
  exact sum_congr rfl fun s _ => by rw [value_pass F T₀,ite_mul,one_mul,zero_mul]

theorem joint_sandwich (hs : D ⊆ P ×ˢ P) (X : ℝ) :
    Passing.hits (joint F S₀ T₀ P) D ≤ (∑ s ∈ D, topWeight F T₀ X s * value F 1 S₀ s) ∧
    (∑ s ∈ D, topWeight F T₀ X s * value F 1 S₀ s) ≤
      Passing.hits (joint F S₀ T₀ P) D + ∑ s ∈ D, tailWeight F T₀ X s * value F 1 S₀ s := by
  rw [joint_hits hs,← sum_add_distrib]
  refine ⟨sum_le_sum fun s _ => ?_,sum_le_sum fun s _ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (weights_point F T₀ X s).2.1 (weights_point F S₀ X s).1
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (weights_point F T₀ X s).2.2 (weights_point F S₀ X s).1

theorem absorb_low :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)}, Medium a₁ T₀ →
      ∀ U V : Finset ℂ, 20 * lowCost P U V X ≤
        passingRate T₀ * (Bounds.error X*Bounds.error X * basicCost P U V) := by
  have hh : ∀ᶠ X : ℝ in atTop, 20 + 2000000*X + 2*exp (0.27*X) ≤ exp (0.4*X) :=
    by rate_bound
  filter_upwards [hh] with X h P F a₁ T₀ hm U V
  unfold lowCost
  rw [← mul_assoc 20,← mul_assoc (passingRate T₀)]
  apply mul_le_mul_of_nonneg_right _ (by unfold basicCost; positivity)
  apply (mul_le_mul_of_nonneg_right (show (20:ℝ) ≤ exp 20 by linarith [add_one_le_exp 20])
    (dust_pos 0.4 X).le).trans
  rw [passingRate,Bounds.error,dust,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [h,hm.volume,a₁.large]

theorem combine_estimates {n t r z q b u v j₀ : ℝ}
    (h₀ : 0 ≤ n) (ht : 0 ≤ t) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hc : 20*z ≤ t*b) (hm : |u - n*t| ≤ 7*z) (hl : v ≤ 2*z)
    (he : Estimate q u r z) {w : ℝ} (he' : Estimate w v r z)
    (hs : j₀ ≤ q ∧ q ≤ j₀ + w) :
    j₀ ≤ r*t*(4*n+b) ∧ r*t*(1/4*n) ≤ j₀ + r*t*b := by
  have hp := mul_nonneg h₀ ht
  constructor
  · apply hs.1.trans (he.upper.trans _)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr
    linarith only [hp,hz,hc,(abs_le.mp hm).2]
  · have hh : r*t*(1/4*n) ≤ r*(0.95*u-z) - r*(1.05*v+z) + r*t*b := by
      rw [mul_assoc,mul_assoc r t b,← mul_sub,← mul_add]
      apply mul_le_mul_of_nonneg_left _ hr
      linarith only [hp,hz,hc,(abs_le.mp hm).1,hl]
    linarith only [hh,hs.2,he.lower,he'.upper]

theorem joint_estimate :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      Medium a₁ T₀ → Disjoint T₀ S₀ →
      approximate P (joint F S₀ T₀ P) (passingRate S₀*passingRate T₀) X := by
  filter_upwards [low_means,weight_estimates,absorb_low]
    with X hm he h P F a₁ S₀ T₀ hs ht hd
  have both (U V : Finset ℂ) (hu : U ⊆ P) (hv : V ⊆ P) :
      let r := passingRate S₀ * passingRate T₀
      let b := Bounds.error X * Bounds.error X * basicCost P U V
      let n := (U.card:ℝ)*V.card
      let j := Passing.hits (joint F S₀ T₀ P) (U ×ˢ V)
      j ≤ r*(4*n+b) ∧ r*(1/4*n) ≤ j + r*b := by
    have hl := hm ht hu hv
    obtain ⟨hq,hr⟩ := he a₁ hs ht hd hu hv hl
    exact combine_estimates (by positivity : 0 ≤ (U.card:ℝ)*V.card) (omega_pos T₀).le
      (omega_pos S₀).le (mul_nonneg (dust_pos ..).le (by unfold basicCost; positivity))
      (h ht U V) hl.top hl.tail hq hr (joint_sandwich (product_subset_product hu hv) X)
  constructor
  · intro U hu V hv
    simpa only [basicCost,mul_assoc] using (both U V hu hv).1
  · intro U hu V hv
    simpa only [basicCost,mul_assoc] using (both U V hu hv).2

/-- The two discriminant branches give the same rotation model. -/
theorem rebox :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (_ : BlockData P F X),
      Bounds.Yields P F X (1 - exp (-0.03*X)) := by
  filter_upwards [windows,large_case,medium_event,joint_estimate,joint_data,model_transfer]
    with X hw hl hm he hd ht P F q
  obtain ⟨a₁⟩ := hw q
  rcases le_total (exp (0.8*X)) (delta F.K) with h|h
  · exact hl a₁ h
  obtain ⟨S₀,hs⟩ := Terminal.select F (L P.card) (exp (100*old X))
  obtain ⟨T₀,hT⟩ := a₁.choice
  have hc := hm a₁ hT h
  exact ht a₁ hs (hd a₁ hs hT hc (he a₁ hs hc (a₁.supplement_disjoint hs hT)))

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
