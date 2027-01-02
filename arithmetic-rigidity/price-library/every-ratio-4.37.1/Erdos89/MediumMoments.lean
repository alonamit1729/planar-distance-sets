module

public import Erdos89.WindowSpectrum

@[expose] public section

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni
set_option maxHeartbeats 1000000

variable {P U V : Finset ℂ} {X : ℝ} {F : StableField}
    {p₀ : Place F.K} {S₀ : Finset (Place F.K)} {m : ℕ} {x y : ℂ} {s : Segment}

/-! ## Joint control of the moments at intermediate primes -/

theorem sample_of_unit (hx : x ∈ F.K) (hy : y ∈ F.K)
    (hx' : dil m x ∈ integral F) (hy' : dil m y ∈ integral F)
    (hm : 0 < m) (hu : ¬prime p₀ ∣ m) :
    sample F (dil m) (dil m) (x,y) p₀ = mark F (x,y) p₀ := by
  have ht : Descent.step F (m:ℂ) p₀ = 0 := by
    rw [step_nat p₀ hm]
    have := mt (natural_order p₀ hm.ne').mp hu
    omega
  have e : Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀ := by
    unfold Hit vec
    simp only [dil,← mul_sub]
    by_cases he : y-x = 0
    · simp [he]
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [or_iff_right (mul_ne_zero h he),or_iff_right he,
      step_mul (natCast_mem F.K _) (F.K.sub_mem hy hx) h he,ht,zero_add]
  unfold sample mark
  simp only [label_mark hx' hy',e]

theorem unit_collision {α β : Type} (r₁ : α → ℂ) (r₂ : β → ℂ) (x : α × β) :
    collision (F:=F) 1 r₁ r₂ x = 1 := by
  unfold collision
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]

namespace WindowData
variable (a₁ : WindowData P F X)

theorem usable_unit (hp : p₀ ∉ a₁.exceptSet) : ¬prime p₀ ∣ a₁.mult :=
  fun h => hp ((a₁.except_iff _).mpr (h.trans a₁.mult_dvd))

theorem low_mark (hp : p₀ ∉ a₁.exceptSet) (hs : s ∈ P ×ˢ P) :
    sample F (dil a₁.mult) (dil a₁.mult) s p₀ = mark F s p₀ := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact sample_of_unit (a₁.ctx.room.field hx) (a₁.ctx.room.field hy)
    (multiply_iff.mp (a₁.all_pt _ hx)) (multiply_iff.mp (a₁.all_pt _ hy))
    a₁.mult_pos (a₁.usable_unit hp)

theorem low_monomial (hs : ∀ p ∈ S₀, p ∉ a₁.exceptSet) (hu : U ⊆ P) (hv : V ⊆ P) :
    (∑ s ∈ U ×ˢ V, (1:ℝ) * ∏ p ∈ S₀, mark F s p) =
      incidence (attachI 1 S₀) U (dil a₁.mult) V (dil a₁.mult) := by
  apply sum_congr rfl
  intro s h
  rw [← (free_unit S₀).product,unit_collision]
  exact congrArg ((1:ℝ) * ·) (prod_congr rfl fun p hp =>
    (a₁.low_mark (hs _ hp) (product_subset_product hu hv h)).symm)

theorem low_error (hs : ∀ p ∈ S₀, p ∉ a₁.exceptSet) (hu : U ⊆ P) (hv : V ⊆ P) :
    |(∑ s ∈ U ×ˢ V, (1:ℝ) * ∏ p ∈ S₀, mark F s p) -
        (U.card:ℝ)*V.card * ∏ p ∈ S₀, chance p| ≤
      Wide.prob S₀ * ∑ χ ∈ novel 1 S₀, billAt U (dil a₁.mult) V (dil a₁.mult) χ := by
  rw [a₁.low_monomial hs hu hv]
  have he : incidence (F:=F) 1 U (dil a₁.mult) V (dil a₁.mult) = (U.card:ℝ)*V.card := by
    simp [incidence,unit_collision,card_product]
  have h := extra_bound (A₁:=U) (B₁:=V) (r₁:=dil a₁.mult) (r₂:=dil a₁.mult) 1 S₀
  rw [he,sizeI_one,inv_one,one_mul] at h
  exact h
end WindowData

theorem low_moments :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {T₀ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))}
      {U V : Finset ℂ}, Medium a₁ T₀ → 𝒯 ⊆ T₀.powerset →
      (∀ T ∈ 𝒯, price T ≤ exp (1100000*X)) → U ⊆ P → V ⊆ P →
      totalError (fun _ => 1) (mark F) ((U.card:ℝ)*V.card) chance 𝒯 (U ×ˢ V) ≤
        exp (volume T₀ - exp X) * (WindowData.pointBill X P * (U.card+V.card)) := by
  filter_upwards [eligible_card] with X hc P F a₁ T₀ 𝒯 U V hm ht hl hu hv
  have hs : ∀ T ∈ 𝒯, ∀ p ∈ T, p ∉ a₁.exceptSet :=
    fun T hT p hp => (hm.test _ (mem_powerset.mp (ht hT) hp)).1
  let 𝒳 := 𝒯.biUnion (novel (F:=F) 1)
  have he : ∀ χ ∈ 𝒳, a₁.Eligible χ := by
    intro χ hχ
    obtain ⟨T,hT,hχ'⟩ := mem_biUnion.mp hχ
    have hh := (mem_sdiff.mp hχ').1
    rw [attachI,one_mul] at hh
    exact ⟨_,packet_valid (hs T hT) 1,(packet_log _).le.trans (hl T hT),hh⟩
  apply (sum_le_sum fun T hT => a₁.low_error (hs T hT) hu hv).trans
  rw [reverse_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (a₁.tone_pair he (hc a₁ he) hu hv) (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right
    (novel_mass ht (fun _ h => (hm.test _ h).2.1.le) hχ) (bill_nonneg _)

/-- The extra list has total reciprocal mass only linear in X.
One odd truncation of exponentially greater degree suffices. -/
def truncation (X : ℝ) := ⌈exp (0.6*X)⌉₊

abbrev basicCost (P U V : Finset ℂ) := (P.card:ℝ) * ((U.card:ℝ)+V.card)
abbrev lowCost (P U V : Finset ℂ) (X : ℝ) := dust 0.4 X * basicCost P U V

theorem area_le (hu : U ⊆ P) (V : Finset ℂ) : (U.card:ℝ)*V.card ≤ basicCost P U V :=
  mul_le_mul (Nat.cast_le.mpr (card_le_card hu)) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem trunc_price :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)}, Medium a₁ T₀ →
      ∀ T ∈ chunks (Wide.order (truncation X)+1) T₀, price T ≤ exp (1100000*X) := by
  have he : ∀ᶠ X : ℝ in atTop,
      (2*(exp (0.6*X)+1)+201)*exp (1000000*X) ≤ exp (1100000*X) := by rate_bound
  filter_upwards [he] with X h P F a₁ T₀ hm T hT
  obtain ⟨ht,hk⟩ := mem_chunks.mp hT
  have hc : (T.card:ℝ) ≤ Wide.order (truncation X) := Nat.cast_le.mpr (Nat.le_of_lt_succ hk)
  rw [Wide.order,truncation] at hc
  push_cast at hc
  apply (sum_le_sum (fun p hp => (hm.test p (ht hp)).2.2)).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [hc,Nat.ceil_lt_add_one (exp_pos (0.6*X)).le]

theorem medium_rates :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)}, Medium a₁ T₀ →
      exp (volume T₀ - exp X) * (2*Initial.budget X) ≤ dust 0.4 X ∧
      exp (exp 1 * volume T₀ - Wide.order (truncation X)) ≤ dust 0.4 X ∧
      ∑ p ∈ T₀, chance p ^ 2 ≤ dust 0.4 X := by
  have he : ∀ᶠ X : ℝ in atTop,
      2000000*X + 1 + 33*exp (0.00001*X) + exp (0.4*X) ≤ exp (1*X) := by rate_bound
  have he' : ∀ᶠ X : ℝ in atTop, 6000000*X + exp (0.4*X) ≤ exp (0.6*X) := by rate_bound
  filter_upwards [he,he'] with X h h' P F a₁ T₀ hm
  rw [one_mul] at h
  have hv : volume T₀ ≤ 2000000*X := by linarith only [hm.volume,a₁.large]
  have h1 : exp (volume T₀ - exp X) * (2*Initial.budget X) ≤ dust 0.4 X := by
    apply le_trans (b := exp (volume T₀ - exp X) * (exp 1 * Initial.budget X))
    · unfold Initial.budget
      gcongr
      linarith [add_one_le_exp 1]
    rw [Initial.budget,← exp_add,← exp_add,dust,exp_le_exp]
    linarith only [hv,h]
  refine ⟨h1,?_,?_⟩
  · rw [Wide.order,truncation,dust,exp_le_exp]
    push_cast
    have hh := mul_le_mul_of_nonneg_right exp_one_lt_three.le (volume_nonneg T₀)
    linarith only [hh,hv,h',Nat.le_ceil (exp (0.6*X)),exp_pos (0.6*X)]
  calc
    _ ≤ ∑ p ∈ T₀, chance p * exp (-exp X) := sum_le_sum fun p hp => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (p_cost (hm.test _ hp).2.1.le) (chance_pos _).le
    _ ≤ exp (volume T₀) * exp (-exp X) := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      unfold volume
      linarith [add_one_le_exp (∑ p ∈ T₀, chance p)]
    _ ≤ dust 0.4 X := by
      rw [← exp_add,dust,exp_le_exp]
      linarith only [hv,h,exp_pos (0.00001*X)]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
