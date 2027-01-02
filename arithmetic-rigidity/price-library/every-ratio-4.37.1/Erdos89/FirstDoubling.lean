module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.CutPlaces

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField
set_option linter.unusedSectionVars false
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

theorem price_estimate (C : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n →
      Levels.price P C (exp (10*b*W n)^4) (exp (b*W n)) (exp (2*b*W n)) (exp (10*b*W n))
        ≤ exp (0.1*W n)*n^3 := by
  have hr : ∀ᶠ x in atTop,
      128*C*(4*(10*b*x)) + exp (b*x)*(2*(exp (2*b*x)^2*21*(C*exp (1*x)/exp (10*b*x))))
        ≤ exp (0.1*x) := by
    rate_bound
  filter_upwards [tendsto_W.eventually hr,eventually_ge_atTop 1] with n hr hn P hP
  subst n
  rw [one_mul,expW hn] at hr
  unfold Levels.price Local.scale
  rw [log_pow,log_exp]
  push_cast
  convert mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ (P.card:ℝ)^3) using 1 <;>
    first | rfl | ring

theorem loss_estimate (C : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ exp (W n / 100) →
      Levels.loss P C (exp (10*b*W n)^4) (exp (b*W n)) (exp (2*b*W n)) (exp (10*b*W n))
        ≤ exp (-0.1*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, exp (b*x) / exp (2*b*x) + 2*exp (-0.19*x) ≤ exp (-0.1*x) := by
    rate_bound
  filter_upwards [tendsto_W.eventually hr,price_estimate C hb,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hr hc hx hn P hP hp
  subst n
  have he := root_price (b := 0.19) hn hp (hc P rfl) hx (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (sq_nonneg (P.card:ℝ)))
  unfold Levels.loss
  rw [add_mul,mul_assoc 2 (exp (-0.19*W P.card))]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))

theorem small_lists (hA : 1 ≤ A) (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ {P : Finset ℂ}, P.card = n → ratio P ≤ exp (W n / 100) →
      ∀ {F : StableField}, (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W n)) →
      (I.card:ℝ) ≤ exp ((A+1)*W n) ∧
      ∀ {i : Bool} (X : Axis P F i), ∃ D, Lists X id I D (exp (83*(A+1)*W n)) ∧
        ((P.offDiag \ D).card:ℝ) ≤ exp (-0.1*W n)*n^2 := by
  have hb : 1 ≤ A+1 := by linarith
  have hi : ∀ᶠ x in atTop, (exp (A*x)+1)*(100*x^3)+100*x^3 ≤ exp ((A+1)*x) := by
    rate_bound
  have hl : ∀ᶠ x in atTop, exp (2*(A+1)*x)*exp (10*(A+1)*x)^8*9 ≤ exp (83*(A+1)*x) := by
    rate_bound
  filter_upwards [tendsto_W.eventually hi,tendsto_W.eventually hl,
    tendsto_W.eventually (grows (by linarith : 0 < 10*(A+1)) 1024),
    loss_estimate C hb,eventually_ge_atTop 1] with n hi hl hz he hn P hP hp F hf I hu
  subst n
  have h₁ := Small.small_size (multiplicity I) (by positivity) hu (exp_pos _).le
  have h₂ : (I.card:ℝ) + Module.finrank ℚ F.K ≤ exp ((A+1)*W P.card) :=
    le_trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hf (by positivity))) hf) hi
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans h₂,?_⟩
  intro i X
  have hr : Regular P C (exp (10*(A+1)*W P.card)^4) :=
    ⟨hC,hc,hn,le_trans (by norm_num : (2:ℝ) ≤ 1024^4)
      (pow_le_pow_left₀ (by norm_num) hz _)⟩
  obtain ⟨D,hD,h⟩ := simultaneous hr X id h₂ (exp_pos (2*(A+1)*W P.card)) hz le_rfl
  exact ⟨D,⟨hD.off,fun i hi => (hD.finite i hi).trans hl,
    hD.arch.trans (pow_le_pow_left₀ (by positivity) hl _)⟩,h.trans (he P rfl hp)⟩
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField
set_option linter.unusedSectionVars false
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

theorem list_power (hg : 0 < γ) (ha : 0 < a) :
    ∀ᶠ x in atTop, ∀ m : ℕ, (m:ℝ) ≤ exp (2*γ*x) →
      exp (a*x)^m ≤ big (6*γ) x := by
  have hr : ∀ᶠ x in atTop, exp (2*γ*x) * (a*x) ≤ exp (6*γ*x) := by rate_bound
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with x hx hx' m hm
  rw [big,← exp_nat_mul,exp_le_exp]
  exact le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) hx

def vectorCount (F : StableField) (a γ x : ℝ) :=
  big (6*γ) x * (Small.patternLimit (exp (a*x)) (exp (2*γ*x)) (exp (83*a*x)) *
    (exp (83*a*x)^Module.finrank ℚ F.K * unitLimit F))

theorem vector_power (hg : 0 < γ) (ha : 0 < a) (hb : 6*γ < b) :
    ∀ᶠ x in atTop, ∀ F : StableField, (Module.finrank ℚ F.K : ℝ) ≤ 100*x^3 →
      2 * vectorCount F a γ x ^ 2 ≤ big b x := by
  have hr : ∀ᶠ x in atTop, 100*x^3 ≤ exp (2*γ*x) := by rate_bound
  have hs : ∀ᶠ x in atTop, exp (2*γ*x)+1 ≤ exp (6*γ*x) := by
    rate_bound
    all_goals constructor <;> linarith
  filter_upwards [list_power hg ha,list_power hg (show 0 < 83*a by positivity),hr,hs,
    grows (show 0 < 83*a by positivity) (2*exp 1+1),big_ge (show 0 < 6*γ by positivity) 2,
    big_pow hb 13] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ F hf
  have hq := Nat.floor_le (exp_pos (2*γ*x)).le
  have h₈ : (↑(⌊exp (2*γ*x)⌋₊+1) : ℝ) ≤ big (6*γ) x := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left hq 1).trans
      (h₄.trans (by unfold big; linarith [add_one_le_exp (exp (6*γ*x))]))
  have h₉ := h₂ _ (hf.trans h₃)
  have hu : unitLimit F ≤ big (6*γ) x :=
    (pow_le_pow_left₀ (by positivity) h₅ _).trans h₉
  have hb' : 0 ≤ big (6*γ) x := (big_one _ _).trans' zero_le_one
  apply le_trans _ h₇
  let T := big (6*γ) x
  have ht : T^13 = T * (T * (T*T*T * (T*T)))^2 := by ring
  rw [ht]
  unfold vectorCount Small.patternLimit
  exact mul_le_mul h₆ (pow_le_pow_left₀ (by unfold unitLimit big; positivity)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (mul_le_mul h₈ (h₁ _ hq) (by positivity) hb')
        (h₂ _ hq) (by positivity) (mul_nonneg hb' hb'))
        (mul_le_mul h₉ hu (by unfold unitLimit; positivity) hb') (by unfold unitLimit; positivity)
        (mul_nonneg (mul_nonneg hb' hb') hb')) hb') _) (sq_nonneg _) hb'

theorem deletion_power (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in atTop, ∀ n : ℝ,
      4 * (exp (-0.0005*x)*n^2 + (exp (-0.1*x)*n^2 + exp (-e*x)*n^2)) ≤
      exp (-d*x)*n*n := by
  let d := min 0.0001 (e/2)
  have hd : d ≤ 0.0001 := min_le_left _ _
  have hd' : d ≤ e/2 := min_le_right _ _
  have hr : ∀ᶠ x in atTop, 4*(exp (-0.0005*x)+(exp (-0.1*x)+exp (-e*x))) ≤ exp (-d*x) := by
    rate_bound
    all_goals repeat' first | constructor | linarith
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hr] with x h n
  convert mul_le_mul_of_nonneg_right h (sq_nonneg n) using 1 <;> first | rfl | ring
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField
set_option linter.unusedSectionVars false
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

open scoped Pointwise

/-- Chapter 17. The subset has small difference set without a height,
integrality or discriminant hypothesis. -/
theorem first_doubling (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ exp (W n / 100) →
    ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 →
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ exp (-d*W n)*n ∧ ((V - V).card:ℝ) ≤ n * big b (W n) := by
  let γ := min 0.001 (b/7)
  have hg : 0 < γ := by unfold γ; positivity
  have hu : 6*γ < b := by linarith [show γ ≤ b/7 from min_le_right _ _]
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨A,hA,hl⟩ := all_large hg (min_le_left _ _)
  obtain ⟨e,he,hs⟩ := all_small (show (0:ℝ) < 0.1 by norm_num) hA hg
  obtain ⟨d,hd,hloss⟩ := deletion_power he
  have ha : 0 < A+1 := by linarith
  refine ⟨d,hd,?_⟩
  filter_upwards [hl,region_first C hc hC,tendsto_W.eventually hs,
    small_lists hA hC (by linarith),tendsto_W.eventually hloss,
    tendsto_W.eventually (vector_power hg ha hu),tendsto_W.eventually (eventually_ge_atTop 0),
    eventually_ge_atTop 1] with n hl hr hs hi hloss hv hw hn P hP hp F hF hf
  subst n
  let X := Axis.original hF false
  obtain ⟨G,hG⟩ := cover_all X
  let I := G.filter fun i => (prime i:ℝ) ≤ exp (A*W P.card)
  let O := G.filter fun i => ¬(prime i:ℝ) ≤ exp (A*W P.card)
  have hO : ∀ i ∈ O, exp (A*W P.card) ≤ (prime i:ℝ) := fun i h =>
    (not_le.mp (mem_filter.mp h).2).le
  have hI : ∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W P.card) := fun i h => (mem_filter.mp h).2
  have hc : G ⊆ I ∪ O := le_of_eq (filter_union_filter_not_eq _ _).symm
  obtain ⟨E,hE,h₃,ho⟩ := hl P rfl hp hF hf O hO X
  obtain ⟨hu,hi⟩ := hi rfl hp hf I hI
  obtain ⟨D,hD,h₁⟩ := hi X
  have hf' := hs (hr P rfl hp _ le_rfl) hF hf I hI X
  obtain ⟨V,hV,hv₁,hv₂⟩ := doubling_step hG hc hD (one_le_exp_iff.mpr (by positivity))
    h₁ hf' (one_le_exp_iff.mpr (by positivity)) hu ho hE h₃
  have hpos : (0:ℝ) < P.card := by positivity
  refine ⟨V,hV,(mul_le_mul_iff_left₀ hpos).mp (hv₁.trans (hloss _)),
    (mul_le_mul_iff_left₀ hpos).mp (hv₂.trans ?_)⟩
  have hd' : (distinctDistances P:ℝ) ≤ P.card := (count_dist hn hp).trans
    (div_le_self hpos.le (one_le_exp_iff.mpr (by positivity)))
  change 2 * ((distinctDistances P:ℝ) * vectorCount F (A+1) γ (W P.card)) ^ 2 ≤ _
  rw [mul_pow]
  calc
    _ ≤ 2 * ((P.card:ℝ)^2 * vectorCount F (A+1) γ (W P.card)^2) := by gcongr
    _ = 2 * vectorCount F (A+1) γ (W P.card)^2 * (P.card:ℝ)^2 := by ring
    _ ≤ big b (W P.card) * (P.card:ℝ)^2 := mul_le_mul_of_nonneg_right (hv F hf) (by positivity)
    _ = _ := by ring
end Erdos89.Growth

end
