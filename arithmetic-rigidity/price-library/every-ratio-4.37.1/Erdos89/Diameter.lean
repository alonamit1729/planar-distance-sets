module

public import Erdos89.Crop

@[expose] public section

/-!
# Diameter propagation up the flag

All rows tracked by the same tuple of cells are treated on a single set.
In particular the induction hypothesis is applied only once per dimension.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

variable {α : Type*} [DecidableEq α] {F : ℂ → α}

def multiplierCost (q : ℝ) := 1+exp (level q 1)
def diameterCost (q : ℝ) (ι : Type*) [Fintype ι] :=
  (3:ℝ)^(Fintype.card ι)*2*gapFactor q

theorem diameter_ge (q : ℝ) (ι : Type*) [Fintype ι] : 1 ≤ diameterCost q ι :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (level_pos ..).le))

theorem Family.propagate (ha : Family P q a E G) (h : Regime P q C)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 9))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 10)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ diameterCost q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := diameterCost q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (diameter_ge ..)
    have hm' : D ≤ exp (level q 10) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(gapFactor q*d)) f := by
      have hp : 0 < gapFactor q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      apply ha.long_edges h hs hv hc _ hu hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < gapFactor q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(gapFactor q*d)) =
      diameterCost q ι * diameterCost q ι ^ I.card by unfold d diameterCost;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)


theorem Size.tracking_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    multiplierCost q ^ I.card * (3^I.card * 2) ≤ exp (level q 10) := by
  have h₁ : multiplierCost q ≤ exp (level q 3) := by
    unfold multiplierCost
    cap_bound
    rw [max_eq_right (level_pos ..).le]
    linarith [h.step (show (1:ℝ)+1 ≤ 3 by norm_num),h.size,
      h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]
  have h₂ := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₃ := hs.power h I 3
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold multiplierCost; positivity) h₁ I.card) (by positivity))
  cap_bound
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 3+1 by norm_num),
    h.step (show (3:ℝ)+1+1 ≤ 10 by norm_num)]

theorem Size.diameter_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    diameterCost q ι ^ I.card ≤ exp (level q 12) := by
  have h₁ : diameterCost q ι ≤ exp (level q 11) := by
    have h₂ := hs.pow h univ (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    rw [card_univ] at h₂
    unfold diameterCost gapFactor
    cap_bound
    linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
      h.level_mono (show (2:ℝ) ≤ 10 by norm_num),
      h.step (show (10:ℝ)+1 ≤ 11 by norm_num)]
  exact (pow_le_pow_left₀ (zero_le_one.trans (diameter_ge ..)) h₁ I.card).trans
    ((hs.power h I 11).out (h.level_mono (by norm_num)))

theorem Size.crop_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    (I.card:ℝ)*(Fintype.card ι * (exp (-5*q)*P.card)) ≤ exp (-4*q)*P.card := by
  rw [← mul_assoc (Fintype.card ι:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht := hs.sub I
  unfold Size at hs
  cap_bound
  linarith [h.ge]

end Erdos89.Scale
