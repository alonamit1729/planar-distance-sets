module

public import Erdos89.Observable

@[expose] public section

/-!
# Outside a narrow strip the quotient of endpoints predicts the slope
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

theorem ratio_approx {x y t : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ}
    (h : 1024*(n:ℝ)*‖y-t*x‖ ≤ ‖y‖) : Approx n (y/x) t := by
  refine ⟨div_ne_zero hy hx,?_⟩
  rw [norm_sub_rev,div_sub' hx,mul_comm x t,norm_div,norm_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

theorem Large.outer_size (h : Large N q C) :
    1024*(precision (firstLevel q):ℝ)*
      (1 + exp (level q 1) + exp (2*level q 14)) ≤ exp (4*level q 14) := by
  have hr : Range q (firstLevel q) := ⟨le_rfl,h.first⟩
  have ht : Cap (precision (firstLevel q)) (400*firstLevel q) := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    linarith [h.round hr,exp_pos (400*firstLevel q)]
  cap_bound
  simp only [max_def]
  split_ifs <;> linarith [h.first_small,h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.step (show (1:ℝ)+1 ≤ 14 by norm_num)]

def exterior (a : ι → Coordinate P) (f : ι → ℂ) (S : Finset ℂ) (q : ℝ) (x : ℂ) (s : ℝ) :=
  S.filter fun y => exp (4*level q 14)*s ≤ ‖along a f y-along a f x‖

theorem State.outer (hs : State a I q S G v) (h : Large N q C)
    (hf : f ∈ rows (insert i I)) (hu : U ⊆ S) (hx : x ∈ U)
    (hp : 0 < osc a U f) {z : Comparison} (hz : z ∈ all S)
    (hg : G (ofPair z)) (hv : Visible P U q (ofPair z))
    (h₁ : z.1 ∈ exterior a f S q x (osc a U f) ×ˢ U)
    (h₂ : z.2 ∈ exterior a f S q x (osc a U f) ×ˢ U) :
    Approx (precision (firstLevel q))
      ((along a f z.2.1-along a f x)/(along a f z.1.1-along a f x)) ((a i).slope (ofPair z)) := by
  obtain ⟨h₁',h₁⟩ := mem_product.mp h₁
  obtain ⟨h₂',h₂⟩ := mem_product.mp h₂
  obtain ⟨h₁',hl⟩ := mem_filter.mp h₁'
  obtain ⟨_,hr⟩ := mem_filter.mp h₂'
  have hn := mul_pos (exp_pos (4*level q 14)) hp
  apply ratio_approx (norm_pos_iff.mp (hn.trans_le hl)) (norm_pos_iff.mp (hn.trans_le hr))
  let b := (a i).slope (ofPair z)
  let s := osc a U f
  have hm := comparisons_mono (offDiag_mono hs.family.sub) lengthOf hz
  have he := (le_osc a _ h₁' (hu h₁)).trans (hs.observe h hg hu hv hf)
  have he' := along_residual (a:=a) (i:=i) (f:=f) (left_mem hm) (right_mem hm)
  change ‖along a _ (left z).1 - along a _ (right z).1‖ ≤ _ at he
  rw [he'] at he
  have hbp : ‖b‖ ≤ exp (level q 1) := ((hs.family.band _ hg i).relax h).1
  have h₃ : ‖(along a f z.2.2-along a f x) - b * (along a f z.1.2-along a f x)‖ ≤
      (1+exp (level q 1))*s := by
    rw [add_mul,one_mul]
    exact norm_sub_le_of_le (le_osc a f h₂ hx) ((norm_mul _ _).le.trans
      (mul_le_mul hbp (le_osc _ _ h₁ hx) (norm_nonneg _) (exp_pos _).le))
  apply le_trans _ hr
  apply le_trans _ (mul_le_mul_of_nonneg_right h.outer_size hp.le)
  conv_rhs => rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ ((norm_add_le ..).trans (add_le_add h₃ he))
  simp only [b,left,right]
  exact le_of_eq (congrArg norm (by ring))


theorem State.exterior_small (hs : State a I q S G v) (h : Regime P q C)
    (hv : Limit P q v) (hf : f ∈ rows (insert i I)) (hu : U ⊆ S)
    (hU : cutoff q P.card ≤ U.card) (hx : x ∈ U) (hp : 0 < osc a U f) :
    ((exterior a f S q x (osc a U f)).card:ℝ) < cutoff q P.card := by
  have hl := h.toLarge
  let E := exterior a f S q x (osc a U f)
  let η := exp (-100*firstLevel q)
  let J := gapCost P.card C (middle q) (exp (-200*q)) η
  have ht : Limit P q (J*P.card^3+toll P) := by
    have hj : Cap J (12*q) := by
      have hc := h.const
      unfold J η
      rw [gapCost,middle,Real.log_exp,h.log]
      cap_bound
      simp only [max_def]
      split_ifs <;> linarith [h.size,h.ge,large_level h.size (le_refl (firstLevel q))]
    rw [Limit,toll,← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cap_bound
    rw [max_def];split <;> linarith [h.size]
  by_contra! hh
  apply (hl.product hh hU).not_ge
  apply hs.supply.small h hs.family.sub hv ht (product_subset_product (filter_subset _ _) hu)
  intro R hr he
  rw [← card_filter_add_card_filter_not (s:=R) (fun t => Visible P U q (ofPair t)),
    Nat.cast_add]
  apply add_le_add
  · apply (hs.family.slopes i _ ⟨le_rfl,h.first⟩).approx_count
      (prec_pos _) h.incidences h.const.nonneg h.middle_ge h.pos hs.family.sub
      ((filter_subset _ _).trans hr)
      (fun t => (along a f t.2 - along a f x)/(along a f t.1 - along a f x))
      _ h.Hδ (exp_pos _) (exp_pos _).le
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂,hg⟩ := he t ht
    exact hs.outer hl hf hu hx hp (hr ht) hg hh h₁ h₂
  apply h.rare ((filter_subset _ _).trans
    (hr.trans (comparisons_mono (offDiag_mono hs.family.sub) _)))
  intro t ht
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  obtain ⟨h₁,h₂,_⟩ := he t ht
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hb⟩

end Erdos89.Scale
