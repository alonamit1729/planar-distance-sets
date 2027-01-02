module

public import Erdos89.CellExclude

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Erdos89.Lattice Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

def readout (r : ℝ) (σ : F.K →+* ℂ) (x : ℂ) := embAt σ x / (r:ℂ)

theorem readout_norm (hr : 0 < r) (σ : F.K →+* ℂ) (x y : ℂ) :
    ‖embAt σ x - embAt σ y‖ = r * ‖readout r σ x - readout r σ y‖ := by
  rw [readout,readout,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  field_simp

theorem readout_le (rm : Room P F H) (hx : x ∈ P) (σ : F.K →+* ℂ) :
    ‖readout (radius F H (L P.card)) σ x‖ ≤ 1 := by
  have hr : 0 < radius F H (L P.card) := exp_pos _
  rw [readout,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_one hr]
  exact picked (rm.cap _ hx) _

theorem readout_post (σ : F.K →+* ℂ) (r : ℝ) (x : ℂ) :
    readout r (post σ) x = conj (readout r σ x) := by
  rw [readout,readout,map_div₀,Complex.conj_ofReal]
  rfl

theorem readout_real (h : post σ = σ) (r : ℝ) (x : ℂ) :
    ((readout r σ x).re:ℂ) = readout r σ x := by
  have hm := readout_post σ r x
  rw [h] at hm
  exact Complex.conj_eq_iff_re.mp hm.symm

theorem angle (ctx : Conditions P F θ) (hc : c ∈ all P) :
    Weighted.Angle F (ofPair c).u := angle_of_move ctx.room ctx.nonreal hc false

theorem readout_match (ctx : Conditions P F θ) (hc : c ∈ all P) (hc' : c' ∈ all P)
    (he : ofPair c = ofPair c') (r : ℝ) (σ : F.K →+* ℂ) :
    readout r σ (Sample.target c) - readout r σ (Sample.target c') =
      multiplier σ (ofPair c) * (readout r σ (Sample.source c) - readout r σ (Sample.source c')) := by
  obtain ⟨hx,hg⟩ := mem_matchesOf.mp (Motion.left_mem hc)
  obtain ⟨hx',hg'⟩ := mem_matchesOf.mp (Motion.left_mem hc')
  rw [← he] at hg'
  have hi : Sample.target c - Sample.target c' =
      (ofPair c).u * (Sample.source c - Sample.source c') := by
    change (left c).2 - (left c').2 = (ofPair c).u * ((left c).1 - (left c').1)
    rw [← hg,← hg',Motion.act,Motion.act,add_sub_add_right_eq_sub,mul_sub]
  have h₁ : Sample.source c ∈ F.K := ctx.room.field (mem_product.mp hx).1
  have h₂ : Sample.target c ∈ F.K := ctx.room.field (mem_product.mp hx).2
  have h₁' : Sample.source c' ∈ F.K := ctx.room.field (mem_product.mp hx').1
  have h₂' : Sample.target c' ∈ F.K := ctx.room.field (mem_product.mp hx').2
  unfold readout
  rw [← sub_div,← sub_div,← embAt_sub σ h₂ h₂',← embAt_sub σ h₁ h₁',hi,
    embAt_mul σ (angle ctx hc).field (F.K.sub_mem h₁ h₁'),mul_div_assoc]
  rfl

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Erdos89.Lattice Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

theorem short_slope (ctx : Conditions P F θ) (hc : c ∈ all P)
    (hn : ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) (σ : F.K →+* ℂ) :
    ‖multiplier σ (ofPair c)‖ ≤ 2*exp (exp (10*θ)) := by
  let r := radius F (exp (3*θ)) (L P.card)
  obtain ⟨hc₁,hc₂,_⟩ := mem_comparisons.mp hc
  have h₁ : vec c.2 = (ofPair c).u * vec c.1 :=
    (div_mul_cancel₀ _ (vec_ne_zero hc₁)).symm
  have hx : embAt σ (vec c.2) = multiplier σ (ofPair c) * embAt σ (vec c.1) := by
    rw [h₁,embAt_mul σ (angle ctx hc).field (vec_in ctx.room (off_sub _ hc₁))]
    rfl
  have hu : ‖embAt σ (vec c.2)‖ ≤ 2*r := by
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hc₂
    rw [vec,embAt_sub _ (ctx.room.field hb) (ctx.room.field ha)]
    exact diff_bound ctx.room hb ha _
  rw [hx,norm_mul] at hu
  have hh : r * exp (-exp (10*θ)) ≤ ‖embAt σ (vec c.1)‖ :=
    le_of_not_ge fun h => hn ⟨σ,h⟩
  apply le_of_mul_le_mul_right _ (width_pos P F (exp (3*θ)) (exp (10*θ)))
  refine ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans hu).trans_eq ?_
  unfold Terminal.width r
  rw [exp_neg]
  field_simp

theorem moderate (ctx : Conditions P F θ) (H : Calibrated n θ q C)
    (hc : c ∈ all P) (hn : ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) (σ : F.K →+* ℂ) :
    Moderate q (multiplier σ (ofPair c)) := by
  have hh : 2*exp (exp (10*θ)) ≤ exp (level q 10/100) := by
    have hw : exp (10*θ) ≤ level q 1 := exp_le_exp.mpr (by linarith [H.lower,H.size])
    refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : 2 ≤ exp 1)
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [H.step (show (1:ℝ)+1 ≤ 10 by norm_num),H.tall (show (1:ℝ) ≤ 1 from le_rfl)]
  refine ⟨((short_slope ctx hc hn σ).trans hh).trans (exp_le_exp.mpr
    (by linarith [level_pos q 10])),?_⟩
  have ha := angle ctx hc
  have hu := (short_slope ctx hc hn (pre F.stable σ)).trans hh
  rw [pre_multiplier F.stable σ ha.unit,norm_inv] at hu
  have hne : multiplier σ (ofPair c) ≠ 0 := by
    intro he
    have he' := into_coe ha.field
    rw [show into F.K (ofPair c).u = 0 from σ.injective (he.trans (map_zero σ).symm)] at he'
    have ht := ha.unit
    simp [← he'] at ht
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hne)).mp hu

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

theorem shrink_mass (rm : Room P F H) (hp : 1 ≤ P.card)
    (ht : 0 ≤ T) (ht' : F.degree*T ≤ L P.card)
    {V : Finset ℂ} (hv : V ⊆ P)
    (hu : ∀ x ∈ V, ∀ y ∈ V, ∀ σ ∈ U,
      ‖readout (radius F H (L P.card)) σ x - readout (radius F H (L P.card)) σ y‖ ≤
        2*exp (-T)) :
    (V.card:ℝ) ≤ exp (10*H^2-U.card*T)*P.card := by
  let f := fun σ : F.K →+* ℂ => H+stretch F (L P.card)+2 - (if σ ∈ U then T else 0)
  have hh : Fits F f V := by
    intro x hx y hy σ
    unfold f
    split
    · rename_i hσ
      have hr : 0 < radius F H (L P.card) := exp_pos _
      rw [readout_norm hr,sub_eq_add_neg _ T,exp_add _ (-T)]
      refine (mul_le_mul_of_nonneg_left (hu x hx y hy σ hσ) hr.le).trans ?_
      rw [← mul_assoc,mul_comm _ 2]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 2) (exp_pos _).le
    rw [sub_zero]
    exact (diff_bound rm (hv hx) (hv hy) σ).trans (radius_weight P F H 2)
  have hsum : ∑ σ, f σ ≤ L P.card+3*H^2-U.card*T := by
    unfold f
    rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,Finset.univ_inter,
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  have hn : U.card ≤ F.degree := by
    have h := card_le_univ U
    rw [Embeddings.card] at h; exact h
  have hX : 0 ≤ L P.card + 3*H^2-U.card*T := by
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht]
  refine (occupancy rm hh hv hsum hX).trans ?_
  calc
    _ ≤ exp (10*H^2-U.card*T-1) * exp (L P.card) := by
      rw [← exp_add,exp_le_exp]; nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]

theorem grid_scales (ctx : Conditions P F θ) (h : Calibrated n θ q C) :
    (F.degree:ℝ) ≤ level q 1 ∧
    F.degree * level q 450 ≤ L P.card ∧
    10*exp (3*θ)^2 ≤ 2*(level q 450/level q 60) := by
  have h₀ : (F.degree:ℝ) ≤ level q 1 := ctx.room.dim.trans
    (exp_le_exp.mpr (by linarith [h.lower,h.size]))
  refine ⟨h₀,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right h₀ (level_pos _ _).le).trans ?_
    refine le_trans ?_ ctx.space
    rw [level,level,← exp_add,exp_le_exp]
    linarith [h.upper,h.size]
  have he : 10*exp (3*θ)^2 ≤ level q 1 := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 10] : 10 ≤ exp 10) (sq_nonneg _)).trans ?_
    rw [sq,← exp_add,← exp_add,level,exp_le_exp]
    linarith [h.lower,h.size]
  refine he.trans ?_
  rw [level,level,level,← exp_sub]
  exact le_trans (exp_le_exp.mpr (by linarith [h.ge])) (le_mul_of_one_le_left
    (exp_pos _).le (by norm_num))

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open Real Pencil Law Motion Erdos89.Scale
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {P : Finset ℂ} {q C θ : ℝ} {n : ℕ} {F : StableField}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

structure Selection (F : StableField) (n : ℕ) (U : Finset (F.K →+* ℂ)) : Prop where
  number : U.card = Places.count n
  separate : (U : Set _).PairwiseDisjoint (orbit F.stable)

theorem Selection.small (_s : Selection F n U) : U.card ≤ F.degree := by
  have hh := card_le_univ U
  rw [Embeddings.card] at hh
  exact hh

theorem Selection.large (s : Selection F n U) (h : Large n q C) :
    (100*q)^2 ≤ (Fintype.card U:ℝ) := by
  have hw : W n = 100*q := by rw [W,h.log,log_exp]
  rw [Fintype.card_coe,s.number,← hw]
  exact Nat.le_ceil _

theorem orbit_grid (ctx : Conditions P F θ) (h : Calibrated n θ q C)
    (s : Selection F n U) (z : ℂ → U → Coord ι)
    (hd : ∀ i : U, Fintype.card ι ≤ (orbit F.stable i.val).card)
    (hb : ∀ x ∈ P, ∀ i : U, ‖z x i‖ ≤ 1)
    (hh : ∀ x y : ℂ, ∀ i : U, ∀ σ ∈ orbit F.stable i.val,
      ‖readout (radius F (exp (3*θ)) (L P.card)) σ x -
        readout (radius F (exp (3*θ)) (L P.card)) σ y‖ ≤ 2*‖z x i - z y i‖) :
    CellGrid P q (level q 450) z := by
  let V := U.biUnion (orbit F.stable)
  have hv : Fintype.card (U × ι) ≤ V.card := by
    rw [Fintype.card_prod,Fintype.card_coe,show V = _ from rfl,
      card_biUnion s.separate,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun σ hσ => hd ⟨σ,hσ⟩
  have hv' : V.card ≤ F.degree := by
    have hh := card_le_univ V
    rw [Embeddings.card] at hh
    exact hh
  obtain ⟨h₁,h₂,h₃⟩ := grid_scales ctx h
  refine ⟨s.large h.toLarge,?_,h.level_mono (by norm_num),h.level_mono (by norm_num),?_,?_⟩
  · rw [Fintype.card_sum,Nat.cast_add]
    have hf : (Fintype.card (U × ι):ℝ) ≤ F.degree := Nat.cast_le.mpr (hv.trans hv')
    linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),level_pos q 1]
  · rintro x hx y hy ⟨i,j⟩
    have h₄ : 1 ≤ level q 450 / level q 100 :=
      (one_le_div (level_pos ..)).mpr (h.level_mono (by norm_num))
    rw [← Real.norm_eq_abs]
    apply (norm_sub_le _ _).trans
    linarith only [show ‖flat z x (i,j)‖ ≤ 1 from (norm_le_pi_norm _ j).trans (hb _ hx i),
      show ‖flat z y (i,j)‖ ≤ 1 from (norm_le_pi_norm _ j).trans (hb _ hy i),
      add_one_le_exp (level q 450 / level q 100),h₄]
  intro a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (sub_le_sub h₃ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv)
      (level_pos q 450).le))) (Nat.cast_nonneg _))
  apply shrink_mass ctx.room (le_trans (by decide : 1 ≤ 2) ctx.many)
    (level_pos _ _).le h₂ (filter_subset _ _)
  intro x hx y hy σ hσ
  obtain ⟨τ,hτ,hσ⟩ := mem_biUnion.mp hσ
  let i : U := ⟨τ,hτ⟩
  refine (hh _ _ i _ hσ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro j
  rw [Pi.sub_apply,Real.norm_eq_abs,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact Mesh.same_bin ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (i,j)

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end
