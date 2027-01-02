module

public import Erdos89.GridTrial

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

/-- Coordinates for one copy of the scalar field. -/
structure FieldAxes (K β : Type) [RCLike K] [Fintype β] where
  map : Coord β ≃ₗ[ℝ] K
  vol : MeasurePreserving map
  up : ∀ x, ‖map x‖ ≤ 2*‖x‖
  lo : ∀ x, ‖x‖ ≤ ‖map x‖
  size : Fintype.card β ≤ 2

namespace FieldAxes

variable (a : FieldAxes K β)

def double : Coord (β ⊕ β) ≃ₗ[ℝ] Row K :=
  (LinearEquiv.sumPiEquivProdPi ℝ β β (fun _ => ℝ)).trans (a.map.prodCongr a.map)

theorem double_apply (x : Coord (β ⊕ β)) :
    a.double x = (a.map (x ∘ Sum.inl),a.map (x ∘ Sum.inr)) := rfl

theorem double_vol : MeasurePreserving a.double :=
  (a.vol.prod a.vol).comp (volume_measurePreserving_sumPiEquivProdPi (fun _ : β ⊕ β => ℝ))

theorem double_up (x : Coord (β ⊕ β)) : ‖a.double x‖ ≤ 2*‖x‖ := by
  have hh (e : β → β ⊕ β) : ‖x ∘ e‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (e i)
  rw [double_apply,Prod.norm_def]
  exact max_le ((a.up _).trans (mul_le_mul_of_nonneg_left (hh _) (by norm_num)))
    ((a.up _).trans (mul_le_mul_of_nonneg_left (hh _) (by norm_num)))

theorem double_lo (x : Coord (β ⊕ β)) : ‖x‖ ≤ ‖a.double x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (j|j)
  · exact (norm_le_pi_norm (x ∘ Sum.inl) j).trans ((a.lo _).trans (norm_fst_le (a.double x)))
  exact (norm_le_pi_norm (x ∘ Sum.inr) j).trans ((a.lo _).trans (norm_snd_le (a.double x)))

end FieldAxes

def axisR : FieldAxes ℝ Unit where
  map := LinearEquiv.piUnique ℝ (fun _ => ℝ)
  vol := volume_preserving_piUnique (fun _ : Unit => ℝ)
  up x := (norm_le_pi_norm x default).trans (by linarith [norm_nonneg x])
  lo x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  size := by simp

def splitBool : Bool ≃ Unit ⊕ Unit where
  toFun b := if b then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => true) (fun _ => false)
  left_inv b := by cases b <;> rfl
  right_inv s := by cases s <;> rfl

def axisPair : Coord Bool ≃ₗ[ℝ] Row ℝ :=
  (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) splitBool).trans axisR.double

theorem axisPair_apply (x : Coord Bool) : axisPair x = (x true,x false) := rfl

theorem pair_vol : MeasurePreserving axisPair :=
  axisR.double_vol.comp (volume_measurePreserving_piCongrLeft (fun _ => ℝ) splitBool)

theorem pair_norm (x : Coord Bool) : ‖axisPair x‖ = ‖x‖ := by
  rw [axisPair_apply,Prod.norm_def]
  apply le_antisymm (max_le (norm_le_pi_norm x true) (norm_le_pi_norm x false))
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
  intro i
  cases i
  · exact le_max_right _ _
  exact le_max_left _ _

def axisC : FieldAxes ℂ Bool where
  map := axisPair.trans Complex.equivRealProdCLM.symm.toLinearEquiv
  vol := (MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod).comp pair_vol
  up x := by
    let y := Complex.equivRealProdCLM.symm (axisPair x)
    change ‖y‖ ≤ _
    refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
    have he : (y.re,y.im) = axisPair x := Complex.equivRealProdCLM.apply_symm_apply _
    rw [← pair_norm,← he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  lo x := by
    let y := Complex.equivRealProdCLM.symm (axisPair x)
    change ‖x‖ ≤ ‖y‖
    have he : (y.re,y.im) = axisPair x := Complex.equivRealProdCLM.apply_symm_apply _
    rw [← pair_norm,← he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (Complex.abs_re_le_norm y) (Complex.abs_im_le_norm y)
  size := by simp

theorem axisC_apply (x : Coord Bool) :
    axisC.map x = (x true:ℂ) + (x false:ℂ) * Complex.I :=
  Complex.equivRealProdCLM_symm_apply (x true,x false)

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

def trade : Mat K →ₗ[ℝ] Mat K where
  toFun z := ((z.1.1,z.2.2),(z.2.1,z.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trade_self (z : Mat K) : trade (trade z) = z := rfl

theorem trade_vol : MeasurePreserving (trade (K:=K)) := by
  let T := trade (K:=K)
  have he : T ∘ₗ T = LinearMap.id := LinearMap.ext trade_self
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have hu : |T.det| = 1 := by
    rcases mul_self_eq_one_iff.mp hd with h|h <;> rw [h] <;> simp
  have hn : T.det ≠ 0 := fun h => by simp [h] at hu
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  change volume.map T = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hu]
  simp

theorem trade_norm (z : Mat K) : ‖trade z‖ = ‖z‖ := by
  change ‖((z.1.1,z.2.2),(z.2.1,z.1.2))‖ = ‖z‖
  simp only [Prod.norm_def]
  exact le_antisymm (max_le (max_le (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))) (max_le
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))))
    (max_le (max_le (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))) (max_le
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))))

namespace FieldAxes
variable (a : FieldAxes K β)

def swapped : Block (β ⊕ β) ≃ₗ[ℝ] Mat K :=
  (a.double.prodCongr a.double).trans (LinearEquiv.ofInvolutive trade trade_self)

theorem swapped_apply (z : Block (β ⊕ β)) :
    a.swapped z = (((a.double z.1).1, (a.double z.2).2),
      ((a.double z.2).1,(a.double z.1).2)) := rfl

theorem swapped_norm (z : Block (β ⊕ β)) :
    ‖z‖ ≤ ‖a.swapped z‖ ∧ ‖a.swapped z‖ ≤ 2*‖z‖ := by
  change ‖z‖ ≤ ‖trade (a.double z.1,a.double z.2)‖ ∧
    ‖trade (a.double z.1,a.double z.2)‖ ≤ _
  rw [trade_norm,Prod.norm_def,Prod.norm_def]
  exact ⟨max_le_max (a.double_lo _) (a.double_lo _),
    max_le ((a.double_up _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      ((a.double_up _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))⟩

def grid : ChartGrid K (β ⊕ β) where
  axes := a.double
  frame := a.swapped
  avol := a.double_vol
  fvol := trade_vol.comp (a.double_vol.prod a.double_vol)
  aup x := (a.double_up x).trans (by linarith [norm_nonneg x])
  alo x := by
    have h := a.double_lo (a.double.symm x)
    rw [a.double.apply_symm_apply] at h
    linarith [norm_nonneg x]
  fup x := (a.swapped_norm x).2.trans (by linarith [norm_nonneg x])
  flo x := by
    have h := (a.swapped_norm (a.swapped.symm x)).1
    rw [a.swapped.apply_symm_apply] at h
    linarith [norm_nonneg x]
  size := by rw [Fintype.card_sum]; have := a.size; omega

theorem normal_grid (u : K) (z : Block (β ⊕ β)) :
    normal u (a.grid.frame z) =
      ((a.double z.2).1-u*(a.double z.1).1,(a.double z.1).2-u*(a.double z.2).2) := rfl

end FieldAxes

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

namespace FieldAxes
variable (a : FieldAxes K β) {D : Widths} {u : K}

theorem grid_regular (hu : ‖u‖ ≤ D.L) (hl : 1 ≤ exp (D.k/100)*‖u‖) :
    a.grid.Regular D u := by
  have hp : 1 ≤ exp (D.k/100) := one_le_exp_iff.mpr (by linarith [D.kp])
  have h₁ (x : K) : ‖x‖ ≤ exp (D.k/100) * ‖x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hp
  have h₂ (x : K) : ‖x‖ ≤ exp (D.k/100) * (‖u‖ * ‖x‖) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hl
  refine ⟨hu,?_⟩
  rintro ⟨x,y⟩ (he|he)
  · change x = 0 at he
    subst x
    rw [a.normal_grid]
    simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,mul_zero,
      sub_zero,zero_sub,norm_neg,norm_mul,max_eq_right (norm_nonneg _)]
    apply (a.double_lo y).trans
    rw [Prod.norm_def]
    exact max_le ((h₁ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le))
      ((h₂ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le))
  change y = 0 at he
  subst y
  rw [a.normal_grid]
  simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,mul_zero,
    sub_zero,zero_sub,norm_neg,norm_mul,max_eq_left (norm_nonneg _)]
  apply (a.double_lo x).trans
  rw [Prod.norm_def]
  exact max_le ((h₂ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le))
    ((h₁ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le))

/-- Two reciprocal diagonal actions give one scalar graph after the swap. -/
theorem grid_residual (x y : Coord (β ⊕ β)) (u : K)
    (h : ‖(a.double y).1 - u*(a.double x).1‖ ≤ 1)
    (h' : ‖(a.double x).2 - u*(a.double y).2‖ ≤ 1) :
    ‖normal u (a.grid.frame (x,y))‖ ≤ 1 := by
  rw [a.normal_grid,Prod.norm_def]
  exact max_le h h'

theorem grid_exact {x y : Coord (β ⊕ β)} (hu : u ≠ 0)
    (h : a.double y = (u*(a.double x).1,u⁻¹*(a.double x).2)) :
    normal u (a.grid.frame (x,y)) = 0 := by
  rw [a.normal_grid]
  simp only [h,sub_self,mul_inv_cancel_left₀ hu,Prod.mk_zero_zero]

theorem grid_approx {x y y' : Coord (β ⊕ β)} (hu : ‖u‖ ≤ D.L)
    (h : normal u (a.grid.frame (x,y')) = 0) (he : ‖y-y'‖ ≤ exp (-4*D.k)) :
    ‖normal u (a.grid.frame (x,y))‖ ≤ 1 := by
  rw [← sub_zero (normal u _),← h,← map_sub,← map_sub]
  have hb : ‖(x,y)-(x,y')‖ ≤ exp (-4*D.k) := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    exact max_le (exp_pos _).le he
  refine (normal_bound _ _).trans ((mul_le_mul (add_le_add_right hu _)
    (((a.grid).fup _).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
    (norm_nonneg _) (by unfold Widths.L; positivity)).trans ?_)
  unfold Widths.L
  apply le_trans _ exp_zero.le
  cap_bound
  rw [max_eq_right D.kp.le]
  linarith [D.big]

end FieldAxes

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

theorem stair_slice {o : γ → ℕ} {G : Motion → Prop} {M : Motion → Module.End ℝ (γ × β → ℝ)}
    {B : γ → Motion → β → β → ℂ}
    (h : Large n q C) (hs : Stair o G B M (exp (-level q 140)))
    {g : Motion} (hg : G g) (i : γ) (x : γ × β → ℝ)
    (hh : ∀ j, o j < o i → ‖Layers.part x j‖ ≤ exp (level q 30)) :
    ‖Layers.part (M g x) i - matrix (B i g) (Layers.part x i)‖ ≤ exp (-level q 130) := by
  let y : γ × β → ℝ := fun p => if o p.1 < o i then x p else 0
  have hy : ‖y‖ ≤ exp (level q 30) := by
    apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
    rintro ⟨j,k⟩
    by_cases hji : o j < o i
    · exact (show y (j,k) = Layers.part x j k by simp [y,Layers.part,hji]) ▸
        ((norm_le_pi_norm (Layers.part x j) k).trans (hh j hji))
    simp [y,hji,(exp_pos _).le]
  have hn : ∀ j, o j < o i → Layers.part (x-y) j = 0 := by
    intro j hj
    ext1 k; simp [y,hj,Layers.part]
  have he := hs.lower g hg i (x-y) hn
  have hi : Layers.part y i = 0 := by ext1 k; simp [Layers.part,y]
  have hm : ∀ u v : γ × β → ℝ, Layers.part (u-v) i = Layers.part u i - Layers.part v i := fun _ _ => rfl
  rw [map_sub,hm,hm,hi,sub_zero] at he
  have hc := hs.close g hg i y
  rw [hi,map_zero,sub_zero] at hc
  rw [← he,sub_sub_cancel]
  refine hc.trans ((mul_le_mul_of_nonneg_left hy (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith [h.step (show (130:ℝ)+1 ≤ 140 by norm_num),
    h.level_mono (show (30:ℝ) ≤ 130 by norm_num),level_pos q 130]

theorem blocks_first (b d : β → β → ℂ) (x : Coord (β ⊕ β)) :
    matrix (blocks b d) x ∘ Sum.inl = matrix b (x ∘ Sum.inl) := by
  ext1 i
  simp [matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

theorem blocks_second (b d : β → β → ℂ) (x : Coord (β ⊕ β)) :
    matrix (blocks b d) x ∘ Sum.inr = matrix d (x ∘ Sum.inr) := by
  ext1 i
  simp [matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

theorem double_blocks (a : FieldAxes K β) (b d : β → β → ℂ) (x : Coord (β ⊕ β)) :
    a.double (matrix (blocks b d) x) =
      (a.map (matrix b (x ∘ Sum.inl)),a.map (matrix d (x ∘ Sum.inr))) := by
  rw [a.double_apply,blocks_first,blocks_second]

theorem plane_apply (c : ℂ) (x : Coord Bool) :
    axisC.map (matrix (plane c) x) = c * axisC.map x := by
  rw [axisC_apply,axisC_apply]
  apply Complex.ext <;>
    simp [matrix_apply,readings_apply,plane,two] <;> ring

theorem line_apply (c : ℂ) (x : Coord Unit) :
    axisR.map (matrix (line c) x) = c.re * axisR.map x := by
  change matrix (line c) x () = c.re * x ()
  simp [matrix_apply,readings_apply,line]

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

def Moderate (q : ℝ) (u : K) :=
  ‖u‖ ≤ exp (level q 10) ∧ 1 ≤ exp (level q 10/100)*‖u‖

theorem moderate_ne {u : K} (h : Moderate q u) : u ≠ 0 := by
  rintro rfl
  have := h.2
  simp at this
  norm_num at this

theorem moderate_grid (a : FieldAxes K β) (h : Large n q C)
    {u : K} (hu : Moderate q u) : a.grid.Regular h.widths u :=
  a.grid_regular hu.1 hu.2

theorem band_upper (h : Large n q C) {c : ℂ} (hb : Band q c) :
    ‖c‖ ≤ exp (level q 10/1000) := by
  apply hb.1.trans
  rw [exp_le_exp]
  linarith [h.first_small,h.step (show (1:ℝ)+1 ≤ 10 by norm_num),level_pos q 1]

theorem band_lower (h : Large n q C) {c : ℂ} (hb : Band q c) :
    exp (-(level q 10/1000)) ≤ ‖c‖ := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  apply hb.2.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_le_exp]
  linarith [h.first_small,h.step (show (1:ℝ)+1 ≤ 10 by norm_num),level_pos q 1]

theorem band_moderate (h : Large n q C) {c : ℂ} (hb : Band q c) : Moderate q c := by
  constructor
  · exact (band_upper h hb).trans (exp_le_exp.mpr (by linarith [level_pos q 10]))
  apply le_trans _ (mul_le_mul_of_nonneg_left (band_lower h hb) (exp_pos _).le)
  rw [← exp_add,one_le_exp_iff]
  linarith [level_pos q 10]

theorem real_band (h : Large n q C) {c : ℂ} (hb : Band q c)
    (hi : |c.im| ≤ exp (-level q 1000)) : Moderate q c.re := by
  constructor
  · exact (Complex.abs_re_le_norm c).trans (band_moderate h hb).1
  have he : 2*exp (-level q 1000) ≤ exp (-(level q 10/1000)) := by
    cap_bound
    linarith [h.step (show (10:ℝ)+1 ≤ 1000 by norm_num),h.tall (show (1:ℝ) ≤ 10 by norm_num)]
  have hn : exp (-(level q 10/1000))/2 ≤ ‖c.re‖ := by
    rw [Real.norm_eq_abs]
    linarith [Complex.norm_le_abs_re_add_abs_im c,band_lower h hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
  rw [← mul_div_assoc,← exp_add,le_div_iff₀ (by norm_num)]
  cap_bound
  linarith [h.tall (show (1:ℝ) ≤ 10 by norm_num)]

theorem tiny_stair (h : Large n q C) : exp (-level q 130) ≤ exp (-4*h.widths.k) := by
  change _ ≤ exp (-4*level q 10)
  rw [exp_le_exp]
  linarith [h.step (show (10:ℝ)+1 ≤ 130 by norm_num),level_pos q 10]

variable {o : γ → ℕ} {G : Motion → Prop} {g : Motion} {T : ℝ}
    {c d : γ → Motion → ℂ}

theorem real_graph (h : Large n q C)
    {M : Motion → Module.End ℝ (γ × (Unit ⊕ Unit) → ℝ)}
    (hs : Stair o G (fun i g => blocks (line (c i g)) (line (d i g))) M
      (exp (-level q 140))) (hg : G g)
    (hb : ∀ i, Band q (c i g)) (hinv : ∀ i, d i g = (c i g)⁻¹)
    (hr : ∀ i, (c i g).im = 0) :
    GraphChart axisR.grid h.widths o (Equiv.refl _) T (fun i => (c i g).re) (M g) := by
  have hu (i) := real_band h (hb i) (by rw [hr,abs_zero]; exact (exp_pos _).le)
  refine ⟨fun i => moderate_grid _ h (hu i),?_⟩
  intro x _ i hp
  have he := (stair_slice h hs hg i x hp).trans (tiny_stair h)
  apply axisR.grid_approx (D:=h.widths) (hu i).1 _ he
  apply axisR.grid_exact (moderate_ne (hu i))
  have hc : ((c i g).re:ℂ) = c i g := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hr i))
  have hd : (d i g).re = (c i g).re⁻¹ := by
    rw [hinv,← hc,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_re]
  rw [double_blocks,line_apply,line_apply,hd,FieldAxes.double_apply]
  rfl

theorem separated_graph (h : Large n q C)
    {M : Motion → Module.End ℝ (γ × (Bool ⊕ Bool) → ℝ)}
    (hs : Stair o G (fun i g => blocks (plane (c i g)) (plane (d i g))) M
      (exp (-level q 140))) (hg : G g)
    (hb : ∀ i, Band q (c i g)) (hinv : ∀ i, d i g = (c i g)⁻¹) :
    GraphChart axisC.grid h.widths o (Equiv.refl _) T (fun i => c i g) (M g) := by
  have hu (i) := band_moderate h (hb i)
  refine ⟨fun i => moderate_grid _ h (hu i),?_⟩
  intro x _ i hp
  have he := (stair_slice h hs hg i x hp).trans (tiny_stair h)
  apply axisC.grid_approx (D:=h.widths) (hu i).1 _ he
  apply axisC.grid_exact (moderate_ne (hu i))
  rw [double_blocks,plane_apply,plane_apply,hinv,FieldAxes.double_apply]
  rfl

end Charts

end Erdos89.Scale

end
