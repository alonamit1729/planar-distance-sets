module

public import Erdos89.NearGraph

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

namespace Cayley
open Complex (I)
variable {h : ℝ}

def low (a x : ℂ) := I/2 * (a-x)

def high (h : ℝ) (a x : ℂ) := a+x+h*low a x

def pair (h : ℝ) : Row ℂ →ₗ[ℝ] Row ℂ where
  toFun z := (high h z.1 z.2,low z.1 z.2)
  map_add' z w := by ext1 <;> simp [high,low] <;> ring
  map_smul' r z := by ext1 <;> simp [high,low,Complex.real_smul] <;> ring

theorem pair_preserves (h : ℝ) : MeasurePreserving (pair h) := by
  let u : ℂ := I/2
  have he : ⇑(pair h) = block (E:=ℂ) (1+h*u) (1-h*u) u (-u) := by
    funext z
    change (high h z.1 z.2,low z.1 z.2) = _
    ext1 <;> simp only [block,smul_eq_mul,high,low,u] <;> ring
  rw [he]
  apply blockVolume (n:=dim ℂ) (fun x hx => mul_preserves x hx)
  rw [show (1+h*u)*(-u) - (1-h*u)*u = -I by unfold u; ring,norm_neg,Complex.norm_I]

theorem solve_left (h : ℝ) (a x : ℂ) :
    a = (high h a x - h * low a x)/2 - I * low a x := by
  rw [high,add_sub_cancel_right,low,← mul_assoc I,show I*(I/2) = -1/2 by
    rw [← mul_div_assoc,Complex.I_mul_I]]
  ring

theorem solve_right (h : ℝ) (a x : ℂ) :
    x = (high h a x - h * low a x)/2 + I * low a x := by
  rw [high,add_sub_cancel_right,low,← mul_assoc I,show I*(I/2) = -1/2 by
    rw [← mul_div_assoc,Complex.I_mul_I]]
  ring

def turn (h : ℝ) : Row ℂ ≃ₗ[ℝ] Row ℂ :=
  LinearEquiv.ofInjectiveEndo (pair h) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    change (high h a x,low a x) = (high h b y,low b y) at he
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    exact Prod.ext ((solve_left h a x).trans (by rw [hu,hv,← solve_left]))
      ((solve_right h a x).trans (by rw [hu,hv,← solve_right])))

theorem low_norm (a x : ℂ) : ‖low a x‖ = 1/2*‖a-x‖ := by
  rw [low,norm_mul,norm_div,Complex.norm_I]
  norm_num

theorem turn_up (hh : |h| ≤ 1) (z : Row ℂ) : ‖turn h z‖ ≤ 3*‖z‖ := by
  have h₁ : ‖low z.1 z.2‖ ≤ ‖z‖ := by
    rw [low_norm]
    linarith [norm_sub_le_of_le (norm_fst_le z) (norm_snd_le z)]
  have h₂ : ‖(h:ℂ) * low z.1 z.2‖ ≤ ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hh h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  change ‖(high h z.1 z.2,low z.1 z.2)‖ ≤ _
  rw [Prod.norm_def,high]
  refine max_le ((norm_add_le _ _).trans ?_) (by linarith [norm_nonneg z])
  linarith [norm_add_le z.1 z.2,norm_fst_le z,norm_snd_le z]

theorem turn_lo (hh : |h| ≤ 1) (z : Row ℂ) : ‖z‖ ≤ 2*‖turn h z‖ := by
  let r := ‖turn h z‖
  have h₁ : ‖low z.1 z.2‖ ≤ r := norm_snd_le (turn h z)
  have h₂ : ‖high h z.1 z.2‖ ≤ r := norm_fst_le (turn h z)
  have h₃ : ‖(h:ℂ) * low z.1 z.2‖ ≤ r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hh h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₄ : ‖(high h z.1 z.2 - h*low z.1 z.2)/2‖ ≤ r := by
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [norm_sub_le_of_le h₂ h₃]
  have h₅ : ‖I*low z.1 z.2‖ ≤ r := by rw [norm_mul,Complex.norm_I,one_mul]; exact h₁
  rw [Prod.norm_def,two_mul]
  apply max_le
  · exact (congrArg norm (solve_left h z.1 z.2)).le.trans (norm_sub_le_of_le h₄ h₅)
  exact (congrArg norm (solve_right h z.1 z.2)).le.trans
    ((norm_add_le _ _).trans (add_le_add h₄ h₅))

end Cayley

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

namespace Cayley
open Complex (I)
variable {h : ℝ}

def toRow : ℂ ≃ₗ[ℝ] Row ℝ := Complex.equivRealProdCLM.toLinearEquiv
def readPair : Block Bool ≃ₗ[ℝ] Row ℂ := axisC.map.prodCongr axisC.map
def writePair : Row ℂ ≃ₗ[ℝ] Mat ℝ := toRow.prodCongr toRow
def frame (h : ℝ) : Block Bool ≃ₗ[ℝ] Mat ℝ := (readPair.trans (turn h)).trans writePair

theorem row_up (x : ℂ) : ‖toRow x‖ ≤ ‖x‖ := by
  change ‖(x.re,x.im)‖ ≤ _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem row_lo (x : ℂ) : ‖x‖ ≤ 2*‖toRow x‖ := by
  change _ ≤ 2*‖(x.re,x.im)‖
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem read_up (z : Block Bool) : ‖readPair z‖ ≤ 2*‖z‖ := by
  rw [Prod.norm_def]
  exact max_le ((axisC.up z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (by norm_num)))
    ((axisC.up z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (by norm_num)))

theorem read_lo (z : Block Bool) : ‖z‖ ≤ ‖readPair z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (axisC.lo _) (axisC.lo _)

theorem write_up (z : Row ℂ) : ‖writePair z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (row_up _) (row_up _)

theorem write_lo (z : Row ℂ) : ‖z‖ ≤ 2*‖writePair z‖ := by
  rw [Prod.norm_def]
  exact max_le ((row_lo z.1).trans (mul_le_mul_of_nonneg_left
    (norm_fst_le (writePair z)) (by norm_num)))
    ((row_lo z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (writePair z)) (by norm_num)))

theorem frame_lo (hh : |h| ≤ 1) (z : Block Bool) : ‖z‖ ≤ 4*‖frame h z‖ := by
  change _ ≤ 4*‖writePair (turn h (readPair z))‖
  linarith only [read_lo z,turn_lo hh (readPair z),write_lo (turn h (readPair z))]

def grid (hh : |h| ≤ 1) : ChartGrid ℝ Bool where
  axes := axisPair
  frame := frame h
  avol := pair_vol
  fvol := (Complex.volume_preserving_equiv_real_prod.prod
    Complex.volume_preserving_equiv_real_prod).comp
    ((pair_preserves h).comp (axisC.vol.prod axisC.vol))
  aup x := by rw [pair_norm]; linarith [norm_nonneg x]
  alo x := by
    have he := pair_norm (axisPair.symm x)
    rw [axisPair.apply_symm_apply] at he
    linarith [norm_nonneg x]
  fup x := by
    change ‖writePair (turn h (readPair x))‖ ≤ _
    linarith only [write_up (turn h (readPair x)),turn_up hh (readPair x),
      read_up x,norm_nonneg x]
  flo x := by
    have hu := frame_lo hh ((frame h).symm x)
    rw [LinearEquiv.apply_symm_apply] at hu
    linarith [norm_nonneg x]
  size := by simp

theorem offset_formula (hh : |h| ≤ 1) (t : ℝ) (x y : Coord Bool) :
    normal t ((grid hh).frame (x,y)) =
      toRow (low (axisC.map x) (axisC.map y) -
        t * high h (axisC.map x) (axisC.map y)) := by
  rw [← Complex.real_smul,map_sub,map_smul]
  rfl

end Cayley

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

namespace Cayley
open Complex (I)
variable {h : ℝ}

def coeff (h t : ℝ) : ℂ := I/2 - t*(1+h*(I/2))

theorem coeff_lower (hh : |h| ≤ 1) (t : ℝ) : 1 ≤ 3*‖coeff h t‖ := by
  have hr := Complex.abs_re_le_norm (coeff h t)
  have hi := Complex.abs_im_le_norm (coeff h t)
  simp [coeff] at hr hi
  unfold coeff
  have hx := (abs_mul t h).le.trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
  have hb := (le_abs_self _).trans hi
  linarith [le_abs_self (t*h)]

theorem coeff_left (h t : ℝ) (a : ℂ) :
    low a 0 - t*high h a 0 = coeff h t * a := by unfold coeff high low; ring

theorem coeff_right (h t : ℝ) (x : ℂ) :
    low 0 x - t*high h 0 x = conj (coeff h t) * x := by
  simp [coeff,high,low,map_ofNat]
  ring

theorem offset_endpoint (hh : |h| ≤ 1) (t : ℝ) (z : Block Bool) (hz : z.1 = 0 ∨ z.2 = 0) :
    ‖z‖ ≤ 6*‖normal t ((grid hh).frame z)‖ := by
  obtain ⟨x,y⟩ := z
  rw [offset_formula]
  apply (read_lo _).trans
  rw [show (6:ℝ) = 3*2 by norm_num,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_lo _) (by norm_num : (0:ℝ) ≤ 3))
  change ‖(axisC.map x,axisC.map y)‖ ≤ _
  rcases hz with hz|hz
  · change x = 0 at hz
    subst x
    rw [map_zero,coeff_right,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
      norm_mul,RCLike.norm_conj,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (coeff_lower hh t)
  change y = 0 at hz
  subst y
  rw [map_zero,coeff_left,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
    norm_mul,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (coeff_lower hh t)

theorem regular (hh : |h| ≤ 1) {D : Widths} {t : ℝ} (ht : ‖t‖ ≤ D.L) :
    (grid hh).Regular D t := by
  refine ⟨ht,fun z hz => (offset_endpoint hh t z hz).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  cap_bound
  linarith [D.high]

end Cayley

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

namespace Cayley
open Complex (I)
variable {h : ℝ}

def safe (q h : ℝ) (c : ℂ) := exp (-level q 5) ≤ ‖high h 1 c‖
def slope (h : ℝ) (c : ℂ) := (low 1 c / high h 1 c).re

variable {c : ℂ}

theorem safe.nz (hs : safe q h c) : high h 1 c ≠ 0 :=
  norm_pos_iff.mp ((exp_pos _).trans_le hs)

theorem small_rotation (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖c‖ ≤ 2 := by
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (level_pos q 1000).le)
  linarith [(abs_le.mp hc).2]

theorem safe.slope_bound (hs : safe q h c) (hn : Large n q C)
    (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖slope h c‖ ≤ hn.widths.L := by
  rw [slope,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div]
  have h₁ : ‖low 1 c‖ ≤ 2 := by
    rw [low_norm]
    linarith [norm_sub_le (1:ℂ) c,norm_one (α:=ℂ),small_rotation hc]
  apply le_trans (div_le_div₀ (by norm_num) h₁ (exp_pos _) hs)
  change _ ≤ exp (level q 10)
  cap_bound
  linarith [hn.step (show (5:ℝ)+1 ≤ 10 by norm_num),hn.tall (show (1:ℝ) ≤ 5 by norm_num)]

theorem area (h : ℝ) (c : ℂ) :
    (low 1 c).im * (high h 1 c).re - (low 1 c).re * (high h 1 c).im =
      (1-‖c‖^2)/2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [low,high]
  ring

theorem safe.residual_eq (hs : safe q h c) :
    ‖low 1 c - slope h c * high h 1 c‖ = |1-‖c‖^2|/2/‖high h 1 c‖ := by
  have hp := norm_pos_iff.mpr hs.nz
  rw [show low 1 c - slope h c * high h 1 c =
      (low 1 c / high h 1 c - ↑(slope h c)) * high h 1 c by
        rw [sub_mul,div_mul_cancel₀ _ hs.nz],
    norm_mul,slope,real_distance,Complex.div_im,← sub_div,area,Complex.normSq_eq_norm_sq,
    abs_div,abs_div,abs_of_nonneg (sq_nonneg ‖high h 1 c‖),abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp

theorem safe.residual (hs : safe q h c) (hn : Large n q C)
    (hc : |‖c‖-1| ≤ exp (-level q 1000)) :
    ‖low 1 c - slope h c * high h 1 c‖ ≤ exp (-level q 900) := by
  have h₁ : |1-‖c‖^2| ≤ exp (-level q 1000)*3 := by
    rw [abs_sub_comm,show ‖c‖^2-1 = (‖c‖-1)*(‖c‖+1) by ring,abs_mul,
      abs_of_pos (by positivity : 0 < ‖c‖+1)]
    exact mul_le_mul hc (by linarith [small_rotation hc]) (by positivity) (exp_pos _).le
  rw [hs.residual_eq]
  apply le_trans (div_le_div₀ (by positivity) (le_trans (half_le_self (abs_nonneg _)) h₁)
    (exp_pos _) hs)
  cap_bound
  linarith [hn.step (show (900:ℝ)+1 ≤ 1000 by norm_num),
    hn.level_mono (show (5:ℝ) ≤ 900 by norm_num),hn.tall (show (1:ℝ) ≤ 900 by norm_num)]

end Cayley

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

namespace Cayley
open Complex (I)
variable {h : ℝ}

variable {c : ℂ}

theorem safe.action (hs : safe q h c) (hn : Large n q C) (hh : |h| ≤ 1)
    (hc : |‖c‖-1| ≤ exp (-level q 1000))
    {x : Coord Bool} (hx : ‖x‖ ≤ exp (3*level q 450)) :
    ‖normal (slope h c) ((grid hh).frame (x,matrix (plane c) x))‖ ≤ 1/2 := by
  rw [offset_formula,plane_apply]
  apply (row_up _).trans
  have he (a : ℂ) : low a (c*a) - slope h c * high h a (c*a) =
      (low 1 c - slope h c * high h 1 c)*a := by unfold high low; ring
  rw [he,norm_mul]
  apply le_trans (mul_le_mul (hs.residual hn hc)
    ((axisC.up x).trans (mul_le_mul_of_nonneg_left hx (by norm_num))) (norm_nonneg _) (exp_pos _).le)
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans _ exp_zero.le
  cap_bound
  linarith [hn.step (show (450:ℝ)+1 ≤ 900 by norm_num),hn.tall (show (1:ℝ) ≤ 450 by norm_num)]

theorem safe.shift (hs : safe q h c) (hn : Large n q C) (hh : |h| ≤ 1)
    (hc : |‖c‖-1| ≤ exp (-level q 1000))
    {x y : Coord Bool} (hx : ‖x‖ ≤ exp (3*level q 450))
    (hy : ‖y - matrix (plane c) x‖ ≤ exp (-level q 130)) :
    ‖normal (slope h c) ((grid hh).frame (x,y))‖ ≤ 1 := by
  let z := (x,matrix (plane c) x)
  have hz : ‖z - (x,y)‖ ≤ exp (-level q 130) := by
    rw [norm_sub_rev,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    exact max_le (exp_pos _).le hy
  have hb : ‖slope h c‖ ≤ exp (level q 10) := hs.slope_bound hn hc
  apply (norm_le_insert (normal (slope h c) ((grid hh).frame z)) _).trans
  rw [← map_sub,← map_sub]
  refine (add_le_add (hs.action hn hh hc hx) ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right hb _) (((grid hh).fup _).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))) (norm_nonneg _) (by positivity)))).trans ?_
  suffices he : (1 + exp (level q 10)) * (100 * exp (-level q 130)) * 2 ≤ 1 by linarith
  apply le_trans _ exp_zero.le
  cap_bound
  rw [max_eq_right (level_pos q 10).le]
  linarith [hn.step (show (10:ℝ)+1 ≤ 130 by norm_num),hn.tall (show (1:ℝ) ≤ 10 by norm_num)]

theorem compact_graph {o : γ → ℕ} {G : Motion → Prop} {g : Motion}
    {c : γ → Motion → ℂ} {M : Motion → Module.End ℝ (γ × Bool → ℝ)}
    (hn : Large n q C) (hs : Stair o G (fun i g => plane (c i g)) M (exp (-level q 140)))
    (hg : G g) (hh : |h| ≤ 1)
    (hr : ∀ i, |‖c i g‖-1| ≤ exp (-level q 1000))
    (hu : ∀ i, safe q h (c i g)) :
    GraphChart (grid hh) hn.widths o (Equiv.refl _) (level q 450)
      (fun i => slope h (c i g)) (M g) := by
  refine ⟨fun i => regular hh ((hu i).slope_bound hn (hr i)),?_⟩
  intro x hx i hp
  exact (hu i).shift hn hh (hr i) ((Layers.part_norm x i).trans hx) (stair_slice hn hs hg i x hp)

end Cayley

end Charts

end Erdos89.Scale

end
