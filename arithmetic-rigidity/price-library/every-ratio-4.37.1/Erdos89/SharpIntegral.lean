module

public import Erdos89.FiniteGap

@[expose] public section

/-!
# Integrating radial functions of a row by their level sets
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

def rowSq (x : Row K) := ‖x.1‖^2 + ‖x.2‖^2

@[bound] theorem rowSq_nn (x : Row K) : 0 ≤ rowSq x := by unfold rowSq; positivity

@[fun_prop] theorem rowSq_cont : Continuous (rowSq (K:=K)) := by unfold rowSq; fun_prop

theorem dim_cases (K : Type) [RCLike K] : dim K = 1 ∨ dim K = 2 := by
  have hp : 0 < dim K := Module.finrank_pos
  have hb : dim K ≤ 2 := RCLike.finrank_le_two _
  omega

theorem rowSq_smul (x : Row K) (r : ℝ) : rowSq (r • x) = r^2 * rowSq x := by
  simp only [rowSq,Prod.smul_fst,Prod.smul_snd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_add]

def rowUnit (K : Type) [RCLike K] :=
  volume {x : Row K | rowSq x < 1}

theorem rowUnit_reg (K : Type) [RCLike K] : Regular (rowUnit K) := by
  constructor
  · exact (isOpen_lt rowSq_cont continuous_const).measure_pos _ ⟨0,by simp [rowSq]⟩
  refine lt_of_le_of_lt (measure_mono ?_) (show volume (closedBall (0:Row K) 1) < ∞ from
    measure_closedBall_lt_top)
  intro x hx
  simp only [rowSq,mem_ofPred_eq] at hx
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]

theorem rowSq_lt {a : ℝ} (ha : 0 < a) :
    volume {x : Row K | rowSq x < a} =
      ENNReal.ofReal (a ^ dim K) * rowUnit K := by
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have e : r^2 = a := Real.sq_sqrt ha.le
  have he : {x : Row K | rowSq x < a} =
      (fun x => r⁻¹ • x) ⁻¹' {x : Row K | rowSq x < 1} := by
    ext x
    simp only [mem_ofPred_eq,mem_preimage,rowSq_smul,inv_pow,e,inv_mul_lt_iff₀ ha,mul_one]
  rw [he,Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'),inv_pow,inv_inv,
    abs_of_pos (pow_pos hr _),Module.finrank_prod,← two_mul,pow_mul,e]
  rfl

theorem tail_integral {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∫⁻ t : ℝ in Ioi a, ENNReal.ofReal (s * t ^ (-s-1)) = ENNReal.ofReal (a ^ (-s)) := by
  have hi := integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) ha
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul s) ?_,
    integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) ha,sub_add_cancel]
  · congr 1
    field_simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := ha.trans ht
  change 0 ≤ s*t^(-s-1)
  positivity

def radialSize (K : Type) [RCLike K] (s : ℝ) :=
  ∫⁻ x : Row K, ENNReal.ofReal ((1+rowSq x)^(-s))

theorem radialLayer (K : Type) [RCLike K] {s : ℝ} (hs : 0 < s) :
    radialSize K s = (∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal ((s * t ^ (-s-1)) *
      (t-1)^(dim K))) * rowUnit K := by
  let f := fun (x : Row K) (t : ℝ) => if 1+rowSq x < t then
    ENNReal.ofReal (s * t^(-s-1)) else 0
  have hm : Measurable (Function.uncurry f) := by
    apply Measurable.ite (measurableSet_lt
      (measurable_const.add (rowSq_cont.measurable.comp measurable_fst)) measurable_snd)
      _ measurable_const
    fun_prop
  have he (x : Row K) : ENNReal.ofReal ((1+rowSq x)^(-s)) = ∫⁻ t : ℝ in Ioi 1, f x t := by
    have hq := rowSq_nn x
    have hh : Ioi (1+rowSq x) ⊆ Ioi 1 := Ioi_subset_Ioi (by linarith)
    rw [← tail_integral hs (by linarith : 0 < 1+rowSq x)]
    change _ = ∫⁻ t in Ioi 1, (Ioi (1+rowSq x)).indicator
      (fun t => ENNReal.ofReal (s * t^(-s-1))) t
    rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr hh]
  unfold radialSize
  simp only [he]
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_mul_const _
    (show Measurable (fun t : ℝ => ENNReal.ofReal (s*t^(-s-1)*(t-1)^dim K)) by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have h0 : 0 < t := by linarith
  let U := {x : Row K | rowSq x < t-1}
  have hU : MeasurableSet U := (isOpen_lt rowSq_cont continuous_const).measurableSet
  have hf (x : Row K) : f x t = U.indicator (fun _ => ENNReal.ofReal (s*t^(-s-1))) x := by
    simp only [f,U,indicator,mem_ofPred_eq,lt_sub_iff_add_lt,add_comm (rowSq x)]
  simp only [hf,lintegral_indicator_const hU]
  unfold U
  rw [rowSq_lt (by linarith : 0 < t-1),← mul_assoc,← ENNReal.ofReal_mul (by positivity)]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

theorem oneLayer {s : ℝ} (h : 1 < s) :
    ∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (s * t ^ (-s-1) * (t-1)^1) =
      ENNReal.ofReal (1/(s-1)) := by
  let f := fun t : ℝ => s * (t^(-s) - t^(-s-1))
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1), s * t ^ (-s-1) * (t-1)^1 = f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    have he := Real.rpow_add_one hp.ne' (-s-1)
    rw [sub_add_cancel] at he
    unfold f
    rw [he]
    ring
  have h₁ := integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
  have h₂ := integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
  have hi : IntegrableOn f (Ioi 1) := (h₁.sub h₂).const_mul s
  refine (lintegral_congr_ae (he.mono fun t ht => congrArg ENNReal.ofReal ht)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi ?_]
  · unfold f
    rw [integral_const_mul,integral_sub h₁ h₂,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,Real.one_rpow,Real.one_rpow,sub_add_cancel]
    congr 1
    rw [show -s+1 = -(s-1) by ring]
    have hs : 0 < s := by linarith
    have hp : 0 < s - 1 := by linarith
    field_simp
    ring
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
  have hp : 0 < t := lt_trans zero_lt_one h'
  have hm : 0 < t-1 := sub_pos.mpr h'
  have hs : 0 < s := by linarith
  change 0 ≤ f t
  rw [← ht]
  positivity

theorem twoLayer {s : ℝ} (h : 2 < s) :
    ∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (s * t ^ (-s-1) * (t-1)^2) =
      ENNReal.ofReal (2/((s-1)*(s-2))) := by
  let f := fun t : ℝ => s * (t^(-s+1) - 2*t^(-s) + t^(-s-1))
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1), s * t ^ (-s-1) * (t-1)^2 = f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    have he := Real.rpow_add_one hp.ne' (-s-1)
    rw [sub_add_cancel] at he
    unfold f
    rw [Real.rpow_add_one hp.ne',he]
    ring
  have h₁ := integrableOn_Ioi_rpow_of_lt (show -s+1 < -1 by linarith) zero_lt_one
  have h₂ := integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
  have h₃ := integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
  have hi : IntegrableOn f (Ioi 1) := ((h₁.sub (h₂.const_mul 2)).add h₃).const_mul s
  refine (lintegral_congr_ae (he.mono fun t ht => congrArg ENNReal.ofReal ht)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi ?_]
  · unfold f
    rw [integral_const_mul,integral_add (show IntegrableOn (fun t : ℝ => t^(-s+1)-2*t^(-s)) (Ioi 1) volume from
      h₁.sub (h₂.const_mul 2)) h₃,
      integral_sub h₁ (h₂.const_mul 2),integral_const_mul]
    simp only [integral_Ioi_rpow_of_lt (show -s + 1 < -1 by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one,
      Real.one_rpow,sub_add_cancel]
    congr 1
    rw [show -s+1+1 = -(s-2) by ring,show -s+1 = -(s-1) by ring]
    have hs : 0 < s := by linarith
    have hp : 0 < s - 1 := by linarith
    have hq : 0 < s - 2 := by linarith
    field_simp
    ring
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
  have hp : 0 < t := lt_trans zero_lt_one h'
  have hs : 0 < s := by linarith
  change 0 ≤ f t
  rw [← ht]
  positivity

abbrev beta (K : Type) [RCLike K] : ℝ := dim K

theorem beta_cases (K : Type) [RCLike K] : beta K = 1 ∨ beta K = 2 := by
  rcases dim_cases K with h | h <;> simp [beta,h]

theorem beta_pos (K : Type) [RCLike K] : 0 < beta K := by
  rcases beta_cases K with h | h <;> rw [h] <;> norm_num

theorem radial_formula (K : Type) [RCLike K] {s : ℝ} (hs : beta K < s) :
    radialSize K s =
      ENNReal.ofReal (if dim K = 1 then 1/(s-1) else 2/((s-1)*(s-2))) * rowUnit K := by
  rw [radialLayer K ((beta_pos K).trans hs)]
  unfold beta at hs
  rcases dim_cases K with h | h
  · rw [h,Nat.cast_one] at hs
    rw [h,oneLayer hs,if_pos rfl]
  rw [h,Nat.cast_ofNat] at hs
  rw [h,twoLayer hs,if_neg (by decide)]

theorem radial_regular (K : Type) [RCLike K] {s : ℝ} (hs : beta K < s) :
    Regular (radialSize K s) := by
  rw [radial_formula K hs]
  refine Regular.mul ⟨ENNReal.ofReal_pos.mpr ?_,ENNReal.ofReal_lt_top⟩ (rowUnit_reg K)
  unfold beta at hs
  rcases dim_cases K with h | h
  · rw [h,Nat.cast_one] at hs
    rw [if_pos h]
    exact div_pos zero_lt_one (sub_pos.mpr hs)
  rw [h,Nat.cast_ofNat] at hs
  rw [if_neg (by omega)]
  exact div_pos (by norm_num) (mul_pos (by linarith) (sub_pos.mpr hs))

theorem radial_ratio (K : Type) [RCLike K] :
    radialSize K (3*beta K/2) =
    ENNReal.ofReal (beta K+1) * radialSize K (2*beta K) := by
  have hp := beta_pos K
  rw [radial_formula K (by linarith),radial_formula K (by linarith : beta K < 2*beta K),
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ beta K+1)]
  unfold beta
  rcases dim_cases K with h | h <;> norm_num [h]

end Erdos89.Pencil

end

/-!
# Volume changes for a pair of vectors over the real or complex field
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [SecondCountableTopology E]
    [MeasureSpace E] [BorelSpace E] [SFinite (volume : Measure E)]
    [(volume : Measure E).IsAddLeftInvariant]

def block (a b c d : K) (z : E × E) := (a • z.1 + b • z.2, c • z.1 + d • z.2)

theorem shearBottom (a : K) :
    MeasurePreserving (fun z : E × E => (z.1,a • z.1 + z.2)) volume volume := by
  apply (MeasurePreserving.id (volume : Measure E)).skew_product
    (μc:=volume) (g:=fun x y => a • x + y)
  · unfold Function.uncurry
    fun_prop
  exact Eventually.of_forall fun x => (measurePreserving_add_left _ _).map_eq

theorem shearTop (a : K) :
    MeasurePreserving (fun z : E × E => (z.1 + a • z.2,z.2)) volume volume := by
  have hh := Measure.measurePreserving_swap.comp
    ((shearBottom (E:=E) a).comp Measure.measurePreserving_swap)
  simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk,add_comm] at hh
  exact hh

variable {n : ℕ} (hscale : ∀ r : K, r ≠ 0 →
    MeasurePreserving (fun x : E => r • x) (ENNReal.ofReal (‖r‖^n) • volume) volume)
include hscale

omit [SecondCountableTopology E] [BorelSpace E] [(volume : Measure E).IsAddLeftInvariant] in
theorem diagonalVolume {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    MeasurePreserving (fun z : E × E => (a • z.1,b • z.2))
      (ENNReal.ofReal (‖a*b‖^n) • volume) volume := by
  have h := (hscale a ha).prod (hscale b hb)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul
    (by positivity),← mul_pow,← norm_mul] at h
  exact h

theorem blockVolumePivot {a b c d : K} (ha : a ≠ 0) (hd : ‖a*d-b*c‖ = 1) :
    MeasurePreserving (block (E:=E) a b c d) volume volume := by
  let r := (a*d-b*c)/a
  have he : a*r = a*d-b*c := mul_div_cancel₀ _ ha
  have hr : r ≠ 0 := by
    intro h
    rw [← he,h,mul_zero,norm_zero] at hd
    exact zero_ne_one hd
  have h := diagonalVolume hscale ha hr
  rw [he,hd,one_pow,ENNReal.ofReal_one,one_smul] at h
  have heq : block (E:=E) a b c d = (fun z => (z.1,(c/a) • z.1 + z.2)) ∘
      (fun z => (a • z.1,r • z.2)) ∘ (fun z : E × E => (z.1 + (b/a) • z.2,z.2)) := by
    ext1 z
    simp only [Function.comp_apply,block,smul_add,smul_smul,mul_div_cancel₀ _ ha,
      div_mul_cancel₀ _ ha]
    refine Prod.ext rfl ?_
    rw [add_assoc,← add_smul,show c/a*b+r=d by unfold r; field_simp;ring]
  rw [heq]
  exact (shearBottom _).comp (h.comp (shearTop _))

theorem blockVolume {a b c d : K} (hd : ‖a*d-b*c‖ = 1) :
    MeasurePreserving (block (E:=E) a b c d) volume volume := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro h; simp [ha,h] at hd
    have he : ‖b*c-a*d‖ = 1 := by rw [norm_sub_rev,hd]
    have hh := (blockVolumePivot hscale hb he).comp Measure.measurePreserving_swap
    simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,block,add_comm] at hh
    exact hh
  exact blockVolumePivot hscale ha hd

end Pair

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem area_apply (x y : Row K) : area x y = x.1 * y.2 - x.2 * y.1 := rfl

def gram (z : Mat K) := 1 + rowSq z.1 + rowSq z.2 + ‖area z.1 z.2‖^2

@[fun_prop] theorem gram_cont : Continuous (gram (K:=K)) := by
  unfold gram
  simp only [area_apply]
  fun_prop

theorem gram_pos (z : Mat K) : 0 < gram z :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
    (rowSq_nn _)) (rowSq_nn _)) (sq_nonneg _)

def normalRow (u : Row K) (z : Mat K) := u.1 • z.2 - u.2 • z.1

def turn (u : Row K) := block (E:=K) (conj u.1) (conj u.2) (-u.2) u.1
def turnMat (u : Row K) := block (E:=Row K) (conj u.1) (conj u.2) (-u.2) u.1

theorem turn_snd (u x : Row K) : (turn u x).2 = area u x := by
  simp [turn,block,area,sub_eq_neg_add]

theorem turnMat_snd (u : Row K) (z : Mat K) : (turnMat u z).2 = normalRow u z := by
  simp [turnMat,block,normalRow,sub_eq_neg_add]

theorem turn_det (u : Row K) :
    conj u.1 * u.1 - conj u.2 * (-u.2) = (rowSq u : K) := by
  simp [rowSq,RCLike.conj_mul]

theorem turn_preserves {u : Row K} (hu : rowSq u = 1) :
    MeasurePreserving (turn u) volume volume := by
  apply blockVolume (n:=dim K) (fun r hr => mul_preserves r hr)
  rw [turn_det,hu,RCLike.ofReal_one,norm_one]

theorem turnMat_preserves {u : Row K} (hu : rowSq u = 1) :
    MeasurePreserving (turnMat u) volume volume := by
  apply blockVolume (n:=2*dim K) scale_row
  rw [turn_det,hu,RCLike.ofReal_one,norm_one]

theorem turn_size (u x : Row K) : rowSq (turn u x) = rowSq u * rowSq x := by
  apply RCLike.ofReal_injective (K:=K)
  simp only [rowSq,turn,block,smul_eq_mul,
    RCLike.ofReal_pow,← RCLike.mul_conj,map_add,map_mul,map_neg,starRingEnd_self_apply]
  ring

theorem turn_area (u : Row K) (z : Mat K) :
    area (turnMat u z).1 (turnMat u z).2 = (rowSq u : K) * area z.1 z.2 := by
  rw [← turn_det]
  simp only [turnMat,block,area_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

theorem turn_invariant {u : Row K} (hu : rowSq u = 1) (z : Mat K) :
    gram (turnMat u z) = gram z := by
  have h₁ := turn_size u (z.1.1,z.2.1)
  have h₂ := turn_size u (z.1.2,z.2.2)
  rw [hu,one_mul] at h₁ h₂
  unfold gram
  rw [turn_area,hu,RCLike.ofReal_one,one_mul]
  simp only [rowSq,turnMat,turn,block,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem rowSq_zero {y : Row K} (h : rowSq y = 0) : y = 0 := by
  unfold rowSq at h
  apply Prod.ext <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖y.1‖,sq_nonneg ‖y.2‖]

theorem unit_row (y : Row K) :
    ∃ (u : Row K) (a : ℝ), rowSq u = 1 ∧ y = a • u := by
  by_cases h : rowSq y = 0
  · exact ⟨(1,0),0,by simp [rowSq],by rw [rowSq_zero h,zero_smul]⟩
  have hp := lt_of_le_of_ne (rowSq_nn y) (Ne.symm h)
  have hs := Real.sqrt_pos.mpr hp
  exact ⟨(Real.sqrt (rowSq y))⁻¹ • y,Real.sqrt (rowSq y),by
    rw [rowSq_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ h],
    (smul_inv_smul₀ hs.ne' y).symm⟩

theorem area_weight (x u : Row K) (a : ℝ) :
    ‖area x (a • u)‖^2 = a^2 * ‖area u x‖^2 := by
  have he : area x (a • u) = a • -(area u x) := by
    simp only [area_apply,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul]
    ring
  rw [he,norm_smul,norm_neg,mul_pow,Real.norm_eq_abs,sq_abs]

def damp (a : ℝ) (x : Row K) := ((Real.sqrt a)⁻¹ • x.1, x.2)

theorem damp_preserving {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (damp (K:=K) a)
      (ENNReal.ofReal (a ^ (-(beta K/2))) • volume) volume := by
  have hp := (Real.sqrt_pos.mpr ha)
  have hm := (mul_preserves (K:=K) ((↑(Real.sqrt a))⁻¹)
    (inv_ne_zero (RCLike.ofReal_ne_zero.mpr hp.ne'))).prod
    (MeasurePreserving.id (volume : Measure K))
  rw [Measure.prod_smul_left,norm_inv,RCLike.norm_ofReal,abs_of_pos hp,inv_pow] at hm
  rw [Real.rpow_neg ha.le,Real.rpow_div_two_eq_sqrt _ ha.le,beta,Real.rpow_natCast]
  have hd : damp (K:=K) a = Prod.map (fun x : K => (↑(Real.sqrt a))⁻¹ * x) id := by
    ext1 x
    simp [damp,Prod.map,RCLike.real_smul_eq_coe_mul]
  rw [hd]
  exact hm

theorem gram_factor (y : Row K) :
    ∃ D : Row K → Row K,
      MeasurePreserving D
        (ENNReal.ofReal ((1+rowSq y)^(-(beta K/2))) • volume) volume ∧
      ∀ x, gram (x,y) = (1+rowSq y) * (1+rowSq (D x)) := by
  obtain ⟨u,a,hu,hy⟩ := unit_row y
  have hp : 0 < 1+rowSq y := add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn y)
  refine ⟨damp (1+rowSq y) ∘ turn u, (damp_preserving hp).comp
    ((turn_preserves hu).smul_measure _),?_⟩
  intro x
  have hq : rowSq (turn u x) = rowSq x := by rw [turn_size,hu,one_mul]
  have hr : rowSq y = a^2 := by rw [hy,rowSq_smul,hu,mul_one]
  have he : ‖area x y‖^2 = rowSq y * ‖(turn u x).2‖^2 := by
    rw [hr,hy,turn_snd,area_weight]
  change 1 + rowSq x + rowSq y + ‖area x y‖^2 = _
  rw [he,← hq]
  have hD (z : Row K) : rowSq (damp (1+rowSq y) z) =
      (1+rowSq y)⁻¹ * ‖z.1‖^2 + ‖z.2‖^2 := by
    rw [rowSq]
    simp only [damp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hp.le]
  rw [Function.comp_apply,hD]
  change 1 + (‖(turn u x).1‖^2 + ‖(turn u x).2‖^2) + _ + _ = _
  field_simp
  ring

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

theorem gram_slice (y : Row K) (s : ℝ) :
    ∫⁻ x : Row K, ENNReal.ofReal ((gram (x,y))^(-s)) =
      ENNReal.ofReal ((1+rowSq y)^(beta K/2 - s)) * radialSize K s := by
  obtain ⟨D,hD,he⟩ := gram_factor y
  have hm : Measurable (fun x : Row K => ENNReal.ofReal ((1+rowSq x)^(-s))) := by fun_prop
  have hh := hD.lintegral_comp hm
  rw [lintegral_smul_measure,smul_eq_mul] at hh
  have hp : 0 < 1+rowSq y := add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn y)
  unfold radialSize
  rw [← hh,← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
    ← Real.rpow_add hp,show beta K/2-s+-(beta K/2) = -s by ring,
    ← lintegral_const_mul _ (show Measurable
      (fun x => ENNReal.ofReal ((1+rowSq (D x))^(-s))) from hm.comp hD.measurable)]
  apply lintegral_congr
  intro x
  rw [he,Real.mul_rpow hp.le (add_nonneg zero_le_one (rowSq_nn _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)]

def base (z : Mat K) := gram z ^ (-(beta K/2))

def rowKernel (x : Row K) := (1+rowSq x) ^ (-(beta K))

def kernelAt (u : Row K) (z : Mat K) := rowKernel (normalRow u z)

theorem base_pos (z : Mat K) : 0 < base z := Real.rpow_pos_of_pos (gram_pos z) _

theorem rowKernel_pos (x : Row K) : 0 < rowKernel x :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn _)) _

theorem rowKernel_le (x : Row K) : rowKernel x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (rowSq_nn x))
    (neg_nonpos.mpr (beta_pos K).le)

@[fun_prop] theorem base_cont : Continuous (base (K:=K)) :=
  gram_cont.rpow_const (fun z => Or.inl (gram_pos z).ne')

@[fun_prop] theorem rowKernel_cont : Continuous (rowKernel (K:=K)) :=
  (continuous_const.add rowSq_cont).rpow_const (fun x =>
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn x)).ne')

@[fun_prop] theorem kernelAt_cont : Continuous (Function.uncurry (kernelAt (K:=K))) := by
  unfold Function.uncurry kernelAt normalRow
  fun_prop

theorem rowKernel_integral (K : Type) [RCLike K] :
    ∫⁻ x : Row K, ENNReal.ofReal ((rowKernel x)^2) = radialSize K (2*beta K) := by
  unfold radialSize rowKernel
  apply lintegral_congr
  intro x
  rw [← Real.rpow_mul_natCast (add_nonneg zero_le_one (rowSq_nn _))]
  norm_num
  ring_nf

theorem base_fourth (K : Type) [RCLike K] :
    ∫⁻ z : Mat K, ENNReal.ofReal ((base z)^4) =
      radialSize K (2*beta K) * radialSize K (3*beta K/2) := by
  have he (z : Mat K) : (base z)^4 = gram z ^ (-(2*beta K)) := by
    rw [base,← Real.rpow_mul_natCast (gram_pos _).le]
    norm_num
    ring_nf
  simp only [he]
  have hm : Measurable (fun z : Mat K => ENNReal.ofReal (gram z ^ (-(2*beta K)))) := by fun_prop
  rw [show (volume : Measure (Mat K)) = volume.prod volume from rfl, lintegral_prod_symm _ hm.aemeasurable]
  simp only [gram_slice,show beta K/2-2*beta K=-(3*beta K/2) by ring]
  rw [lintegral_mul_const _ (show Measurable
    (fun y : Row K => ENNReal.ofReal ((1+rowSq y)^(-(3*beta K/2)))) by fun_prop),mul_comm]
  rfl

theorem base_third_slice (y : Row K) :
    ∫⁻ x : Row K, ENNReal.ofReal ((base (x,y))^3) =
      ENNReal.ofReal (rowKernel y) * radialSize K (3*beta K/2) := by
  have he (z : Mat K) : (base z)^3 = gram z ^ (-(3*beta K/2)) := by
    rw [base,← Real.rpow_mul_natCast (gram_pos _).le]
    norm_num
    ring_nf
  simp only [he,gram_slice,show beta K/2-3*beta K/2= -beta K by ring]
  rfl

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

def normMass (K : Type) [RCLike K] :=
  radialSize K (2*beta K) * radialSize K (3*beta K/2)

def jointMass (K : Type) [RCLike K] := (normMass K).toReal

def offsetMass (K : Type) [RCLike K] := (radialSize K (2*beta K)).toReal

theorem offset_reg (K : Type) [RCLike K] : Regular (radialSize K (2*beta K)) :=
  radial_regular K (by linarith [beta_pos K])

theorem normMass_reg (K : Type) [RCLike K] : Regular (normMass K) :=
  (offset_reg K).mul (radial_regular K (by linarith [beta_pos K]))

theorem joint_pos (K : Type) [RCLike K] : 0 < jointMass K := (normMass_reg K).real

theorem offset_pos (K : Type) [RCLike K] : 0 < offsetMass K := (offset_reg K).real

theorem joint_offset (K : Type) [RCLike K] :
    jointMass K = (beta K+1) * (offsetMass K)^2 := by
  unfold jointMass normMass offsetMass
  rw [radial_ratio,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [beta_pos K])]
  ring

theorem row_sharp (K : Type) [RCLike K] :
    ∫⁻ z : Mat K, ENNReal.ofReal (base z^3 * rowKernel z.2) = normMass K := by
  have hm : Measurable (fun z : Mat K => ENNReal.ofReal (base z^3 * rowKernel z.2)) := by
    fun_prop
  rw [show (volume : Measure (Mat K)) = volume.prod volume from rfl,lintegral_prod_symm _ hm.aemeasurable]
  have hi (y : Row K) : ∫⁻ x : Row K, ENNReal.ofReal (base (x,y)^3 * rowKernel y) =
      ENNReal.ofReal (rowKernel y^2) * radialSize K (3*beta K/2) := by
    simp only [ENNReal.ofReal_mul (pow_nonneg (base_pos _).le 3)]
    rw [lintegral_mul_const _ (show Measurable
      (fun x : Row K => ENNReal.ofReal (base (x,y)^3)) by fun_prop),
      base_third_slice,sq,ENNReal.ofReal_mul (rowKernel_pos _).le]
    ring
  simp only [hi]
  rw [lintegral_mul_const _ (show Measurable
    (fun y : Row K => ENNReal.ofReal (rowKernel y^2)) by fun_prop),rowKernel_integral]
  rfl

@[fun_prop] theorem kernelAt_right (u : Row K) : Continuous (kernelAt u) :=
  by unfold kernelAt normalRow; fun_prop

@[fun_prop] theorem kernelAt_left (z : Mat K) : Continuous (fun u => kernelAt u z) :=
  by unfold kernelAt normalRow; fun_prop

theorem joint_sharp {u : Row K} (hu : rowSq u = 1) :
    ∫⁻ z : Mat K, ENNReal.ofReal (base z^3 * kernelAt u z) = normMass K := by
  rw [← row_sharp,← (turnMat_preserves hu).lintegral_comp
    (show Measurable (fun z => ENNReal.ofReal (base z^3 * rowKernel z.2)) by fun_prop)]
  simp only [turnMat_snd,base,turn_invariant hu,kernelAt]

theorem real_from_mass {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {a : ℝ≥0∞} (ha : Regular a) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (he : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = a) :
    Integrable f μ ∧ ∫ x, f x ∂μ = a.toReal := by
  have h : 0 ≤ᵐ[μ] f := Eventually.of_forall hp
  exact ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h).mpr (he ▸ ha.2)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae h hm.aestronglyMeasurable,he]⟩

theorem kernel_norm (K : Type) [RCLike K] :
    Integrable (fun y : Row K => rowKernel y^2) volume ∧
    ∫ y : Row K, rowKernel y^2 = offsetMass K :=
  real_from_mass (offset_reg K) (by fun_prop) (fun _ => sq_nonneg _) (rowKernel_integral K)

theorem base_norm (K : Type) [RCLike K] :
    Integrable (fun z : Mat K => base z^4) volume ∧
    ∫ z : Mat K, base z^4 = jointMass K :=
  real_from_mass (normMass_reg K) (by fun_prop) (fun _ => pow_nonneg (base_pos _).le _)
    (base_fourth K)

theorem unit_norm {u : Row K} (hu : rowSq u = 1) :
    Integrable (fun z => base z^3 * kernelAt u z) volume ∧
    ∫ z, base z^3 * kernelAt u z = jointMass K :=
  real_from_mass (normMass_reg K) (by fun_prop)
    (fun _ => mul_nonneg (pow_nonneg (base_pos _).le _) (rowKernel_pos _).le) (joint_sharp hu)

end Erdos89.Pencil

end
