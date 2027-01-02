module

public import Erdos89.NormalizeLabels

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

variable {Ω α β γ δ : Type*} (p : Law Ω)

def marginal (X : Ω → α) : Law α :=
  ⟨p.values X,p.mass X,fun _ h => p.mass_pos h,p.mass_total X⟩

theorem avg_marginal (X : Ω → α) (f : α → ℝ) :
    (p.marginal X).avg f = p.avg (fun z => f (X z)) :=
  (p.avg_factors X f).symm

theorem marginal_id_mass (X : Ω → α) (i : α) :
    (p.marginal X).mass id i = p.mass X i := by
  rw [mass_indicator,avg_marginal,← mass_indicator]
  rfl

theorem marginal_mass (X : Ω → α) (Y : α → β) (j : β) :
    (p.marginal X).mass Y j = p.mass (fun z => Y (X z)) j := by
  rw [mass_indicator,avg_marginal,← mass_indicator]

theorem marginal_ent (X : Ω → α) (Y : α → β) :
    (p.marginal X).ent Y = p.ent (fun z => Y (X z)) := by
  simp only [ent,avg_marginal,marginal_mass]

def given (Y : Ω → β) (j : β) : Law Ω :=
  if h : j ∈ p.values Y then
    { space := p.fiber Y j
      wt := fun z => p.wt z / p.mass Y j
      pos := fun _ hz => div_pos (p.pos _ (p.mem_fiber.mp hz).1) (p.mass_pos h)
      total := by
        rw [← Finset.sum_div]
        exact div_self (p.mass_pos h).ne' }
  else p

theorem given_space {Y : Ω → β} {j : β} (h : j ∈ p.values Y) :
    (p.given Y j).space = p.fiber Y j := by simp [given,h]

theorem given_wt {Y : Ω → β} {j : β} (h : j ∈ p.values Y) (z : Ω) :
    (p.given Y j).wt z = p.wt z / p.mass Y j := by simp [given,h]

theorem given_mass {Y : Ω → β} {j : β} (h : j ∈ p.values Y) (X : Ω → α) (i : α) :
    (p.given Y j).mass X i = p.mass (joint X Y) (i,j) / p.mass Y j := by
  simp only [mass,fiber,given_space _ h,given_wt _ h,← sum_div,filter_filter,joint,
    Prod.mk.injEq,and_comm]

theorem given_values {Y : Ω → β} {j : β} (h : j ∈ p.values Y) (X : Ω → α) :
    (p.given Y j).values X = p.after X Y j := by rw [values,given_space _ h]; rfl

theorem avg_given (Y : Ω → β) (f : β → Ω → ℝ) :
    (p.marginal Y).avg (fun j => (p.given Y j).avg (f j)) = p.avg (fun z => f (Y z) z) := by
  unfold avg marginal
  dsimp only
  rw [← p.sum_fibers Y (fun z => p.wt z * f (Y z) z)]
  apply sum_congr rfl
  intro j hj
  rw [given_space _ hj,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [given_wt _ hj,(p.mem_fiber.mp hz).2,← mul_assoc,mul_div_cancel₀ _ (p.mass_pos hj).ne']

theorem avg_posterior (X : Ω → α) (Y : Ω → β) (g : β → α → ℝ) :
    (p.marginal Y).avg (fun j => ((p.given Y j).marginal X).avg (g j)) =
      p.avg (fun z => g (Y z) (X z)) := by
  simp only [avg_marginal (p.given _ _)]
  exact p.avg_given Y (fun j z => g j (X z))

theorem entropy_given (X : Ω → α) (Y : Ω → β) :
    (p.marginal Y).avg (fun j => (p.given Y j).ent X) = p.cond X Y := by
  unfold cond ent
  rw [p.avg_given,← p.avg_sub]
  apply p.avg_congr
  intro z hz
  rw [p.given_mass (p.val_mem Y hz),log_div (show p.mass (joint X Y) (X z,Y z) ≠ 0 from (p.observed (joint X Y) hz).ne') (p.observed Y hz).ne']
  unfold joint
  ring

end Erdos89.Law

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

variable {Ω α β γ δ : Type*} (p : Law Ω)

variable (X : Ω → α) (Y : Ω → β)

def productMass (z : α × β) := p.mass X z.1 * p.mass Y z.2
def infoRatio (z : α × β) := p.productMass X Y z / p.mass (joint X Y) z

theorem joint_subset :
    p.values (joint X Y) ⊆ p.values X ×ˢ p.values Y := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hz
  exact mem_product.mpr ⟨p.val_mem X hx,p.val_mem Y hx⟩

theorem productMass_nn (z : α × β) : 0 ≤ p.productMass X Y z :=
  mul_nonneg (p.mass_nonneg _ _) (p.mass_nonneg _ _)

theorem productMass_pos {z : α × β} (hz : z ∈ p.values (joint X Y)) :
    0 < p.productMass X Y z := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (p.joint_subset X Y hz)
  exact mul_pos (p.mass_pos h₁) (p.mass_pos h₂)

theorem ratio_pos {z : α × β} (hz : z ∈ p.values (joint X Y)) :
    0 < p.infoRatio X Y z := div_pos (p.productMass_pos X Y hz) (p.mass_pos hz)

theorem cancel_ratio {z : α × β} (hz : z ∈ p.values (joint X Y)) :
    p.mass (joint X Y) z * p.infoRatio X Y z = p.productMass X Y z :=
  mul_div_cancel₀ _ (p.mass_pos hz).ne'

theorem ratio_mean :
    (p.marginal (joint X Y)).avg (p.infoRatio X Y) ≤ 1 := by
  unfold avg marginal
  dsimp only
  rw [sum_congr rfl (fun _ hz => p.cancel_ratio X Y hz)]
  have hs := sum_le_sum_of_subset_of_nonneg (f:=p.productMass X Y)
    (p.joint_subset X Y) (fun i _ _ => p.productMass_nn X Y i)
  simp only [sum_product,productMass,← mul_sum,p.mass_total,mul_one] at hs
  exact hs

theorem ratio_log :
    (p.marginal (joint X Y)).avg (fun z => log (p.infoRatio X Y z)) = -p.info X Y := by
  rw [avg_marginal,info,ent,ent,ent,← avg_add,← avg_sub,← avg_neg]
  apply p.avg_congr
  intro z hz
  rw [infoRatio,log_div (p.productMass_pos X Y (p.val_mem (joint X Y) hz)).ne'
    (p.observed (joint X Y) hz).ne',productMass]
  simp only [joint,log_mul (p.observed X hz).ne' (p.observed Y hz).ne']
  ring

theorem ratio_slack :
    (p.marginal (joint X Y)).avg (fun z => slack (p.infoRatio X Y z)) ≤ p.info X Y := by
  unfold slack
  rw [avg_sub,p.ratio_log,avg_sub,avg_const]
  linarith only [p.ratio_mean X Y]

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Real
open scoped Classical ENNReal Topology

namespace Erdos89.Law

variable {Ω X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable {α β : Type*} (p : Law Ω) (A : Ω → α) (B : Ω → β)
    (M : α → Measure X) (N : β → Measure Y)
    [∀ i, IsProbabilityMeasure (M i)] [∀ j, IsProbabilityMeasure (N j)]

theorem mix_product (s : Set (X × Y)) :
    ((p.marginal A).mix M).prod ((p.marginal B).mix N) s =
      ∑ z ∈ p.values A ×ˢ p.values B,
        ENNReal.ofReal (p.productMass A B z) * (M z.1).prod (N z.2) s := by
  have := (p.marginal B).mix_prob (m:=N) (fun _ _ => inferInstance)
  rw [mix_prod,mix_eval,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [prod_mix,mix_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [productMass,ENNReal.ofReal_mul (p.mass_nonneg _ _),mul_assoc]
  rfl

theorem mix_independent (s : Set (X × Y)) :
    ((p.marginal (joint A B)).mix (fun z => (M z.1).prod (N z.2))) s ≤
      ((p.marginal A).mix M).prod ((p.marginal B).mix N) s +
        ENNReal.ofReal (2 * √(p.info A B)) := by
  have h := (p.marginal (joint A B)).mix_slack
    (m:=fun z => (M z.1).prod (N z.2)) (fun _ _ => inferInstance)
    (w:=p.infoRatio A B) (fun _ hz => p.ratio_pos _ _ hz) s
  rw [mix_product]
  refine h.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (p.ratio_slack A B)) (by norm_num))))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (p.joint_subset A B))
  exact le_of_eq (Finset.sum_congr rfl fun z hz => by
    dsimp only [marginal]
    rw [p.cancel_ratio _ _ hz])

omit [∀ j, IsProbabilityMeasure (N j)] in
theorem mix_marginal {γ : Type*} (Z : Ω → γ) (f : γ → α) :
    (p.marginal Z).mix (fun z => M (f z)) = (p.marginal (fun z => f (Z z))).mix M := by
  ext s _
  rw [mix_eval,mix_eval]
  have he := (p.marginal Z).avg_factors f (fun i => (M i).real s)
  have hs : (p.marginal Z).values f = p.values (fun z => f (Z z)) := by
    simp only [marginal,values,Finset.image_image,Function.comp_def]
  rw [hs] at he
  simp only [marginal_mass] at he
  have hh := congrArg ENNReal.ofReal he
  rw [avg,ENNReal.ofReal_sum_of_nonneg (fun _ hz =>
    mul_nonneg ((p.marginal Z).pos _ hz).le measureReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (p.mass_nonneg _ _) measureReal_nonneg)] at hh
  simpa only [marginal,ENNReal.ofReal_mul (p.mass_nonneg _ _),
    Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh

end Erdos89.Law

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

namespace Cells

variable {α β Ω : Type} {C : Cells (α × β) K}
    {U V : Mat K →ₗ[ℝ] Row K}

structure Endpoints (C : Cells (α × β) K) (U V : Mat K →ₗ[ℝ] Row K) : Prop where
  left : Function.Surjective U
  right : Function.Surjective V
  split : ∃ (M : α → Measure (Row K)) (N : β → Measure (Row K)),
    (∀ i, IsProbabilityMeasure (M i)) ∧ (∀ j, IsProbabilityMeasure (N j)) ∧
    ∀ z, (volume.restrict (C.box z)).map (U.prod V) = (M z.1).prod (N z.2)

theorem Endpoints.control (h : C.Endpoints U V) (p : Law Ω) (X : Ω → α) (Y : Ω → β) :
    EndpointBound (C.cloud (p.marginal (Law.joint X Y))) U V (p.info X Y) := by
  obtain ⟨M,N,hM,hN,he⟩ := h.split
  let μ := C.cloud (p.marginal (Law.joint X Y))
  have hm := (U.prod V).continuous_of_finiteDimensional.measurable
  have hj : μ.map (U.prod V) =
      (p.marginal (Law.joint X Y)).mix (fun z => (M z.1).prod (N z.2)) := by
    unfold μ cloud
    rw [Law.mix_map _ _ hm]
    exact Law.mix_congr _ fun z _ => he z
  have hl : μ.map U = (p.marginal X).mix M := by
    change μ.map (Prod.fst ∘ (U.prod V)) = _
    rw [← Measure.map_map measurable_fst hm,hj,Law.mix_map _ _ measurable_fst]
    simp only [Measure.map_fst_prod,measure_univ,one_smul]
    exact p.mix_marginal M (Law.joint X Y) Prod.fst
  have hr : μ.map V = (p.marginal Y).mix N := by
    change μ.map (Prod.snd ∘ (U.prod V)) = _
    rw [← Measure.map_map measurable_snd hm,hj,Law.mix_map _ _ measurable_snd]
    simp only [Measure.map_snd_prod,measure_univ,one_smul]
    exact p.mix_marginal N (Law.joint X Y) Prod.snd
  intro s _
  change μ.map (U.prod V) s ≤ (μ.map U).prod (μ.map V) s + _
  rw [hj,hl,hr]
  exact p.mix_independent X Y M N s

end Cells

end Erdos89.Pencil

end
