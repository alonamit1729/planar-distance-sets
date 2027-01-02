module

public import Erdos89.OrbitGrid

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

open Finset NumberField Descent Places Charts Weighted
variable {σ τ : F.K →+* ℂ} {U : Finset (F.K →+* ℂ)} {c c' : Comparison}
    {x y : ℂ} {g : Motion} {H T r : ℝ}

theorem orbit_norm {A : ℝ} (hr : ‖readout r σ x - readout r σ y‖ ≤ A)
    (hi : ‖readout r (pre F.stable σ) x - readout r (pre F.stable σ) y‖ ≤ A)
    (ht : τ ∈ orbit F.stable σ) : ‖readout r τ x - readout r τ y‖ ≤ A := by
  simp only [orbit,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact hr
  · rw [readout_post,readout_post,← map_sub,Complex.norm_conj]
    exact hr
  · exact hi
  rw [readout_post,readout_post,← map_sub,Complex.norm_conj]
  exact hi

def unitRadius (P : Finset ℂ) (F : StableField) (θ : ℝ) :=
  radius F (exp (3*θ)) (L P.card)

structure PairModel (F : StableField) (U : Finset (F.K →+* ℂ))
    (a : FieldAxes K β) (φ : K →+* ℂ) (r : ℝ)
    (z : ℂ → U → Coord (β ⊕ β)) (t : Motion → U → K) : Prop where
  norm : ∀ w : K, ‖φ w‖ = ‖w‖
  number : ∀ i : U, Fintype.card (β ⊕ β) ≤ (orbit F.stable i.val).card
  fst : ∀ (x) (i : U), φ (a.double (z x i)).1 = readout r i.val x
  snd : ∀ (x) (i : U), φ (a.double (z x i)).2 = readout r (pre F.stable i.val) x
  slope : ∀ (g) (i : U), φ (t g i) = multiplier i.val g

namespace PairModel

variable {a : FieldAxes K β} {φ : K →+* ℂ} {t : Motion → U → K}
    {z : ℂ → U → Coord (β ⊕ β)}

theorem grid (m : PairModel F U a φ (unitRadius P F θ) z t)
    (ctx : Conditions P F θ) (h : Calibrated n θ q C) (s : Selection F n U) :
    CellGrid P q (level q 450) z := by
  unfold unitRadius at m
  apply orbit_grid ctx h s z m.number
  · intro x hx i
    apply (a.double_lo _).trans
    rw [Prod.norm_def,max_le_iff]
    constructor
    · rw [← m.norm,m.fst]
      exact readout_le ctx.room hx _
    rw [← m.norm,m.snd]
    exact readout_le ctx.room hx _
  intro x y i σ hσ
  refine orbit_norm (σ:=i.val) ?_ ?_ hσ
  · rw [← show φ (a.double (z x i)).1 = _ from m.fst x i,
      ← m.fst y i,← map_sub,m.norm]
    have he := (norm_fst_le _).trans (a.double_up (z x i - z y i))
    rw [map_sub] at he
    exact he
  rw [← show φ (a.double (z x i)).2 = _ from m.snd x i,← m.snd y i,← map_sub,m.norm]
  have he := (norm_snd_le _).trans (a.double_up (z x i - z y i))
  rw [map_sub] at he
  exact he

end PairModel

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

namespace PairModel

variable {a : FieldAxes K β} {φ : K →+* ℂ} {t : Motion → U → K}
    {z : ℂ → U → Coord (β ⊕ β)}

theorem applies (m : PairModel F U a φ r z t) (ctx : Conditions P F θ)
    (hc : c ∈ all P) (hc' : c' ∈ all P) (he : ofPair c = ofPair c') (i : U) :
    a.double (z (Sample.target c) i - z (Sample.target c') i) =
      (t (ofPair c) i * (a.double (z (Sample.source c) i - z (Sample.source c') i)).1,
      (t (ofPair c) i)⁻¹ * (a.double (z (Sample.source c) i - z (Sample.source c') i)).2) := by
  rw [map_sub,map_sub]
  apply Prod.ext
  · apply φ.injective
    simp only [Prod.fst_sub,map_sub,map_mul,m.slope,m.fst]
    exact readout_match ctx hc hc' he r _
  apply φ.injective
  simp only [Prod.snd_sub,map_sub,map_mul,map_inv₀,m.slope,m.snd]
  have hh := readout_match ctx hc hc' he r (pre F.stable i.val)
  rw [pre_multiplier F.stable i.val (angle ctx hc).unit] at hh
  exact hh

theorem chart (m : PairModel F U a φ r z t) (ctx : Conditions P F θ)
    (h : Calibrated n θ q C) (hs : R ⊆ all P)
    (hn : ∀ c ∈ R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) :
    ExactChart R a.grid h.widths z t := by
  have hh (c) (hc : c ∈ R) (i : U) : Moderate q (t (ofPair c) i) := by
    have hm := moderate ctx h (hs hc) (hn _ hc) i.val
    rw [← m.slope] at hm
    simpa only [Moderate,m.norm] using hm
  refine ⟨fun x hx i => moderate_grid a h.toLarge (hh x hx i),?_⟩
  intro x hx y hy he i
  exact a.grid_exact (moderate_ne (hh x hx i)) (m.applies ctx (hs hx) (hs hy) he i)

theorem exclude [Nonempty β] (m : PairModel F U a φ (unitRadius P F θ) z t)
    (ctx : Conditions P F θ) (h : Calibrated n θ q C) (hs : SparseCount C)
    (hc : 0 < C) (hg : GapAt K q) (s : Selection F n U)
    (hR : Batch P q R) (hn : ∀ c ∈ R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1) :
    False :=
  (m.grid ctx h s).exclude h.toLarge ctx hs hc hg hR (m.chart ctx h hR.all_mem hn)

end PairModel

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

theorem free_pre (h : Nonreal F) (σ : F.K →+* ℂ) : pre F.stable σ ≠ σ := by
  intro he
  apply h
  apply AlgEquiv.ext
  intro x
  exact σ.injective (DFunLike.congr_fun he x)

theorem orbit_pair (h : Nonreal F) (σ : F.K →+* ℂ) : 2 ≤ (orbit F.stable σ).card := by
  have hs : ({pre F.stable σ,σ} : Finset (F.K →+* ℂ)) ⊆ orbit F.stable σ := by
    intro τ hτ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hτ
    rcases hτ with rfl|rfl <;> simp [orbit]
  have hh := Finset.card_le_card hs
  simpa [free_pre h σ] using hh

theorem orbit_four (h : Nonreal F) (hr : post σ ≠ σ) (hc : pre F.stable σ ≠ post σ) :
    4 ≤ (orbit F.stable σ).card := by
  have h₁ := free_pre h σ
  have h₂ : post (pre F.stable σ) ≠ pre F.stable σ := by
    intro he
    apply hr
    rw [← pre_post F.stable σ] at he
    simpa only [pre_pre F.stable] using congrArg (pre F.stable) he
  have h₃ : post (pre F.stable σ) ≠ σ := by
    intro he
    exact hc (by simpa only [post_post] using congrArg post he)
  have h₄ : post (pre F.stable σ) ≠ post σ := by
    intro he
    apply h₁
    simpa only [post_post] using congrArg post he
  simp [orbit,Ne.symm hr,Ne.symm h₁,Ne.symm h₂,Ne.symm hc,Ne.symm h₃,Ne.symm h₄]

theorem real_model (h : Nonreal F) (hr : ∀ σ ∈ U, post σ = σ) (r : ℝ) :
    ∃ z t, PairModel F U axisR Complex.ofRealHom r z t := by
  let z (x : ℂ) (i : U) := axisR.double.symm
    ((readout r i.val x).re,(readout r (pre F.stable i.val) x).re)
  refine ⟨z,fun g i => (multiplier i.val g).re,fun w => Complex.norm_real w,?_,?_,?_,?_⟩
  · intro i
    simpa only [Fintype.card_sum,Fintype.card_unit] using orbit_pair h i.val
  · intro x i
    rw [show z x i = _ from rfl,LinearEquiv.apply_symm_apply]
    exact readout_real (hr _ i.property) _ _
  · intro x i
    rw [show z x i = _ from rfl,LinearEquiv.apply_symm_apply]
    exact readout_real (by rw [← pre_post F.stable i.val,hr _ i.property]) _ _
  intro g i
  exact Complex.conj_eq_iff_re.mp
    (Complex.conj_eq_iff_im.mpr (real_multiplier (hr _ i.property) g))

theorem complex_model (h : Nonreal F)
    (hr : ∀ σ ∈ U, post σ ≠ σ ∧ pre F.stable σ ≠ post σ) (r : ℝ) :
    ∃ z t, PairModel F U axisC (RingHom.id ℂ) r z t := by
  refine ⟨fun x i => axisC.double.symm
    (readout r i.val x,readout r (pre F.stable i.val) x),
    fun g i => multiplier i.val g, fun _ => rfl,?_,?_,?_ ,fun _ _ => rfl⟩
  · intro i
    simpa only [Fintype.card_sum,Fintype.card_bool] using
      orbit_four h (hr _ i.property).1 (hr _ i.property).2
  · intro x i; rw [LinearEquiv.apply_symm_apply]; rfl
  intro x i; rw [LinearEquiv.apply_symm_apply]; rfl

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

def compactRow (U : Finset (F.K →+* ℂ)) (r : ℝ) (x : ℂ) (i : U) :=
  axisC.map.symm (readout r i.val x)

theorem compact_grid (ctx : Conditions P F θ) (h : Calibrated n θ q C)
    (s : Selection F n U) (hu : ∀ σ ∈ U, pre F.stable σ = post σ) :
    CellGrid P q (level q 450) (compactRow U (unitRadius P F θ)) := by
  let r := unitRadius P F θ
  apply orbit_grid ctx h s
  · intro i
    rw [Fintype.card_bool]; exact orbit_pair ctx.nonreal _
  · intro x hx i
    apply (axisC.lo _).trans
    rw [compactRow,LinearEquiv.apply_symm_apply]
    exact readout_le ctx.room hx _
  intro x y i σ hσ
  have hh := axisC.up (compactRow U r x i - compactRow U r y i)
  rw [map_sub,compactRow,compactRow,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at hh
  refine orbit_norm (σ:=i.val) hh ?_ hσ
  rw [hu _ i.property,readout_post,readout_post,← map_sub,Complex.norm_conj]
  exact hh

open Charts.Cayley

theorem real_slope {w : ℂ} {b : ℝ} (hh : |b| ≤ 1) (hs : safe q b w)
    (hw : ‖w‖ = 1) (x y : Coord Bool) (he : axisC.map y = w * axisC.map x) :
    normal (slope b w) ((Cayley.grid hh).frame (x,y)) = 0 := by
  have he' := hs.residual_eq
  rw [hw,one_pow,sub_self,abs_zero,zero_div,zero_div,norm_eq_zero] at he'
  rw [offset_formula,he]
  have heq : Cayley.low (axisC.map x) (w * axisC.map x) -
      (slope b w : ℂ) * Cayley.high b (axisC.map x) (w * axisC.map x) =
      (Cayley.low 1 w - (slope b w:ℂ)*Cayley.high b 1 w)*axisC.map x := by
    unfold Cayley.high Cayley.low; ring
  rw [heq,he',zero_mul,map_zero]

theorem circle_exact (ctx : Conditions P F θ) (h : Large n q C)
    (hu : ∀ σ ∈ U, pre F.stable σ = post σ) (hr : R ⊆ all P)
    {b : ℝ} (hh : |b| ≤ 1)
    (hs : ∀ c ∈ R, ∀ i : U, safe q b (multiplier i.val (ofPair c))) (r : ℝ) :
    ExactChart R (Cayley.grid hh) h.widths (compactRow U r)
      (fun g i => slope b (multiplier i.val g)) := by
  have hnorm (c) (hc : c ∈ R) (i : U) : ‖multiplier i.val (ofPair c)‖ = 1 :=
    compact_multiplier F.stable (hu _ i.property)
      (angle ctx (hr hc)).unit (angle ctx (hr hc)).field
  constructor
  · intro x hx i
    apply Cayley.regular hh
    apply (hs x hx i).slope_bound h
    rw [hnorm x hx i,sub_self,abs_zero]; exact (exp_pos _).le
  intro c hc c' hc' he i
  apply real_slope hh (hs _ hc i) (hnorm _ hc i)
  simp only [map_sub,compactRow,LinearEquiv.apply_symm_apply]
  exact readout_match ctx (hr hc) (hr hc') he r i.val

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

theorem circle_exclude (ctx : Conditions P F θ) (h : Calibrated n θ q C)
    (hC : SparseCount C) (hc : 0 < C) (hg : GapAt ℝ q)
    (s : Selection F n U) (hu : ∀ σ ∈ U, pre F.stable σ = post σ)
    (hR : R ⊆ all P) (hm : ∀ z ∈ R, Middle P (middle q) (ofPair z))
    (hl : 6*allowance P q < R.card) : False := by
  have hd : (Fintype.card U:ℝ) ≤ level q 1 := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr s.small).trans (grid_scales ctx h).1
  obtain ⟨b,hb,Y,hy,hy',hs⟩ := Cayley.select_shear h.toLarge hd
    (fun i : U => multiplier i.val) R
  have h₁ : 3*(R.card:ℝ) ≤ 4*Y.card := by exact_mod_cast hy'
  obtain ⟨W,hw,hS⟩ := trim_batch h.toLarge hC ctx (hy.trans hR)
    (fun c hc => hm c (hy hc)) (by linarith [allowance_pos ctx q])
  apply (compact_grid ctx h s hu).exclude h.toLarge ctx hC hc hg hS
  exact circle_exact ctx h.toLarge hu hS.all_mem hb (fun c h => hs c (hw h)) _

theorem select_orbits (hd : 16*Places.count n ≤ F.degree) :
    ∃ U, Selection F n U ∧
      ((∀ σ ∈ U, post σ = σ) ∨ (∀ σ ∈ U, pre F.stable σ = post σ) ∨
        (∀ σ ∈ U, post σ ≠ σ ∧ pre F.stable σ ≠ post σ)) := by
  let color : (F.K →+* ℂ) → Fin 4 := fun σ =>
    if post σ = σ then 0 else if pre F.stable σ = post σ then 1 else 2
  have hn : 16*Places.count n ≤ (Finset.univ : Finset (F.K →+* ℂ)).card := by
    rw [Finset.card_univ,Embeddings.card]; exact hd
  obtain ⟨U,j,_,hU,h',hh⟩ := Places.select F.stable Finset.univ hn color
  refine ⟨U,⟨hU,h'⟩,?_⟩
  by_cases h₁ : j = 0
  · left
    intro σ hσ
    have he := (hh _ hσ).trans h₁
    unfold color at he
    split_ifs at he <;> first | assumption | contradiction
  right
  by_cases h₂ : j = 1
  · left
    intro σ hσ
    have he := (hh _ hσ).trans h₂
    unfold color at he
    split_ifs at he <;> first | assumption | contradiction
  right
  intro σ hσ
  have he := hh _ hσ
  unfold color at he
  split_ifs at he <;> first | exact False.elim (h₁ he.symm) | exact False.elim (h₂ he.symm) |
    exact ⟨by assumption, by assumption⟩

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

theorem grid_degree (ctx : Conditions P F θ) (h : Calibrated n θ q C)
    (hC : SparseCount C) (hc : 0 < C) (hg : GapAt ℝ q) (hg' : GapAt ℂ q)
    (hR : R ⊆ all P) (hm : ∀ z ∈ R, Middle P (middle q) (ofPair z))
    (hn : ∀ c ∈ R, ¬Close F (exp (3*θ)) (exp (10*θ)) P c.1)
    (hl : 6*allowance P q < R.card) :
    F.degree < 16*Places.count n := by
  by_contra! hd
  obtain ⟨U,s,hs⟩ := select_orbits hd
  obtain ⟨Y,hy,hy'⟩ := trim_batch h.toLarge hC ctx hR hm (by linarith [allowance_pos ctx q])
  rcases hs with ha|hb|ha
  · obtain ⟨_,_,m⟩ := real_model ctx.nonreal ha (unitRadius P F θ)
    exact m.exclude ctx h hC hc hg s hy' (fun _ hx => hn _ (hy hx))
  · exact circle_exclude ctx h hC hc hg s hb hR hm hl
  obtain ⟨_,_,m⟩ := complex_model ctx.nonreal ha (unitRadius P F θ)
  exact m.exclude ctx h hC hc hg' s hy' (fun _ hx => hn _ (hy hx))

theorem grid_size_bound (h : Calibrated n θ q C) (ht : 10^22 ≤ θ) :
    16*(Places.count n:ℝ) ≤ (θ/2)^3 := by
  have he := (Places.count_bounds h.toLarge).2.1
  rw [W,h.log,log_exp] at he
  have hq : (100*q)^2 ≤ (100*(2000000*θ))^2 :=
    pow_le_pow_left₀ (by linarith [h.ge]) (by linarith [h.upper]) _
  linarith only [he,hq,mul_le_mul_of_nonneg_right ht (sq_nonneg θ),sq_nonneg θ]

/-- The ambient box field already meets the next degree threshold. -/
theorem inner_degree :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      (F.degree:ℝ) ≤ (t/2)^3 := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  filter_upwards [calibrate (by linarith : 0 ≤ C),collect hC,eventually_ge_atTop ((10:ℝ)^22)]
    with t ha hb ht P F ctx
  obtain ⟨n,q,h,hg,hg'⟩ := ha
  obtain ⟨R,hR,hm,hn,hl⟩ := hb ctx h
  have hd := grid_degree ctx h hC (by linarith) hg hg' hR hm hn hl
  refine le_trans ?_ (grid_size_bound h ht)
  exact_mod_cast hd.le

end Erdos89.Rotation.Signal.Wide.Terminal.Obstruction

end
