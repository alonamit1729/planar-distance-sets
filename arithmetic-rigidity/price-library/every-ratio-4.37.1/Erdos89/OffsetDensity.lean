module

public import Erdos89.NoProduct

@[expose] public section

/-!
# Equality of null sets for a distribution and its linear images
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}


theorem measurableSet_ae_prod [SFinite ν] {p : X × Y → Prop}
    (hp : MeasurableSet {x | p x}) : MeasurableSet {x | ∀ᵐ y ∂ν, p (x,y)} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=ν) hp.compl) measurable_const

/-- A weaker condition than preservation of measure. -/
def Represents (μ : Measure X) (f : X → Y) (ν : Measure Y) :=
  ∀ p : Y → Prop, MeasurableSet {y | p y} → ((∀ᵐ x ∂μ, p (f x)) ↔ ∀ᵐ y ∂ν, p y)

namespace Represents

variable {f : X → Y} {g : Y → Z}

theorem of_preserving (h : MeasurePreserving f μ ν) : Represents μ f ν := by
  intro p hp
  rw [ae_iff,ae_iff]
  change μ (f ⁻¹' ({y | p y})ᶜ) = 0 ↔ _
  rw [h.measure_preimage hp.compl.nullMeasurableSet]
  rfl

theorem comp (h : Represents μ f ν) (k : Represents ν g ρ) (hg : Measurable g) :
    Represents μ (g ∘ f) ρ := by
  intro p hp
  exact (h (p ∘ g) (hg hp)).trans (k p hp)

theorem congr (h : Represents μ f ν) {f' : X → Y} (he : ∀ᵐ x ∂μ, f x = f' x) :
    Represents μ f' ν := by
  intro p hp
  rw [← h p hp]
  apply eventually_congr
  filter_upwards [he] with x hx
  rw [hx]

theorem inverse (h : Represents μ f ν) (r : Y → X) (hr : Measurable r)
    (he : Function.LeftInverse r f) : Represents ν r μ := by
  intro p hp
  rw [← h (fun y => p (r y)) (hr hp)]
  simp only [he _]

theorem prod [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite κ] {g : Z → W}
    (h : Represents μ f ν) (k : Represents ρ g κ) (hf : Measurable f) (hg : Measurable g) :
    Represents (μ.prod ρ) (Prod.map f g) (ν.prod κ) := by
  intro p hp
  have hfg : Measurable (Prod.map f g) := hf.prodMap hg
  rw [Measure.ae_prod_iff_ae_ae (p:=fun x => p (Prod.map f g x)) (hfg hp),Measure.ae_prod_iff_ae_ae hp]
  refine Iff.trans ?_ (h (fun y => ∀ᵐ w ∂κ, p (y,w)) (measurableSet_ae_prod hp))
  apply eventually_congr
  filter_upwards with x
  exact k (fun w => p (f x,w)) (measurable_prodMk_left hp)

end Represents

end Erdos89.Pencil

end

/-!
# Transporting a null-set comparison through fibers
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} {κ : Measure W}


theorem measurable_imp {p q : X → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x → q x} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

theorem ae_iff_and_imp {p q : X → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ↔ q x} := by
  simp only [iff_iff_implies_and_implies,ofPred_and]
  exact (measurable_imp hp hq).inter (measurable_imp hq hp)

namespace Represents

theorem refl (μ : Measure X) : Represents μ id μ := by intro _ _; rfl

theorem map {f : X → Y} (hf : Measurable f) :
    Represents μ f (μ.map f) := of_preserving ⟨hf,rfl⟩

theorem cancel {f : X → Y} {g : Y → Z} (h : Represents μ f ν)
    (k : Represents μ (g ∘ f) ρ) (hg : Measurable g) : Represents ν g ρ := by
  intro p hp
  exact (h (p ∘ g) (hg hp)).symm.trans (k p hp)

theorem fiber_imp [SFinite ν] [SFinite ρ] {f : X → Y → Z}
    (h : Represents (μ.prod ν) (fun z => (z.1,f z.1 z.2)) (μ.prod ρ))
    (hf : Measurable (fun z : X × Y => f z.1 z.2)) {p : X × Z → Prop}
    (hp : MeasurableSet {z | p z}) :
    ∀ᵐ x ∂μ, (∀ᵐ y ∂ν, p (x,f x y)) ↔ (∀ᵐ z ∂ρ, p (x,z)) := by
  let l := fun x => ∀ᵐ y ∂ν, p (x,f x y)
  let r := fun x => ∀ᵐ z ∂ρ, p (x,z)
  have hp' : MeasurableSet {z : X × Y | p (z.1,f z.1 z.2)} :=
    (measurable_fst.prodMk hf) hp
  have hl : MeasurableSet {x | l x} :=
    measurableSet_ae_prod (p:=fun z => p (z.1,f z.1 z.2)) hp'
  have hr : MeasurableSet {x | r x} := measurableSet_ae_prod hp
  have he (q : X → Prop) (hq : MeasurableSet {x | q x}) :
      (∀ᵐ x ∂μ, q x → l x) ↔ ∀ᵐ x ∂μ, q x → r x := by
    have h₁ := measurable_imp (p:=fun z : X × Y => q z.1) (measurable_fst hq) hp'
    have h₂ := measurable_imp (p:=fun z : X × Z => q z.1) (measurable_fst hq) hp
    have hw := h (fun z => q z.1 → p z) h₂
    rw [Measure.ae_prod_iff_ae_ae h₁,Measure.ae_prod_iff_ae_ae h₂] at hw
    simp only [eventually_imp_distrib_left] at hw
    exact hw
  filter_upwards [(he l hl).mp (by simp),(he r hr).mpr (by simp)] with x hx hy
  exact ⟨hx,hy⟩

end Represents

end Erdos89.Pencil

end

/-!
# Null sets under a shear in two rows
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ ν : Measure (Row K)} {r s : K}
    {p : Row K → Prop}


def Shear (μ ν : Measure (Row K)) (r : K) : Prop :=
  ∃ ρ : Measure (Row K), SFinite ρ ∧
    Represents (μ.prod ν) (fun z => (z.1,z.2+r • z.1)) (μ.prod ρ)

abbrev Pair (K : Type) := Row K × Row K
def delta (x : Pair K) := x.1 - x.2

@[fun_prop] theorem delta_cont : Continuous (delta (K:=K)) := continuous_fst.sub continuous_snd

theorem Shear.translate [SFinite ν] (h : Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b + r • (y-x))) := by
  obtain ⟨ρ,hρ,h⟩ := h
  have hm : Measurable (fun z : Pair K => z.2+r • z.1) := by fun_prop
  have hi := h.fiber_imp (f:=fun a b => b+r • a) hm (p:=fun z => p (z.2-r • z.1))
    ((show Measurable (fun z : Pair K => z.2-r • z.1) by fun_prop) hp)
  filter_upwards [hi] with x hx
  have hu := h.fiber_imp (f:=fun a b => b+r • a) hm (p:=fun z => p (z.2-r • x))
    ((show Measurable (fun z : Pair K => z.2-r • x) by fun_prop) hp)
  filter_upwards [hu] with y hy
  simp only [add_sub_cancel_right] at hx
  rw [hx,← hy]
  simp only [smul_sub,add_sub_assoc]

theorem Shear.single [SFinite μ] [SFinite ν] (h : Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ x ∂μ.prod μ, (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b+r • delta x)) := by
  have hm : MeasurableSet {x : Pair K | (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (b+r • delta x))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : Pair K × Row K => p (z.2+r • delta z.1))
    exact (show Measurable (fun z : Pair K × Row K => z.2+r • delta z.1) by fun_prop) hp
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact (Measure.ae_ae_comm hm).mpr (h.translate hp)

abbrev Quad (K : Type) := Pair K × Pair K

def shift (a : Row K) (d : Quad K) (b : Row K) :=
  b + a.2 • delta d.2 + a.1 • delta d.1

theorem Shear.double [SFinite μ] [SFinite ν] (h : Shear μ ν r) (k : Shear μ ν s)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift (r,s) d b)) := by
  have hm : MeasurableSet {d : Quad K |
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift (r,s) d b))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : Quad K × Row K => p (shift (r,s) z.1 z.2))
    exact (show Measurable (fun z : Quad K × Row K => shift (r,s) z.1 z.2) by
      unfold shift; fun_prop) hp
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [h.single hp] with x hx
  filter_upwards [k.single (p:=fun b => p (b+r • delta x))
    ((show Measurable (fun b => b+r • delta x) by fun_prop) hp)] with y hy
  exact hx.trans hy

theorem all_shifts [SFinite μ] [SFinite ν] (h : ∀ᵐ r ∂volume, Shear μ ν r)
    (hp : MeasurableSet {b | p b}) :
    ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ), (∀ᵐ b ∂ν, p b) ↔
      (∀ᵐ a ∂(volume : Measure (Row K)), ∀ᵐ b ∂ν, p (shift a d b)) := by
  have hm : MeasurableSet {z : Row K × Quad K |
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift z.1 z.2 b))} := by
    refine ae_iff_and_imp (MeasurableSet.const _) ?_
    apply measurableSet_ae_prod (p:=fun z : (Row K × Quad K) × Row K => p (shift z.1.1 z.1.2 z.2))
    exact (show Measurable (fun z : (Row K × Quad K) × Row K => shift z.1.1 z.1.2 z.2) by
      unfold shift; fun_prop) hp
  have hh : ∀ᵐ a ∂(volume : Measure (Row K)), ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
      (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift a d b)) := by
    have hh' : MeasurableSet {a : Row K | ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ),
        (∀ᵐ b ∂ν, p b) ↔ (∀ᵐ b ∂ν, p (shift a d b))} := measurableSet_ae_prod hm
    apply (Measure.ae_prod_iff_ae_ae hh').mpr
    filter_upwards [h] with r hr
    filter_upwards [h] with s hs
    exact hr.double hs hp
  filter_upwards [(Measure.ae_ae_comm (p:=fun a d => (∀ᵐ b ∂ν, p b) ↔
    (∀ᵐ b ∂ν, p (shift a d b))) hm).mp hh] with d hd
  exact eventually_const.symm.trans (eventually_congr hd)

end Erdos89.Pencil

end

/-!
# Full difference span and equivalence of the offset law with volume
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ ν : Measure (Row K)} {r s : K}
    {p : Row K → Prop}


section Haar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m₀ : Measure E} [m₀.IsAddHaarMeasure]

theorem linear_ae (e : E ≃ₗ[ℝ] E) {p : E → Prop} :
    (∀ᵐ x ∂m₀, p (e x)) ↔ ∀ᵐ x ∂m₀, p x := by
  rw [ae_iff,ae_iff]
  change m₀ (e ⁻¹' {x | ¬p x}) = 0 ↔ _
  rw [Measure.addHaar_preimage_linearEquiv,← LinearEquiv.coe_det,mul_eq_zero,
    or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (Units.ne_zero _)))]

theorem Represents.linear (e : E ≃ₗ[ℝ] E) : Represents m₀ e m₀ :=
  fun _ _ => linear_ae e

end Haar

def Full (μ : Measure (Row K)) :=
  ∀ f : Row K →ₗ[K] K, f ≠ 0 → ∀ c : K, ¬∀ᵐ x ∂μ, f x = c

theorem Full.choose [SFinite μ] [NeZero μ] (h : Full μ) {p : Pair K → Prop}
    (hp : ∀ᵐ x ∂μ.prod μ, p x) (f : Row K →ₗ[K] K) (hf : f ≠ 0) :
    ∃ x, p x ∧ f (delta x) ≠ 0 := by
  by_contra! he
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  apply h f hf (f x)
  filter_upwards [hx] with y hy
  exact (sub_eq_zero.mp ((map_sub f x y).symm.trans (he _ hy))).symm

def area (x : Row K) : Row K →ₗ[K] K where
  toFun y := x.1*y.2 - x.2*y.1
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

theorem area_ne {x : Row K} (hx : x ≠ 0) : area x ≠ 0 := by
  intro he
  have h₁ := DFunLike.congr_fun he (0,1)
  have h₂ := DFunLike.congr_fun he (1,0)
  simp [area] at h₁ h₂
  exact hx (Prod.ext h₁ h₂)

theorem Full.directions [SFinite μ] [NeZero μ] (h : Full μ) {p : Quad K → Prop}
    (hp : ∀ᵐ d ∂(μ.prod μ).prod (μ.prod μ), p d) :
    ∃ d, p d ∧ area (delta d.1) (delta d.2) ≠ 0 := by
  obtain ⟨x,hx,h₁⟩ := h.choose (Measure.ae_ae_of_ae_prod hp)
    (area (1,0)) (area_ne (by simp))
  have hn : delta x ≠ 0 := fun he => h₁ (by rw [he,map_zero])
  obtain ⟨y,hy,h₂⟩ := h.choose hx (area (delta x)) (area_ne hn)
  exact ⟨(x,y),hy,h₂⟩

def combine (x y : Row K) : Row K →ₗ[K] Row K where
  toFun a := a.2 • y + a.1 • x
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,mul_smul,RingHom.id_apply]

theorem combine_bij {x y : Row K} (h : area x y ≠ 0) :
    Function.Bijective (combine x y) := by
  suffices hh : Function.Injective (combine x y) from ⟨hh,LinearMap.surjective_of_injective hh⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  have e₁ := congrArg (area y) ha
  have e₂ := congrArg (area x) ha
  change area y (a.2 • y+a.1 • x) = area y 0 at e₁
  change area x (a.2 • y+a.1 • x) = area x 0 at e₂
  have e (z : Row K) : area z z = 0 := sub_eq_zero.mpr (mul_comm ..)
  have h' : area y x ≠ 0 := by
    rw [show area y x = -(area x y) from by simp [area]; ring]
    exact neg_ne_zero.mpr h
  simp only [map_add,map_smul,map_zero,e,mul_zero,zero_add,add_zero,smul_eq_mul] at e₁ e₂
  exact Prod.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero h' e₁)
    (eq_zero_of_ne_zero_of_mul_right_eq_zero h e₂)

theorem good_shift {d : Quad K} (hd : area (delta d.1) (delta d.2) ≠ 0)
    (b : Row K) : Represents volume (fun a => shift a d b) volume := by
  let e := (LinearEquiv.ofBijective _ (combine_bij hd)).restrictScalars ℝ
  have hh := (Represents.linear (m₀:=volume) e).comp
    (Represents.of_preserving (measurePreserving_add_left volume b))
    (measurable_const.add measurable_id)
  apply hh.congr
  filter_upwards with a
  change b + (a.2 • delta d.2 + a.1 • delta d.1) = _
  rw [shift,add_assoc]

theorem Full.volume [SFinite μ] [SFinite ν] [NeZero μ] [NeZero ν] (h : Full μ)
    (hs : ∀ᵐ r ∂volume, Shear μ ν r) : Represents ν id volume := by
  intro p hp
  obtain ⟨d,he,hd⟩ := h.directions (all_shifts hs hp)
  have hs' : MeasurableSet {z : Row K × Row K | p (shift z.1 d z.2)} :=
    (show Measurable (fun z : Row K × Row K => shift z.1 d z.2) by unfold shift; fun_prop) hp
  apply he.trans
  rw [Measure.ae_ae_comm hs']
  refine Iff.trans ?_ (eventually_const (f:=ae ν))
  apply eventually_congr
  filter_upwards with b
  exact good_shift hd b p hp

end Erdos89.Pencil

end

/-!
# Two independent offsets and full difference span
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}


def offsets (u v : K) (z : Mat K) := (normal u z,normal v z)
def marginal (μ : Measure (Mat K)) (u : K) := μ.map (normal u)

@[fun_prop] theorem normal_cont (u : K) : Continuous (normal u) :=
  show Continuous (fun z : Mat K => z.2-u • z.1) by fun_prop

@[fun_prop] theorem offsets_cont (u v : K) : Continuous (offsets u v) :=
  (normal_cont u).prodMk (normal_cont v)

instance marginalFinite [IsFiniteMeasure μ] : IsFiniteMeasure (marginal μ u) := by
  unfold marginal
  infer_instance

instance marginalNz [NeZero μ] : NeZero (marginal μ u) :=
  ⟨(Measure.map_ne_zero_iff (normal_cont u).measurable.aemeasurable).mpr (NeZero.ne _)⟩

def Decoupled (μ : Measure (Mat K)) (u v : K) :=
  Represents μ (offsets u v) ((marginal μ u).prod (marginal μ v))

def Nonflat (μ : Measure (Mat K)) :=
  ∀ f : Row K →ₗ[K] K, f ≠ 0 → ∀ a b : K, ¬∀ᵐ z ∂μ, f z.1 = a ∧ f z.2 = b

theorem Decoupled.swap [IsFiniteMeasure μ] (h : Decoupled μ u v) : Decoupled μ v u :=
  Represents.comp h (Represents.of_preserving Measure.measurePreserving_swap) measurable_swap

theorem norm_combo (u v t : K) (z : Mat K) :
    (v-u) • normal t z = (v-t) • normal u z + (t-u) • normal v z := by
  simp only [normal_apply]
  module

theorem units_ae (u : K) : ∀ᵐ v ∂volume, v ≠ u := by simp [ae_iff]

theorem marginal_eq {p : Row K → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂marginal μ t, p x) ↔ ∀ᵐ z ∂μ, p (normal t z) :=
  ae_map_iff (normal_cont t).measurable.aemeasurable hp

theorem scalar_offset (f : Row K →ₗ[K] K) (t : K) (z : Mat K) :
    f (normal t z) = f z.2 - t*f z.1 := by rw [normal_apply,map_sub,map_smul,smul_eq_mul]

theorem distinct_rows (h : Nonflat μ) (f : Row K →ₗ[K] K) (hf : f ≠ 0)
    (htu : u ≠ t) {a b : K} (ha : ∀ᵐ z ∂μ, f (normal t z) = a)
    (hb : ∀ᵐ z ∂μ, f (normal u z) = b) : False := by
  apply h f hf ((a-b)/(u-t)) (a+t*((a-b)/(u-t)))
  filter_upwards [ha,hb] with z ha hb
  rw [scalar_offset] at ha hb
  have he : f z.1 = (a-b)/(u-t) := by
    rw [eq_div_iff (sub_ne_zero.mpr htu)]
    linear_combination ha - hb
  exact ⟨he,by rw [← he]; linear_combination ha⟩

theorem full_offset [IsFiniteMeasure μ] [NeZero μ]
    (h : Nonflat μ) (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) (t : K) :
    Full (marginal μ t) := by
  obtain ⟨u,hu,htu⟩ := (ht.and (units_ae t)).exists
  obtain ⟨v,hv,htv⟩ := (hu.and (units_ae t)).exists
  intro f hf c hc
  have hm := f.continuous_of_finiteDimensional.measurable
  have hh := (marginal_eq (μ:=μ) (t:=t) (p:=fun x => f x = c)
    (measurableSet_eq_fun hm measurable_const)).mp hc
  let P := fun x : Mat K => (v-u)*c = (v-t)*f x.1 + (t-u)*f x.2
  have he : ∀ᵐ x ∂(marginal μ u).prod (marginal μ v), P x := by
    apply (hv P (measurableSet_eq_fun measurable_const (by fun_prop))).mp
    filter_upwards [hh] with z hz
    have h' := congrArg f (norm_combo u v t z)
    simp only [map_add,map_smul,smul_eq_mul,hz] at h'
    exact h'
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)).exists
  let b := ((v-u)*c - (t-u)*f y)/(v-t)
  apply distinct_rows h f hf htu (b:=b) hh
  apply (marginal_eq (μ:=μ) (t:=u) (p:=fun x => f x = b)
    (measurableSet_eq_fun hm measurable_const)).mp
  filter_upwards [hy] with x hx
  change (v-u)*c = (v-t)*f x + (t-u)*f y at hx
  rw [show b = _ from rfl,eq_div_iff (sub_ne_zero.mpr htv),mul_comm]
  exact (eq_sub_iff_add_eq.mpr hx.symm)

end Erdos89.Pencil

end

/-!
# Generic shears in the affine slope coordinate
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}


theorem affine_ae (a : K) {b : K} (hb : b ≠ 0)
    {p : K → Prop} (hp : ∀ᵐ t ∂volume, p t) : ∀ᵐ t ∂volume, p ((t+a)/b) := by
  let l := (LinearEquiv.smulOfNeZero K K b⁻¹ (inv_ne_zero hb)).restrictScalars ℝ
  have he : ∀ᵐ x ∂volume, p (l x) := (linear_ae l).mpr hp
  filter_upwards [ae_move he a] with t ht
  rw [div_eq_mul_inv,mul_comm]
  exact ht

theorem generic_parameter (u : K) {p : K → Prop} (hp : ∀ᵐ t ∂volume, p t) :
    ∀ᵐ v ∂volume, ∀ᵐ r ∂volume, p ((v+r*u)/(1+r)) := by
  obtain ⟨S,hs,hm,he⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hu : ∀ᵐ t ∂volume, t ∉ S := by simpa [ae_iff] using he
  have hm' : MeasurableSet {x : K × K | (x.1+x.2*u)/(1+x.2) ∉ S} :=
    (show Measurable (fun x : K × K => (x.1+x.2*u)/(1+x.2)) by fun_prop) hm.compl
  suffices hw : ∀ᵐ v ∂volume, ∀ᵐ r ∂volume, (v+r*u)/(1+r) ∉ S from
    hw.mono fun _ h => h.mono fun _ hy => by_contra fun hz => hy (hs hz)
  apply (Measure.ae_ae_comm (p:=fun v r => (v+r*u)/(1+r) ∉ S) hm').mpr
  filter_upwards [units_ae (-1:K)] with r hr
  exact affine_ae _ (by simpa [add_comm] using sub_ne_zero.mpr hr) hu

theorem shear_eq (u v : K) (hr : 1+r ≠ 0) (z : Mat K) :
    normal v z + r • normal u z = (1+r) • normal ((v+r*u)/(1+r)) z := by
  simp only [normal_apply,smul_sub,smul_smul]
  rw [mul_div_cancel₀ _ hr]
  module

theorem shear_of_third [IsFiniteMeasure μ] (h : Decoupled μ u v)
    (hr : 1+r ≠ 0) (h' : Decoupled μ u ((v+r*u)/(1+r))) :
    Shear (marginal μ u) (marginal μ v) r := by
  let w := (v+r*u)/(1+r)
  let f := fun x : Row K => (1+r) • x
  have hf : Measurable f := by unfold f; fun_prop
  let ρ := (marginal μ w).map f
  refine ⟨ρ,by unfold ρ; infer_instance,?_⟩
  let g := fun z : Mat K => (z.1,z.2+r • z.1)
  apply Represents.cancel (g:=g) h _ (by unfold g; fun_prop)
  have ht := (Represents.refl (marginal μ u)).prod
    (Represents.map (μ:=marginal μ w) hf) measurable_id hf
  apply (Represents.comp h' ht (measurable_id.prodMap hf)).congr
  filter_upwards with z
  exact Prod.ext rfl (shear_eq u v hr z).symm

theorem offset_volume [IsFiniteMeasure μ] [NeZero μ] (h : Nonflat μ)
    (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) :
    ∀ᵐ v ∂volume, Represents (marginal μ v) id volume := by
  obtain ⟨u,hu⟩ := ht.exists
  filter_upwards [hu,generic_parameter u hu] with v hv hh
  apply (full_offset h ht u).volume
  filter_upwards [hh,units_ae (-1:K)] with r hr he
  exact shear_of_third hv (by simpa [add_comm] using sub_ne_zero.mpr he) hr

end Erdos89.Pencil

end

/-!
# Absolute continuity from two graph labels

The distribution in the two normal coordinates need only have the same
null sets as the product of its marginals. The previous generic-shear
argument produces two independent directions of translation in the
offset space.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K] {μ : Measure (Mat K)} {t u v r : K}


def pairLinear (u v : K) : Mat K →ₗ[K] Mat K where
  toFun := offsets u v
  map_add' := by intro x y; simp only [offsets,map_add];rfl
  map_smul' := by
    intro r z
    simp only [offsets,normal_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module

theorem pairBij (h : u ≠ v) : Function.Bijective (pairLinear u v) := by
  suffices hi : Function.Injective (pairLinear u v) from ⟨hi,LinearMap.surjective_of_injective hi⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro z hz
  have hu : z.2 = u • z.1 := sub_eq_zero.mp (congrArg Prod.fst hz)
  have hv : z.2 = v • z.1 := sub_eq_zero.mp (congrArg Prod.snd hz)
  have hx : (u-v) • z.1 = 0 := by rw [sub_smul,← hu,← hv,sub_self]
  have he := (smul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)
  exact Prod.ext he (hu.trans (by rw [he,smul_zero];rfl))

def coordinates (h : u ≠ v) := (LinearEquiv.ofBijective _ (pairBij h)).restrictScalars ℝ

@[simp] theorem coordinates_apply (h : u ≠ v) (x : Mat K) :
    coordinates h x = offsets u v x := rfl

theorem point_class [IsFiniteMeasure μ] [NeZero μ] (h : Nonflat μ)
    (ht : ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, Decoupled μ u v) :
    Represents μ id volume := by
  have hv := offset_volume h ht
  obtain ⟨u,hu,hu'⟩ := (ht.and hv).exists
  obtain ⟨v,hv,hv',he⟩ := (hu.and (hv.and (units_ae u))).exists
  let e := coordinates he.symm
  have hp : Represents μ e volume :=
    Represents.comp (f:=offsets u v) (g:=Prod.map id id) hv
      (hu'.prod hv' measurable_id measurable_id) (measurable_id.prodMap measurable_id)
  have hk := hp.comp (Represents.linear e.symm) e.symm.continuous_of_finiteDimensional.measurable
  exact hk.congr (Eventually.of_forall e.symm_apply_apply)

section Density

variable {X : Type*} [MeasurableSpace X] {m n : Measure X}

theorem Represents.ac (h : Represents m id n) : m ≪ n := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs he
  have hf := h (fun x => x ∉ s) hs.compl
  simpa [ae_iff] using hf.mpr (by simpa [ae_iff] using he)

theorem Represents.reverse (h : Represents m id n) : Represents n id m :=
  fun p hp => (h p hp).symm

def density (m n : Measure X) (x : X) := (m.rnDeriv n x).toReal

@[fun_prop] theorem density_meas (m n : Measure X) : Measurable (density m n) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem Represents.density_pos [SigmaFinite m] [SigmaFinite n] (h : Represents m id n) :
    ∀ᵐ z ∂n, 0 < density m n z := by
  filter_upwards [h.reverse.ac.ae_le (Measure.rnDeriv_pos h.ac),Measure.rnDeriv_lt_top m n]
    with z hz ht
  exact ENNReal.toReal_pos hz.ne' ht.ne

theorem density_integrable [IsFiniteMeasure m] : Integrable (density m n) n :=
  Measure.integrable_toReal_rnDeriv

end Density

end Erdos89.Pencil

end
