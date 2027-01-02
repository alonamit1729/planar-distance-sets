module

public import Erdos89.RowLimit

@[expose] public section

/-!
# Normalization by affine statistics of a single label

Choose the three coordinates successively. This keeps the first one a
function of the direction alone and allows all three quantiles to be
controlled without imposing any moment assumption.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

abbrev Coeff (K : Type) := K × Label K

def affineValue (p : Coeff K) (z : Label K) :=
  p.1 + p.2.1 * z.1 + p.2.2.1 * z.2.1 + p.2.2.2 * z.2.2

def Thin (P : Measure (Label K)) : Prop :=
  ∀ p : Coeff K, p ≠ 0 → P {z | affineValue p z = 0} < (7:ℝ≥0∞)/8

def AdmissibleStat (P : Measure (Label K)) (p : Coeff K) :=
  (7:ℝ≥0∞)/8 ≤ P {z | ‖affineValue p z‖ ≤ 1}

theorem affine_smul (c : ℝ) (p : Coeff K) (z : Label K) :
    affineValue (c • p) z = c • affineValue p z := by
  simp only [affineValue,Prod.smul_fst,Prod.smul_snd,smul_add,smul_mul_assoc]

theorem Thin.bounded [IsProbabilityMeasure P] (h : Thin P) :
    ∃ C : ℝ, ∀ p, AdmissibleStat P p → ‖p‖ ≤ C := by
  by_contra! he
  choose p hp hg using fun i : ℕ => he i
  let r := fun i => ‖p i‖⁻¹
  let d := fun i => r i • p i
  have hn (i) : 0 < ‖p i‖ := lt_of_le_of_lt (Nat.cast_nonneg i) (hg i)
  have hr (i) : 0 < r i := inv_pos.mpr (hn i)
  have hd (i) : d i ∈ sphere 0 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (hr i).le]
    exact inv_mul_cancel₀ (hn i).ne'
  obtain ⟨a,ha,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hd
  have hx : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun i => (hg i).le) tendsto_natCast_atTop_atTop)
  have hh := ht.prodMk_nhds (hx.comp hφ.tendsto_atTop)
  let f := fun z : Label K × Coeff K × ℝ => ‖affineValue z.2.1 z.1‖ - z.2.2
  have hf : Continuous f := by unfold f affineValue; fun_prop
  have hw : Weak (atTop : Filter ℕ) (fun _ => P) P := by
    exact ⟨fun _ => inferInstance,inferInstance,tendsto_const_nhds⟩
  have hw' := hw.vary hh hf.measurable (Eventually.of_forall fun _ => hf.continuousAt)
  have hb : (7:ℝ≥0∞)/8 ≤ P {z | affineValue a z = 0} := by
    have hle := hw'.closed_bound (a:=(7:ℝ≥0∞)/8) (s:=Iic 0) isClosed_Iic
    have hm (t : Coeff K × ℝ) : Measurable (fun z => f (z,t)) :=
      hf.measurable.comp measurable_prodMk_right
    simp only [Measure.map_apply (hm _) measurableSet_Iic] at hle
    convert hle _ using 2
    · ext z; simp [f]
    filter_upwards with i
    apply (hp (φ i)).trans
    apply measure_mono
    intro z hz
    change ‖affineValue (p (φ i)) z‖ ≤ 1 at hz
    change ‖affineValue (r (φ i) • p (φ i)) z‖ - r (φ i) ≤ 0
    rw [affine_smul,norm_smul,Real.norm_of_nonneg (hr _).le,sub_nonpos]
    exact mul_le_of_le_one_right (hr _).le hz
  exact (h a (by intro h'; simp [h'] at ha)).not_ge hb

theorem large_section {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → K) :
    ∃ r : ℝ, 0 < r ∧ (7:ℝ≥0∞)/8 ≤ μ {x | ‖f x‖ ≤ r} := by
  let s := fun n : ℕ => {x | ‖f x‖ ≤ (n:ℝ)+1}
  have hm : Monotone s := fun i j hij x hx =>
    (show ‖f x‖ ≤ (i:ℝ)+1 from hx).trans (add_le_add_left (Nat.cast_le.mpr hij) _)
  have he : ⋃ n, s n = univ := by
    ext x
    simp only [s,mem_iUnion,mem_ofPred_eq,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt ‖f x‖
    exact ⟨n,by linarith⟩
  have ha : (7:ℝ≥0∞)/8 < μ (⋃ n, s n) := by
    rw [he,measure_univ,ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  rw [hm.measure_iUnion,lt_iSup_iff] at ha
  obtain ⟨n,hn⟩ := ha
  exact ⟨n+1,by positivity,hn.le⟩

def MaximalStat (P : Measure (Label K)) (A : Coeff K → Prop) (g : Coeff K → K) (p : Coeff K) :=
  A p ∧ AdmissibleStat P p ∧ g p ≠ 0 ∧
    ∀ b, A b → AdmissibleStat P b → ‖g b‖ ≤ 2 * ‖g p‖

theorem Thin.maximal [IsProbabilityMeasure P] (h : Thin P)
    (A : Coeff K → Prop) (g : Coeff K → K) (hg : ∀ b, ‖g b‖ ≤ ‖b‖)
    (u : K → Coeff K) (f : Label K → K)
    (hu : ∀ r, A (u r)) (he : ∀ r, g (u r) = r)
    (hf : ∀ r z, affineValue (u r) z = r * f z) :
    ∃ p, MaximalStat P A g p := by
  let s := {x | ∃ p, A p ∧ AdmissibleStat P p ∧ ‖g p‖ = x}
  obtain ⟨C,hC⟩ := h.bounded
  have hb : BddAbove s := ⟨C, by
    rintro _ ⟨p,_,hp,rfl⟩
    exact (hg p).trans (hC p hp)⟩
  obtain ⟨r,hr,hm⟩ := large_section P f
  let a := (r : K)⁻¹
  have ha : ‖a‖ = r⁻¹ := by simp [a,abs_of_pos hr]
  have hs : ‖a‖ ∈ s := by
    refine ⟨u a,hu _,hm.trans (measure_mono ?_),by rw [he]⟩
    intro z hz
    change ‖affineValue (u a) z‖ ≤ 1
    rw [hf,norm_mul,ha]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using (show ‖f z‖ ≤ r from hz))
  have hx : 0 < sSup s := lt_of_lt_of_le (by rw [ha];positivity) (le_csSup hb hs)
  obtain ⟨_,⟨p,hp,hp',rfl⟩,ht⟩ := exists_lt_of_lt_csSup ⟨_,hs⟩ (half_lt_self hx)
  refine ⟨p,hp,hp',norm_pos_iff.mp (by linarith),?_⟩
  intro b h₁ h₂
  have hh : ‖g b‖ ≤ sSup s := le_csSup hb ⟨b,h₁,h₂,rfl⟩
  linarith

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

structure Gauge (P : Measure (Label K)) where
  u : Coeff K
  v : Coeff K
  w : Coeff K
  first : MaximalStat P (fun b => b.2.2 = 0) (fun b => b.2.1) u
  second : MaximalStat P (fun b => b.2.2.2 = 0) (fun b => b.2.2.1) v
  last : MaximalStat P (fun _ => True) (fun b => b.2.2.2) w

theorem Thin.gauge [IsProbabilityMeasure P] (h : Thin P) : Nonempty (Gauge P) := by
  obtain ⟨u,hu⟩ := h.maximal (fun b => b.2.2 = 0) (fun b => b.2.1)
    (fun b => by simp [Prod.norm_def]) (fun t => (0,t,0,0)) Prod.fst
    (fun _ => rfl) (fun _ => rfl) (by simp [affineValue])
  obtain ⟨v,hv⟩ := h.maximal (fun b => b.2.2.2 = 0) (fun b => b.2.2.1)
    (fun b => by simp [Prod.norm_def]) (fun t => (0,0,t,0)) (fun z => z.2.1)
    (fun _ => rfl) (fun _ => rfl) (by simp [affineValue])
  obtain ⟨w,hw⟩ := h.maximal (fun _ => True) (fun b => b.2.2.2)
    (fun b => by simp [Prod.norm_def]) (fun t => (0,0,0,t)) (fun z => z.2.2)
    (fun _ => trivial) (fun _ => rfl) (by simp [affineValue])
  exact ⟨u,v,w,hu,hv,hw⟩

theorem AdmissibleStat.tail [IsProbabilityMeasure P] {p : Coeff K} (h : AdmissibleStat P p) :
    P.real {z | ‖affineValue p z‖ ≤ 1}ᶜ ≤ 1/8 := by
  have hm : MeasurableSet {z | ‖affineValue p z‖ ≤ 1} :=
    (isClosed_le (by unfold affineValue;fun_prop) continuous_const).measurableSet
  rw [probReal_compl_eq_one_sub hm]
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h
  norm_num [ENNReal.toReal_div] at ht
  unfold Measure.real
  linarith

namespace Gauge

variable (G : Gauge P)

def apply (z : Label K) := (affineValue G.u z,affineValue G.v z,affineValue G.w z)

@[fun_prop] theorem cont : Continuous G.apply := by unfold apply affineValue; fun_prop

theorem u0 : G.u.2.2 = 0 := G.first.1
theorem v0 : G.v.2.2.2 = 0 := G.second.1
theorem u_ne : G.u.2.1 ≠ 0 := G.first.2.2.1
theorem v_ne : G.v.2.2.1 ≠ 0 := G.second.2.2.1
theorem w_ne : G.w.2.2.2 ≠ 0 := G.last.2.2.1

theorem anchored [IsProbabilityMeasure P] : Anchored (P.map G.apply) := by
  let s := G.apply ⁻¹' closedBall 0 1
  let B := fun p : Coeff K => {z | ‖affineValue p z‖ ≤ 1}ᶜ
  have hs : sᶜ ⊆ B G.u ∪ B G.v ∪ B G.w := by
    intro z
    simp only [s,mem_compl_iff,mem_preimage,mem_closedBall,dist_zero_right,apply,Prod.norm_def,
      max_le_iff,mem_union,B,mem_ofPred_eq]
    tauto
  have hh := (measureReal_mono (μ:=P) hs).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  have hm : MeasurableSet s := G.cont.measurable measurableSet_closedBall
  rw [probReal_compl_eq_one_sub hm] at hh
  unfold Anchored
  rw [Measure.map_apply G.cont.measurable measurableSet_closedBall,
    ← ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)]
  norm_num [ENNReal.toReal_div]
  change _ ≤ P.real s
  have h₁ : P.real (B G.u) ≤ 1/8 := G.first.2.1.tail
  have h₂ : P.real (B G.v) ≤ 1/8 := G.second.2.1.tail
  have h₃ : P.real (B G.w) ≤ 1/8 := G.last.2.1.tail
  linarith

end Gauge

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

theorem affine_add (a b : Coeff K) (z : Label K) :
    affineValue (a+b) z = affineValue a z + affineValue b z := by
  simp only [affineValue,Prod.fst_add,Prod.snd_add]
  ring

theorem affine_scale (c : K) (a : Coeff K) (z : Label K) :
    affineValue (c • a) z = c * affineValue a z := by
  simp only [affineValue,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem AdmissibleStat.by_stat {r : ℝ} (hr : 0 < r) {p : Coeff K}
    (h : (7:ℝ≥0∞)/8 ≤ P {z | ‖affineValue p z‖ < r}) :
    AdmissibleStat P (r⁻¹ • p) := by
  apply h.trans
  apply measure_mono
  intro z hz
  change ‖affineValue (r⁻¹ • p) z‖ ≤ 1
  rw [affine_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
  exact le_of_lt hz

theorem MaximalStat.blocks {A : Coeff K → Prop} {g : Coeff K → K} {p b : Coeff K}
    (h : MaximalStat P A g p) {a : K} (ha : a ≠ 0)
    (hb : A ((‖a‖/4)⁻¹ • b))
    (he : g ((‖a‖/4)⁻¹ • b) = (‖a‖/4)⁻¹ • (a * g p)) :
    P {z | ‖affineValue b z‖ < ‖a‖/4} ≤ (7:ℝ≥0∞)/8 := by
  have hr := norm_pos_iff.mpr ha
  have hs : 0 < ‖a‖/4 := by positivity
  by_contra! hi
  have hh := h.2.2.2 _ hb (AdmissibleStat.by_stat hs hi.le)
  rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,norm_mul,inv_mul_le_iff₀ hs] at hh
  nlinarith [mul_pos hr (norm_pos_iff.mpr h.2.2.1)]

theorem linear_label (f : Label K →ₗ[K] K) (z : Label K) :
    f z = f (1,0,0) * z.1 + f (0,1,0) * z.2.1 + f (0,0,1) * z.2.2 := by
  have he : z.1 • ((1,0,0) : Label K) + z.2.1 • ((0,1,0) : Label K) +
      z.2.2 • ((0,0,1) : Label K) = z := by simp
  simpa only [map_add,map_smul,smul_eq_mul,mul_comm] using congrArg f he.symm

namespace Gauge

variable (G : Gauge P)

def mix (a b d c : K) : Coeff K := a • G.u + b • G.v + d • G.w + (-c,0,0,0)

theorem mix_eq (f : Label K →ₗ[K] K) (c : K) (z : Label K) :
    affineValue (G.mix (f (1,0,0)) (f (0,1,0)) (f (0,0,1)) c) z = f (G.apply z)-c := by
  rw [linear_label f (G.apply z)]
  simp only [mix,affine_add,affine_scale,apply]
  simp [affineValue,sub_eq_add_neg]

def radius (a b d : K) := if d ≠ 0 then ‖d‖/4 else if b ≠ 0 then ‖b‖/4 else ‖a‖/4

theorem spread (a b d c : K) (h : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    P {z | ‖affineValue (G.mix a b d c) z‖ < radius a b d} ≤ (7:ℝ≥0∞)/8 := by
  by_cases hd : d ≠ 0
  · rw [radius,if_pos hd]
    exact G.last.blocks hd trivial (by simp [mix,G.u0,G.v0])
  have hd' := not_not.mp hd
  subst d
  by_cases hb : b ≠ 0
  · rw [radius,if_neg hd,if_pos hb]
    apply G.second.blocks hb
    · simp [mix,G.u0,G.v0]
    simp [mix,G.u0]
  have hb' := not_not.mp hb
  subst b
  rw [radius,if_neg hd,if_neg hb]
  apply G.first.blocks (by simpa using h : a ≠ 0)
  · simp [mix,G.u0]
  simp [mix]

theorem dispersed {m : ℕ → Measure (Label K)} (G : ∀ i, Gauge (m i)) :
    Dispersed (fun i => (m i).map (G i).apply) := by
  intro f hf c
  let a := f (1,0,0)
  let b := f (0,1,0)
  let d := f (0,0,1)
  have hn : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 := by
    by_contra! he
    apply hf
    apply LinearMap.ext
    intro z
    rw [linear_label f z]
    unfold a b d at he
    simp [he.1,he.2.1,he.2.2]
  refine ⟨radius a b d,?_,(7:ℝ≥0∞)/8,?_,?_⟩
  · unfold radius
    split_ifs with hd hb
    · positivity
    · positivity
    exact div_pos (norm_pos_iff.mpr (hn.resolve_right (not_or.mpr ⟨hb,hd⟩))) (by norm_num)
  · rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num
  filter_upwards with i
  have hm : MeasurableSet {z | ‖f z - c‖ < radius a b d} :=
    (isOpen_lt (f.continuous_of_finiteDimensional.sub continuous_const).norm
      continuous_const).measurableSet
  rw [Measure.map_apply (G i).cont.measurable hm]
  simpa only [a,b,d,mix_eq,preimage_ofPred_eq] using (G i).spread a b d c hn

end Gauge

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

namespace Gauge

variable (G : Gauge P)

def lower : Row K →ₗ[K] Row K where
  toFun r := (G.v.2.2.1 * r.1, G.w.2.2.1 * r.1 + G.w.2.2.2 * r.2)
  map_add' _ _ := by ext1 <;> simp <;> ring
  map_smul' _ _ := by ext1 <;> simp <;> ring

theorem lower_injective : Function.Injective G.lower := by
  intro x y h
  have h₁ := mul_left_cancel₀ G.v_ne (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  change G.w.2.2.1 * x.1 + G.w.2.2.2 * x.2 = G.w.2.2.1 * y.1 + G.w.2.2.2 * y.2 at h₂
  change x.1 = y.1 at h₁
  rw [h₁] at h₂
  exact Prod.ext h₁ (mul_left_cancel₀ G.w_ne (add_left_cancel h₂))

def shear : Row K := (G.v.2.1,G.w.2.1)
def shift : Row K := (G.v.1,G.w.1)

theorem apply_first (z : Label K) : (G.apply z).1 = G.u.1 + G.u.2.1 * z.1 := by
  simp [apply,affineValue,G.u0]

theorem apply_second (z : Label K) : (G.apply z).2 =
    G.shift + z.1 • G.shear + G.lower z.2 := by
  ext1 <;> simp [apply,affineValue,lower,shear,shift,G.v0] <;> ring

def lift (a : Line K) : Line K :=
  (G.apply a.1,(G.u.2.1 * a.2.1,a.2.1 • G.shear + G.lower a.2.2))

@[fun_prop] theorem lift_cont : Continuous G.lift := by
  have := G.lower.continuous_of_finiteDimensional
  unfold lift
  fun_prop

theorem lift_good {a : Line K} (ha : goodLine a) : goodLine (G.lift a) :=
  mul_ne_zero G.u_ne ha

theorem lift_onLine (a : Line K) (t : K) :
    onLine (G.lift a) t = G.apply (onLine a t) := by
  apply Prod.ext
  · rw [apply_first]
    simp only [onLine,lift,Prod.fst_add,Prod.smul_fst,smul_eq_mul,apply_first]
    ring
  rw [apply_second]
  simp only [onLine,lift,Prod.snd_add,Prod.smul_snd,apply_second,smul_add,map_add,map_smul,
    Prod.fst_add,Prod.smul_fst,add_smul,smul_assoc]
  abel

def act : Mat K →ₗ[K] Mat K where
  toFun z :=
    let u := G.u.2.1⁻¹ • G.lower z.1
    (u,G.lower z.2 + G.u.1 • u)
  map_add' x y := by ext1 <;> simp [smul_add]; abel
  map_smul' t x := by
    ext1 <;> simp [smul_add,smul_comm G.u.2.1⁻¹ t,smul_comm G.u.1 t]

theorem act_injective : Function.Injective G.act := by
  intro x y h
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change G.u.2.1⁻¹ • G.lower x.1 = G.u.2.1⁻¹ • G.lower y.1 at hu
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,hu] at hv
  exact Prod.ext (G.lower_injective (smul_right_injective _ (inv_ne_zero G.u_ne) hu))
    (G.lower_injective (add_right_cancel hv))

def equiv : Mat K ≃ₗ[K] Mat K := LinearEquiv.ofBijective G.act
  ⟨G.act_injective,LinearMap.injective_iff_surjective.mp G.act_injective⟩

def delta : Mat K :=
  let x := -(G.u.2.1⁻¹ • G.shear)
  (x,G.shift + G.u.1 • x)

theorem decode_first {a : Line K} (ha : goodLine a) : (decode (G.lift a)).1 =
    G.u.2.1⁻¹ • G.lower (decode a).1 - G.u.2.1⁻¹ • G.shear := by
  simp only [decode,lift,neg_smul,smul_add,map_neg,map_smul,mul_inv,mul_smul,
    inv_smul_smul₀ (show a.2.1 ≠ 0 from ha),smul_neg]
  abel

theorem lift_decode {a : Line K} (ha : goodLine a) :
    decode (G.lift a) = G.equiv (decode a) + G.delta := by
  refine Prod.ext ?_ ?_
  · rw [G.decode_first ha,sub_eq_add_neg]
    rfl
  change (G.apply a.1).2 + (G.apply a.1).1 • (decode (G.lift a)).1 =
    G.lower (a.1.2 + a.1.1 • (decode a).1) +
      G.u.1 • (G.u.2.1⁻¹ • G.lower (decode a).1) + (G.shift + G.u.1 • -(G.u.2.1⁻¹ • G.shear))
  rw [G.decode_first ha,G.apply_second,G.apply_first,add_smul,
    mul_comm G.u.2.1,mul_smul,smul_sub,smul_sub,smul_inv_smul₀ G.u_ne,
    smul_inv_smul₀ G.u_ne,map_add,map_smul,smul_neg,smul_sub]
  abel

end Gauge

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {P : Measure (Label K)}

theorem Separate.affine {m n : ℕ → Measure (Mat K)}
    [∀ i, IsProbabilityMeasure (m i)] {A B : ℕ → Mat K →ₗ[ℝ] Row K}
    (hs : Separate m A B) (T : ℕ → Mat K ≃ₗ[ℝ] Mat K) (d : ℕ → Mat K)
    (he : ∀ i, n i = (m i).map (fun z => T i z + d i)) :
    Separate n (fun i => (A i).comp (T i).symm.toLinearMap)
      (fun i => (B i).comp (T i).symm.toLinearMap) := by
  let f := fun i (z : Mat K) => T i z + d i
  let shift := fun (L : ℕ → Mat K →ₗ[ℝ] Row K) i (x : Row K) =>
    x + L i ((T i).symm (d i))
  have hm (i) : Measurable (f i) :=
    ((T i).toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable
  have hL (l : Mat K →ₗ[ℝ] Row K) := l.continuous_of_finiteDimensional.measurable
  have ha (L : ℕ → Mat K →ₗ[ℝ] Row K) (i) : Measurable (shift L i) :=
    measurable_id.add measurable_const
  have hu (L : ℕ → Mat K →ₗ[ℝ] Row K) (i) (x) :
      (L i).comp (T i).symm.toLinearMap (f i x) = shift L i (L i x) := by
    simp [f,shift]
  let U := fun i => (A i).comp (T i).symm.toLinearMap
  let V := fun i => (B i).comp (T i).symm.toLinearMap
  have h₁ (i) : (n i).map ((U i).prod (V i)) =
      ((m i).map ((A i).prod (B i))).map (Prod.map (shift A i) (shift B i)) := by
    rw [he,Measure.map_map (U i |>.prod (V i)).continuous_of_finiteDimensional.measurable
      (hm i),Measure.map_map ((ha A i).prodMap (ha B i))
        ((A i).prod (B i)).continuous_of_finiteDimensional.measurable]
    congr 1
    exact funext fun x => Prod.ext (hu A i x) (hu B i x)
  have h₂ (i) : ((n i).map (U i)).prod ((n i).map (V i)) =
      (((m i).map (A i)).prod ((m i).map (B i))).map (Prod.map (shift A i) (shift B i)) := by
    rw [he,Measure.map_map (hL _) (hm i),Measure.map_map (hL _) (hm i),
      ← Measure.map_prod_map _ _ (ha A i) (ha B i),Measure.map_map (ha A i) (hL _),
      Measure.map_map (ha B i) (hL _)]
    congr 2
    · exact funext (hu A i)
    exact funext (hu B i)
  change Separate n U V
  unfold Separate
  simp only [h₁,h₂]
  exact Below.map hs (f:=fun i => Prod.map (shift A i) (shift B i))
    (fun i => (ha A i).prodMap (ha B i))

namespace Gauge

variable (G : Gauge P) (M : Measure (Line K × Row K))

def redraw := M.map (Prod.map G.lift id)

theorem redraw_fst : (G.redraw M).fst = M.fst.map G.lift := by
  rw [redraw,Measure.fst,Measure.fst,Measure.map_map measurable_fst
    (G.lift_cont.measurable.prodMap measurable_id),Measure.map_map G.lift_cont.measurable
    measurable_fst]
  rfl

theorem redraw_labels : (G.redraw M).map evaluate =
    (M.map evaluate).map (Prod.map G.apply G.apply) := by
  rw [redraw,Measure.map_map evaluate_cont.measurable
    (G.lift_cont.measurable.prodMap measurable_id),
    Measure.map_map (G.cont.measurable.prodMap G.cont.measurable) evaluate_cont.measurable]
  congr 1
  ext1 z
  exact Prod.ext (G.lift_onLine _ _) (G.lift_onLine _ _)

theorem redraw_decode (h : ∀ᵐ a ∂M.fst, goodLine a) :
    (G.redraw M).fst.map decode =
      (M.fst.map decode).map (fun z => G.equiv z + G.delta) := by
  rw [G.redraw_fst,Measure.map_map decode_meas G.lift_cont.measurable,
    Measure.map_map (show Measurable (fun z => G.equiv z + G.delta) from
      (G.equiv.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable)
      decode_meas]
  exact Measure.map_congr (h.mono fun _ ha => G.lift_decode ha)

end Gauge

end Erdos89.Pencil

end

/-!
# The compactness and rigidity obstruction in graph coordinates
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {M : ℕ → Measure (Line K × Row K)} {m : ℕ → Measure (Label K)}
    {ν : Measure (Row K)} {A B : ℕ → Mat K →ₗ[ℝ] Row K}

structure NearExtremal (M : ℕ → Measure (Line K × Row K)) (m : ℕ → Measure (Label K))
    (ν : Measure (Row K)) : Prop where
  prob : ∀ i, IsProbabilityMeasure (M i)
  label : ∀ i, IsProbabilityMeasure (m i)
  slope : IsProbabilityMeasure ν
  ac : ν ≪ volume
  valid : ∀ i, ∀ᵐ a ∂(M i).fst, goodLine a
  thin : ∀ i, Thin (m i)
  limit : ∀ G : ∀ i, Gauge (m i), Standardized (fun i => (G i).redraw (M i)) ν
  joint : Below atTop (fun i => (M i).map evaluate) (fun i => (m i).prod (m i))

theorem NearExtremal.coupled (h : NearExtremal M m ν) (G : ∀ i, Gauge (m i)) :
    Coupled (fun i => (G i).redraw (M i)) (fun i => (m i).map (G i).apply) ν := by
  have := h.label
  refine ⟨fun i => map_prob (h.prob i) ((G i).lift_cont.measurable.prodMap measurable_id),
    fun i => map_prob (h.label i) (G i).cont.measurable,h.slope,h.ac,h.limit G,
    Eventually.of_forall fun i => (G i).anchored,?_⟩
  simp only [Gauge.redraw_labels,Measure.map_prod_map _ _ (G _).cont.measurable
    (G _).cont.measurable]
  exact h.joint.map (fun i => (G i).cont.measurable.prodMap (G i).cont.measurable)

theorem NearExtremal.impossible {c : ℝ≥0∞} (hc : Regular c)
    (h : NearExtremal M m (reference K c))
    (ha : ∀ i, Function.Surjective (A i)) (hb : ∀ i, Function.Surjective (B i))
    (hs : Separate (fun i => (M i).fst.map decode) A B) : False := by
  have := h.label
  have := h.prob
  let G := fun i => (h.thin i).gauge.some
  let T := fun i => (G i).equiv.restrictScalars ℝ
  have hp : ∀ i, IsProbabilityMeasure ((M i).fst.map decode) :=
    fun i => map_prob (by infer_instance) decode_meas
  have ht := hs.affine (n:=fun i => ((G i).redraw (M i)).fst.map decode)
    T (fun i => (G i).delta) (fun i => (G i).redraw_decode _ (h.valid i))
  exact (h.coupled G).impossible hc (Gauge.dispersed G)
    (U:=fun i => (A i).comp (T i).symm.toLinearMap)
    (V:=fun i => (B i).comp (T i).symm.toLinearMap)
    (fun i => (ha i).comp (T i).symm.surjective)
    (fun i => (hb i).comp (T i).symm.surjective) ht

end Erdos89.Pencil

end
