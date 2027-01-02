module

public import Erdos89.WaveStability

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

abbrev Coord (ι : Type) := ι → ℝ
abbrev Index (ι : Type) := ι → ℤ
abbrev Tile (ι : Type) := Index ι × Index ι
abbrev Block (ι : Type) := Coord ι × Coord ι

def value (a : Index ι) : Coord ι := fun i => a i
def point (u : Tile ι) : Block ι := (value u.1,value u.2)

omit [Fintype ι] in
@[simp] theorem value_sub (a b : Index ι) : value (a-b) = value a - value b := by
  ext i; simp [value]

omit [Fintype ι] in
@[simp] theorem value_add (a b : Index ι) : value (a+b) = value a + value b := by
  ext i; simp [value]

@[simp] theorem point_sub (a b : Tile ι) : point (a-b) = point a - point b := by
  simp only [point,Prod.fst_sub,Prod.snd_sub,value_sub,Prod.mk_sub_mk]

@[simp] theorem point_add (a b : Tile ι) : point (a+b) = point a + point b := by
  simp only [point,Prod.fst_add,Prod.snd_add,value_add,Prod.mk_add_mk]

def voxel (a : Index ι) : Set (Coord ι) :=
  Set.univ.pi (fun i => Set.Ico (value a i) (value a i + 1))

theorem voxel_meas (a : Index ι) : MeasurableSet (voxel a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem voxel_vol (a : Index ι) : volume (voxel a) = 1 := by
  simp [voxel,Real.volume_pi_Ico]

theorem voxel_close {x : Coord ι} {a : Index ι} (h : x ∈ voxel a) :
    ‖x-value a‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hi := Set.mem_univ_pi.mp h i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [hi.1],by linarith [hi.2]⟩

def cellId (x : Coord ι) : Index ι := fun i => ⌊x i⌋

omit [Fintype ι] in
theorem voxel_index (x : Coord ι) : x ∈ voxel (cellId x) :=
  Set.mem_univ_pi.mpr fun _ => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

omit [Fintype ι] in
theorem index_of_voxel {x : Coord ι} {a : Index ι} (h : x ∈ voxel a) :
    cellId x = a :=
  funext fun i => Int.floor_eq_iff.mpr (Set.mem_univ_pi.mp h i)

def signedCube (ι : Type) [Fintype ι] (m : ℕ) : Finset (Index ι) :=
  Finset.Icc (fun _ => -(m:ℤ)) (fun _ => (m:ℤ))

def tileCube (ι : Type) [Fintype ι] (m : ℕ) : Finset (Tile ι) :=
  signedCube ι m ×ˢ signedCube ι m

theorem mem_signedCube {a : Index ι} {m : ℕ} :
    a ∈ signedCube ι m ↔ ‖value a‖ ≤ m := by
  rw [signedCube,Finset.mem_Icc,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  simp only [Pi.le_def,Real.norm_eq_abs,abs_le,value,forall_and]
  norm_cast

theorem mem_tileCube {x : Tile ι} {m : ℕ} :
    x ∈ tileCube ι m ↔ ‖point x‖ ≤ m := by
  rw [tileCube,Finset.mem_product,mem_signedCube,mem_signedCube,point,Prod.norm_def,max_le_iff]

theorem signedCube_card (ι : Type) [Fintype ι] (m : ℕ) :
    ((signedCube ι m).card:ℝ) = (2*(m:ℝ)+1)^Fintype.card ι := by
  have he : ((m:ℤ)+1 + (m:ℤ)).toNat = 2*m+1 := by omega
  simp [signedCube,Pi.card_Icc,Int.card_Icc,he]

theorem tileCube_card (ι : Type) [Fintype ι] (m : ℕ) :
    ((tileCube ι m).card:ℝ) = ((2*(m:ℝ)+1)^Fintype.card ι)^2 := by
  rw [tileCube,Finset.card_product,Nat.cast_mul,signedCube_card,sq]

theorem signedCube_ne (ι : Type) [Fintype ι] (m : ℕ) : (signedCube ι m).Nonempty :=
  ⟨0,mem_signedCube.mpr (by rw [show value (0:Index ι) = 0 by ext i; simp [value],norm_zero]; positivity)⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

/-- Volume preserving identifications of the endpoint and matrix spaces.
The bounds use the maximum norm on each product. -/
structure ChartGrid (K ι : Type) [RCLike K] [Fintype ι] where
  axes : Coord ι ≃ₗ[ℝ] Row K
  frame : Block ι ≃ₗ[ℝ] Mat K
  avol : MeasurePreserving axes
  fvol : MeasurePreserving frame
  aup : ∀ x, ‖axes x‖ ≤ 100*‖x‖
  alo : ∀ x, ‖axes.symm x‖ ≤ 100*‖x‖
  fup : ∀ x, ‖frame x‖ ≤ 100*‖x‖
  flo : ∀ x, ‖frame.symm x‖ ≤ 100*‖x‖
  size : Fintype.card ι ≤ 4

namespace ChartGrid

variable (L : ChartGrid K ι)

theorem avol' : MeasurePreserving L.axes.symm :=
  MeasurePreserving.symm L.axes.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.avol

theorem fvol' : MeasurePreserving L.frame.symm :=
  MeasurePreserving.symm L.frame.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv L.fvol

def cells : Cells (Tile ι) K where
  box y := L.frame.symm ⁻¹' (voxel y.1 ×ˢ voxel y.2)
  meas y := ((voxel_meas _).prod (voxel_meas _)).preimage L.fvol'.measurable
  unit y := by
    rw [L.fvol'.measure_preimage ((voxel_meas _).prod (voxel_meas _)).nullMeasurableSet,
      Measure.volume_eq_prod,Measure.prod_prod,voxel_vol,voxel_vol,one_mul]
  disjoint := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro p hp hp'
    exact hyz (Prod.ext ((index_of_voxel hp.1).symm.trans (index_of_voxel hp'.1))
      ((index_of_voxel hp.2).symm.trans (index_of_voxel hp'.2)))

def atPoint (z : Mat K) : Tile ι := (cellId (L.frame.symm z).1, cellId (L.frame.symm z).2)

theorem covers (z : Mat K) : z ∈ L.cells.box (L.atPoint z) :=
  ⟨voxel_index _,voxel_index _⟩

def center (y : Tile ι) : Mat K := L.frame (point y)

@[simp] theorem center_add (x y : Tile ι) : L.center (x+y) = L.center x + L.center y := by
  rw [center,point_add,map_add]; rfl

@[simp] theorem center_sub (x y : Tile ι) : L.center (x-y) = L.center x - L.center y := by
  rw [center,point_sub,map_sub]; rfl

@[simp] theorem from_center (y : Tile ι) : L.frame.symm (L.center y) = point y :=
  L.frame.symm_apply_apply _

theorem box_near {z : Mat K} {y : Tile ι} (hz : z ∈ L.cells.box y) :
    ‖L.frame.symm z - point y‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨voxel_close hz.1,voxel_close hz.2⟩

theorem near_center {z : Mat K} {y : Tile ι} (hz : z ∈ L.cells.box y) :
    ‖z - L.center y‖ ≤ 100 := by
  have h := (L.fup _).trans (mul_le_mul_of_nonneg_left (L.box_near hz) (by norm_num))
  rwa [map_sub,L.frame.apply_symm_apply,mul_one] at h

def left : Mat K →ₗ[ℝ] Row K :=
  L.axes.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp L.frame.symm.toLinearMap)

def right : Mat K →ₗ[ℝ] Row K :=
  L.axes.toLinearMap.comp ((LinearMap.snd ℝ _ _).comp L.frame.symm.toLinearMap)

theorem endpoints : L.cells.Endpoints L.left L.right := by
  let M : Index ι → Measure (Row K) := fun i => (volume.restrict (voxel i)).map L.axes
  have hm (i : Index ι) : IsProbabilityMeasure (M i) := by
    constructor
    rw [show M i = _ from rfl,Measure.map_apply L.avol.measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,voxel_vol]
  refine ⟨?_,?_,M,M,hm,hm,?_⟩
  · intro z
    refine ⟨L.frame (L.axes.symm z,0),?_⟩
    change L.axes (L.frame.symm _).1 = _
    rw [L.frame.symm_apply_apply,L.axes.apply_symm_apply]
  · intro z
    refine ⟨L.frame (0,L.axes.symm z),?_⟩
    change L.axes (L.frame.symm _).2 = _
    rw [L.frame.symm_apply_apply,L.axes.apply_symm_apply]
  intro y
  have h : (volume.restrict (L.cells.box y)).map L.frame.symm =
      volume.restrict (voxel y.1 ×ˢ voxel y.2) :=
    (L.fvol'.restrict_preimage ((voxel_meas _).prod (voxel_meas _))).map_eq
  change _ = ((volume.restrict _).map L.axes).prod ((volume.restrict _).map L.axes)
  rw [Measure.map_prod_map _ _ L.avol.measurable L.avol.measurable,
    Measure.prod_restrict,← Measure.volume_eq_prod,← h,
    Measure.map_map (L.avol.measurable.prodMap L.avol.measurable) L.fvol'.measurable]
  rfl

end ChartGrid

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

theorem normal_bound (t : K) (z : Mat K) : ‖normal t z‖ ≤ (1+‖t‖)*‖z‖ := by
  change ‖z.2 - t • z.1‖ ≤ _
  rw [add_mul,one_mul]
  exact (norm_sub_le _ _).trans <| add_le_add (norm_snd_le _)
    ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _)))

namespace ChartGrid

variable (L : ChartGrid K ι)

def cube (r : ℝ) := L.frame.symm ⁻¹' Metric.closedBall 0 r

theorem mem_cube {z : Mat K} {r : ℝ} : z ∈ L.cube r ↔ ‖L.frame.symm z‖ ≤ r := by
  rw [cube,mem_preimage,mem_closedBall,dist_zero_right]

theorem cube_meas (r : ℝ) : MeasurableSet (L.cube r) :=
  measurableSet_closedBall.preimage L.fvol'.measurable

theorem cube_vol {r : ℝ} (hr : 0 ≤ r) :
    volume (L.cube r) = ENNReal.ofReal (((2*r)^Fintype.card ι)^2) := by
  rw [cube,L.fvol'.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    show (0:Block ι) = (0,0) from rfl,← closedBall_prod_same,Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_pi_closedBall _ hr,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (2*r)^Fintype.card ι),sq]

def bin (T d : ℝ) (j : Index ι) : Set (Row K) :=
  L.axes.symm ⁻¹' univ.pi (fun i => Ico (T * value j i - d) (T * (value j i + 1) + d))

theorem bin_meas (T d : ℝ) (j : Index ι) : MeasurableSet (L.bin T d j) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage L.avol'.measurable

theorem bin_vol {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (j : Index ι) :
    volume (L.bin T d j) = ENNReal.ofReal ((T+2*d)^Fintype.card ι) := by
  rw [bin,L.avol'.measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico,ENNReal.ofReal_pow (by positivity : 0 ≤ T+2*d)]
  simp_rw [show ∀ x : ℝ, T * (x+1)+d-(T*x-d) = T+2*d by intro x; ring]
  simp

def number (T : ℝ) (x : Row K) : Index ι := cellId (T⁻¹ • L.axes.symm x)

theorem mem_bin {x : Row K} {T : ℝ} {j : Index ι} (hT : 0 < T) :
    x ∈ L.bin T 0 j ↔ L.number T x = j := by
  have he : x ∈ L.bin T 0 j ↔ T⁻¹ • L.axes.symm x ∈ voxel j := by
    rw [bin,mem_preimage,voxel,Set.mem_univ_pi,Set.mem_univ_pi]
    simp only [mem_Ico,sub_zero,add_zero,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hT,
      inv_mul_lt_iff₀ hT]
  rw [he]
  exact ⟨index_of_voxel, fun h => h ▸ voxel_index _⟩

theorem same_bin {x y : Row K} {T : ℝ} (hT : 0 < T)
    (h : L.number T x = L.number T y) : ‖x-y‖ ≤ 100*T := by
  have hx := (L.mem_bin hT).mpr h
  have hy := (L.mem_bin hT (x:=y)).mpr rfl
  have hb : ‖L.axes.symm (x-y)‖ ≤ T := by
    rw [map_sub]
    apply (pi_norm_le_iff_of_nonneg hT.le).mpr
    intro i
    have hi := Set.mem_univ_pi.mp hx i
    have hj := Set.mem_univ_pi.mp hy i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  exact (L.axes.apply_symm_apply (x-y)) ▸
    ((L.aup _).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))

theorem larger_bin {x y : Row K} {T d : ℝ} (hT : 0 < T)
    (h : 100*‖x-y‖ ≤ d) : x ∈ L.bin T d (L.number T y) := by
  have hy := (L.mem_bin hT (x:=y)).mpr rfl
  have ha := (L.alo _).trans h
  rw [map_sub] at ha
  apply Set.mem_univ_pi.mpr
  intro i
  have hj := Set.mem_univ_pi.mp hy i
  have hi := (norm_le_pi_norm _ i).trans ha
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]

def key (T : ℝ) (y : Tile ι) (t : K) := L.number T (normal t (L.center y))

end ChartGrid

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

/-- Two noise scales together with an intermediate bin size and their error budget. -/
structure Widths where
  k : ℝ
  w : ℝ
  high : 100000 ≤ k
  wide : 10^8 * k ≤ w

namespace Widths

variable (D : Widths)

def δ := exp (-D.k)
def L := exp D.k
def W := exp (D.k/2)
def T := exp (D.w/16)
def S := exp (D.w/4)
def R := ⌈exp (D.w/2)⌉₊
def U := ⌈exp (D.w/3)⌉₊
def E := exp (2*D.w/5)
def d := exp (3*D.k)
def H (ι : Type) [Fintype ι] := (1+2*D.d/D.T)^Fintype.card ι
def V (ι : Type) [Fintype ι] := ((tileCube ι D.R).card:ℝ)

theorem big : 1000 ≤ D.k := by linarith [D.high]
theorem kp : 0 < D.k := by linarith [D.high]
theorem wp : 0 < D.w := by linarith [D.high,D.wide]
theorem dp : 0 < D.δ := exp_pos _
theorem dle : D.δ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr D.kp.le)
theorem Lb : 100 ≤ D.L := by
  unfold L
  cap_bound
  linarith [D.high]
theorem Wp : 0 < D.W := exp_pos _
theorem Tp : 0 < D.T := exp_pos _
theorem Sp : 0 < D.S := exp_pos _
theorem Hp (ι : Type) [Fintype ι] : 0 < D.H ι := by unfold H d T; positivity
theorem Vp (ι : Type) [Fintype ι] : 0 < D.V ι := by rw [V,tileCube_card]; positivity
theorem Rlo : exp (D.w/2) ≤ D.R := Nat.le_ceil _
theorem Ulo : exp (D.w/3) ≤ D.U := Nat.le_ceil _
theorem Rhi : Cap D.R (D.w/2+1) := (Cap.unit _).ceil (by linarith [D.wp])
theorem Uhi : Cap D.U (D.w/3+1) := (Cap.unit _).ceil (by linarith [D.wp])
theorem Rp : 0 < (D.R:ℝ) := (exp_pos _).trans_le D.Rlo
theorem Up : 0 < (D.U:ℝ) := (exp_pos _).trans_le D.Ulo

theorem ratio_le {a : ℝ} (ha : 0 ≤ a) (ha' : 16*a ≤ D.δ)
    (hi : Fintype.card ι ≤ 4) :
    ((1+a)^Fintype.card ι)^2 ≤ exp (D.δ/2) := by
  have hb : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast hi
  rw [← pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity) ((add_comm (1:ℝ) a).le.trans (add_one_le_exp a)) _)
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  nlinarith

theorem Hle (hi : Fintype.card ι ≤ 4) : (D.H ι)^2 ≤ 1+D.δ := by
  have hb : 16 * (2*D.d/D.T) ≤ D.δ := by
    unfold d T δ
    cap_bound
    linarith [D.wide,D.high]
  apply le_trans (D.ratio_le (by unfold d T; positivity) hb hi)
  apply le_trans (exp_bound_div_one_sub_of_interval
    (by linarith [D.dp]) (by linarith [D.dle]))
  rw [div_le_iff₀ (by linarith [D.dle])]
  nlinarith [D.dle,D.dp]

theorem expand (hi : Fintype.card ι ≤ 4) :
    ((2*(D.R+D.E))^Fintype.card ι)^2 ≤ exp D.δ * D.V ι := by
  have hp := D.Rp
  have he : 16*(D.E/D.R) ≤ D.δ := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) D.Rlo) (by norm_num))
    unfold δ
    cap_bound
    linarith [D.wide,D.high]
  have h := D.ratio_le (by unfold E; positivity) he hi
  rw [V,tileCube_card,show 2*((D.R:ℝ)+D.E) = (1+D.E/D.R)*(2*D.R) by field_simp,
    mul_pow,mul_pow]
  exact mul_le_mul (h.trans (exp_le_exp.mpr (by linarith [D.dp])))
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _) _)
    (by positivity) (exp_pos _).le

end Widths

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω : Type}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths)

/-- Neither endpoint is nearly tangent to the kernel of the projection. -/
structure Regular (t : K) : Prop where
  norm : ‖t‖ ≤ D.L
  lower : ∀ v : Block ι, v.1 = 0 ∨ v.2 = 0 →
    ‖v‖ ≤ exp (D.k/100)*‖normal t (L.frame v)‖

def data (p : Law Ω) (y : Ω → Tile ι) (t : Ω → K) :
    BinData Ω (Tile ι) K (Index ι) where
  p := p
  y := y
  t := t
  key := L.key D.T
  N := D.T^Fintype.card ι
  pos := pow_pos D.Tp _

variable {L D}

theorem Regular.diam {t : K} (h : L.Regular D t) {x y : Tile ι}
    (he : L.key D.T x t = L.key D.T y t) (hf : x.1 = y.1 ∨ x.2 = y.2) :
    ‖point x - point y‖ ≤ exp (D.k/100)*(100*D.T) := by
  refine (h.lower _ ?_).trans ?_
  · rcases hf with hf|hf
    · left; simp [point,hf]
    · right; simp [point,hf]
  rw [map_sub,map_sub]
  exact mul_le_mul_of_nonneg_left (L.same_bin D.Tp he) (exp_pos _).le

variable (L D)

include L in
theorem fiberSize {α : Type} (F : Finset α) (f : α → Index ι)
    (hi : Set.InjOn f (F:Set α))
    (hd : ∀ x ∈ F, ∀ y ∈ F, ‖value (f x) - value (f y)‖ ≤ exp (D.k/100)*(100*D.T)) :
    (F.card:ℝ) ≤ D.W * D.T^Fintype.card ι := by
  have ht := D.Tp
  have hw := D.Wp
  obtain h0|⟨y,hy⟩ := F.eq_empty_or_nonempty
  · simp only [h0,Finset.card_empty,Nat.cast_zero]; positivity
  let r := exp (D.k/100)*(100*D.T)
  have hr : 0 ≤ r := by unfold r; positivity
  have hc : F.card ≤ (signedCube ι ⌈r⌉₊).card := by
    apply Finset.card_le_card_of_injOn (fun x => f x-f y)
    · intro x hx
      apply mem_signedCube.mpr
      rw [value_sub]
      exact (hd x hx y hy).trans (Nat.le_ceil r)
    intro a ha b hb h
    exact hi ha hb (sub_left_inj.mp h)
  have h₁ : 2*(⌈r⌉₊:ℝ)+1 ≤ exp (D.k/10)*D.T := by
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one hr).le (by norm_num : (0:ℝ) ≤ 2)) 1)
    unfold r Widths.T
    rw [← exp_add]
    cap_bound
    simp only [max_eq_left (show 0 ≤ D.k / 100 + (100 + D.w / 16) by linarith [D.kp,D.wp])]
    rw [max_eq_left (by linarith [D.kp,D.wp])]
    linarith [D.high]
  apply le_trans (Nat.cast_le.mpr hc)
  rw [signedCube_card]
  apply le_trans (pow_le_pow_left₀ (by positivity) h₁ _)
  rw [mul_pow,← exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
  have hs : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast L.size
  nlinarith [D.kp]

attribute [local instance 2100] Classical.propDecidable

theorem narrow {p : Law Ω} {X : Ω → Tile ι} {t : Ω → K}
    (h : ∀ x ∈ p.space, L.Regular D (t x)) :
    (L.data D p X t).Narrow D.W := by
  intro u hu j F hF
  obtain ⟨z,hz,rfl⟩ := p.mem_values.mp hu
  constructor
  · intro a
    apply L.fiberSize D _ Prod.snd
    · intro x hx y hy hxy
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
    intro x hx y hy
    obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
    exact (norm_snd_le (point x - point y)).trans
      ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inl (ex.trans ey.symm)))
  · intro b
    apply L.fiberSize D _ Prod.fst
    · intro x hx y hy hxy
      exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    intro x hx y hy
    obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
    exact (norm_fst_le (point x - point y)).trans
      ((h z hz).diam ((hF _ hx).trans (hF _ hy).symm) (.inr (ex.trans ey.symm)))

end ChartGrid

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

open Law
variable {Ω : Type}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths)

theorem enlarged_vol (j : Index ι) :
    volume (L.bin D.T D.d j) = ENNReal.ofReal (D.T^Fintype.card ι*D.H ι) := by
  have ht := D.Tp
  rw [L.bin_vol ht (show 0 ≤ D.d from (exp_pos _).le),Widths.H,← mul_pow,
    show D.T * (1+2*D.d/D.T) = D.T+2*D.d by field_simp]

theorem bin_cover {t : K} (ht : ‖t‖ ≤ D.L) {y : Tile ι} {z : Mat K}
    (hz : z ∈ L.cells.box y) : normal t z ∈ L.bin D.T D.d (L.key D.T y t) := by
  apply L.larger_bin D.Tp
  rw [← map_sub]
  apply le_trans (mul_le_mul_of_nonneg_left ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right ht _) (L.near_center hz) (norm_nonneg _)
      (by unfold Widths.L; positivity))) (by norm_num))
  unfold Widths.d Widths.L
  cap_bound
  rw [max_eq_right D.kp.le]
  linarith [D.high]

theorem gain {p : Law Ω} {y : Ω → Tile ι} {t : Ω → K}
    (h : ∀ x ∈ p.space, L.Regular D (t x)) {A : Menu K} {c : ℝ}
    (hg : BlockGap A D.L D.δ c) :
    ∃ G : Tile ι → ChartTest K, (∀ z, (G z).Valid A D.L) ∧
      c ≤ p.ent y/2 + p.avg (fun x => (G (y x)).score (t x) +
        log ((L.data D p y t).cost (y x) (t x))) +
        D.W/D.L + p.info (fun x => (y x).1) (fun x => (y x).2) := by
  apply (L.data D p y t).discrete_gap hg D.Lb (fun x hx => (h x hx).norm)
    (L.narrow D h) L.endpoints (D.Hp ι) (L.bin_meas _ _) (L.enlarged_vol D)
    _ (D.Hle L.size) D.dp.le
  intro a u hu z hz
  obtain ⟨x,hx,rfl⟩ := p.mem_values.mp ((L.data D p y t).seen_t hu)
  exact L.bin_cover D (h x hx).norm hz

end ChartGrid

end Erdos89.Pencil

end
