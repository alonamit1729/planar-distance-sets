module

public import Erdos89.PulseEstimate

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (t : K) (b : Row K)

def sectionAt (j : Index ι) : Set (Row K) :=
  ⋂ v ∈ L.bin D.T 0 j, {x | ‖L.frame.symm (x, t • x + (b-v))‖ ≤ (D.R:ℝ)+D.E}

theorem section_meas (j : Index ι) : MeasurableSet (L.sectionAt D t b j) := by
  have h := L.frame.symm.continuous_of_finiteDimensional
  apply IsClosed.measurableSet
  apply isClosed_biInter
  intro v _
  apply isClosed_le _ continuous_const
  exact (h.comp (show Continuous (fun x : Row K => (x,t • x + (b-v))) by fun_prop)).norm

def prism (j : Index ι) := L.bin D.T 0 j ×ˢ L.sectionAt D t b j

theorem prism_meas (j : Index ι) : MeasurableSet (L.prism D t b j) :=
  (L.bin_meas _ _ _).prod (L.section_meas _ _ _ _)

theorem prism_disjoint {i j : Index ι} (hne : i ≠ j) :
    Disjoint (L.prism D t b i) (L.prism D t b j) := by
  refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
  exact ((L.mem_bin D.Tp).mp hz.1).symm.trans ((L.mem_bin D.Tp).mp hz'.1)

theorem reflect_volume : MeasurePreserving (fun z : Mat K => (b-normal t z,z.1)) := by
  have hn : MeasurePreserving (fun x : Row K => -x) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hu := ((measurePreserving_add_left volume b).comp hn).prod
    (MeasurePreserving.id (volume : Measure (Row K)))
  rw [← Measure.volume_eq_prod] at hu
  simp only [sub_eq_add_neg]
  exact hu.comp (shift_row t)

theorem prism_inside (j : Index ι) :
    (fun z : Mat K => (b-normal t z,z.1)) ⁻¹' L.prism D t b j ⊆ L.cube (D.R+D.E) := by
  intro z hz
  have he := mem_iInter₂.mp hz.2 _ hz.1
  rw [L.mem_cube]
  change ‖L.frame.symm (z.1,t • z.1 + (b-(b-normal t z)))‖ ≤ _ at he
  rwa [sub_sub_cancel,normal_apply,add_sub_cancel] at he

theorem prism_sum (J : Finset (Index ι)) :
    ∑ j ∈ J, volume (L.prism D t b j) ≤ ENNReal.ofReal (exp D.δ * D.V ι) := by
  have hd : (J:Set (Index ι)).PairwiseDisjoint (L.prism D t b) :=
    fun _ _ _ _ h => L.prism_disjoint D t b h
  have hm : MeasurableSet (⋃ j ∈ J, L.prism D t b j) := MeasurableSet.biUnion J.countable_toSet
    (fun j _ => L.prism_meas D t b j)
  have hr : 0 ≤ (D.R:ℝ)+D.E := by unfold Widths.E; positivity
  rw [← measure_biUnion_finset hd (fun _ _ => L.prism_meas D t b _),
    ← (reflect_volume t b).measure_preimage hm.nullMeasurableSet]
  apply le_trans _ ((L.cube_vol hr).le.trans (ENNReal.ofReal_le_ofReal (D.expand L.size)))
  apply measure_mono
  rw [Set.preimage_iUnion₂]
  exact iUnion₂_subset (fun j _ => L.prism_inside D t b j)

theorem zero_vol (j : Index ι) :
    volume (L.bin D.T 0 j) = ENNReal.ofReal (D.T^Fintype.card ι) := by
  rw [L.bin_vol D.Tp le_rfl,mul_zero,add_zero]

theorem section_finite (j : Index ι) : volume (L.sectionAt D t b j) ≠ ∞ := by
  have he := L.prism_sum D t b {j}
  rw [Finset.sum_singleton,prism,Measure.volume_eq_prod,Measure.prod_prod,L.zero_vol] at he
  intro h
  exact (he.trans_lt ENNReal.ofReal_lt_top).ne
    (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.ofReal_pos.mpr (pow_pos D.Tp _)).ne',h⟩))

theorem section_sum (J : Finset (Index ι)) :
    ∑ j ∈ J, D.T^Fintype.card ι * volume.real (L.sectionAt D t b j) ≤
      exp D.δ * D.V ι := by
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (L.prism_sum D t b J)
  have hp := D.Tp
  have hv := D.Vp ι
  have hf (j) (_ : j ∈ J) : volume (L.prism D t b j) ≠ ∞ := by
    rw [prism,Measure.volume_eq_prod,Measure.prod_prod,L.zero_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (L.section_finite D t b j)
  rw [ENNReal.toReal_sum hf,ENNReal.toReal_ofReal (by positivity)] at hu
  apply le_trans _ hu
  apply Finset.sum_le_sum
  intro j _
  rw [prism,Measure.volume_eq_prod (Row K) (Row K),Measure.prod_prod,L.zero_vol,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Measure.real_def]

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

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (t : K) (b : Row K)

def fog (A : ChartTest K) (y : Tile ι) (z : Mat K) :=
  ENNReal.ofReal (A.wave D.S t (normal t z + L.off t b y)^2)

theorem fog_mass (A : ChartTest K) (y : Tile ι) (X : Set (Row K)) :
    ∫⁻ z in X ×ˢ (univ : Set (Row K)), L.fog D t b A y z = volume X := by
  have hm : Measurable (L.fog D t b A y) := by
    unfold fog
    simp only [normal_apply]
    fun_prop
  rw [Measure.volume_eq_prod (Row K) (Row K),← Measure.prod_restrict,
    Measure.restrict_univ,lintegral_prod _ hm.aemeasurable]
  have he (x : Row K) : ∫⁻ l, L.fog D t b A y (x,l) = 1 := by
    simp only [fog,normal_apply]
    rw [lintegral_sub_right_eq_self
      (fun l => ENNReal.ofReal (A.wave D.S t (l+L.off t b y)^2)) (t • x),
      lintegral_add_right_eq_self (fun l => ENNReal.ofReal (A.wave D.S t l^2)),A.wave_mass D.Sp]
  simp only [he,lintegral_const,Measure.restrict_apply_univ,one_mul]

theorem fog_le (A : ChartTest K) (y : Tile ι) (F : Finset (Tile ι))
    (X : Set (Row K)) (h : ∀ x ∈ F, ∀ z ∈ L.cells.box (x-y), z.1 ∈ X) :
    ∑ x ∈ F, ∫⁻ z in L.cells.box (x-y), L.fog D t b A y z ≤ volume X := by
  have hd : (F : Set (Tile ι)).PairwiseDisjoint (fun x => L.cells.box (x-y)) :=
    fun _ _ _ _ hn => L.cells.disjoint (fun h' => hn (sub_left_inj.mp h'))
  rw [← lintegral_biUnion_finset hd (fun _ _ => L.cells.meas _),
    ← L.fog_mass D t b A y X]
  apply lintegral_mono_set
  exact iUnion₂_subset fun x hx _ hz => ⟨h x hx _ hz,mem_univ _⟩

variable {L D t b}

theorem shift_cost :
    (D.U:ℝ) + (1 + 100*(D.S*exp (-500*D.k) + D.S*exp (80*D.k)+100*D.T)) ≤ D.E := by
  have hu := D.Uhi
  unfold Widths.S Widths.T Widths.E
  cap_bound
  simp only [max_eq_right (show D.w/4+-500*D.k ≤ D.w/4+80*D.k by linarith [D.kp])]
  simp only [max_eq_left (show 100+D.w/16 ≤ D.w/4+80*D.k+1 by linarith [D.wp,D.high])]
  simp only [max_eq_right (show 0 ≤ 100+(D.w/4+80*D.k+1+1) by linarith [D.wp,D.high])]
  rw [max_eq_left (by linarith [D.wide,D.high])]
  linarith [D.wide,D.high]

theorem fog_diff (ht : ‖t‖ ≤ D.L) {y x : Tile ι} {z : Mat K}
    (hz : z ∈ L.cells.box (x-y)) :
    ‖normal t z + L.off t b y - L.off t b x‖ ≤ D.S*exp (-500*D.k) := by
  rw [show normal t z + L.off t b y - L.off t b x =
    normal t z - normal t (L.center (x-y)) by simp only [off,center_sub,map_sub]; abel]
  exact Coded.cell_error ht hz

theorem shift_base (ht : ‖t‖ ≤ D.L) {y x : Tile ι}
    (hx : L.plausible D t b y x) {z : Mat K} (hz : z ∈ L.cells.box (x-y)) :
    z.1 ∈ L.sectionAt D t b (L.key D.T y t) := by
  apply mem_iInter₂.mpr
  intro v hv
  have h₁ := L.same_bin D.Tp ((L.mem_bin D.Tp).mp hv)
  have h₂ := (norm_le_insert (L.off t b x) (normal t z + L.off t b y)).trans
    (add_le_add hx.2 ((norm_sub_rev _ _).le.trans (fog_diff ht hz)))
  have h₃ : ‖normal t z - (b-v)‖ ≤
      D.S*exp (-500*D.k)+D.S*exp (80*D.k)+100*D.T := by
    rw [show normal t z - (b-v) =
      (normal t z + L.off t b y) + (v-normal t (L.center y)) by unfold off; abel]
    exact (norm_add_le _ _).trans (add_le_add (h₂.trans_eq (add_comm _ _)) h₁)
  let z' : Mat K := (z.1,t • z.1+(b-v))
  have h₄ : ‖z-z'‖ = ‖normal t z - (b-v)‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_right (norm_nonneg _),normal_apply,sub_sub]
  have h₅ := (norm_le_insert (point (x-y)) (L.frame.symm z)).trans
    (add_le_add hx.1 ((norm_sub_rev _ _).le.trans (L.box_near hz)))
  change ‖L.frame.symm z'‖ ≤ _
  apply (norm_le_insert (L.frame.symm z) _).trans
  rw [← map_sub]
  have h₆ := (L.flo (z-z')).trans (mul_le_mul_of_nonneg_left (h₄.le.trans h₃) (by norm_num))
  linarith only [h₅,h₆,shift_cost (D:=D)]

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

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (t : K) (b : Row K)

variable {L D t b} {A : ChartTest K}

theorem density_fog (ha : A.Ready D) (ht : ‖t‖ ≤ D.L) (b : Row K)
    (y x : Tile ι) :
    ENNReal.ofReal ((exp (6*D.δ))⁻¹*L.density D A t b x) ≤
      ∫⁻ z in L.cells.box (x-y), L.fog D t b A y z := by
  have hh : ∀ z ∈ L.cells.box (x-y),
      ENNReal.ofReal ((exp (6*D.δ))⁻¹*L.density D A t b x) ≤ L.fog D t b A y z := by
    intro z hz
    have hd := fog_diff (b:=b) ht hz
    have hh := ha.compare ht ht (Coded.self ht).fine
      (combined' hd)
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (exp_pos _),density,
      show 6*D.δ = 3*D.δ + 3*D.δ by ring,exp_add,← sq,← mul_pow]
    exact pow_le_pow_left₀ (A.wave_pos D.Sp _ _).le hh _
  have he := setLIntegral_mono' (μ:=volume) (L.cells.meas _) hh
  rwa [lintegral_const,Measure.restrict_apply_univ,L.cells.unit,mul_one] at he
where
  combined' {v w : Row K} (hv : ‖v-w‖ ≤ D.S*exp (-500*D.k)) :
      ‖w-v‖ ≤ D.S*exp (-100*D.k) := by
    rw [norm_sub_rev]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [D.kp])) D.Sp.le)

theorem slice_bound (ha : A.Ready D) (ht : ‖t‖ ≤ D.L)
    {y : Tile ι} (F : Finset (Tile ι)) (h : ∀ x ∈ F, L.plausible D t b y x) :
    ∑ x ∈ F, L.density D A t b x ≤
      exp (6*D.δ) * volume.real (L.sectionAt D t b (L.key D.T y t)) := by
  rw [← inv_mul_le_iff₀ (exp_pos _),Measure.real_def,
    ← ENNReal.ofReal_le_iff_le_toReal (L.section_finite _ _ _ _),Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg (inv_pos.mpr (exp_pos _)).le (L.density_nn _ _ _ _ _))]
  exact (Finset.sum_le_sum fun _ _ => density_fog ha ht b y _).trans
    (L.fog_le D t b A y F _ (fun x hx _ hz => shift_base ht (h x hx) hz))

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
variable {Ω : Type} {L : ChartGrid K ι} {D : Widths}

structure Ticket (L : ChartGrid K ι) (D : Widths) where
  test : Tile ι → ChartTest K
  ready : ∀ y, (test y).Ready D
  cost : Tile ι → K → ℝ
  nn : ∀ y t, 0 ≤ cost y t
  budget : ∀ (t : K) j (F : Finset (Tile ι)),
    (∀ y ∈ F, L.key D.T y t = j) → ∑ y ∈ F, cost y t ≤ D.T ^ Fintype.card ι

namespace Ticket
variable (B : Ticket L D)

def earn (y : Tile ι) (t : K) := (B.test y).score t + log (B.cost y t)
def weight (y a : Tile ι) := L.energy D (B.test y) a
def refWt (t : K) (b : Row K) (y x : Tile ι) :=
  exp (12*D.δ) * (B.cost y t * L.density D (B.test y) t b x) / D.V ι
def draw (y : Tile ι) {u : K} (hu : ‖u‖ ≤ D.L) := L.second (B.ready y) hu

theorem weight_nn (y a : Tile ι) : 0 ≤ B.weight y a := L.energy_nn _ _ _

theorem weight_budget (y : Tile ι) (F : Finset (Tile ι)) : ∑ a ∈ F, B.weight y a ^ 4 ≤ 1 :=
  L.energy_budget _ _ _

theorem weight_le (y a : Tile ι) : B.weight y a ≤ 1 := by
  have he := B.weight_budget y {a}
  rw [Finset.sum_singleton] at he
  exact le_of_not_gt fun hh => he.not_gt (one_lt_pow₀ hh (by decide))

theorem ref_nn (t : K) (b : Row K) (y x : Tile ι) : 0 ≤ B.refWt t b y x :=
  div_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (B.nn y t) (L.density_nn _ _ _ _ _)))
    (D.Vp ι).le

theorem draw_mem {y a : Tile ι} {u : K} {hu : ‖u‖ ≤ D.L}
    (ha : a ∈ (B.draw y hu).space) : a ∈ tileCube ι D.U :=
  (Finset.mem_filter.mp ha).1

theorem step {v a f : Tile ι} {t u : K} (ht : Coded D t u)
    (hv : v ∈ tileCube ι D.R) (ha : a ∈ (B.draw (f+v) ht.rep).space)
    (hp : 0 < B.cost (f+v) t)
    {b : Row K} (hb : ‖L.off t b f‖ ≤ D.S*exp (-500*D.k)) :
    L.plausible D t b (f+v) (f+a) ∧
      exp (B.earn (f+v) t) / D.V ι * (B.draw (f+v) ht.rep).wt a^2 ≤
        B.refWt t b (f+v) (f+a) * (B.weight (f+v) a^3)^2 := by
  refine ⟨ChartGrid.plausible_of_noise (B.ready _) ht ha hb hv,?_⟩
  have he := mul_le_mul_of_nonneg_left (ChartGrid.pulse_estimate (B.ready _) ht ha hb)
    (div_pos hp (D.Vp ι)).le
  rw [earn,exp_add,exp_log hp,refWt,weight,draw]
  exact le_trans (le_of_eq (by ring : _ = _ / _ * (_ * _))) (he.trans_eq (by ring))

theorem exists_good {A : Menu K} {c : ℝ} (hg : BlockGap A D.L D.δ c)
    (hA : A.Fits D.L) {p : Law Ω} {X : Ω → Tile ι} {s : Ω → K}
    (h : ∀ x ∈ p.space, L.Regular D (s x)) :
    ∃ B : Ticket L D, (∀ x ∈ p.space, 0 < B.cost (X x) (s x)) ∧
      c ≤ p.ent X/2 + p.avg (fun x => B.earn (X x) (s x)) + D.W/D.L +
        p.info (fun x => (X x).1) (fun x => (X x).2) := by
  let F := L.data D p X s
  obtain ⟨G,hG,hi⟩ := L.gain D (y:=X) h hg
  exact ⟨⟨G,fun y => ⟨A,hG y,hA⟩,F.cost,F.cost_nn,F.cost_budget⟩,
    fun x hx => F.cost_pos (F.obs x hx),hi⟩

end Ticket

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
variable {Ω : Type} {L : ChartGrid K ι} {D : Widths}

namespace Ticket
variable (B : Ticket L D)

theorem grouped (t : K) (b : Row K) (F : Finset (Tile ι)) :
    ∑ y ∈ F, B.cost y t * volume.real (L.sectionAt D t b (L.key D.T y t)) ≤
      exp D.δ * D.V ι := by
  let k := fun y => L.key D.T y t
  let J := F.image k
  have hm : ∀ y ∈ F, k y ∈ J := fun y hy => Finset.mem_image_of_mem k hy
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply le_trans _ (L.section_sum D t b J)
  apply Finset.sum_le_sum
  intro j _
  have hh (y) (hy : y ∈ F.filter (fun y => k y = j)) : L.key D.T y t = j :=
    (Finset.mem_filter.mp hy).2
  apply le_trans _ (mul_le_mul_of_nonneg_right (B.budget t j _ hh) measureReal_nonneg)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y hy => by rw [hh _ hy]

theorem coverage {t : K} (ht : ‖t‖ ≤ D.L) (b : Row K)
    (Y : Finset (Tile ι)) (X : Tile ι → Finset (Tile ι))
    (hp : ∀ y ∈ Y, ∀ x ∈ X y, L.plausible D t b y x) :
    ∑ y ∈ Y, ∑ x ∈ X y, B.refWt t b y x ≤ exp (19*D.δ) := by
  have hs (y) (hy : y ∈ Y) :
      ∑ x ∈ X y, B.refWt t b y x ≤
        (exp (18*D.δ)/D.V ι) * (B.cost y t * volume.real (L.sectionAt D t b (L.key D.T y t))) := by
    simp only [refWt,← Finset.sum_div,← Finset.mul_sum]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ChartGrid.slice_bound (B.ready _) ht (X y) (hp y hy))
        (B.nn y t)) (exp_pos _).le) (D.Vp ι).le)
    rw [show 18*D.δ = 12*D.δ+6*D.δ by ring,exp_add]
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (B.grouped t b Y)
    (div_pos (exp_pos _) (D.Vp ι)).le)
  have hv := D.Vp ι
  rw [show 19*D.δ = 18*D.δ+D.δ by ring,exp_add]
  exact le_of_eq (by field_simp)

theorem reference_sum {t : K} (ht : ‖t‖ ≤ D.L) (b : Row K)
    (F : Finset (Tile ι × Tile ι)) (hp : ∀ z ∈ F, L.plausible D t b z.1 z.2) :
    ∑ z ∈ F, B.refWt t b z.1 z.2 ≤ exp (19*D.δ) := by
  let Y := F.image Prod.fst
  let Z := fun y => F.filter (fun z => z.1 = y)
  let X := fun y => (Z y).image Prod.snd
  have hh (y) (_ : y ∈ Y) (x) (hx : x ∈ X y) : L.plausible D t b y x := by
    obtain ⟨⟨y',x'⟩,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
    rw [← he]
    exact hp _ hz'
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem Prod.fst hz)]
  apply le_trans _ (B.coverage ht b Y X hh)
  apply Finset.sum_le_sum
  intro y _
  have hi : InjOn Prod.snd (Z y : Set (Tile ι × Tile ι)) := by
    intro x hx z hz he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm) he
  rw [show X y = _ from rfl,Finset.sum_image hi]
  exact Finset.sum_le_sum fun z hz => by rw [(Finset.mem_filter.mp hz).2]

end Ticket

end Erdos89.Pencil

end
