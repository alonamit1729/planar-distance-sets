module

public import Erdos89.GridGap

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

open Real

variable {ι : Type} [Fintype ι]

def VolumeTest.Fits (T : VolumeTest K) (R : ℝ) :=
  ∀ z, T.v z ≠ 0 → ‖z‖ ≤ R

theorem VolumeTest.fits_large (T : VolumeTest K) : ∀ᶠ R in atTop, T.Fits R := by
  obtain ⟨C,hC⟩ := T.supp.isCompact.isBounded.exists_norm_le
  exact (eventually_ge_atTop C).mono fun R hR z hz =>
    (hC z (subset_tsupport _ hz)).trans hR

def Menu.Fits (A : Menu K) (R : ℝ) := ∀ T, A.allows T → T.Fits R

/-- Uniformity over test functions with a growing support cutoff. -/
theorem local_gap (K : Type) [RCLike K] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℝ in atTop,
      ∃ A : Menu K, A.Fits (exp k) ∧ BlockGap A (exp k) (exp (-k)) c := by
  let ε : ℕ → ℝ := fun i => 1 / (i+1:ℝ)
  have hp (i) : 0 < ε i := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T hT using fun i => uniform_test K (hp i)
  by_contra hn
  have hc (i : ℕ) : ∃ k : ℝ, i ≤ k ∧ (T i).Fits (exp k) ∧
      ¬ ∃ A : Menu K, A.Fits (exp k) ∧ BlockGap A (exp k) (exp (-k)) (ε i) := by
    have hf := not_eventually.mp (fun h => hn ⟨ε i,hp i,h⟩)
    exact ((((hf.and_eventually (tendsto_exp_atTop.eventually (T i).fits_large))).and_eventually
      (eventually_ge_atTop (i:ℝ))).exists.imp (fun k ⟨⟨a,b⟩,c⟩ => ⟨c,b,a⟩))
  choose k h₁ h₂ h₃ using hc
  let A : ℕ → Menu K := fun i =>
    ⟨fun V => V.Fits (exp (k i)),ε i,hp i,T i,h₂ i,hT i⟩
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono h₁ tendsto_natCast_atTop_atTop
  have hL := tendsto_exp_atTop.comp hk
  have hA : Exhausts A := ⟨he,fun V => hL.eventually V.fits_large⟩
  obtain ⟨c,hc',hg⟩ := income_gap hL hA (tendsto_exp_neg_atTop_nhds_zero.comp hk)
  obtain ⟨i,hi,hi'⟩ := (hg.and (he.eventually (gt_mem_nhds hc'))).exists
  exact h₃ i ⟨A i,fun _ h => h,fun B => hi'.le.trans (hi (exp_pos _).le B)⟩

def ChartTest.Ready (A : ChartTest K) (D : Widths) :=
  ∃ B : Menu K, A.Valid B D.L ∧ B.Fits D.L

theorem ChartTest.Ready.supp {A : ChartTest K} {D : Widths} (h : A.Ready D) :
    A.T.Fits D.L := by
  obtain ⟨B,hB,hf⟩ := h
  exact hf _ hB.2.2.2

theorem ChartTest.Ready.compare {A : ChartTest K} {D : Widths} (h : A.Ready D)
    {t u : K} (ht : ‖t‖ ≤ D.L) (hu : ‖u‖ ≤ D.L) (he : ‖t-u‖ ≤ exp (-100*D.k))
    {x y : Row K} (hd : ‖x-y‖ ≤ D.S*exp (-100*D.k)) :
    A.wave D.S t x ≤ exp (3*D.δ) * A.wave D.S u y := by
  obtain ⟨B,hB,_⟩ := h
  exact ChartTest.Valid.wave_le (k:=D.k) hB D.big D.Sp ht hu he hd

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

variable {D : Widths} {A : ChartTest K}

theorem ChartTest.Ready.pullback (h : A.Ready D) {z : Mat K} (hz : ‖A.transform z‖ ≤ D.L) :
    ‖z‖ ≤ exp (30*D.k) := by
  obtain ⟨B,hB,_⟩ := h
  have hs := sqrt_pos.mpr A.scale
  have hu : Cap (√A.r) (15*D.k/2) :=
    (show Cap A.r (15*D.k) from ⟨A.scale.le,ChartTest.Valid.r_bound (k:=D.k) hB⟩).sqrt
  have hv : Cap (√A.r)⁻¹ (15*D.k/2) := by
    rw [← sqrt_inv]
    exact (show Cap A.r⁻¹ (15*D.k) from
      ⟨(inv_pos.mpr A.scale).le,ChartTest.Valid.ri_bound (k:=D.k) hB⟩).sqrt
  have h₁ : ‖z.1‖ ≤ exp (10*D.k) := by
    have he : z.1 = (√A.r)⁻¹ • (A.transform z).1 := (inv_smul_smul₀ hs.ne' _).symm
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hz) (inv_pos.mpr hs).le)
    unfold Widths.L
    cap_bound
    linarith [D.kp]
  have h₂ : ‖normal A.b z‖ ≤ exp (10*D.k) := by
    have he : normal A.b z = √A.r • (A.transform z).2 := (smul_inv_smul₀ hs.ne' _).symm
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hz) hs.le)
    unfold Widths.L
    cap_bound
    linarith [D.kp]
  rw [Prod.norm_def]
  apply max_le (h₁.trans (exp_le_exp.mpr (by linarith [D.kp])))
  rw [show z.2 = normal A.b z + A.b • z.1 by rw [normal_apply,sub_add_cancel]]
  refine (norm_add_le _ _).trans ((add_le_add h₂ ((norm_smul_le _ _).trans
    (mul_le_mul (ChartTest.Valid.b_bound (k:=D.k) hB) h₁ (norm_nonneg _) (exp_pos _).le))).trans ?_)
  cap_bound
  rw [max_eq_right (by linarith [D.kp])]
  linarith [D.high]

theorem ChartTest.Ready.radius (h : A.Ready D) {z : Mat K}
    (hz : A.amplitude D.S z ≠ 0) : ‖z‖ ≤ D.S * exp (30*D.k) := by
  have hp : A.T.v (A.transform (D.S⁻¹ • z)) ≠ 0 := by
    intro he
    exact hz (by rw [amplitude,he,zero_div])
  have hu := h.pullback (h.supp _ hp)
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr D.Sp),inv_mul_le_iff₀ D.Sp] at hu

namespace ChartGrid
variable {L : ChartGrid K ι} {a : Tile ι} {z : Mat K}

theorem in_range (h : A.Ready D) (hz : z ∈ L.cells.box a) (ha : A.amplitude D.S z ≠ 0) :
    ‖L.center a‖ ≤ D.S * exp (40*D.k) := by
  refine (norm_le_insert z _).trans ((add_le_add (h.radius ha) (L.near_center hz)).trans ?_)
  unfold Widths.S
  rw [← exp_add (D.w/4) (40*D.k)]
  cap_bound
  rw [max_eq_left (by linarith [D.high,D.wp])]
  linarith [D.high]

theorem in_second (h : A.Ready D) (hz : z ∈ L.cells.box a) (ha : A.amplitude D.S z ≠ 0) :
    a ∈ tileCube ι D.U := by
  rw [mem_tileCube,← L.from_center]
  refine (L.flo _).trans ((mul_le_mul_of_nonneg_left (in_range h hz ha)
    (by norm_num : (0:ℝ) ≤ 100)).trans (le_trans ?_ D.Ulo))
  unfold Widths.S
  cap_bound
  linarith [D.high,D.wide]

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

variable {D : Widths} {A : ChartTest K}

/-- A slope and the representative of its code. -/
structure Coded (D : Widths) (t u : K) : Prop where
  bound : ‖t‖ ≤ D.L
  rep : ‖u‖ ≤ D.L
  close : ‖t-u‖ ≤ exp (-2000*D.k)

namespace Coded

variable {t u : K}

theorem self (ht : ‖t‖ ≤ D.L) : Coded D t t :=
  ⟨ht,ht,by rw [sub_self,norm_zero]; exact (exp_pos _).le⟩

theorem fine (h : Coded D t u) : ‖t-u‖ ≤ exp (-100*D.k) :=
  h.close.trans (exp_le_exp.mpr (by linarith [D.kp]))

theorem change (h : Coded D t u) {z : Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) :
    ‖normal t z - normal u z‖ ≤ D.S*exp (-500*D.k) := by
  rw [normal_apply,normal_apply,sub_sub_sub_cancel_left,← sub_smul]
  refine (norm_smul_le _ _).trans ((mul_le_mul (by rw [norm_sub_rev]; exact h.close : ‖u-t‖ ≤ exp (-2000*D.k))
    ((norm_fst_le _).trans hz) (norm_nonneg _) (exp_pos _).le).trans ?_)
  unfold Widths.S
  rw [← exp_add (D.w/4) (-500*D.k)]
  cap_bound
  linarith [D.kp]

theorem combined {V : Type} [NormedAddCommGroup V] {x y z : V}
    (hx : ‖x-y‖ ≤ D.S*exp (-500*D.k)) (hz : ‖y-z‖ ≤ D.S*exp (-500*D.k)) :
    ‖x-z‖ ≤ D.S*exp (-100*D.k) := by
  refine (norm_sub_le_norm_sub_add_norm_sub x y z).trans ((add_le_add hx hz).trans ?_)
  unfold Widths.S
  rw [← exp_add (D.w/4) (-100*D.k)]
  cap_bound
  rw [max_self]
  linarith [D.big]

theorem small : exp (5*D.k) ≤ D.S*exp (-500*D.k) := by
  rw [Widths.S,← exp_add,exp_le_exp]
  linarith [D.wide,D.kp]

theorem cell_error {L : ChartGrid K ι} {z : Mat K} {y : Tile ι}
    (ht : ‖t‖ ≤ D.L) (hz : z ∈ L.cells.box y) :
    ‖normal t z - normal t (L.center y)‖ ≤ D.S*exp (-500*D.k) := by
  rw [← map_sub]
  refine (normal_bound _ _).trans ((mul_le_mul (add_le_add_right ht _)
    (L.near_center hz) (norm_nonneg _) (by unfold Widths.L; positivity)).trans (le_trans ?_ small))
  unfold Widths.L
  cap_bound
  rw [max_eq_right D.kp.le]
  linarith [D.big]

theorem compare_cell (h : Coded D t u) (ha : A.Ready D)
    {L : ChartGrid K ι} {z : Mat K} {y : Tile ι} (hz : z ∈ L.cells.box y)
    (hp : A.amplitude D.S z ≠ 0) :
    A.wave D.S t (normal t z) ≤ exp (3*D.δ)*A.wave D.S u (normal u (L.center y)) :=
  ha.compare h.bound h.rep h.fine
    (combined (cell_error h.bound hz) (h.change (ChartGrid.in_range ha hz hp)))

theorem compare_offset (h : Coded D t u) (ha : A.Ready D)
    {z : Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k)) {x : Row K}
    (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
    A.wave D.S u (normal u z) ≤ exp (3*D.δ)*A.wave D.S t x :=
  ha.compare h.rep h.bound (by rw [norm_sub_rev]; exact h.fine)
    (combined (by rw [norm_sub_rev]; exact h.change hz) hx)

theorem near_offset (ht : ‖t‖ ≤ D.L) {z : Mat K} (hz : ‖z‖ ≤ D.S*exp (40*D.k))
    {x : Row K} (hx : ‖normal t z - x‖ ≤ D.S*exp (-500*D.k)) :
    ‖x‖ ≤ D.S*exp (80*D.k) := by
  apply (norm_le_insert (normal t z) x).trans
  apply le_trans (add_le_add ((normal_bound _ _).trans (mul_le_mul (add_le_add_right ht _) hz
    (norm_nonneg _) (by unfold Widths.L; positivity))) hx)
  unfold Widths.S Widths.L
  rw [← exp_add (D.w/4) (80*D.k)]
  cap_bound
  simp only [max_eq_right D.kp.le]
  rw [max_eq_left (by linarith [D.big])]
  linarith [D.big]

end Coded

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

variable {D : Widths} {A : ChartTest K}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (A : ChartTest K)

/-- A fourth root of a cell average, to keep the fourth-power budget exact. -/
def energy (a : Tile ι) := √(√(∫ z in L.cells.box a, A.amplitude D.S z ^ 4))

theorem energy_nn (a : Tile ι) : 0 ≤ L.energy D A a := sqrt_nonneg _

theorem energy_pow (a : Tile ι) :
    L.energy D A a ^ 4 = ∫ z in L.cells.box a, A.amplitude D.S z ^ 4 := by
  rw [energy,show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),
    sq_sqrt (integral_nonneg (fun _ => by exact pow_nonneg (A.amplitude_nn D.Sp _) _))]

theorem energy_range {a : Tile ι} (hh : 0 < L.energy D A a) :
    ∃ z ∈ L.cells.box a, A.amplitude D.S z ≠ 0 := by
  by_contra! hn
  have hx : (∫ z in L.cells.box a, A.amplitude D.S z ^ 4) =
      ∫ _z in L.cells.box a, (0:ℝ) :=
    setIntegral_congr_fun (L.cells.meas _) (fun z hz => by simp [hn z hz])
  rw [← L.energy_pow,integral_zero] at hx
  exact (pow_pos hh 4).ne' hx

theorem sum_cells {f : Mat K → ℝ} (hf : Integrable f volume) (F : Finset (Tile ι)) :
    ∑ a ∈ F, ∫ z in L.cells.box a, f z = ∫ z in ⋃ a ∈ F, L.cells.box a, f z :=
  (integral_biUnion_finset F (fun _ _ => L.cells.meas _)
    (fun _ _ _ _ he => L.cells.disjoint he) (fun _ _ => hf.integrableOn)).symm

theorem energy_budget (F : Finset (Tile ι)) : ∑ a ∈ F, L.energy D A a^4 ≤ 1 := by
  simp_rw [L.energy_pow]
  have hi := A.amplitude_int D.Sp (n:=4) (by decide)
  rw [L.sum_cells hi F,← A.amplitude_fourth D.Sp]
  exact setIntegral_le_integral hi (Eventually.of_forall fun _ => pow_nonneg (A.amplitude_nn D.Sp _) _)

theorem energy_cubic (a : Tile ι) :
    (∫ z in L.cells.box a, A.amplitude D.S z ^ 3) ≤ L.energy D A a ^ 3 := by
  let v := L.energy D A a
  have hv : 0 ≤ v := L.energy_nn D A a
  have h₃ := (A.amplitude_int D.Sp (n:=3) (by decide)).integrableOn (s:=L.cells.box a)
  have h₄ := (A.amplitude_int D.Sp (n:=4) (by decide)).integrableOn (s:=L.cells.box a)
  have he : v^4 = ∫ z in L.cells.box a, A.amplitude D.S z ^ 4 := L.energy_pow D A a
  rcases hv.eq_or_lt with h|h
  · have hf := (integral_eq_zero_iff_of_nonneg
      (fun z => pow_nonneg (A.amplitude_nn D.Sp z) 4) h₄).mp
      (he.symm.trans (by rw [← h]; norm_num))
    have hg : (fun z => A.amplitude D.S z ^ 3) =ᵐ[volume.restrict (L.cells.box a)] 0 := by
      filter_upwards [hf] with z hz
      have hh : A.amplitude D.S z ^ 4 = 0 := hz
      simp [eq_zero_of_pow_eq_zero hh]
    simp only [integral_congr_ae hg,Pi.zero_apply,integral_zero]
    exact pow_nonneg hv _
  have hc : IntegrableOn (fun _z => v^4) (L.cells.box a) volume :=
    integrableOn_const (by rw [L.cells.unit]; simp)
  have hu : ∀ z, A.amplitude D.S z ^ 3 * (4*v) ≤ 3 * A.amplitude D.S z ^ 4 + v^4 := by
    intro z
    generalize A.amplitude D.S z = x
    linarith only [mul_nonneg (sq_nonneg (x-v))
      (show 0 ≤ 3*x^2+2*x*v+v^2 by nlinarith [sq_nonneg (x+v),sq_nonneg x])]
  have hh := integral_mono (h₃.integrable.mul_const (4*v))
    ((h₄.integrable.const_mul 3).add hc) hu
  simp only [Pi.add_apply,integral_mul_const,integral_add (h₄.integrable.const_mul _) hc,integral_const_mul,
    setIntegral_const,Measure.real_def,L.cells.unit,ENNReal.toReal_one,one_smul,← he] at hh
  apply (mul_le_mul_iff_left₀ (show 0 < 4*v by positivity)).mp
  change _ ≤ v^3*(4*v)
  linarith only [hh]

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

variable {D : Widths} {A : ChartTest K}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (A : ChartTest K)

def active := (tileCube ι D.U).filter fun a => 0 < L.energy D A a
def pulse (u : K) (a : Tile ι) :=
  L.energy D A a ^ 3 * A.wave D.S u (normal u (L.center a))
def pulseMass (u : K) := ∑ a ∈ L.active D A, L.pulse D A u a

theorem pulse_nn (u : K) (a : Tile ι) : 0 ≤ L.pulse D A u a :=
  mul_nonneg (pow_nonneg (L.energy_nn D A a) _) (A.wave_pos D.Sp _ _).le

theorem pulse_pos (u : K) {a : Tile ι} (ha : a ∈ L.active D A) : 0 < L.pulse D A u a :=
  mul_pos (pow_pos (Finset.mem_filter.mp ha).2 _) (A.wave_pos D.Sp _ _)

variable {D A}

theorem cell_bound (ha : A.Ready D) {t u : K} (h : Coded D t u) (a : Tile ι) :
    (∫ z in L.cells.box a, A.weighted D.S t z) ≤ exp (3*D.δ)*L.pulse D A u a := by
  let B := exp (3*D.δ)*A.wave D.S u (normal u (L.center a))
  have hb : 0 < B := mul_pos (exp_pos _) (A.wave_pos D.Sp _ _)
  have he : ∀ z ∈ L.cells.box a, A.weighted D.S t z ≤ A.amplitude D.S z^3*B := by
    intro z hz
    unfold ChartTest.weighted
    by_cases hp : A.amplitude D.S z = 0
    · simp [hp]
    exact mul_le_mul_of_nonneg_left (h.compare_cell ha hz hp)
      (pow_nonneg (A.amplitude_nn D.Sp _) _)
  apply le_trans (setIntegral_mono_on (A.weighted_int D.Sp t).integrableOn
    ((A.amplitude_int D.Sp (n:=3) (by decide)).mul_const B).integrableOn
    (L.cells.meas _) he)
  rw [integral_mul_const]
  apply le_trans (mul_le_mul_of_nonneg_right (L.energy_cubic D A a) hb.le)
  unfold pulse B
  exact (mul_left_comm _ _ _).le

theorem pulse_lower (ha : A.Ready D) {t u : K} (h : Coded D t u) :
    A.strength t ≤ exp (3*D.δ)*L.pulseMass D A u := by
  let C := tileCube ι D.U
  have he : ∀ z ∉ ⋃ a ∈ C, L.cells.box a, A.weighted D.S t z = 0 := by
    intro z hz
    have hp : A.amplitude D.S z = 0 := by
      by_contra hp
      exact hz (mem_iUnion.mpr ⟨L.atPoint z,mem_iUnion.mpr
        ⟨in_second ha (L.covers z) hp,L.covers z⟩⟩)
    simp [ChartTest.weighted,hp]
  have hsum : L.pulseMass D A u = ∑ a ∈ C, L.pulse D A u a := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a hx hn
    have hz : L.energy D A a = 0 := le_antisymm (le_of_not_gt
      (fun h' => hn (Finset.mem_filter.mpr ⟨hx,h'⟩))) (L.energy_nn _ _ _)
    simp [pulse,hz]
  rw [← A.weighted_mass D.Sp,← setIntegral_eq_integral_of_forall_compl_eq_zero he,
    ← L.sum_cells (A.weighted_int D.Sp t),hsum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => L.cell_bound ha h _)

theorem mass_pos (ha : A.Ready D) {u : K} (hu : ‖u‖ ≤ D.L) : 0 < L.pulseMass D A u :=
  pos_of_mul_pos_right ((A.strength_pos u).trans_le (L.pulse_lower ha (.self hu))) (exp_pos _).le

def second (ha : A.Ready D) {u : K} (hu : ‖u‖ ≤ D.L) : Law (Tile ι) where
  space := L.active D A
  wt a := L.pulse D A u a / L.pulseMass D A u
  pos _ h := div_pos (L.pulse_pos D A u h) (L.mass_pos ha hu)
  total := by rw [← Finset.sum_div]; exact div_self (L.mass_pos ha hu).ne'

theorem second_lower (ha : A.Ready D) {t u : K} (h : Coded D t u) {a : Tile ι}
    (hx : a ∈ (L.second ha h.rep).space) :
    A.strength t * (L.second ha h.rep).wt a ≤ exp (3*D.δ)*L.pulse D A u a := by
  apply le_trans (mul_le_mul_of_nonneg_right (L.pulse_lower ha h)
    ((L.second ha h.rep).pos _ hx).le)
  rw [mul_assoc]
  apply le_of_eq
  exact congrArg _ (mul_div_cancel₀ _ (L.mass_pos ha h.rep).ne')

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

variable {D : Widths} {A : ChartTest K}

namespace ChartGrid
variable (L : ChartGrid K ι) (D : Widths) (A : ChartTest K)

/-- Offset of a point relative to the predicted graph. -/
def off (t : K) (b : Row K) (x : Tile ι) := normal t (L.center x) - b

def density (t : K) (b : Row K) (x : Tile ι) := A.wave D.S t (L.off t b x) ^ 2

def plausible (t : K) (b : Row K) (y x : Tile ι) :=
  ‖point (x-y)‖ ≤ (D.R:ℝ)+D.U ∧ ‖L.off t b x‖ ≤ D.S*exp (80*D.k)

theorem density_nn (t : K) (b : Row K) (x : Tile ι) : 0 ≤ L.density D A t b x :=
  sq_nonneg _

variable {D A L} {u t : K} {a b' : Tile ι} {b : Row K}

theorem off_diff (ha : A.Ready D) (h : Coded D t u)
    (hx : a ∈ (L.second ha h.rep).space)
    (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
    ‖L.center a‖ ≤ D.S*exp (40*D.k) ∧
    ‖normal t (L.center a) - L.off t b (b'+a)‖ ≤ D.S*exp (-500*D.k) := by
  obtain ⟨z,hz,hp⟩ := L.energy_range D A (Finset.mem_filter.mp hx).2
  refine ⟨in_range ha hz hp,?_⟩
  rw [off,L.center_add,map_add,add_comm,add_sub_assoc,sub_add_cancel_left,norm_neg]
  exact hb

theorem plausible_of_noise (ha : A.Ready D) (h : Coded D t u)
    (hx : a ∈ (L.second ha h.rep).space)
    (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) {v : Tile ι} (hv : v ∈ tileCube ι D.R) :
    L.plausible D t b (b'+v) (b'+a) := by
  obtain ⟨hz,hd⟩ := off_diff ha h hx hb
  refine ⟨?_,Coded.near_offset h.bound hz hd⟩
  rw [add_sub_add_left_eq_sub,point_sub,norm_sub_rev]
  exact norm_sub_le_of_le (mem_tileCube.mp hv) (mem_tileCube.mp (Finset.mem_filter.mp hx).1)

theorem pulse_estimate (ha : A.Ready D) (h : Coded D t u)
    (hx : a ∈ (L.second ha h.rep).space)
    (hb : ‖L.off t b b'‖ ≤ D.S*exp (-500*D.k)) :
    exp (A.score t) * (L.second ha h.rep).wt a ^ 2 ≤
      exp (12*D.δ) * L.density D A t b (b'+a) * (L.energy D A a^3)^2 := by
  obtain ⟨hz,hd⟩ := off_diff ha h hx hb
  have hl := L.second_lower ha h hx
  have hu := h.compare_offset ha hz hd
  have he := L.energy_nn D A a
  rw [A.exp_score,← mul_pow]
  apply le_trans (pow_le_pow_left₀
    (mul_pos (A.strength_pos t) ((L.second ha h.rep).pos _ hx)).le
    (hl.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (pow_nonneg he 3)) (exp_pos _).le)) 2)
  unfold density
  rw [show 12*D.δ = 4*(3*D.δ) by ring,
    show exp (4*(3*D.δ)) = exp (3*D.δ)^4 by
      rw [← exp_nat_mul]; norm_num]
  exact le_of_eq (by ring)

end ChartGrid

end Erdos89.Pencil

end
