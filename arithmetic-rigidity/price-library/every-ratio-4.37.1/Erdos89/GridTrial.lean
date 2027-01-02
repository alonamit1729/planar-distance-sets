module

public import Erdos89.TrialBound

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

def Large.widths (h : Large n q C) : Widths where
  k := level q 10
  w := level q 30
  high := by linarith [h.tall (show (1:ℝ) ≤ 10 by norm_num)]
  wide := by linarith [h.step (show (10:ℝ)+1 ≤ 30 by norm_num),level_pos q 10]

def GapAt (K : Type) [RCLike K] (q : ℝ) :=
  ∃ A : Menu K, A.Fits (exp (level q 10)) ∧
    BlockGap A (exp (level q 10)) (exp (-level q 10))
      (1/q + (30*exp (-level q 10)+exp (-(level q 10/2))))

theorem gap_eventually (K : Type) [RCLike K] : ∀ᶠ q in atTop, GapAt K q := by
  obtain ⟨c,hc,h⟩ := local_gap K
  have hk : Tendsto (fun q => level q 10) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_id : Tendsto (id:ℝ → ℝ) atTop atTop).const_mul_atTop
      (show (0:ℝ) < 10 by norm_num)).atTop_div_const (by norm_num : (0:ℝ)<10000))
  have he : Tendsto (fun q => 1/q + (30*exp (-level q 10)+exp (-(level q 10/2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,one_div,mul_zero,add_zero] using
      (tendsto_inv_atTop_zero (𝕜:=ℝ)).add
        (((tendsto_exp_neg_atTop_nhds_zero.comp hk).const_mul 30).add
          (tendsto_exp_neg_atTop_nhds_zero.comp (hk.atTop_div_const (by norm_num : (0:ℝ)<2))))
  filter_upwards [hk.eventually h,he.eventually (gt_mem_nhds hc)] with q hq hq'
  obtain ⟨A,hA,hA'⟩ := hq
  exact ⟨A,hA,fun B => hq'.le.trans (hA' B)⟩

theorem GapAt.get (g : GapAt K q) (h : Large n q C) :
    ∃ A : Menu K, A.Fits h.widths.L ∧
      BlockGap A h.widths.L h.widths.δ (1/q + (30*h.widths.δ+h.widths.W/h.widths.L)) := by
  have he : h.widths.W / h.widths.L = exp (-(level q 10/2)) := by
    rw [Widths.W,Widths.L,← exp_sub]
    change exp (level q 10/2-level q 10) = _
    congr 1; ring
  rw [he]
  exact g

def binLimit (q : ℝ) := ⌈exp (2*q)⌉₊

theorem Large.binLimit_cap (h : Large n q C) : Cap (binLimit q) (2*q+1) :=
  (Cap.unit _).ceil (by linarith [h.ge])

theorem Large.limit_middle (h : Large n q C) : exp (6*(binLimit q:ℝ)) ≤ middle q := by
  have := h.binLimit_cap
  rw [middle,exp_le_exp]
  cap_bound
  linarith [h.size]

theorem Large.charge (h : Large n q C) {a : ℝ} (hc : 0 < C)
    (ha : 3*Real.log n-q ≤ a) : loss n (binLimit q) C a ≤ 302*q := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  have hb := h.binLimit_cap
  have he := h.const
  have hf : fee n (binLimit q) C ≤ exp (150*q) := by
    rw [fee,h.log]
    cap_bound
    rw [max_eq_left (by linarith [h.ge])]
    linarith [h.size]
  have hf' : 0 < fee n (binLimit q) C := by rw [fee,h.log]; positivity
  have hg : 16*C*(n:ℝ)^3*L n ≤ exp (150*q+3*Real.log n) := by
    rw [h.log]
    have := h.num
    cap_bound
    linarith [h.size]
  have hg' : 0 < 16*C*(n:ℝ)^3*L n := by rw [h.log]; positivity
  unfold loss
  linarith only [ha,log_le_log hf' hf,log_le_log hg' hg,log_exp (150*q),log_exp (150*q+3*Real.log n)]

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

omit [Fintype β] in
theorem Sample.impossible {L : ChartGrid K ι} {o : γ → ℕ}
    {f : ℂ → Pencil.Stream γ ι} {t : Motion → γ → K} {V : Comparison → β}
    (s : Sample P E q A R) (h : Regime P q C) (hc : 0 < C)
    (hE : E ⊆ P) (hA : ∀ g ∈ A, Middle P (middle q) g)
    (hg : GapAt K q) (hb : Places.count P.card ≤ Fintype.card γ)
    (hp : Trial L h.widths o s.law f t V)
    (hN : Trial.Capacity h.widths s.law f (binLimit q))
    {α : Type} (J : Comparison → α)
    (hJ : ∀ x ∈ s.law.space, ∀ z ∈ s.law.space, J x = J z →
      ∀ i, ‖point (fine f x i - fine f z i)‖ ≤ exp (level q 30)+1)
    (hd : axesCount γ ι * level q 30 - 1 ≤ s.law.cond (fine f) (joint J V)) :
    False := by
  obtain ⟨B,hB,hg'⟩ := hg.get h.toLarge
  have ht := hp.bound hg' hB h.incidences hc h.middle_ge h.pos
    (s.all_mem.trans (comparisons_mono (Finset.offDiag_mono hE) _))
    (fun x hx => hA _ (s.motions x hx)) h.limit_middle hN J hJ hd
  rw [add_sub_cancel_right] at ht
  have hu := h.charge hc (a:=s.law.ent id)
    (by rw [Sample.law,Law.ent_uniform]; exact s.full h.toLarge)
  have hl : (100*q)^2 ≤ (Fintype.card γ:ℝ) := by
    have hw : W P.card = 100*q := by rw [W,h.log,log_exp]
    rw [← hw]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)
  have h₁ : 10000*q ≤ Fintype.card γ * (1/q) := by
    rw [← mul_div_assoc,le_div_iff₀ h.posq]
    linarith only [hl]
  linarith only [ht,hu,h₁,s.dependence h.toLarge hE,h.ge]

theorem Large.limit_size (h : Large n q C) {r : ℝ} (hr : r ≤ level q 2300)
    (hd : (axesCount γ ι:ℝ) ≤ level q 2) :
    2*axesCount γ ι*(3*r+200) ≤ (binLimit q:ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 3)) 200) (by positivity))
  have hc : Cap (axesCount γ ι) (2*q/10000) := ⟨Nat.cast_nonneg _,hd⟩
  unfold level
  cap_bound
  rw [max_eq_left (by linarith [h.ge])]
  linarith [h.size]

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

def components (t : Motion → γ → K) (x : Comparison) (i : γ × Bool) :=
  if i.2 then RCLike.re (t (ofPair x) i.1) else RCLike.im (t (ofPair x) i.1)

def slopeCode (q : ℝ) (t : Motion → γ → K) :=
  Mesh.bin (level q 20) 0 ∘ components t

omit [Fintype γ] in
theorem component_bound (t : Motion → γ → K) (x : Comparison) (i : γ × Bool) :
    |components t x i| ≤ ‖t (ofPair x) i.1‖ := by
  unfold components
  split
  · exact RCLike.abs_re_le_norm _
  exact RCLike.abs_im_le_norm _

omit [Fintype γ] in
theorem code_approx (h : Large n q C) {t : Motion → γ → K} {x z : Comparison}
    (he : slopeCode q t x = slopeCode q t z) (i : γ) :
    ‖t (ofPair x) i - t (ofPair z) i‖ ≤ exp (-2000*level q 10) := by
  have hb (j : Bool) := Mesh.same_bin (u:=components t x) (v:=components t z)
    (t:=level q 20) (a:=0) he (i,j)
  let w := t (ofPair x) i - t (ofPair z) i
  have hr : |RCLike.re w| ≤ exp (-level q 20) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    simpa [w,components,map_sub] using hb true
  have hi : |RCLike.im w| ≤ exp (-level q 20) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    simpa [w,components,map_sub] using hb false
  have hu : ‖w‖ ≤ 2 * exp (-level q 20) := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at h₁ h₂
    nlinarith only [h₁,h₂,RCLike.norm_sq_eq_def (z:=w),sq_nonneg (exp (-level q 20)),
      norm_nonneg w,exp_pos (-level q 20)]
  apply hu.trans
  cap_bound
  linarith [h.step (show (10:ℝ)+1 ≤ 20 by norm_num),h.tall (show (1:ℝ) ≤ 10 by norm_num)]

theorem code_entropy (h : Large n q C) (hd : (Fintype.card γ:ℝ) ≤ level q 2)
    {p : Law Comparison} {t : Motion → γ → K}
    (ht : ∀ x ∈ p.space, ∀ i, ‖t (ofPair x) i‖ ≤ exp (level q 10)) :
    p.ent (slopeCode q t) ≤ level q 40 := by
  have hb (x) (hx : x ∈ p.space) (z) (hz : z ∈ p.space) (i : γ × Bool) :
      exp (level q 20) * |components t x i - components t z i| ≤ exp (level q 21) := by
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add ((component_bound t x i).trans (ht _ hx _))
        ((component_bound t z i).trans (ht _ hz _)))) (exp_pos _).le).trans ?_
    cap_bound
    rw [max_self]
    linarith [h.level_mono (show (10:ℝ) ≤ 20 by norm_num),
      h.step (show (20:ℝ)+1 ≤ 21 by norm_num),h.tall (show (1:ℝ) ≤ 20 by norm_num)]
  apply le_trans (Mesh.bound (level_pos q 21).le hb 0)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have hc : Cap (Fintype.card γ) (2*q/10000) := ⟨Nat.cast_nonneg _,hd⟩
  unfold level
  cap_bound
  rw [max_eq_left (by linarith [h.size])]
  linarith [h.size]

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

variable {X : Type} (e : γ × ι ≃ X)

def rowAt (x : X → ℝ) (i : γ) : Coord ι := fun j => x (e (i,j))

def tags (z : ℂ → X → ℝ) (s b : ℝ) (a : ℂ) : Pencil.Stream γ ι :=
  fun i j => Mesh.bin s b (z a) (e (i,j))

def joined (z : ℂ → X → ℝ) (x : Comparison) :=
  Sum.elim (z (Sample.source x)) (z (Sample.target x))

omit [Fintype γ] [Fintype ι] in
theorem tags_eq {z : ℂ → X → ℝ} {s b : ℝ} {x y : Comparison} :
    fine (tags e z s b) x = fine (tags e z s b) y ↔
    (Mesh.bin s b ∘ joined z) x = (Mesh.bin s b ∘ joined z) y := by
  constructor
  · intro h
    ext1 k
    cases k with
    | inl l =>
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
      exact congrFun (congrArg Prod.fst (congrFun h i)) j
    | inr l =>
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
      exact congrFun (congrArg Prod.snd (congrFun h i)) j
  intro h
  exact funext fun i => Prod.ext (funext fun j => congrFun h (.inl (e (i,j))))
    (funext fun j => congrFun h (.inr (e (i,j))))

omit [Fintype γ] in
theorem tags_round (z : ℂ → X → ℝ) (s b : ℝ) (x y : ℂ) (i : γ) :
    ‖value (tags e z s b x i - tags e z s b y i) -
      rowAt e (exp s • (z x - z y)) i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  let k := e (i,j)
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le,value,Int.cast_sub,tags,rowAt,
    Mesh.bin,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith only [Int.floor_le (exp s*z x k+b),Int.floor_le (exp s*z y k+b),
    Int.lt_floor_add_one (exp s*z x k+b),Int.lt_floor_add_one (exp s*z y k+b)]

omit [Fintype γ] in
theorem pair_round (z : ℂ → X → ℝ) (s b : ℝ) (x y : Comparison) (i : γ) :
    ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i) -
      (rowAt e (exp s • (z (Sample.source x) - z (Sample.source y))) i,
       rowAt e (exp s • (z (Sample.target x) - z (Sample.target y))) i)‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨tags_round e z s b _ _ _,tags_round e z s b _ _ _⟩

omit [Fintype γ] in
theorem tags_gap {z : ℂ → X → ℝ} {s b r : ℝ} {x y : Comparison}
    (hr : 0 ≤ r) (hh : ∀ k, exp s * |joined z x k - joined z y k| ≤ r) (i : γ) :
    ‖point (fine (tags e z s b) x i - fine (tags e z s b) y i)‖ ≤ r+1 := by
  rw [Prod.norm_def,max_le_iff]
  constructor <;> apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ r+1)).mpr
  · intro j
    rw [Real.norm_eq_abs]
    exact (Mesh.gap (joined z x) (joined z y) (.inl (e (i,j))) s b).trans
      (add_le_add_left (hh _) 1)
  intro j
  rw [Real.norm_eq_abs]
  exact (Mesh.gap (joined z x) (joined z y) (.inr (e (i,j))) s b).trans
    (add_le_add_left (hh _) 1)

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

variable {X : Type} {e : γ × ι ≃ X} {o : γ → ℕ}
    {t : Motion → γ → K} {L : ChartGrid K ι}

variable [Fintype X] in
/-- Matrix-chart requirements on a single motion, in unrounded coordinates. -/
structure GraphChart (L : ChartGrid K ι) (D : Widths) (o : γ → ℕ)
    (e : γ × ι ≃ X) (T : ℝ) (t : γ → K) (M : Module.End ℝ (X → ℝ)) :
    Prop where
  regular : ∀ i, L.Regular D (t i)
  graph : ∀ x, ‖x‖ ≤ exp (3*T) →
    ∀ i, (∀ j, o j < o i → ‖rowAt e x j‖ ≤ exp D.w) →
    ‖normal (t i) (L.frame (rowAt e x i,rowAt e (M x) i))‖ ≤ 1

namespace GraphChart

variable [Fintype X] {T : ℝ} {D : Widths} {M : Module.End ℝ (X → ℝ)}
    {u : γ → K}

theorem scales (D : Widths) : 2*(D.R:ℝ)+1 ≤ exp D.w := by
  have := D.Rhi
  cap_bound
  rw [max_eq_left (by linarith [D.wp])]
  linarith [D.high,D.wide]

theorem rounded (h : GraphChart L D o e T u M)
    {a : X → ℝ} (ha : ‖a‖ ≤ exp (3*T)) {v : Panel γ ι}
    (hv : ∀ i, ‖point (v i) - (rowAt e a i,rowAt e (M a) i)‖ ≤ 1)
    (i : γ) (hp : ∀ j, o j < o i → ‖point (v j)‖ ≤ 2*D.R) :
    ‖normal (u i) (L.center (v i))‖ ≤ exp (5*D.k) := by
  let Z := fun j => (rowAt e a j,rowAt e (M a) j)
  have hz (j) (hj : o j < o i) : ‖rowAt e a j‖ ≤ exp D.w :=
    (norm_fst_le (Z j)).trans (((norm_le_insert (point (v j)) _).trans
      (add_le_add (hp j hj) (hv j))).trans (scales D))
  have hh := h.graph a ha i hz
  have hg : ‖L.frame (Z i) - L.center (v i)‖ ≤ 100 := by
    rw [ChartGrid.center,norm_sub_rev,← map_sub]
    exact (L.fup _).trans (by linarith only [show ‖point (v i) - Z i‖ ≤ 1 from hv i])
  apply (norm_le_insert (normal (u i) (L.frame (Z i))) _).trans
  rw [← map_sub]
  apply le_trans (add_le_add hh ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right (h.regular i).norm _) hg (norm_nonneg _)
      (by unfold Widths.L; positivity))))
  unfold Widths.L
  cap_bound
  simp only [max_eq_right D.kp.le]
  rw [max_eq_right (by linarith [D.kp])]
  linarith [D.big]

end GraphChart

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

namespace RealGrid
variable (D : RealGrid P q) {o : γ → ℕ} {e : γ × ι ≃ D.Space}
    {t : Motion → γ → K} {L : ChartGrid K ι}

theorem shape_limits (h : Large P.card q C) :
    level q 400 ≤ D.T ∧ D.T ≤ level q 2300 := by
  rw [D.resolution]
  exact ⟨h.level_mono (by linarith [D.shape.bounds.1]),
    h.level_mono (by linarith [D.shape.bounds.2])⟩

theorem axes_limit (h : Large P.card q C) :
    (Fintype.card (D.Space ⊕ D.Space):ℝ) ≤ level q 2 := by
  rw [Fintype.card_sum,Nat.cast_add]
  have hn : (Fintype.card D.Space:ℝ) ≤ level q 1 := Layers.Size_level D.size
  linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),level_pos q 1]

theorem axes_equal (e : γ × ι ≃ D.Space) :
    axesCount γ ι = Fintype.card (D.Space ⊕ D.Space) := by
  rw [axesCount,Fintype.card_sum,← Fintype.card_congr e,Fintype.card_prod]
  ring

theorem endpoint_gap (s : Sample P D.E q D.A R)
    (x) (hx : x ∈ s.law.space) (z) (hz : z ∈ s.law.space) (i) :
    |D.point x i - D.point z i| ≤ exp (D.T/level q 100) := by
  have hx' := Finset.mem_product.mp (s.left_mem hx)
  have hz' := Finset.mem_product.mp (s.left_mem hz)
  rw [← Real.norm_eq_abs]
  cases i with
  | inl j =>
    exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.1 _ hz'.1)
  | inr j =>
    exact (norm_le_pi_norm (D.z _ - D.z _) j).trans (D.diameter _ hx'.2 _ hz'.2)

theorem room (h : Large P.card q C) {d : ℝ} (hd : d < D.T) :
    exp (d+level q 30) * exp (D.T/level q 100) ≤ exp (3*D.T) := by
  have ht := (level_pos ..).trans_le (D.shape_limits h).1
  have h₁ := h.level_mono (show (30:ℝ) ≤ 400 by norm_num)
  have h₂ : D.T/level q 100 ≤ D.T := div_le_self ht.le
    (by linarith [h.tall (show (1:ℝ) ≤ 100 by norm_num)])
  rw [← exp_add,exp_le_exp]
  linarith [(D.shape_limits h).1]

theorem encoded_step [Nonempty ι] (h : Large P.card q C) (s : Sample P D.E q D.A R)
    (e : γ × ι ≃ D.Space) (ht : ∀ x ∈ R, ∀ i, ‖t (ofPair x) i‖ ≤ exp (level q 10)) :
    ∃ d a b, Mesh.GoodStep s.law D.point (slopeCode q t) D.T (level q 30) d a b := by
  have hγ : (Fintype.card γ:ℝ) ≤ level q 2 := by
    apply le_trans _ (D.axes_limit h)
    rw [← D.axes_equal e,axesCount]
    exact_mod_cast Nat.le_mul_of_pos_right _ (by have := Fintype.card_pos (α:=ι); omega)
  exact Mesh.choose_step h (D.shape_limits h).1 (D.axes_limit h)
    (D.endpoint_gap s) (code_entropy h hγ (p:=s.law) ht) (D.terminal_entropy h s)

end RealGrid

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

namespace RealGrid
variable (D : RealGrid P q) {o : γ → ℕ} {e : γ × ι ≃ D.Space}
    {t : Motion → γ → K} {L : ChartGrid K ι}

omit [Fintype γ] in
theorem tag_range (h : Large P.card q C) (s : Sample P D.E q D.A R)
    (e : γ × ι ≃ D.Space) {d : ℝ} (hd : d < D.T) (b : ℝ)
    (x) (hx : x ∈ s.law.space) (z) (hz : z ∈ s.law.space) (i : γ) :
    ‖Pencil.point (fine (tags e D.z (d+level q 30) b) x i -
      fine (tags e D.z (d+level q 30) b) z i)‖ ≤ exp (3*D.T)+1 :=
  tags_gap e (exp_pos _).le (fun k =>
    (mul_le_mul_of_nonneg_left (D.endpoint_gap s x hx z hz k) (exp_pos _).le).trans
      (D.room h hd)) _

theorem tag_trial (h : Large P.card q C) (s : Sample P D.E q D.A R)
    (ho : Function.Injective o)
    (hg : ∀ x ∈ R, GraphChart L h.widths o e D.T (t (ofPair x)) (D.M (ofPair x)))
    {d : ℝ} (hd : d < D.T) (b : ℝ) :
    Trial L h.widths o s.law (tags e D.z (d+level q 30) b) t (slopeCode q t) := by
  refine ⟨ho,fun x hx => (hg _ hx).regular,fun _ _ _ _ hc => code_approx h hc,?_⟩
  intro x hx z hz he i hp
  let r := d+level q 30
  let X := exp r • (D.z (Sample.source x) - D.z (Sample.source z))
  have hb : ‖X‖ ≤ exp (3*D.T) := by
    have hu := D.diameter _ (Finset.mem_product.mp (s.left_mem hx)).1
      _ (Finset.mem_product.mp (s.left_mem hz)).1
    rw [show X = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans (D.room h hd)
  have hm : D.M (ofPair x) X = exp r • (D.z (Sample.target x) - D.z (Sample.target z)) := by
    unfold X
    rw [map_smul]
    have hx' := Motion.left_mem (s.all_mem hx)
    have hz' := Motion.left_mem (s.all_mem hz)
    rw [← he] at hz'
    exact congrArg (exp r • ·) ((D.acts _ (s.motions _ hx)).diff _ hx' _ hz').symm
  let f := tags e D.z r b
  let v : Panel γ ι := fine f x - fine f z
  have hv (j : γ) : ‖Pencil.point (v j) -
      (rowAt e X j,rowAt e (D.M (ofPair x) X) j)‖ ≤ 1 := by
    rw [hm]
    exact pair_round e D.z r b x z j
  exact (hg x hx).rounded hb hv i hp

theorem exclude [Nonempty ι] (h : Regime P q C) (hc : 0 < C) (g : GapAt K q)
    (s : Sample P D.E q D.A R) (hn : Places.count P.card ≤ Fintype.card γ)
    (ho : Function.Injective o)
    (hg : ∀ x ∈ R, GraphChart L h.widths o e D.T (t (ofPair x)) (D.M (ofPair x))) :
    False := by
  obtain ⟨d,a,b,_,hd,_,_,_,_,_,hk⟩ := D.encoded_step h.toLarge s e (t:=t)
    (fun x hx i => ((hg x hx).regular i).norm)
  let w := level q 30
  let f := tags e D.z (d+w) b
  let J := Mesh.bin d a ∘ D.point
  have hs := D.tag_trial h.toLarge s ho hg hd b
  have h₁ : Trial.Capacity h.widths s.law f (binLimit q) := by
    apply capacity_of_diameter (M:=3*D.T) _ (D.tag_range h.toLarge s e hd b)
    · apply h.limit_size (D.shape_limits h.toLarge).2
      rw [D.axes_equal e]; exact D.axes_limit h.toLarge
    change level q 30 ≤ 3*D.T
    linarith [(D.shape_limits h.toLarge).1,
      h.level_mono (show (30:ℝ) ≤ 400 by norm_num),level_pos q 30]
  refine s.impossible h hc D.sub D.mid g hn hs h₁ J ?_ ?_
  · intro x _ z _ he i
    apply tags_gap e (exp_pos _).le _ i
    intro j
    rw [exp_add,mul_comm (exp d),mul_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le
      (Mesh.same_bin (t:=d) (a:=a) (u:=D.point x) (v:=D.point z) he j)
  rw [D.axes_equal e]
  apply hk.trans_eq
  exact s.law.cond_congr (fun _ _ _ _ _ => (tags_eq e).symm)

end RealGrid

end Erdos89.Scale

end
