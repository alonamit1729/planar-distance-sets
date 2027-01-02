module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.CompactGraph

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

theorem low_of_unsafe (hn : Large n q C) {c : ℂ} (hh : |h| ≤ 1) (hu : ¬safe q h c) :
    1/2 ≤ ‖low 1 c‖ := by
  have h₁ : ‖high h 1 c‖ ≤ 1/4 := by
    apply (lt_of_not_ge hu).le.trans
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans _ exp_zero.le
    cap_bound
    linarith [hn.tall (show (1:ℝ) ≤ 5 by norm_num)]
  have h₂ : ‖(h:ℂ)*low 1 c‖ ≤ ‖low 1 c‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hh
  have h₃ := (congrArg norm (solve_left h 1 c)).le.trans (norm_sub_le _ _)
  rw [norm_one,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,norm_mul,Complex.norm_I,one_mul] at h₃
  linarith only [h₃,norm_sub_le_of_le h₁ h₂]

def meshPoint (N j : ℕ) := (j:ℝ)/N

theorem mesh_bound {N j : ℕ} (hj : j < N) : |meshPoint N j| ≤ 1 := by
  have hp : 0 < N := by omega
  rw [meshPoint,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hj.le

theorem next_point {N j k : ℕ} (hn : 0 < N) (h : j < k) :
    1/(N:ℝ) ≤ |meshPoint N k - meshPoint N j| := by
  apply le_trans _ (le_abs_self _)
  rw [meshPoint,meshPoint,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast h

theorem no_double (hn : Large n q C) {N : ℕ} (hN : (N:ℝ) ≤ level q 2)
    {j k : ℕ} (hj : j < N) (h : j < k)
    (c : ℂ) (hu : ¬safe q (meshPoint N j) c) (hv : ¬safe q (meshPoint N k) c) :
    False := by
  have hp : 0 < N := by omega
  have hlo := low_of_unsafe hn (mesh_bound hj) hu
  have hs := mul_le_mul (next_point hp h) hlo (by norm_num) (abs_nonneg _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← norm_mul,
    show ((meshPoint N k:ℂ) - (meshPoint N j:ℂ))*low 1 c =
      high (meshPoint N k) 1 c - high (meshPoint N j) 1 c by unfold high; ring] at hs
  have hb := hs.trans (norm_sub_le_of_le (lt_of_not_ge hv).le (lt_of_not_ge hu).le)
  have he : (exp (-level q 5)+exp (-level q 5))*level q 2*2 < 1 := by
    apply lt_of_lt_of_le _ exp_zero.le
    unfold level
    cap_bound
    rw [max_self]
    have ht := hn.level_ge (show (1:ℝ) ≤ 5 by norm_num)
    unfold level at ht
    linarith [hn.size]
  have hb' := mul_le_mul hb hN (by positivity) (by positivity)
  have hz : 1/(N:ℝ)*(1/2)*(N:ℝ) = 1/2 := by field_simp
  linarith only [he,hb',hz]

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

open Finset

theorem few_bad (hn : Large n q C) {N : ℕ} (hN : (N:ℝ) ≤ level q 2) (c : γ → ℂ) :
    ((Finset.range N).filter (fun j => ¬ ∀ i, safe q (meshPoint N j) (c i))).card ≤
    Fintype.card γ := by
  let bad := fun i => (Finset.range N).filter fun j => ¬ safe q (meshPoint N j) (c i)
  have hc (i) : (bad i).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim (no_double hn hN (mem_range.mp hj) h _ hj' hk')
    · exact h
    exact False.elim (no_double hn hN (mem_range.mp hk) h _ hk' hj')
  apply le_trans _ ((card_biUnion_le (s:=Finset.univ) (t:=bad)).trans
    (by simpa using (sum_le_sum (s:=Finset.univ) (fun i _ => hc i))))
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨i,hi⟩ := not_forall.mp hj'
  exact mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem_filter.mpr ⟨hj,hi⟩⟩

theorem select_shear (hn : Large n q C) (hd : (Fintype.card γ:ℝ) ≤ level q 1)
    (c : γ → Motion → ℂ) (R : Finset Comparison) :
    ∃ h : ℝ, |h| ≤ 1 ∧ ∃ U ⊆ R, 3*R.card ≤ 4*U.card ∧
      ∀ z ∈ U, ∀ i, safe q h (c i (ofPair z)) := by
  let N := 4*Fintype.card γ+1
  have hN : (N:ℝ) ≤ level q 2 := by
    unfold N
    push_cast
    linarith [hn.step (show (1:ℝ)+1 ≤ 2 by norm_num),hn.tall (le_refl 1)]
  let good := fun j z => ∀ i, safe q (meshPoint N j) (c i (ofPair z))
  let F := Finset.range N
  have hc (z) : (F.filter fun j => ¬good j z).card ≤ Fintype.card γ :=
    few_bad hn hN (fun i => c i (ofPair z))
  have hu : ∑ j ∈ F, 4*(R.filter fun z => ¬good j z).card ≤ ∑ _j ∈ F, R.card := by
    rw [← Finset.mul_sum]
    have he : ∑ j ∈ F, (R.filter fun z => ¬good j z).card =
        ∑ z ∈ R, (F.filter fun j => ¬good j z).card := by
      simp only [card_filter]
      rw [Finset.sum_comm]
    rw [he]
    apply le_trans (Nat.mul_le_mul_left 4 (sum_le_sum (s:=R) fun z _ => hc z))
    simp only [sum_const,smul_eq_mul,F,card_range,N]
    nlinarith
  obtain ⟨j,hj,h⟩ := exists_le_of_sum_le (show F.Nonempty from ⟨0,mem_range.mpr (by unfold N; omega)⟩) hu
  refine ⟨meshPoint N j,mesh_bound (mem_range.mp hj),R.filter (good j),filter_subset ..,?_,
    fun _ hz => (mem_filter.mp hz).2⟩
  have he := card_filter_add_card_filter_not (s:=R) (good j)
  omega

end Cayley

end Charts

end Erdos89.Scale

end

noncomputable section
open Filter Finset
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

theorem heavy_quarter (hr : Regime P q C) (hR : R ⊆ all P)
    (hG : ∀ z ∈ R, Middle P (middle q) (ofPair z)) :
    ((R.filter (fun z => left z ∈ heavyMatches P q R)).card:ℝ) ≤ toll P / 4 := by
  let T := heavyMatches P q R
  have ht : T ⊆ P ×ˢ P := filter_subset .. 
  have hc : T.card ≤ P.card^2 := by simpa [sq] using card_le_card ht
  let U := R.filter fun z => left z ∈ T
  have hu : U ⊆ R := filter_subset .. 
  have hb := hr.incidences.marked hr.const.nonneg hr.middle_ge (hu.trans hR)
    (fun _ hz => hG _ (hu hz)) (I:={Unit.unit}) (fun _ => T)
    (fun _ _ => ht) (fun _ => ()) (fun _ hz => ⟨by simp,(mem_filter.mp hz).2⟩)
    (by simpa) hr.Hδ (exp_pos _).le (fun _ _ => heavy_size hr hR)
  apply hb.trans
  rw [hr.log,toll]
  have he : 32 * exp (-200*q)*C * exp (100*q) ≤ 1/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    apply le_trans _ exp_zero.le
    have hc' := hr.const
    cap_bound
    linarith [hr.size]
  convert mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg P.card) 3) using 1 <;> ring

theorem trim_quarter (hr : Regime P q C) (hp : E ⊆ P) (hR : R ⊆ all E)
    (hG : ∀ z ∈ R, ofPair z ∈ A) (hm : ∀ g ∈ A, Middle P (middle q) g)
    (hb : 3*toll P < 4*R.card) : ∃ U ⊆ R, Sample P E q A U := by
  let U := R.filter (fun z => left z ∉ heavyMatches P q R)
  have hu : U ⊆ R := filter_subset .. 
  refine ⟨U,hu,hu.trans hR,fun _ hz => hG _ (hu hz),?_,?_⟩
  · have hR' := hR.trans (comparisons_mono (offDiag_mono hp) _)
    have hh := heavy_quarter hr hR' (fun _ hz => hm _ (hG _ hz))
    have ht := congrArg (Nat.cast (R:=ℝ))
      (card_filter_add_card_filter_not (s:=R) (fun z => left z ∈ heavyMatches P q R))
    rw [Nat.cast_add] at ht
    unfold U
    linarith
  intro a
  by_cases h : ∃ z ∈ U, left z = a
  · obtain ⟨z,hz,rfl⟩ := h
    have hl := (mem_matchesOf.mp (left_mem (hR (hu hz)))).1
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans (le_of_not_gt ?_)
    intro he
    exact (mem_filter.mp hz).2 (mem_filter.mpr ⟨product_subset_product hp hp hl,he⟩)
  push Not at h
  rw [filter_false_of_mem h,card_empty,Nat.cast_zero]
  positivity

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [ft : Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

def AvoidCharts (D : Widths) (q T : ℝ) (M : Motion → Module.End ℝ (γ × β → ℝ))
    (R : Finset Comparison) : Prop :=
  ∀ {K : Type} [RCLike K] {α ι : Type} [Fintype α] [Fintype ι] [Nonempty ι]
    (L : ChartGrid K ι) (o : α → ℕ) (e : α × ι ≃ γ × β)
    (t : Motion → α → K) (U : Finset Comparison),
    GapAt K q → U ⊆ R → 3*R.card ≤ 4*U.card → Fintype.card γ ≤ Fintype.card α →
    Function.Injective o → (∀ x ∈ U, GraphChart L D o e T (t (ofPair x)) (M (ofPair x))) → False

theorem select_chart {p : ℝ} {G : Motion → Prop} {o : γ → ℕ}
    {c d : γ → Motion → ℂ} {B : γ → Motion → β → β → ℂ}
    {M : Motion → Module.End ℝ (γ × β → ℝ)}
    (hn : Large n q C) (g₁ : GapAt ℝ q) (g₂ : GapAt ℂ q)
    (hd : (Fintype.card γ:ℝ) ≤ level q 1) (ho : Function.Injective o)
    (hR : ∀ x ∈ R, G (ofPair x))
    (hb : ∀ i g, G g → Band q (c i g)) (hi : ∀ i g, G g → d i g = (c i g)⁻¹)
    (hs : Stair o G B M (exp (-level q 140)))
    (shape : Places.Shape q G c d p B) : ¬ AvoidCharts hn.widths q (level q (p+200)) M R := by
  intro hbad
  have hr : 3*R.card ≤ 4*R.card := by omega
  cases shape with
  | real h =>
    cases Subsingleton.elim ft (instFintypeSum Unit Unit)
    apply hbad axisR.grid o (Equiv.refl _) (fun g i => (c i g).re) R g₁
      (Finset.Subset.refl _) hr le_rfl ho
    intro x hx
    exact real_graph hn hs (hR _ hx) (fun i => hb i _ (hR _ hx))
      (fun i => hi i _ (hR _ hx)) (fun i => h i _)
  | separated =>
    cases Subsingleton.elim ft (instFintypeSum Bool Bool)
    apply hbad axisC.grid o (Equiv.refl _) (fun g i => c i g) R g₂
      (Finset.Subset.refl _) hr le_rfl ho
    intro x hx
    exact separated_graph hn hs (hR _ hx) (fun i => hb i _ (hR _ hx))
      (fun i => hi i _ (hR _ hx))
  | compact h =>
    cases Subsingleton.elim ft Bool.fintype
    obtain ⟨a,ha,U,hu,hcard,hgood⟩ := Cayley.select_shear hn hd c R
    apply hbad (Cayley.grid ha) o (Equiv.refl _) (fun g i => Cayley.slope a (c i g))
      U g₁ hu hcard le_rfl ho
    intro x hx
    rw [show (250:ℝ)+200 = 450 by norm_num]
    exact Cayley.compact_graph hn hs (hR _ (hu hx)) ha
      (fun i => h i _ (hR _ (hu hx))) (hgood _ hx)
  | near h =>
    cases Subsingleton.elim ft (instFintypeSum Bool Bool)
    have hm : Fintype.card γ ≤ Fintype.card (γ × Bool) := by
      rw [Fintype.card_prod,Fintype.card_bool]; omega
    apply hbad axisR.grid (refineOrder o) (refineAxes γ)
      (fun g i => (c i.1 g).re) R g₁ (Finset.Subset.refl _) hr hm (refine_inj ho)
    intro x hx
    rw [show (250:ℝ)+200 = 450 by norm_num]
    exact near_graph hn hs (hR _ hx) (fun i => hb i _ (hR _ hx))
      (fun i => hi i _ (hR _ hx)) (fun i => h i _ (hR _ hx))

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

/-- At a sufficiently large scale the sample upper bound rules out
every simultaneous affine grid. -/
theorem RealGrid.impossible (D : RealGrid P q) (h : Regime P q C) (hc : 0 < C)
    (g₁ : GapAt ℝ q) (g₂ : GapAt ℂ q) : False := by
  obtain ⟨v,hs,hv⟩ := D.supply
  obtain ⟨R,hR,hA,hb⟩ := hs.rich h hv D.sub (by have := D.many; omega)
  have hd : (Fintype.card D.γ:ℝ) ≤ level q 1 := by
    apply le_trans _ (Layers.Size_level D.size)
    rw [Fintype.card_prod]
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _
      (Fintype.card_pos_iff.mpr D.shape.axes))
  have hh := Charts.select_chart h.toLarge g₁ g₂ hd D.inj hA
    (fun i g hg => (D.band i g hg).1) D.inv D.stair D.shape
  rw [← D.resolution] at hh
  apply hh
  intro K _ α ι _ _ _ L o e t U hgap hu hcard hα ho hg
  have hl : 3*toll P < 4*(U.card:ℝ) :=
    (mul_lt_mul_of_pos_left hb (by norm_num : (0:ℝ)<3)).trans_le (by exact_mod_cast hcard)
  obtain ⟨W,hW,hS⟩ := trim_quarter h D.sub (hu.trans hR) (fun _ hz => hA _ (hu hz)) D.mid hl
  exact D.exclude h hc hgap hS (D.number ▸ hα) ho (e:=e) (t:=t) (L:=L)
    (fun _ hz => hg _ (hW hz))

end Erdos89.Scale

namespace Erdos89

/-- The degree reduction, including the high-dimensional obstruction, for sets with
`ratio P ≤ K`, for every constant `K`. -/
theorem degree_bound_le (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ K →
      FieldModel P (100 * W n ^ 2) := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  have ht := tendsto_W.atTop_div_const (show (0:ℝ)<100 by norm_num)
  filter_upwards [Scale.eventually_large C (by linarith),ht.eventually (Scale.gap_eventually ℝ),
    ht.eventually (Scale.gap_eventually ℂ),
    ht.eventually (eventually_ge_atTop (Real.log (max K 1)))] with n hn g₁ g₂ hk
  rintro P rfl hp
  by_contra hd
  have hK : K ≤ Real.exp (W P.card/100) :=
    (le_max_left K 1).trans ((Real.exp_log (lt_max_of_lt_right one_pos)).symm.le.trans
      (Real.exp_le_exp.mpr hk))
  have hr : Scale.Regime P (W P.card/100) C := ⟨hn,hp.trans hK,hC⟩
  obtain ⟨D⟩ := hr.real_grid hd
  exact D.impossible hr (by linarith) g₁ g₂

/-- The degree reduction for sets with `ratio P ≤ exp (W n / 100)`, the ratio bound of
`Scale.Regime`. -/
theorem degree_bound_exp :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ Real.exp (W n / 100) →
      FieldModel P (100 * W n ^ 2) := by
  obtain ⟨C,hc,hC⟩ := Motion.sparse_count
  have ht := tendsto_W.atTop_div_const (show (0:ℝ)<100 by norm_num)
  filter_upwards [Scale.eventually_large C (by linarith),ht.eventually (Scale.gap_eventually ℝ),
    ht.eventually (Scale.gap_eventually ℂ)] with n hn g₁ g₂
  rintro P rfl hp
  by_contra hd
  have hr : Scale.Regime P (W P.card/100) C := ⟨hn,hp,hC⟩
  obtain ⟨D⟩ := hr.real_grid hd
  exact D.impossible hr (by linarith) g₁ g₂

/-- The degree reduction, including the high-dimensional obstruction. -/
theorem degree_bound : Degree := degree_bound_le 1

end Erdos89

end
