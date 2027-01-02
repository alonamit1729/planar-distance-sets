module

public import Erdos89.SplitGraphs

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

theorem real_distance {c : ℂ} :
    ‖c - (c.re:ℂ)‖ = |c.im| := by
  rw [show c - (c.re:ℂ) = c.im * Complex.I by
    exact sub_eq_iff_eq_add'.mpr (Complex.re_add_im c).symm,
    norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]

theorem inverse_bound {u : K} (h : Moderate q u) : ‖u⁻¹‖ ≤ exp (level q 10/100) := by
  rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (moderate_ne h))]
  exact h.2

theorem inverse_distance (h : Large n q C) {c : ℂ} (hb : Band q c)
    (hi : |c.im| ≤ exp (-level q 1000)) :
    ‖c⁻¹ - (↑(c.re⁻¹) : ℂ)‖ ≤ exp (-level q 790) := by
  have hu := real_band h hb hi
  have hc := band_moderate h hb
  rw [Complex.ofReal_inv,inv_sub_inv' (moderate_ne hc)
    (Complex.ofReal_ne_zero.mpr (moderate_ne hu)),norm_mul,norm_mul,norm_sub_rev,
    real_distance,← Complex.ofReal_inv,Complex.norm_real]
  apply le_trans (mul_le_mul (mul_le_mul (inverse_bound hc) hi (abs_nonneg _) (exp_pos _).le)
    (inverse_bound hu) (norm_nonneg _) (by positivity))
  cap_bound
  linarith [h.step (show (790:ℝ)+1 ≤ 1000 by norm_num), level_pos q 790,
    h.level_mono (show (10:ℝ) ≤ 790 by norm_num)]

theorem bool_row (B : Bool → Bool → ℂ) (x : Coord Bool) (j : Bool) :
    matrix B x j = (B j j).re * x j + (B j (!j)).re * x (!j) := by
  cases j <;> simp [matrix_apply,readings_apply,add_comm]

theorem near_component (h : Large n q C) {c : ℂ} {u : ℝ} {B : Bool → Bool → ℂ}
    (hB : Near q c B) (hu : ‖c-(u:ℂ)‖ ≤ exp (-level q 790))
    (j : Bool) (x : Coord Bool)
    (hx : ∀ l, ‖x l‖ ≤ exp (3*level q 450))
    (hp : j = false → ‖x true‖ ≤ exp (level q 30)) :
    ‖matrix B x j - u*x j‖ ≤ exp (-level q 100) := by
  have hd : ‖(B j j).re-u‖ ≤ exp (-level q 780) := by
    have hz := Complex.abs_re_le_norm (B j j-(u:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hz
    rw [Real.norm_eq_abs]
    apply hz.trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
    apply le_trans (add_le_add (hB.diag j) hu)
    cap_bound
    rw [max_eq_right (by linarith [h.level_mono (show (790:ℝ) ≤ 800 by norm_num)])]
    linarith [h.step (show (780:ℝ)+1 ≤ 790 by norm_num),h.tall (show (1:ℝ) ≤ 780 by norm_num)]
  have he : ‖(B j j).re - u‖ * ‖x j‖ ≤ exp (-level q 110) := by
    apply le_trans (mul_le_mul hd (hx _) (norm_nonneg _) (exp_pos _).le)
    cap_bound
    linarith [h.step (show (450:ℝ)+1 ≤ 780 by norm_num),level_pos q 450,
      h.level_mono (show (110:ℝ) ≤ 450 by norm_num)]
  have hf : ‖(B j (!j)).re‖ * ‖x (!j)‖ ≤ exp (-level q 110) := by
    rw [Real.norm_eq_abs]
    apply le_trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _))
    cases j
    · apply le_trans (mul_le_mul hB.bot (hp rfl) (norm_nonneg _) (exp_pos _).le)
      cap_bound
      linarith [h.step (show (110:ℝ)+1 ≤ 115 by norm_num), level_pos q 110,
        h.level_mono (show (30:ℝ) ≤ 110 by norm_num)]
    apply le_trans (mul_le_mul hB.top (hx false) (norm_nonneg _) (exp_pos _).le)
    cap_bound
    linarith [h.step (show (450:ℝ)+1 ≤ 800 by norm_num),level_pos q 450,
      h.level_mono (show (110:ℝ) ≤ 450 by norm_num)]
  rw [bool_row,add_sub_right_comm,← sub_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply le_trans (add_le_add he hf)
  cap_bound
  rw [max_self]
  linarith [h.step (show (100:ℝ)+1 ≤ 110 by norm_num),h.tall (show (1:ℝ) ≤ 100 by norm_num)]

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

def refineOrder (o : γ → ℕ) (i : γ × Bool) := 2*o i.1 + if i.2 then 0 else 1

def refineAxes (γ : Type) :
    ((γ × Bool) × (Unit ⊕ Unit)) ≃ (γ × (Bool ⊕ Bool)) where
  toFun z := (z.1.1, Sum.elim (fun _ => Sum.inl z.1.2) (fun _ => Sum.inr z.1.2) z.2)
  invFun z := Sum.elim (fun j => ((z.1,j), Sum.inl ())) (fun j => ((z.1,j), Sum.inr ())) z.2
  left_inv := by rintro ⟨⟨i,j⟩,_|_⟩ <;> rfl
  right_inv := by rintro ⟨i,_|_⟩ <;> rfl

omit [Fintype γ] in
theorem refine_inj {o : γ → ℕ} (ho : Function.Injective o) :
    Function.Injective (refineOrder o) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  simp only [refineOrder] at h
  have he : o x = o y := by split_ifs at h <;> omega
  have hb : a = b := by cases a <;> cases b <;> simp_all
  exact Prod.ext (ho he) hb

omit [Fintype γ] in
theorem refine_lt {o : γ → ℕ} {i k : γ} (h : o k < o i) (j l : Bool) :
    refineOrder o (k,l) < refineOrder o (i,j) := by
  simp only [refineOrder]
  split_ifs <;> omega

omit [Fintype γ] in
theorem earlier_row {o : γ → ℕ} {x : γ × (Bool ⊕ Bool) → ℝ} {i : γ} {j : Bool} {w : ℝ}
    (hp : ∀ k, refineOrder o k < refineOrder o (i,j) →
      ‖rowAt (refineAxes γ) x k‖ ≤ exp w)
    (k : γ) (h : o k < o i) : ‖Layers.part x k‖ ≤ exp w := by
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  rintro (l|l)
  · exact (norm_le_pi_norm (rowAt (refineAxes γ) x (k,l)) (Sum.inl ())).trans
      (hp _ (refine_lt h j l))
  exact (norm_le_pi_norm (rowAt (refineAxes γ) x (k,l)) (Sum.inr ())).trans
    (hp _ (refine_lt h j l))

def swapTarget (u : ℝ) (x : Coord (Unit ⊕ Unit)) : Coord (Unit ⊕ Unit) :=
  Sum.elim (fun j => u * x (.inl j)) (fun j => u⁻¹ * x (.inr j))

theorem swapTarget_eq (u : ℝ) (x : Coord (Unit ⊕ Unit)) :
    axisR.double (swapTarget u x) = (u*(axisR.double x).1,u⁻¹*(axisR.double x).2) := rfl

theorem tiny_sum (h : Large n q C) {x y z : ℝ}
    (h₁ : ‖x-y‖ ≤ exp (-level q 130)) (h₂ : ‖y-z‖ ≤ exp (-level q 100)) :
    ‖x-z‖ ≤ exp (-4*h.widths.k) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
  apply le_trans (add_le_add h₁ h₂)
  change _ ≤ exp (-4*level q 10)
  cap_bound
  rw [max_eq_right (by linarith [h.level_mono (show (100:ℝ) ≤ 130 by norm_num)])]
  linarith [h.step (show (10:ℝ)+1 ≤ 100 by norm_num),h.tall (show (1:ℝ) ≤ 10 by norm_num)]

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

theorem near_graph {o : γ → ℕ} {G : Motion → Prop} {g : Motion}
    {c d : γ → Motion → ℂ} {B : γ → Motion → Bool ⊕ Bool → Bool ⊕ Bool → ℂ}
    {M : Motion → Module.End ℝ (γ × (Bool ⊕ Bool) → ℝ)}
    (h : Large n q C) (hs : Stair o G B M (exp (-level q 140))) (hg : G g)
    (hb : ∀ i, Band q (c i g)) (hinv : ∀ i, d i g = (c i g)⁻¹)
    (hr : ∀ i, |(c i g).im| ≤ exp (-level q 1000) ∧
      AlmostReal q (c i g) (d i g) (B i g)) :
    GraphChart axisR.grid h.widths (refineOrder o) (refineAxes γ)
      (level q 450) (fun i => (c i.1 g).re) (M g) := by
  have hu (i) := real_band h (hb i) (hr i).1
  refine ⟨fun i => moderate_grid _ h (hu i.1),?_⟩
  rintro x hx ⟨i,j⟩ hp
  let a := Layers.part x i
  let u := (c i g).re
  have hh : ‖Layers.part (M g x) i - matrix (B i g) a‖ ≤ exp (-level q 130) :=
    stair_slice h hs hg i x (earlier_row hp)
  obtain ⟨hi,b,d',h₁,h₂,he⟩ := hr i
  rw [he] at hh
  have hwide (k) : ‖a k‖ ≤ exp (3*level q 450) :=
    (norm_le_pi_norm a k).trans ((Layers.part_norm x i).trans hx)
  have hpast (hj : j = false) :
      ‖rowAt (refineAxes γ) x (i,true)‖ ≤ exp (level q 30) := by
    apply hp
    rw [hj]
    simp [refineOrder]
  have hd : ‖d i g - (↑(u⁻¹) : ℂ)‖ ≤ exp (-level q 790) := by
    rw [hinv]
    exact inverse_distance h (hb i) hi
  have hc : ‖c i g - (u:ℂ)‖ ≤ exp (-level q 790) := by
    rw [show u = _ from rfl,real_distance]
    exact hi.trans (exp_le_exp.mpr (by linarith [h.level_mono (show (790:ℝ) ≤ 1000 by norm_num)]))
  apply axisR.grid_approx (D:=h.widths) (y':=swapTarget u (rowAt (refineAxes γ) x (i,j))) (hu i).1
  · exact axisR.grid_exact (moderate_ne (hu i)) (swapTarget_eq _ _)
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  rintro (⟨⟩|⟨⟩)
  · have ha := (norm_le_pi_norm _ (Sum.inl j)).trans hh
    rw [Pi.sub_apply,show matrix (blocks b d') a (.inl j) =
        matrix b (a ∘ Sum.inl) j from congrFun (blocks_first b d' a) j] at ha
    exact tiny_sum h ha (near_component h h₁ hc j (a ∘ Sum.inl)
      (fun k => hwide _) (fun hj =>
        (norm_le_pi_norm (rowAt (refineAxes γ) x (i,true)) (.inl ())).trans (hpast hj)))
  have ha := (norm_le_pi_norm _ (Sum.inr j)).trans hh
  rw [Pi.sub_apply,show matrix (blocks b d') a (.inr j) =
      matrix d' (a ∘ Sum.inr) j from congrFun (blocks_second b d' a) j] at ha
  exact tiny_sum h ha (near_component h h₂ hd j (a ∘ Sum.inr)
    (fun k => hwide _) (fun hj =>
      (norm_le_pi_norm (rowAt (refineAxes γ) x (i,true)) (.inr ())).trans (hpast hj)))

end Charts

end Erdos89.Scale

end
