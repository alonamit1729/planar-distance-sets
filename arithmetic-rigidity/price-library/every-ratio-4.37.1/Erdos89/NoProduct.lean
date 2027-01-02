module

public import Erdos89.ChannelEstimate

@[expose] public section

/-!
# Polynomials on integer translates

In the rigidity argument the conditional direction weights give
fourth-difference identities. We need only an integer-translate
consequence, so there is no need to differentiate measurable functions.
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil


theorem leading_nonneg {P : ℝ[X]} (hd : 0 < P.natDegree)
    (h : ∀ n : ℕ, 0 ≤ P.eval (n:ℝ)) : 0 ≤ P.leadingCoeff := by
  by_contra! hn
  have ht := (-P).tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (by simpa))
    (by rw [leadingCoeff_neg]; exact neg_nonneg.mpr hn.le)
  obtain ⟨n,hn⟩ := ((ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp_apply,eval_neg] at hn
  linarith [h n]

theorem degree_comparison {P Q : ℝ[X]} (h : ∀ n : ℕ, 0 ≤ P.eval (n:ℝ))
    (he : ∀ n : ℕ, P.eval (n:ℝ) ≤ Q.eval (n:ℝ)) : P.natDegree ≤ Q.natDegree := by
  by_contra! hd
  have hp := lt_of_le_of_lt (Nat.zero_le _) hd
  have h₁ := leading_nonneg hp h
  have h₂ := leading_nonneg (P:= -(P-Q)) (by
      rw [natDegree_neg,natDegree_sub_eq_left_of_natDegree_lt hd]
      exact hp) (by intro n; simpa using he n)
  rw [leadingCoeff_neg,leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)] at h₂
  have h₀ := leadingCoeff_eq_zero.mp (le_antisymm (neg_nonneg.mp h₂) h₁)
  simp [h₀] at hp

theorem even_start {P : ℝ[X]} (h : ∀ n : ℤ, 0 < P.eval (n:ℝ))
    (h₀ : ∃ n : ℤ, P.eval (n:ℝ) ≠ P.eval 0) : 2 ≤ P.natDegree := by
  by_contra! hd
  have ht := eq_X_add_C_of_natDegree_le_one (p:=P) (by omega)
  have hv (n : ℤ) : 0 < P.coeff 1 * n + P.coeff 0 := by
    simpa using (show 0 < eval (n:ℝ) (C (P.coeff 1) * X + C (P.coeff 0)) from
      ht ▸ h n)
  have hz : P.coeff 1 = 0 := by
    rcases lt_trichotomy 0 (P.coeff 1) with ha|ha|ha
    · obtain ⟨n,hn⟩ := exists_int_gt (P.coeff 0 / P.coeff 1)
      have hu := (div_lt_iff₀ ha).mp hn
      have hw := hv (-n)
      push_cast at hw
      nlinarith
    · exact ha.symm
    obtain ⟨n,hn⟩ := exists_int_gt (P.coeff 0 / (-P.coeff 1))
    have hu := (div_lt_iff₀ (by linarith : 0 < - P.coeff 1)).mp hn
    nlinarith [hv n]
  obtain ⟨n,hn⟩ := h₀
  apply hn
  conv_lhs => rw [ht]
  conv_rhs => rw [ht]
  simp [hz]

theorem incompatible_degrees {P Q S : ℝ[X]}
    (hp : ∀ n : ℤ, 0 < P.eval (n:ℝ)) (hq : ∀ n : ℤ, 0 < Q.eval (n:ℝ))
    (hp' : ∃ n : ℤ, P.eval (n:ℝ) ≠ P.eval 0)
    (hq' : ∃ n : ℤ, Q.eval (n:ℝ) ≠ Q.eval 0)
    (hs : S.natDegree ≤ 3) (he : ∀ n : ℤ, P.eval (n:ℝ)*Q.eval (n:ℝ) ≤ S.eval (n:ℝ)) :
    False := by
  have hm := degree_comparison (P:=P*Q) (Q:=S)
    (by intro n; simpa using (mul_pos (hp n) (hq n)).le)
    (by intro n; simpa using he n)
  rw [natDegree_mul (by intro e; simpa [e] using hp 0) (by intro e; simpa [e] using hq 0)] at hm
  have hl := even_start hp hp'
  have hr := even_start hq hq'
  omega

def d4 (f : ℤ → ℝ) (i : ℤ) :=
  f (i+4) - 4*f (i+3) + 6*f (i+2) - 4*f (i+1) + f i

theorem four_zero {f : ℤ → ℝ} (h : ∀ i, d4 f i = 0)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) (h₂ : f 2 = 0) (h₃ : f 3 = 0) : ∀ i, f i = 0 := by
  have ht (i : ℤ) : f i = 0 ∧ f (i+1) = 0 ∧ f (i+2) = 0 ∧ f (i+3) = 0 := by
    induction i using Int.induction_on with
    | zero => exact ⟨h₀,h₁,h₂,h₃⟩
    | succ i ih =>
      simp only [add_assoc]
      exact ⟨ih.2.1,ih.2.2.1,ih.2.2.2,by
        have he := h i
        unfold d4 at he
        change f ((i:ℤ)+4) = _
        linarith⟩
    | pred i ih =>
      have he := h (-(i:ℤ)-1)
      unfold d4 at he
      simp only [sub_add_cancel,sub_add_eq_add_sub,show ∀ a : ℤ, a+2-1 = a+1 from by omega,
        show ∀ a : ℤ, a+3-1 = a+2 from by omega,show ∀ a : ℤ, a+4-1 = a+3 from by omega] at he ⊢
      exact ⟨by linarith,ih.1,ih.2.1,ih.2.2.1⟩
  exact fun i => (ht i).1

end Erdos89.Pencil

end

/-!
# Interpolation and the algebra of ridge functions
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil


theorem cubic_interp (f : ℤ → ℝ) (h : ∀ i, d4 f i = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ i : ℤ, p.eval (i:ℝ) = f i := by
  let a := (f 3 - 3*f 2 + 3*f 1 - f 0)/6
  let b := (f 2 - 2*f 1 + f 0)/2
  let p : ℝ[X] := C (f 0) + X * (C (f 1-f 0) + (X - 1) * (C b + (X-C 2)*C a))
  have he (t : ℝ) :
      p.eval t = f 0 + t * (f 1-f 0 + (t-1) * (b + (t-2)*a)) := by
    simp only [p,eval_add,eval_mul,eval_C,eval_X,eval_sub,eval_one]
  refine ⟨p,by unfold p; compute_degree!,?_⟩
  let g := fun n : ℤ => p.eval (n:ℝ) - f n
  have hh (i : ℤ) : d4 g i = 0 := by
    have hi := h i
    simp only [d4,g,he] at hi ⊢
    push_cast
    linarith only [hi]
  have hz : ∀ i, g i = 0 := by
    apply four_zero hh <;> simp [g,he,a,b] <;> ring
  exact fun i => sub_eq_zero.mp (hz i)

variable {E : Type*} [AddCommGroup E] {f g : E → ℝ} {a b : E}

def diff (a : E) (f : E → ℝ) (z : E) := f (z+a)-f z

theorem diff_comm (a b : E) (f : E → ℝ) : diff a (diff b f) = diff b (diff a f) := by
  ext z
  simp only [diff,add_right_comm z a b]
  ring

def run : List E → (E → ℝ) → E → ℝ
  | [],f => f
  | a::l,f => diff a (run l f)

theorem run_diff (l : List E) (a : E) (f : E → ℝ) : run l (diff a f) = diff a (run l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [run,ih,run,diff_comm]

theorem run_add (l : List E) (f g : E → ℝ) :
    run l (fun z => f z + g z) = fun z => run l f z + run l g z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run,ih]
    ext z
    simp only [run,diff]
    ring

theorem run_smul (l : List E) (s : ℝ) (f : E → ℝ) :
    run l (fun z => s*f z) = fun z => s*run l f z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run,ih]
    ext z
    simp only [run,diff,mul_sub]

theorem run_zero (l : List E) : run l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [run,ih,diff,funext_iff]

theorem run_const (l : List E) (ha : a ∈ l) (h : ∀ z, f (z+a) = f z) :
    run l f = fun _ => 0 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|hx
    · rw [run,← run_diff,show diff a f = _ from
        (funext fun z => sub_eq_zero.mpr (h z) : diff a f = fun _ => 0),run_zero]
    rw [run,ih hx]
    ext z
    simp [diff]

theorem run_project {D : Type*} [AddCommGroup D] (n : E →+ D) (g : D → ℝ)
    (l : List E) (z : E) : run l (g ∘ n) z = run (l.map n) g (n z) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,run,diff,ih,map_add]

theorem run_four (a : E) (f : E → ℝ) (z : E) (i : ℤ) :
    run [a,a,a,a] f (z + i • a) = d4 (fun j => f (z + j • a)) i := by
  have e₂ : (2:ℤ) • a = a+a := by module
  have e₃ : (3:ℤ) • a = a+a+a := by module
  have e₄ : (4:ℤ) • a = a+a+a+a := by module
  simp only [d4,run,diff,add_smul,one_smul,e₂,e₃,e₄,add_assoc]
  ring

end Erdos89.Pencil

end

/-!
# An affine chart for the real and complex projective pencils
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]


abbrev Row (K : Type) := K × K
abbrev Mat (K : Type) := Row K × Row K

/-- Graph normal in an affine chart. The variable along the graph is
the first row, so the shearing change of coordinates has determinant one. -/
def normal (t : K) : Mat K →+ Row K where
  toFun z := z.2 - t • z.1
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]; abel

@[simp] theorem normal_apply (t : K) (z : Mat K) : normal t z = z.2 - t • z.1 := rfl

def tangent (t : K) (x : Row K) : Mat K := (x,t • x)

@[simp] theorem normal_tangent (t u : K) (x : Row K) :
    normal t (tangent u x) = (u-t) • x := by
  simp [tangent,sub_smul]

theorem cross_step {t u : K} (h : u ≠ t) (v : Mat K) :
    ∃ a, normal u a = 0 ∧ normal t a = normal t v := by
  refine ⟨tangent u ((u-t)⁻¹ • normal t v),by simp [tangent],?_⟩
  rw [normal_tangent,smul_inv_smul₀ (sub_ne_zero.mpr h)]

structure Form (K : Type) where
  a : ℝ
  b : K
  c : ℝ

namespace Form
open RCLike

def q (f : Form K) (t : K) : ℝ :=
  f.a + 2 * (re f.b * re t + im f.b * im t) + f.c * ‖t‖^2

def det (f : Form K) := f.a*f.c - ‖f.b‖^2

def scale (f : Form K) (x : ℝ) : Form K := ⟨x*f.a,x • f.b,x*f.c⟩

theorem q_scale (f : Form K) (x : ℝ) (t : K) : (f.scale x).q t = x*f.q t := by
  simp only [scale,q,smul_re,smul_im]
  ring

theorem det_scale (f : Form K) (x : ℝ) : (f.scale x).det = x^2 * f.det := by
  simp only [det,scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem extrapolate (f : Form K) (t : K) : f.q t =
    3 * f.q (t+1) + (-3) * f.q (t+2) + f.q (t+3) := by
  norm_num [q,norm_sq_eq_def]
  ring

theorem curvature (f : Form K) (t : K) :
    (f.q (t+1)+f.q (t+(-1))-2*f.q t)/2 = f.c := by
  norm_num [q,norm_sq_eq_def]
  ring

theorem along_re (f : Form K) (t : K) :
    (f.q (t+1)-f.q (t+(-1)))/4 = re f.b + f.c * re t := by
  norm_num [q,norm_sq_eq_def]
  ring

theorem along_im (f : Form K) (t : K) :
    (f.q (t+I)-f.q (t+(-I)))/4 = im f.b + f.c * im t := by
  simp only [q,norm_sq_eq_def,map_add,map_neg,I_re]
  linear_combination I_im f.b + f.c * (I_im t)

theorem expansion (f : Form K) (t : K) : f.det =
    f.q t * f.c - (re f.b + f.c * re t)^2 - (im f.b + f.c * im t)^2 := by
  simp only [q,det,norm_sq_eq_def]
  ring

theorem det_le (f : Form K) (t : K) : f.det ≤ f.q t * f.c := by
  rw [expansion f t]
  nlinarith only [sq_nonneg (re f.b + f.c * re t),sq_nonneg (im f.b + f.c * im t)]

end Form

end Erdos89.Pencil

end

/-!
# Fourth differences of a measurable family of Hermitian forms
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]


scoped instance rowHaar : (volume : Measure (Row K)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure K) (volume : Measure K)

scoped instance matHaar : (volume : Measure (Mat K)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Row K)) (volume : Measure (Row K))

section Translate

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] {f g : E → ℝ} {a : E}

theorem ae_move {p : E → Prop} (h : ∀ᵐ z ∂μ, p z) (a : E) :
    ∀ᵐ z ∂μ, p (z+a) := (measurePreserving_add_right μ a).quasiMeasurePreserving.ae h

theorem ae_steps {p : E → Prop} (h : ∀ᵐ z ∂μ, p z) (a : E) :
    ∀ᵐ z ∂μ, ∀ i : ℤ, p (z+i • a) := ae_all_iff.mpr (fun _ => ae_move h _)

theorem run_ae (l : List E) (h : f =ᵐ[μ] g) : run l f =ᵐ[μ] run l g := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    filter_upwards [ih,ae_move (p:=fun z => run l f z = run l g z) ih a] with z hz hz'
    exact congrArg₂ (· - ·) hz' hz

end Translate

def RidgeAt (F : Mat K → Form K) (t : K) :=
  ∃ g : Row K → ℝ, (fun z => (F z).q t) =ᵐ[volume] g ∘ normal t

def CubicAt (f : Mat K → ℝ) (a : Mat K) (z : Mat K) :=
  ∃ P : ℝ[X], P.natDegree ≤ 3 ∧ ∀ i : ℤ, P.eval (i:ℝ) = f (z+i • a)

variable {F : Mat K → Form K} {t : K}

theorem RidgeAt.zero (h : RidgeAt F t) (l : List (Mat K))
    {a} (ha : a ∈ l) (ht : normal t a = 0) :
    run l (fun z => (F z).q t) =ᵐ[volume] fun _ => 0 := by
  obtain ⟨g,hg⟩ := h
  apply (run_ae l hg).trans
  rw [run_const l ha (f:=g ∘ normal t) (by
    intro z
    simp only [Function.comp_apply,map_add,ht,add_zero])]

theorem RidgeAt.same (h : RidgeAt F t) {a : Mat K} (ha : normal t a = 0) :
    ∀ᵐ z ∂volume, ∀ i : ℤ, (F (z+i • a)).q t = (F z).q t := by
  obtain ⟨g,hg⟩ := h
  filter_upwards [hg,ae_steps (p:=fun z => (F z).q t = g (normal t z)) hg a]
    with z hz hz' i
  rw [hz' i,map_add,map_zsmul,ha,smul_zero,add_zero]
  exact hz.symm

theorem RidgeAt.run_vanish (h : RidgeAt F t) (h₁ : RidgeAt F (t+1))
    (h₂ : RidgeAt F (t+2)) (h₃ : RidgeAt F (t+3)) (v : Mat K) :
    run [v,v,v,v] (fun z => (F z).q t) =ᵐ[volume] fun _ => 0 := by
  obtain ⟨a,ha,ha'⟩ := cross_step (t:=t) (u:=t+1) (by simp) v
  obtain ⟨b,hb,hb'⟩ := cross_step (t:=t) (u:=t+2) (by simp) v
  obtain ⟨c,hc,hc'⟩ := cross_step (t:=t) (u:=t+3) (by simp) v
  let l := [a,b,c,a]
  let f := fun x z => (F z).q x
  have hz : run l (f t) =ᵐ[volume] fun _ => 0 := by
    have e : f t = fun z => 3 * f (t+1) z + (-3) * f (t+2) z + f (t+3) z :=
      funext fun z => (F z).extrapolate t
    rw [e,run_add,run_add,run_smul,run_smul]
    filter_upwards [h₁.zero l (by simp [l]) ha,h₂.zero l (by simp [l]) hb,
      h₃.zero l (by simp [l]) hc] with z h₁ h₂ h₃
    unfold f
    rw [h₁,h₂,h₃]
    ring
  obtain ⟨g,hg⟩ := h
  apply (run_ae [v,v,v,v] hg).trans
  have he : run [v,v,v,v] (g ∘ normal t) = run l (g ∘ normal t) := by
    ext z
    rw [run_project,run_project]
    simp only [l,List.map_cons,List.map_nil,ha',hb',hc']
  rw [he]
  exact (run_ae l hg.symm).trans hz

theorem RidgeAt.cubic (h : RidgeAt F t) (h₁ : RidgeAt F (t+1))
    (h₂ : RidgeAt F (t+2)) (h₃ : RidgeAt F (t+3)) (v : Mat K) :
    ∀ᵐ z ∂volume, CubicAt (fun z => (F z).q t) v z := by
  let f := fun z => (F z).q t
  filter_upwards [ae_steps (p:=fun z => run [v,v,v,v] f z = 0)
    (h.run_vanish h₁ h₂ h₃ v) v] with z hz
  exact cubic_interp (fun i => f (z+i • v)) (fun i => (run_four v f z i).symm.trans (hz i))

theorem cubic_all (hf : ∀ᵐ t ∂volume, RidgeAt F t) (v : Mat K) :
    ∀ᵐ t ∂volume, ∀ᵐ z ∂volume, CubicAt (fun z => (F z).q t) v z := by
  filter_upwards [hf,ae_move hf 1,ae_move hf 2,ae_move hf 3] with t h₀ h₁ h₂ h₃
  exact h₀.cubic h₁ h₂ h₃ v

end Erdos89.Pencil

end

/-!
# Polynomial determinant along translated lines
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open RCLike

def PolynomialAt (f : Mat K → ℝ) (a z : Mat K) :=
  ∃ p : ℝ[X], ∀ i : ℤ, p.eval (i:ℝ) = f (z+i • a)

variable {F : Mat K → Form K} {t : K} {v z : Mat K}

theorem curvature_cubic
    (h : CubicAt (fun z => (F z).q t) v z)
    (h₁ : CubicAt (fun z => (F z).q (t+1)) v z)
    (h₂ : CubicAt (fun z => (F z).q (t+(-1))) v z) :
    CubicAt (fun z => (F z).c) v z := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := h₁
  obtain ⟨r,hr,er⟩ := h₂
  refine ⟨C (1/2) * (q+r+ C (-2) * p),?_,?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_add_le ..).trans
    exact max_le ((natDegree_add_le ..).trans (max_le hq hr))
      ((natDegree_C_mul_le ..).trans hp)
  intro i
  simp only [eval_mul,eval_C,eval_add,ep,eq,er]
  linarith only [(F (z+i • v)).curvature t]

theorem polynomial_det
    (h : CubicAt (fun z => (F z).q t) v z)
    (h₁ : CubicAt (fun z => (F z).q (t+1)) v z)
    (h₂ : CubicAt (fun z => (F z).q (t+(-1))) v z)
    (h₃ : CubicAt (fun z => (F z).q (t+I)) v z)
    (h₄ : CubicAt (fun z => (F z).q (t+(-I))) v z) :
    PolynomialAt (fun z => (F z).det) v z := by
  obtain ⟨r,-,er⟩ := curvature_cubic h h₁ h₂
  obtain ⟨p,-,ep⟩ := h
  obtain ⟨p₁,-,e₁⟩ := h₁
  obtain ⟨p₂,-,e₂⟩ := h₂
  obtain ⟨p₃,-,e₃⟩ := h₃
  obtain ⟨p₄,-,e₄⟩ := h₄
  refine ⟨p*r - (C (1/4)*(p₁-p₂))^2 - (C (1/4)*(p₃-p₄))^2,?_⟩
  intro i
  simp only [eval_pow,eval_mul,eval_C,eval_sub,ep,er,e₁,e₂,e₃,e₄]
  rw [(F (z+i • v)).expansion t,← Form.along_re,← Form.along_im]
  ring

theorem degree_data (hf : ∀ᵐ t ∂volume, RidgeAt F t) (v : Mat K) :
    ∀ᵐ z ∂volume, CubicAt (fun z => (F z).c) v z ∧
      PolynomialAt (fun z => (F z).det) v z := by
  have h := cubic_all hf v
  obtain ⟨t,ha,hb,hc,hd,he⟩ :=
    (h.and ((ae_move h 1).and ((ae_move h (-1)).and
      ((ae_move h I).and (ae_move h (-I)))))).exists
  filter_upwards [ha,hb,hc,hd,he] with z a b c d e
  exact ⟨curvature_cubic a b c,polynomial_det a b c d e⟩

theorem degree_drop (hf : ∀ᵐ t ∂volume, RidgeAt F t) (h : RidgeAt F t)
    (hv : normal t v = 0) :
    ∀ᵐ z ∂volume, ∃ P : ℝ[X], P.natDegree ≤ 3 ∧
      ∀ i : ℤ, (F (z+i • v)).det ≤ P.eval (i:ℝ) := by
  filter_upwards [degree_data hf v,h.same hv] with z hz he
  obtain ⟨p,hp,e⟩ := hz.1
  refine ⟨C ((F z).q t)*p,(natDegree_C_mul_le ..).trans hp,?_⟩
  intro i
  rw [eval_mul,eval_C,e,← he i]
  exact Form.det_le _ _

end Erdos89.Pencil

end

/-!
# Escape of translates for an integrable density
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant] {f : E → ℝ} {a b : E}

def window (x : E) := (1+‖x‖)⁻¹

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_pos (x : E) : 0 < window x := by unfold window; positivity

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_bound (x : E) : window x ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])

omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
theorem window_meas (a : E) : AEStronglyMeasurable (fun z => window (z-a)) μ := by
  apply Continuous.aestronglyMeasurable
  exact (continuous_const.add (continuous_id.sub continuous_const).norm).inv₀
    (fun z => (window_pos (z-a) |> inv_pos.mp).ne')

omit [μ.IsAddRightInvariant] [NormedSpace ℝ E] in
theorem window_integrable (hf : Integrable f μ) :
    Integrable (fun z => f z * window z) μ := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by simpa using window_meas (μ:=μ) (0:E)))
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (window_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (window_bound _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem window_escape (ha : a ≠ 0) (z : E) :
    Tendsto (fun n : ℕ => window (z-n • a)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ‖z-n • a‖) atTop atTop := by
    apply tendsto_atTop_mono _
      (tendsto_atTop_add_const_right atTop (-‖z‖)
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (norm_pos_iff.mpr ha)))
    intro n
    rw [norm_sub_rev,← sub_eq_add_neg]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
  exact (tendsto_atTop_add_const_left atTop 1 h).inv_tendsto_atTop

theorem shifted_integral (hf : Integrable f μ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => ∫ z, f (z+n • a) * window z ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ∫ z, f z * window (z-n • a) ∂μ) atTop
      (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun _ => hf.aestronglyMeasurable.mul (window_meas _)) hf.norm
    · intro n
      filter_upwards with z
      rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (window_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (window_bound _)
    filter_upwards with z
    simpa using (window_escape ha z).const_mul (f z)
  rw [integral_zero] at h
  apply h.congr
  intro n
  rw [← integral_add_right_eq_self (μ:=μ) (fun z => f z * window (z-n • a)) (n • a)]
  simp

theorem no_two_periods [NeZero μ] (hf : Integrable f μ) (hp : ∀ᵐ z ∂μ, 0 < f z)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ᵐ z ∂μ, (∀ i : ℤ, f (z+i • a) = f z) ∨ (∀ i : ℤ, f (z+i • b) = f z)) :
    False := by
  have hw := window_integrable hf
  have hv := (shifted_integral hf ha).add (shifted_integral hf hb)
  have ht : (∫ z, f z*window z ∂μ) ≤ 0+0 := by
    apply ge_of_tendsto hv
    filter_upwards with n
    have h₁ := window_integrable (hf.comp_add_right (n • a))
    have h₂ := window_integrable (hf.comp_add_right (n • b))
    rw [← integral_add h₁ h₂]
    apply integral_mono_ae hw (h₁.add h₂)
    filter_upwards [h,ae_move hp (n • a),ae_move hp (n • b)] with z hz h₁ h₂
    rw [Pi.add_apply,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (window_pos z).le
    rcases hz with h|h
    · simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_right h₂.le)
    simpa only [natCast_zsmul] using (h n).symm.le.trans (le_add_of_nonneg_left h₁.le)
  have hn : 0 ≤ᵐ[μ] fun z => f z * window z :=
    hp.mono fun z hz => (mul_pos hz (window_pos _)).le
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hw).mp
    (le_antisymm (by simpa using ht) (integral_nonneg_of_ae hn))
  obtain ⟨z,hz,he⟩ := (hp.and he).exists
  exact (mul_pos hz (window_pos _)).ne' he

end Erdos89.Pencil

end

/-!
# Obstruction to independent endpoints

The determinant is a polynomial along integer translates almost
everywhere. Along a graph direction it is bounded by a cubic. If two
independent projections split that direction, their two positive factors
must be constant in at least one of the directions, in conflict with
integrability. This avoids a classification of the polynomial matrix.
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]


variable {F : Mat K → Form K} {t : K} {u v : Mat K} {f : Mat K → ℝ}

theorem period_alternative (hf : ∀ᵐ t ∂volume, RidgeAt F t)
    (hp : ∀ᵐ z ∂volume, 0 < (F z).det)
    (h : RidgeAt F t) (hv : normal t (u+v) = 0)
    (hm : ∀ i : ℤ, ∀ᵐ z ∂volume,
      (F (z+i • u)).det * (F (z+i • v)).det =
        (F z).det * (F (z+i • (u+v))).det) :
    ∀ᵐ z ∂volume, (∀ i : ℤ, (F (z+i • u)).det = (F z).det) ∨
      (∀ i : ℤ, (F (z+i • v)).det = (F z).det) := by
  filter_upwards [ae_all_iff.mpr hm,hp,ae_steps hp u,ae_steps hp v,
    degree_data hf u,degree_data hf v,degree_drop hf h hv] with z he hz hu hv' h₁ h₂ h₃
  obtain ⟨P,hP⟩ := h₁.2
  obtain ⟨Q,hQ⟩ := h₂.2
  obtain ⟨S,hs,hS⟩ := h₃
  by_contra! e
  obtain ⟨⟨i,hi⟩,j,hj⟩ := e
  apply incompatible_degrees (P:=P) (Q:=Q) (S:=C (F z).det*S)
  · intro n
    rw [hP]
    exact hu n
  · intro n
    rw [hQ]
    exact hv' n
  · refine ⟨i,?_⟩
    rw [hP,← Int.cast_zero (R:=ℝ),hP,zero_smul,add_zero]
    exact hi
  · refine ⟨j,?_⟩
    rw [hQ,← Int.cast_zero (R:=ℝ),hQ,zero_smul,add_zero]
    exact hj
  · exact (natDegree_C_mul_le ..).trans hs
  intro n
  rw [eval_mul,eval_C,hP,hQ,he]
  exact mul_le_mul_of_nonneg_left (hS n) hz.le

theorem obstruction (hf : ∀ᵐ t ∂volume, RidgeAt F t)
    (hp : ∀ᵐ z ∂volume, 0 < (F z).det) (hf' : Integrable f volume)
    (hp' : ∀ᵐ z ∂volume, 0 < f z) {G : ℝ → ℝ} (hg : ∀ᵐ z ∂volume, f z = G (F z).det)
    (h : RidgeAt F t) (hu : u ≠ 0) (hv : v ≠ 0) (ht : normal t (u+v) = 0)
    (hm : ∀ i : ℤ, ∀ᵐ z ∂volume,
      (F (z+i • u)).det * (F (z+i • v)).det =
        (F z).det * (F (z+i • (u+v))).det) : False := by
  apply no_two_periods hf' hp' hu hv
  filter_upwards [period_alternative hf hp h ht hm,hg,ae_steps hg u,ae_steps hg v]
    with z hz he hu hv
  rcases hz with h|h
  · exact Or.inl fun i => by rw [hu i,h i,he]
  exact Or.inr fun i => by rw [hv i,h i,he]

theorem tangent_span (A : Mat K →+ Mat K) {s t : K} (he : s ≠ t)
    (hs : ∀ x, A (tangent s x) = 0)
    (ht : ∀ x, A (tangent t x) = 0) : A = 0 := by
  ext1 z
  let x := (s-t)⁻¹ • normal t z
  have hh : normal t (tangent s x) = normal t z := by
    rw [normal_tangent,show x = _ from rfl,smul_inv_smul₀ (sub_ne_zero.mpr he)]
  have eq : z = tangent s x + tangent t (z.1-x) := by
    change s • x - t • x = z.2 - t • z.1 at hh
    apply Prod.ext
    · simp [tangent]
    simp only [tangent,Prod.snd_add,smul_sub]
    linear_combination (norm:=abel) -hh
  rw [eq,map_add,hs,ht,add_zero]
  rfl

theorem many_tangent {A : Mat K →+ Mat K} (ha : A ≠ 0) :
    ∀ᵐ t ∂volume, ∃ x, A (tangent t x) ≠ 0 := by
  by_cases h : ∃ s, ∀ x, A (tangent s x) = 0
  · obtain ⟨s,hs⟩ := h
    have hu : ∀ᵐ t ∂volume, t ≠ s := by simp [ae_iff]
    filter_upwards [hu] with t ht
    by_contra! he
    exact ha (tangent_span _ ht he hs)
  push Not at h
  exact Eventually.of_forall h

theorem split_tangent {A B : Mat K →+ Mat K} (ha : A ≠ 0) (hb : B ≠ 0) :
    ∀ᵐ t ∂volume, ∃ z, normal t z = 0 ∧ A z ≠ 0 ∧ B z ≠ 0 := by
  filter_upwards [many_tangent ha,many_tangent hb] with t hx hy
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have h (x) : normal t (tangent t x) = 0 := by rw [normal_tangent,sub_self,zero_smul]
  by_cases he : B (tangent t x) = 0
  · by_cases he' : A (tangent t y) = 0
    · refine ⟨tangent t x+tangent t y,?_,?_,?_⟩ <;> simp only [map_add,h,he,he',add_zero,zero_add]
      · exact hx
      exact hy
    exact ⟨_,h y,he',hy⟩
  exact ⟨_,h x,hx,he⟩

end Erdos89.Pencil

end

/-!
# A determinant density with the pencil property cannot factor
-/

noncomputable section
open Finset Real MeasureTheory Filter Polynomial
open scoped Classical Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Nontrivial U] [Nontrivial W]
    {F : Mat K → Form K} {t : K} {u v : Mat K} {f : Mat K → ℝ}

theorem tangent_components (A : Mat K ≃+ U × W) :
    ∀ᵐ t ∂volume, ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ normal t (u+v) = 0 ∧
      (A u).2 = 0 ∧ (A v).1 = 0 := by
  let X : Mat K →+ Mat K := A.symm.toAddMonoidHom.comp
    (((AddMonoidHom.fst U W).prod (0 : U × W →+ W)).comp A.toAddMonoidHom)
  let Y : Mat K →+ Mat K := A.symm.toAddMonoidHom.comp
    (((0 : U × W →+ U).prod (AddMonoidHom.snd U W)).comp A.toAddMonoidHom)
  have hx (z) : A (X z) = ((A z).1,0) := A.apply_symm_apply _
  have hy (z) : A (Y z) = (0,(A z).2) := A.apply_symm_apply _
  have h₁ : X ≠ 0 := by
    obtain ⟨x,hx'⟩ := exists_ne (0:U)
    intro he
    have h := hx (A.symm (x,0))
    apply hx'
    simpa [he] using congrArg Prod.fst h.symm
  have h₂ : Y ≠ 0 := by
    obtain ⟨y,hy'⟩ := exists_ne (0:W)
    intro he
    have h := hy (A.symm (0,y))
    apply hy'
    simpa [he] using congrArg Prod.snd h.symm
  filter_upwards [split_tangent h₁ h₂] with t ht
  obtain ⟨z,hz,hx',hy'⟩ := ht
  have he : X z + Y z = z := A.injective (by simp [hx,hy])
  exact ⟨_,_,hx',hy',he.symm ▸ hz,congrArg Prod.snd (hx z),congrArg Prod.fst (hy z)⟩

omit [Nontrivial U] [Nontrivial W] in
theorem product_shift (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (h : ∀ᵐ z ∂volume, f z = l (A z).1 * r (A z).2)
    (hu : (A u).2 = 0) (hv : (A v).1 = 0) (i : ℤ) :
    ∀ᵐ z ∂volume, f (z+i • u) * f (z+i • v) = f z * f (z+i • (u+v)) := by
  filter_upwards [h,ae_move h (i • u),ae_move h (i • v),ae_move h (i • (u+v))]
    with z hz hx hy hw
  rw [hz,hx,hy,hw]
  simp only [map_add,map_zsmul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,hu,hv,
    smul_zero,zero_add,add_zero]
  ring

theorem density_shift {n : ℕ} {c : ℝ} (hn : n ≠ 0) (hc : 0 < c)
    (hd : ∀ᵐ z ∂volume, 0 < (F z).det)
    (he : ∀ᵐ z ∂volume, f z = c / (F z).det^n)
    (h : ∀ᵐ z ∂volume, f (z+u) * f (z+v) = f z * f (z+(u+v))) :
    ∀ᵐ z ∂volume, (F (z+u)).det * (F (z+v)).det = (F z).det * (F (z+(u+v))).det := by
  filter_upwards [hd,ae_move hd u,ae_move hd v,ae_move hd (u+v),
    he,ae_move he u,ae_move he v,ae_move he (u+v),h]
    with z hz hu hv hw ez eu ev ew h
  rw [ez,eu,ev,ew,div_mul_div_comm,div_mul_div_comm] at h
  apply (pow_left_inj₀ (mul_pos hu hv).le (mul_pos hz hw).le hn).mp
  rw [mul_pow,mul_pow]
  exact (mul_left_cancel₀ (mul_pos hc hc).ne'
    ((div_eq_div_iff (by positivity) (by positivity)).mp h)).symm

/-- The obstruction needed at the end of the compactness argument.
The scalar power may be any positive integer. The directions need
only the almost-everywhere ridge property from the graph identity. -/
theorem no_product {n : ℕ} {c : ℝ} (hn : n ≠ 0) (hc : 0 < c)
    (hf : ∀ᵐ t ∂volume, RidgeAt F t) (hd : ∀ᵐ z ∂volume, 0 < (F z).det)
    (hi : Integrable f volume) (he : ∀ᵐ z ∂volume, f z = c / (F z).det^n)
    (A : Mat K ≃+ U × W) {l : U → ℝ} {r : W → ℝ}
    (h : ∀ᵐ z ∂volume, f z = l (A z).1 * r (A z).2) : False := by
  obtain ⟨t,ht,u,v,hu,hv,ht',hx,hy⟩ := (hf.and (tangent_components A)).exists
  have hp : ∀ᵐ z ∂volume, 0 < f z := by
    filter_upwards [he,hd] with z hz hd
    rw [hz]
    exact div_pos hc (pow_pos hd _)
  apply obstruction (G:=fun x => c/x^n) hf hd hi hp he ht hu hv ht'
  intro i
  rw [smul_add]
  exact density_shift hn hc hd he (by simpa only [smul_add] using product_shift A h hx hy i)

end Erdos89.Pencil

end
