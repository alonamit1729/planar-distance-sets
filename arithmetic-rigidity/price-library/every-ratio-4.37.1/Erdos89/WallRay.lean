module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.External.GuthKatz

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

/-! A criterion that a pencil of polynomial normals has projective degree ≤ 1.
We use iterated Wronskians so we can work over the coefficient field throughout. -/

abbrev U := Polynomial ℝ

theorem prop_of_wron {a b : U} (ha : a ≠ 0) (h : wronskian a b = 0) :
    ∃ r : ℝ, b = C r * a := by
  have hne : {x : ℝ | a.eval x ≠ 0}.Nonempty := by
    by_contra! hn
    apply ha
    apply Polynomial.funext
    intro x
    simpa using Set.notMem_empty x ∘ (congrArg (fun s : Set ℝ => x ∈ s) hn |>.mp)
  obtain ⟨l,u,hu,hI⟩ := (isOpen_ne_fun a.continuous continuous_const).exists_Ioo_subset hne
  let f := fun x : ℝ => b.eval x / a.eval x
  have hf (x : ℝ) (hx : x ∈ Set.Ioo l u) : HasDerivAt f 0 x := by
    have e := congrArg (Polynomial.eval x) h
    simp only [wronskian, eval_sub, eval_mul, eval_zero] at e
    have hd := (b.hasDerivAt x).div (a.hasDerivAt x) (hI hx)
    rw [show (derivative b).eval x * a.eval x - b.eval x * (derivative a).eval x = 0 by
      linarith, zero_div] at hd
    exact hd
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr hu
  refine ⟨f t, Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hu).mono ?_)⟩
  intro x hx
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) isPreconnected_Ioo
    (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hf y hy).deriv) hx ht
  simp only [Set.mem_ofPred_eq, eval_mul,eval_C]
  exact (div_eq_iff (hI hx)).mp eq

def G (a b : U) : U :=
  a * derivative (wronskian a b) - 2 * derivative a * wronskian a b

def H (a b : U) : U := 2 * a * wronskian a b + X * G a b

def obs (a b : U) : U := wronskian (G a b) (H a b)

theorem frac_of_obs {a b : U} (ha : a ≠ 0) (h : obs a b = 0) :
    ∃ p q r s : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧
        (C p + C q * X) * b = (C r + C s * X) * a := by
  have hsq := pow_ne_zero 2 ha
  have eg : wronskian (a^2) (wronskian a b) = a * G a b := by
    simp only [G, wronskian, sq, derivative_mul]
    ring
  by_cases hg : G a b = 0
  · obtain ⟨s,hs⟩ := prop_of_wron hsq (eg.trans (by rw [hg,mul_zero]))
    have e : wronskian a (b - C s * X * a) = 0 := by
      rw [show wronskian a (b - C s * X * a) = wronskian a b - C s * a^2 by
        simp only [wronskian, map_sub, derivative_mul, derivative_X, derivative_C]
        ring, hs, sub_self]
    obtain ⟨r,hr⟩ := prop_of_wron ha e
    refine ⟨1,0,r,s,Or.inl one_ne_zero,?_⟩
    rw [map_one,map_zero]
    linear_combination hr
  obtain ⟨t,ht⟩ := prop_of_wron hg h
  have eq : wronskian (a^2) (wronskian a ((X - C t)*b)) = 0 := by
    rw [show wronskian (a^2) (wronskian a ((X-C t)*b)) =
        a * (H a b - C t * G a b) by
      simp only [H, G, wronskian, sq, derivative_mul, map_add, map_sub,
        derivative_C, derivative_X, map_zero, derivative_one]
      ring, ht, sub_self, mul_zero]
  obtain ⟨s,hs⟩ := prop_of_wron hsq eq
  have e : wronskian a ((X - C t)*b - C s * X * a) = 0 := by
    rw [show wronskian a ((X - C t)*b - C s * X * a) =
        wronskian a ((X - C t)*b) - C s * a^2 by
      simp only [wronskian, map_sub, derivative_mul, derivative_X, derivative_C]
      ring, hs, sub_self]
  obtain ⟨r,hr⟩ := prop_of_wron ha e
  refine ⟨-t,1,r,s,Or.inr one_ne_zero,?_⟩
  rw [map_neg,map_one]
  linear_combination hr

theorem single_of_obs {a b : U} (hb : b ≠ 0) (h : obs a b = 0)
    {t u : ℝ} (ht : a.eval t ≠ 0) (hu : a.eval u ≠ 0)
    (hbt : b.eval t = 0) (hbu : b.eval u = 0) : t = u := by
  obtain ⟨p,q,r,s,hpq,e⟩ := frac_of_obs (a := a) (by rintro rfl; simp at ht) h
  have root (x : ℝ) (hx : a.eval x ≠ 0) (hy : b.eval x = 0) : r + s*x = 0 := by
    have he := congrArg (eval x) e
    simpa [hy,hx] using he.symm
  by_contra htu
  have hs : s = 0 := (mul_eq_zero.mp (show s*(t-u) = 0 by
    linarith only [root t ht hbt,root u hu hbu])).resolve_right (sub_ne_zero.mpr htu)
  have hr := root t ht hbt
  simp only [hs,zero_mul,add_zero] at hr
  rw [hr,hs,map_zero,zero_mul,add_zero,zero_mul] at e
  have hz := (mul_eq_zero.mp e).resolve_right hb
  have hp := congrArg (eval 0) hz
  have hq := congrArg (eval 1) hz
  simp at hp
  simp [hp] at hq
  exact hpq.elim (· hp) (· hq)

end Erdos89.Wall

end

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

theorem obs_change (a b : U) (r s : ℝ) :
    obs a (C r*b + C s*a) = C r^2 * obs a b := by
  have hw : wronskian a (C r*b + C s*a) = C r * wronskian a b := by
    simp only [wronskian, map_add, derivative_mul, derivative_C]
    ring
  have hg : G a (C r*b + C s*a) = C r * G a b := by
    rw [G,hw,G,derivative_mul,derivative_C]
    ring
  have hh : H a (C r*b + C s*a) = C r * H a b := by
    rw [H,hw,hg,H]
    ring
  unfold obs
  rw [hg,hh]
  simp only [wronskian,derivative_mul,derivative_C]
  ring

def jet (A A₁ A₂ B₁ B₂ B₃ : ℝ) :=
  2*A^2*B₁*B₃ - 6*A*B₁^2*A₂ - 3*(A^2*B₂ - 2*A*B₁*A₁)*B₂

set_option maxHeartbeats 1000000 in
theorem obs_eval {a b : U} {t : ℝ} (hb : b.eval t = 0) :
    (obs a b).eval t = -(a.eval t)^2 *
      jet (a.eval t) ((derivative a).eval t) ((derivative (derivative a)).eval t)
        ((derivative b).eval t) ((derivative (derivative b)).eval t)
        ((derivative (derivative (derivative b))).eval t) := by
  simp only [obs,G,H,wronskian,jet,derivative_mul,map_add,map_sub,derivative_X,
    derivative_ofNat,eval_sub,eval_add,eval_mul,eval_zero,eval_one,eval_ofNat,hb]
  ring

theorem w_degree (a b : U) :
    (wronskian a b).natDegree ≤ a.natDegree + b.natDegree := by
  have ha := natDegree_derivative_le a
  have hb := natDegree_derivative_le b
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by omega)

theorem obs_degree {a b : U} {D : ℕ} (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) :
    (obs a b).natDegree ≤ 8*D + 1 := by
  have hw := w_degree a b
  have hd := natDegree_derivative_le (wronskian a b)
  have he := natDegree_derivative_le a
  have hg : (G a b).natDegree ≤ 4*D := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
        (by simp; omega))
  apply (w_degree ..).trans
  suffices (H a b).natDegree ≤ 4*D+1 by omega
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
      (by simp; omega))
  · exact natDegree_mul_le.trans (by simp; omega)

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

abbrev V := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ

def D (v : V) (f : Poly) : Poly := ∑ i, C (v i) * (pderiv i) f

@[simp] theorem D_add (v : V) (f g : Poly) : D v (f + g) = D v f + D v g := by
  simp [D,mul_add,sum_add_distrib]

@[simp] theorem D_C (v : V) (r : ℝ) : D v (C r) = 0 := by simp [D]

theorem D_mul (v : V) (f g : Poly) : D v (f * g) = D v f * g + f * D v g := by
  simp only [D,pderiv_mul,mul_add,sum_add_distrib,sum_mul,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

@[simp] theorem D_X (v : V) (i) : D v (X i) = C (v i) := by
  simp [D,pderiv_X, Pi.single_apply]

theorem D_comm (v w : V) (f : Poly) : D v (D w f) = D w (D v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [D]
  | add f g hf hg => simp only [D_add,hf,hg]
  | mul_X f i hf =>
    simp only [D_mul,D_add,D_X,D_C,hf]
    ring

theorem add_D (v w : V) (f : Poly) : D (v+w) f = D v f + D w f := by
  simp [D,add_mul,sum_add_distrib]

theorem scale_D (r : ℝ) (v : V) (f : Poly) : D (r • v) f = C r * D v f := by
  simp [D, mul_sum, mul_assoc]

theorem D_cmul (v : V) (r : ℝ) (f : Poly) : D v (C r*f) = C r * D v f := by
  simp [D_mul]

theorem partial_degree (f : Poly) (i : Fin 3) :
    ((pderiv i) f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => unfold totalDegree
  apply Finset.sup_le
  intro s hs
  have he : s + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hs
    exact mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have h := le_totalDegree he
  simp only [Finsupp.sum_fintype _ (fun (_ : Fin 3) (a : ℕ) => a) (by simp),Finsupp.add_apply,sum_add_distrib,
    Finsupp.single_apply] at h ⊢
  simp at h
  change _ ≤ f.totalDegree - 1
  omega

theorem D_degree (f : Poly) (v : V) : (D v f).totalDegree ≤ f.totalDegree := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (partial_degree ..).trans (Nat.sub_le ..)

theorem some_partial {f : Poly} (h : f.totalDegree ≠ 0) :
    ∃ i : Fin 3, pderiv i f ≠ 0 := by
  by_contra! hn
  apply h
  apply totalDegree_eq_zero_iff_eq_C.mpr
  ext s
  rw [coeff_C]
  split_ifs with e
  · rw [e]
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp (Ne.symm e)
  have he : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr fun h => hi (by simp [h]))
  have eq := coeff_pderiv (i := i) f (s - Finsupp.single i 1)
  rw [tsub_add_cancel_of_le he,hn,AddMonoidAlgebra.coeff_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (by positivity)

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

structure Ray where
  b : V
  v : V
  zero : b 0 = 0
  one : v 0 = 1

namespace Ray

variable (l : Ray)

def atT (t : ℝ) : V := fun i => l.b i + t*l.v i

@[simp] theorem height (t : ℝ) : l.atT t 0 = t := by
  simp [atT,l.zero,l.one]

def On (x : V) := l.atT (x 0) = x

theorem atT_add (t s : ℝ) : l.atT (t+s) = l.atT t + s • l.v := by
  ext i
  simp only [atT,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem eq_of_v {l m : Ray} {x : V} (hl : l.On x) (hm : m.On x) (h : l.v = m.v) :
    l = m := by
  have e : l.b = m.b := by
    funext i
    have a := congrFun (hl.trans hm.symm) i
    dsimp only [atT] at a
    rw [h] at a
    exact add_right_cancel a
  cases l; cases m; congr

def line : Poly →+* U :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i))

@[simp] theorem line_C (a : ℝ) : l.line (C a) = Polynomial.C a := by
  simp [line]

@[simp] theorem line_X (i) : l.line (X i) =
    Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i) := by simp [line]

theorem ev (f : Poly) (t : ℝ) :
    (l.line f).eval t = eval (l.atT t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [hf,atT]; exact Or.inl (mul_comm ..)

theorem deriv (f : Poly) : Polynomial.derivative (l.line f) = l.line (D l.v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.derivative_mul,D_mul,map_add,map_mul,map_mul,D_X,hf]
    simp [Polynomial.derivative_mul]

theorem deg (f : Poly) : (l.line f).natDegree ≤ f.totalDegree := by
  have hd (i : Fin 3) :
      (Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i)).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  unfold line
  rw [eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans _ (le_totalDegree hs)
  apply sum_le_sum
  intro i _
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (hd i))

def normal (f : Poly) (w : V) : U := l.line (D w f)

theorem normal_combo (f : Poly) (x y z : V) (r s t : ℝ) :
    l.normal f (r • x + s • y + t • z) =
      Polynomial.C r * l.normal f x + Polynomial.C s * l.normal f y +
      Polynomial.C t * l.normal f z := by
  simp only [normal,add_D,scale_D,map_add,map_mul,line_C]

theorem normal_degree (f : Poly) (w : V) :
    (l.normal f w).natDegree ≤ f.totalDegree :=
  (l.deg _).trans (D_degree ..)

end Ray

end Erdos89.Wall

end
