module

public import Erdos89.WallRay

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

/-- Cubic contact in the second tangent direction, after clearing denominators. -/
def quad {R : Type} [CommRing R] (a b q r s : R) : R :=
  a^2*q - 2*a*b*r + b^2*s

def cube {R : Type} [CommRing R] (a b i j k l : R) : R :=
  a^3*i - 3*a^2*b*j + 3*a*b^2*k - b^3*l

def test {R : Type} [CommRing R] (c q t u r : R) : R :=
  4*c^2*t - 6*c*q*u + 3*q^2*r

def flec (a b q r s i j k l : U) : U :=
  test (wronskian a b) (quad a b q r s) (cube a b i j k l)
    (quad a b (derivative q) (derivative r) (derivative s))
    (a * derivative (derivative b) - b * derivative (derivative a))

variable {a b q r s i j k l : U} {t : ℝ}

theorem test_deriv {c p v y z : U} (hp : p.eval t = 0) (hv : v.eval t = 0) :
    (derivative (test c p v y z)).eval t =
    4 * (c.eval t)^2 * (derivative v).eval t -
    6 * c.eval t * (derivative p).eval t * y.eval t := by
  simp only [test,sq,map_sub,map_add,derivative_mul,derivative_ofNat,
    eval_mul,eval_sub,eval_add,eval_zero,eval_ofNat,hp,hv]
  ring

theorem flec_deriv (hb : b.eval t = 0) (hq : q.eval t = 0) (hi : i.eval t = 0) :
    (derivative (flec a b q r s i j k l)).eval t =
    2*(a.eval t)^3*(derivative b).eval t *
      jet (a.eval t) (r.eval t) (j.eval t) ((derivative b).eval t)
        ((derivative q).eval t) ((derivative i).eval t) := by
  unfold flec
  rw [test_deriv (by simp [quad,hb,hq]) (by simp [cube,hb,hi])]
  simp only [wronskian,quad,cube,jet,show ∀ p : U, p^3 = p*p*p from fun p => by ring,
    sq,map_sub,map_add,derivative_mul,derivative_ofNat,eval_mul,eval_add,
    eval_sub,eval_zero,eval_ofNat,hb,hq,hi]
  ring

private theorem ddeg {f : U} {n : ℕ} (h : f.natDegree ≤ n) :
    (derivative f).natDegree ≤ n := (natDegree_derivative_le f).trans ((Nat.sub_le ..).trans h)
private theorem mdeg {f g : U} {m n : ℕ} (h : f.natDegree ≤ m) (i : g.natDegree ≤ n) :
    (f*g).natDegree ≤ m+n := natDegree_mul_le.trans (Nat.add_le_add h i)
private theorem pdeg {f : U} {m : ℕ} (n : ℕ) (h : f.natDegree ≤ m) :
    (f^n).natDegree ≤ n*m := natDegree_pow_le.trans (Nat.mul_le_mul_left n h)
private theorem ndeg (n : ℕ) : (n : U).natDegree ≤ 0 := by simp

theorem flec_degree {d : ℕ} (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hr : r.natDegree ≤ d) (hs : s.natDegree ≤ d)
    (hi : i.natDegree ≤ d) (hj : j.natDegree ≤ d) (hk : k.natDegree ≤ d)
    (hl : l.natDegree ≤ d) : (flec a b q r s i j k l).natDegree ≤ 8*d := by
  have m {u v w : U} (hu : u.natDegree ≤ d) (hv : v.natDegree ≤ d)
      (hw : w.natDegree ≤ d) : (quad a b u v w).natDegree ≤ 3*d := by
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le _ _).trans
      exact max_le ((mdeg (pdeg 2 ha) hu).trans (by omega))
        ((mdeg (mdeg (mdeg (show (2:U).natDegree ≤ 0 by simp) ha) hb) hv).trans (by omega))
    · exact (mdeg (pdeg 2 hb) hw).trans (by omega)
  have m3 : (3:U).natDegree ≤ 0 := by simp
  have h : (cube a b i j k l).natDegree ≤ 4*d := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_add_le_of_degree_le
      · apply (natDegree_sub_le _ _).trans
        exact max_le ((mdeg (pdeg 3 ha) hi).trans (by omega))
          ((mdeg (mdeg (mdeg m3 (pdeg 2 ha)) hb) hj).trans (by omega))
      · exact (mdeg (mdeg (mdeg m3 ha) (pdeg 2 hb)) hk).trans (by omega)
    · exact (mdeg (pdeg 3 hb) hl).trans (by omega)
  have hv : (wronskian a b).natDegree ≤ 2*d := (w_degree ..).trans (by omega)
  have ht : (a*derivative (derivative b) - b*derivative (derivative a)).natDegree ≤ 2*d :=
    (natDegree_sub_le ..).trans (max_le ((mdeg ha (ddeg (ddeg hb))).trans (by omega))
      ((mdeg hb (ddeg (ddeg ha))).trans (by omega)))
  have hm := m hq hr hs
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le _ _).trans
    exact max_le ((mdeg (mdeg (show (4:U).natDegree ≤ 0 by simp) (pdeg 2 hv)) h).trans (by omega))
      ((mdeg (mdeg (mdeg (show (6:U).natDegree ≤ 0 by simp) hv) hm)
        (m (ddeg hq) (ddeg hr) (ddeg hs))).trans (by omega))
  · exact (mdeg (mdeg m3 (pdeg 2 hm)) ht).trans (by omega)

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

def N (f : Poly) (x v : V) := eval x (D v f)
def II (f : Poly) (x v w : V) := eval x (D v (D w f))
def III (f : Poly) (x v w z : V) := eval x (D v (D w (D z f)))

variable (f : Poly) (x v w z : V) (a b : ℝ)

theorem flip₂ : II f x v w = II f x w v := by unfold II; rw [D_comm]
theorem flip₃ : III f x v w z = III f x w v z := by unfold III; rw [D_comm v w]
theorem switch₃ : III f x v w z = III f x v z w := by unfold III; rw [D_comm w z]

theorem N_combo : N f x (a • v + b • w) = a*N f x v + b*N f x w := by
  simp only [N,add_D,scale_D,map_add,map_mul,eval_C]

theorem II_combo : II f x z (a • v + b • w) = a*II f x z v + b*II f x z w := by
  simp only [II,add_D,scale_D,D_add,D_cmul,map_add,map_mul,eval_C]

theorem II_square : II f x (a • v + b • w) (a • v + b • w) =
    a^2*II f x v v + 2*a*b*II f x v w + b^2*II f x w w := by
  rw [II_combo,flip₂,flip₂ f x _ w,II_combo,II_combo,flip₂ f x w v]
  ring

theorem III_combo (u : V) : III f x z u (a • v + b • w) =
    a*III f x z u v + b*III f x z u w := by
  simp only [III,add_D,scale_D,D_add,D_cmul,map_add,map_mul,eval_C]

theorem III_square : III f x z (a • v + b • w) (a • v + b • w) =
    a^2*III f x z v v + 2*a*b*III f x z v w + b^2*III f x z w w := by
  rw [III_combo,switch₃,switch₃ f x z _ w,III_combo,III_combo,switch₃ f x z w v]
  ring

theorem III_cube : III f x (a • v + b • w) (a • v + b • w) (a • v + b • w) =
    a^3*III f x v v v + 3*a^2*b*III f x v v w +
    3*a*b^2*III f x v w w + b^3*III f x w w w := by
  rw [III_square,flip₃,flip₃ f x _ v w,flip₃ f x _ w w,switch₃,switch₃ f x v _ w,
    switch₃ f x w _ w,III_combo,III_combo,III_combo,switch₃ f x v w v,
    switch₃ f x w w v,flip₃ f x w v w]
  ring

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

theorem N_three (f : Poly) (x v w z : V) (a b c : ℝ) :
    N f x (a • v + b • w + c • z) = a*N f x v + b*N f x w + c*N f x z := by
  simp only [N,add_D,scale_D,map_add,map_mul,eval_C]

theorem frame (v w e : V) (hv : v 0 = 1) (hw : w 0 = 1) (hn : v ≠ w)
    (hc : ∀ a b c : ℝ, a • v + b • w + c • e = 0 → c = 0) (z : V) :
    ∃ a b c : ℝ, a • v + b • w + c • e = z := by
  have hi : LinearIndependent ℝ ![v,w,e] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc] at hg
    change g 0 • v + g 1 • w + g 2 • e = 0 at hg
    have he := hc _ _ _ hg
    rw [he,zero_smul,add_zero] at hg
    have hh := congrFun hg 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,hw,mul_one,Pi.zero_apply] at hh
    have hg1 : g 1 = -g 0 := by linarith
    rw [hg1,neg_smul,← sub_eq_add_neg,← smul_sub] at hg
    have hg0 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn)
    fin_cases i <;> simp [he,hg1,hg0]
  have htop := hi.span_eq_top_of_card_eq_finrank (by simp [V])
  simp only [Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union] at htop
  apply Submodule.mem_span_triple.mp
  rw [htop]
  exact Submodule.mem_top

structure Cross (l m : Ray) (f : Poly) (x : V) : Prop where
  left : l.On x
  right : m.On x
  ne : l ≠ m
  vanish : l.line f = 0
  other : m.line f = 0

namespace Cross

variable {l m : Ray} {f : Poly} {x : V} (c : Cross l m f x)
include c

theorem swap : Cross m l f x := ⟨c.right,c.left,c.ne.symm,c.other,c.vanish⟩

theorem zero : N f x l.v = 0 ∧ II f x l.v l.v = 0 ∧ III f x l.v l.v l.v = 0 := by
  unfold N II III
  rw [← c.left]
  simp only [← Ray.ev,← Ray.deriv,c.vanish,map_zero,Polynomial.eval_zero,and_self]

theorem basis {e : V} (he : N f x e ≠ 0) (z : V) :
    ∃ a b d : ℝ, a • l.v + b • m.v + d • e = z := by
  apply frame _ _ _ l.one m.one (fun h => c.ne (Ray.eq_of_v c.left c.right h)) _ z
  intro a b d h
  have hN := N_three f x l.v m.v e a b d
  rw [h,c.zero.1,c.swap.zero.1] at hN
  rw [show N f x 0 = 0 by simp [N,D]] at hN
  simpa [he] using hN.symm

theorem tangent {e : V} (he : N f x e ≠ 0) {z : V} (hz : N f x z = 0) :
    ∃ a b : ℝ, a • l.v + b • m.v = z := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he z
  rw [N_three,c.zero.1,c.swap.zero.1] at hz
  have hd : d = 0 := by simpa [he] using hz
  exact ⟨a,b,by simp [hd]⟩

theorem contact {e : V} (he : N f x e ≠ 0) {z : V} (hz : N f x z = 0) :
    test (II f x l.v z) (II f x z z) (III f x z z z)
      (III f x l.v z z) (III f x l.v l.v z) = 0 := by
  obtain ⟨a,b,rfl⟩ := c.tangent he hz
  rw [II_combo,II_square,III_cube,III_square,III_combo,c.zero.2.1,
    c.zero.2.2,c.swap.zero.2.1,c.swap.zero.2.2]
  unfold test
  ring

end Cross

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

namespace Ray

variable (l : Ray) (f : Poly) (e w : V)

def second (w u : V) : U := l.line (D w (D u f))
def third (w u v : V) : U := l.line (D w (D u (D v f)))

def contact : U := flec (l.normal f e) (l.normal f w) (l.second f w w)
  (l.second f w e) (l.second f e e) (l.third f w w w) (l.third f w w e)
  (l.third f w e e) (l.third f e e e)

theorem second_degree (u : V) : (l.second f w u).natDegree ≤ f.totalDegree :=
  (l.normal_degree ..).trans (D_degree ..)

theorem third_degree (u v : V) : (l.third f w u v).natDegree ≤ f.totalDegree :=
  (l.second_degree ..).trans (D_degree ..)

theorem contact_degree : (l.contact f e w).natDegree ≤ 8*f.totalDegree :=
  flec_degree (l.normal_degree ..) (l.normal_degree ..) (l.second_degree ..)
    (l.second_degree ..) (l.second_degree ..) (l.third_degree ..) (l.third_degree ..)
    (l.third_degree ..) (l.third_degree ..)

variable {l f e w}

theorem contact_eval {x : V} (h : l.On x) (f : Poly) (e w : V) :
    (l.contact f e w).eval (x 0) =
      let z := N f x e • w + (-N f x w) • e
      test (II f x l.v z) (II f x z z) (III f x z z z)
        (III f x l.v z z) (III f x l.v l.v z) := by
  unfold On at h
  dsimp only
  rw [II_combo,II_square,III_cube,III_square,III_combo]
  simp only [contact,flec,quad,cube,test,normal,second,third,Polynomial.wronskian,Ray.deriv,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Ray.ev,h,N,II,III]
  ring

end Ray

namespace Cross

variable {l m : Ray} {f : Poly} {x e : V} (c : Cross l m f x)

include c

theorem van_contact (he : N f x e ≠ 0) (w : V) :
    (l.contact f e w).eval (x 0) = 0 := by
  rw [Ray.contact_eval c.left]
  apply c.contact he
  rw [N_combo]
  ring

theorem nonflat (he : N f x e ≠ 0) (hz : II f x l.v m.v = 0) (w : V) :
    (Polynomial.wronskian (l.normal f e) (l.normal f w)).eval (x 0) = 0 := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he w
  rw [Ray.normal_combo (f := f)]
  have ei : l.normal f l.v = 0 := by
    rw [Ray.normal,← Ray.deriv,c.vanish,map_zero]
  have ej : (l.normal f m.v).eval (x 0) = 0 := by
    rw [Ray.normal, Ray.ev,c.left]; exact c.swap.zero.1
  have ek : (Polynomial.derivative (l.normal f m.v)).eval (x 0) = 0 := by
    rw [Ray.normal, Ray.deriv, Ray.ev,c.left]; exact hz
  simp only [Polynomial.wronskian,ei,Polynomial.derivative_mul,Polynomial.derivative_C,
    map_add,map_zero,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
    Polynomial.eval_sub,ej,ek]
  ring

end Cross

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

namespace Cross

variable {l m : Ray} {f : Poly} {x e : V} (c : Cross l m f x)
include c

theorem transfer (he : N f x e ≠ 0) (hg : II f x l.v m.v ≠ 0)
    (hf : m.contact f e l.v = 0) :
    (obs (l.normal f e) (l.normal f m.v)).eval (x 0) = 0 := by
  have hz := c.zero
  have hb : (m.normal f l.v).eval (x 0) = 0 := by
    rw [Ray.normal,Ray.ev,c.right]; exact hz.1
  have hq : (m.second f l.v l.v).eval (x 0) = 0 := by
    rw [Ray.second,Ray.ev,c.right]; exact hz.2.1
  have hi : (m.third f l.v l.v l.v).eval (x 0) = 0 := by
    rw [Ray.third,Ray.ev,c.right]; exact hz.2.2
  unfold Ray.contact at hf
  have hd := congrArg (fun p : U => (Polynomial.derivative p).eval (x 0)) hf
  rw [flec_deriv hb hq hi,map_zero,Polynomial.eval_zero] at hd
  have hm := c.right
  have hl := c.left
  unfold Ray.On at hm hl
  simp only [Ray.normal,Ray.second,Ray.third,Ray.deriv,Ray.ev,hm] at hd
  rw [D_comm m.v l.v,D_comm m.v l.v (D l.v f),D_comm m.v l.v (D l.v (D l.v f)),
    D_comm m.v l.v f,D_comm m.v l.v (D l.v f),D_comm m.v l.v f] at hd
  have hc : 2 * (eval x (D e f))^3 * eval x (D l.v (D m.v f)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ he)) hg
  have hx := (mul_eq_zero.mp hd).resolve_left hc
  rw [obs_eval (by rw [Ray.normal,Ray.ev,hl]; exact c.swap.zero.1)]
  simp only [Ray.normal,Ray.deriv,Ray.ev,hl,hx,mul_zero]

theorem transfer_all (he : N f x e ≠ 0) (hg : II f x l.v m.v ≠ 0)
    (hf : m.contact f e l.v = 0) (z : V) :
    (obs (l.normal f e) (l.normal f z)).eval (x 0) = 0 := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he z
  have ei : l.normal f l.v = 0 := by
    rw [Ray.normal,← Ray.deriv,c.vanish,map_zero]
  rw [Ray.normal_combo,ei,mul_zero,zero_add,obs_change,Polynomial.eval_mul,
    c.transfer he hg hf,mul_zero]

end Cross

end Erdos89.Wall

end
