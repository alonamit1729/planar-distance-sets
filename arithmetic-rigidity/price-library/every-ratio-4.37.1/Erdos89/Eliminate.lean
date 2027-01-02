module

public import Erdos89.LocalCountable

@[expose] public section

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

/-- Uniform integral polynomial relations, including a coefficient bound. -/
def Root (x H : ℝ) := ∃ p : ℤ[X], p ≠ 0 ∧ p.eval₂ (Int.castRingHom ℝ) x = 0 ∧
    ∀ k, |(p.coeff k:ℝ)| ≤ H

theorem circle_coeff (p : ℂ[X]) (hb : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) (k : ℕ) : ‖p.coeff k‖ ≤ B := by
  by_cases hk : p.coeff k = 0
  · rwa [hk,norm_zero]
  have he : ‖p.coeff k‖^2 ≤ B^2 := by
    apply le_trans (single_le_sum (f := fun i => ‖p.coeff i‖^2)
      (fun _ _ => sq_nonneg _) (mem_support_iff.mpr hk))
    rw [sum_sq_norm_coeff_eq_circleAverage]
    refine circleAverage_mono_on_of_le_circle
      ((p.continuous.norm.pow 2).continuousOn.circleIntegrable' ) ?_
    intro z hz
    rw [Metric.mem_sphere,dist_zero_right,abs_one] at hz
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) _
  exact le_of_sq_le_sq he hb

def plug {R : Type} [CommRing R] (s t : R) : ℤ[X][X] →+* R :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) t) s

theorem plug_cont (p : ℤ[X][X]) :
    Continuous fun st : ℝ × ℝ => plug st.1 st.2 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    have hc : Continuous fun st : ℝ × ℝ => a.eval₂ (Int.castRingHom ℝ) st.2 := by
      simp_rw [eval₂_eq_eval_map]
      exact (Polynomial.continuous _).comp continuous_snd
    change Continuous fun st : ℝ × ℝ =>
      (monomial n a).eval₂ (eval₂RingHom (Int.castRingHom ℝ) st.2) st.1
    simp_rw [eval₂_monomial]
    exact hc.mul (continuous_fst.pow _)

theorem plug_circle (p : ℤ[X][X]) (hb : 0 ≤ B)
    (h : ∀ s t : ℂ, ‖s‖ = 1 → ‖t‖ = 1 → ‖plug s t p‖ ≤ B) (k n : ℕ) :
    |((p.coeff k).coeff n:ℝ)| ≤ B := by
  have h' : ∀ t : ℂ, ‖t‖ = 1 → ‖eval t ((p.coeff k).map (Int.castRingHom ℂ))‖ ≤ B := by
    intro t ht
    have hu : ∀ s : ℂ, ‖s‖ = 1 →
        ‖eval s (p.map (eval₂RingHom (Int.castRingHom ℂ) t))‖ ≤ B := by
      intro s hs
      rw [eval_map]
      exact h s t hs ht
    have he := circle_coeff _ hb hu k
    rw [coeff_map] at he
    rw [eval_map]
    exact he
  have hc := circle_coeff _ hb h' n
  rw [coeff_map] at hc
  simpa using hc
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

theorem lowest {p : ℤ[X][X]} (hp : p ≠ 0) (hb : 0 ≤ B)
    (h : ∀ s t : ℂ, ‖s‖ = 1 → ‖t‖ = 1 → ‖plug s t p‖ ≤ B)
    (hl : ∃ᶠ u : ℝ × ℝ in 𝓝 (0,x), u.1 ≠ 0 ∧ plug u.1 u.2 p = 0) : Root x B := by
  obtain ⟨q,hq⟩ := X_pow_dvd_iff.mpr (fun _ hn =>
    coeff_eq_zero_of_lt_natTrailingDegree (p := p) hn)
  have he : p.coeff p.natTrailingDegree = q.coeff 0 := by
    have hu := congrArg (fun r : ℤ[X][X] => r.coeff p.natTrailingDegree) hq
    exact hu.trans (by simpa only [zero_add] using coeff_X_pow_mul q p.natTrailingDegree 0)
  refine ⟨p.coeff p.natTrailingDegree,coeff_natTrailingDegree_ne_zero.mpr hp,?_,plug_circle p hb h _⟩
  have hz : plug (0:ℝ) x q = 0 := by
    by_contra hz
    obtain ⟨u,⟨hu,ht⟩,hw⟩ := (hl.and_eventually
      ((plug_cont q).continuousAt.eventually_ne hz)).exists
    rw [hq,map_mul,map_pow] at ht
    exact (mul_ne_zero (pow_ne_zero _ (by
      change Polynomial.eval₂ _ _ X ≠ 0
      rwa [eval₂_X])) hw) ht
  rw [he]
  change Polynomial.eval₂ (eval₂RingHom (Int.castRingHom ℝ) x) 0 q = 0 at hz
  rw [eval₂_at_zero] at hz
  exact hz

/-- In row i the diagonal parameter is either s or the coordinate to eliminate. -/
def two (A : Matrix ι ι ℤ) (mark : ι → Prop) : Matrix ι ι ℤ[X][X] :=
  Matrix.diagonal (fun i => if mark i then X else C X) - A.map (fun a => C (C a))

theorem two_nonzero (A : Matrix ι ι ℤ) (mark : ι → Prop) : (two A mark).det ≠ 0 := by
  let f := evalRingHom (X:ℤ[X])
  have he : f.mapMatrix (two A mark) = A.charmatrix := by
    ext i j : 2
    simp only [two,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,
      Matrix.diagonal_apply,map_sub,Matrix.charmatrix_apply]
    simp [f,apply_ite]
  intro hh
  have h := f.map_det (two A mark)
  rw [he,hh,map_zero] at h
  exact A.charpoly_monic.ne_zero h.symm

theorem two_plug (A : Matrix ι ι ℤ) (mark : ι → Prop) {R : Type} [CommRing R] (s t : R) :
    (plug s t).mapMatrix (two A mark) =
      Matrix.diagonal (fun i => if mark i then s else t) - A.map (Int.castRingHom R) := by
  ext i j
  simp only [two,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.diagonal_apply,
    map_sub]
  split_ifs <;> simp [plug]

theorem two_singular (A : Matrix ι ι ℤ) (mark : ι → Prop) (v : ι → ℝ) (hv : v ≠ 0)
    (h : ∀ i, (if mark i then x else y) * v i = ∑ j, (A i j:ℝ)*v j) :
    plug x y (two A mark).det = 0 := by
  rw [RingHom.map_det,two_plug]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero]
  funext i
  rw [Matrix.mulVec_diagonal,h]
  rfl
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

def matrixCost (n : ℕ) (B : ℝ) := ((n:ℝ)*(1+B))^n

theorem matrixCost_pos (n : ℕ) (hb : 0 ≤ B) : 0 ≤ matrixCost n B := by
  unfold matrixCost
  positivity

theorem det_bound (A : Matrix ι ι ℂ) (h : ∀ i j, ‖A i j‖ ≤ B) (hb : 0 ≤ B) :
    ‖A.det‖ ≤ ((Fintype.card ι:ℝ) * B)^(Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ _i : ι, B := by
      apply sum_le_sum
      intro σ _
      rw [norm_mul,norm_prod]
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [hs,one_mul]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ ≤ _ := by
      simp only [prod_const,card_univ,sum_const,nsmul_eq_mul,Fintype.card_perm,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)

theorem two_root {A : Matrix ι ι ℤ} {mark : ι → Prop}
    (ha : ∀ i j, |(A i j:ℝ)| ≤ B) (hb : 0 ≤ B)
    (h : ∃ᶠ u : ℝ × ℝ in 𝓝 (0,x), u.1 ≠ 0 ∧
      ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ i, (if mark i then u.1 else u.2)*v i = ∑ j, (A i j:ℝ)*v j) :
    Root x (matrixCost (Fintype.card ι) B) := by
  refine lowest (two_nonzero A mark) (matrixCost_pos _ hb) ?_ (h.mono ?_)
  swap
  · intro u hu
    obtain ⟨hu,v,hv,he⟩ := hu
    exact ⟨hu,two_singular A mark v hv he⟩
  · intro s t hs ht
    rw [RingHom.map_det,two_plug]
    apply det_bound _ _ (by positivity)
    intro i j
    rw [Matrix.sub_apply,Matrix.diagonal_apply,Matrix.map_apply]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (by simpa using ha i j)
    split_ifs <;> simp [hs,ht]
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}

def deg (e : ι → ℕ) := ∑ i, e i
def mon (e : ι → ℕ) (v : ι → ℝ) := ∏ i, v i ^ e i

theorem deg_add (e a : ι → ℕ) : deg (e+a) = deg e + deg a := by simp [deg,sum_add_distrib]

theorem mon_add (e a : ι → ℕ) (v : ι → ℝ) : mon (e+a) v = mon e v * mon a v := by
  simp [mon,pow_add,prod_mul_distrib]

theorem deg_single (i : ι) (k : ℕ) : deg (Pi.single i k) = k := by simp [deg,Pi.single_apply]

theorem mon_single (i : ι) (k : ℕ) (v : ι → ℝ) : mon (Pi.single i k) v = v i ^ k := by
  rw [mon,prod_eq_single i]
  · simp
  · intro j _ he
    simp [Pi.single_eq_of_ne he]
  · simp

theorem exp_le (e : ι → ℕ) (i : ι) : e i ≤ deg e :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- A finite sum of integral monomials of bounded degree, with the sum of
absolute coefficients bounded even before collecting equal terms. -/
def Poly (f : (ι → ℝ) → ℝ) (d : ℕ) (B : ℝ) :=
  ∃ (α : Type) (s : Finset α) (c : α → ℤ) (e : α → ι → ℕ),
    (∀ i ∈ s, deg (e i) ≤ d) ∧ (∑ i ∈ s, |(c i:ℝ)|) ≤ B ∧
    ∀ v, f v = ∑ i ∈ s, (c i:ℝ)*mon (e i) v

theorem Poly.nonneg (h : Poly f d B) : 0 ≤ B := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := h
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans hc

theorem Poly.mono (h : Poly f d B) (hd : d ≤ k) (hb : B ≤ H) : Poly f k H := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  exact ⟨α,s,c,e,fun i hi => (he i hi).trans hd,hc.trans hb,hf⟩

theorem Poly.const (z : ℤ) (d : ℕ) :
    Poly (fun _ : ι → ℝ => (z:ℝ)) d |(z:ℝ)| := by
  refine ⟨Unit,univ,fun _ => z,fun _ => 0,?_,?_,?_⟩ <;> simp [deg,mon]

theorem Poly.var (i : ι) : Poly (fun v => v i) 1 1 := by
  refine ⟨Unit,univ,fun _ => 1,fun _ => Pi.single i 1,?_,?_,?_⟩ <;> simp [deg_single,mon_single]

theorem Poly.add (h : Poly f d B) (h' : Poly g d H) : Poly (fun v => f v + g v) d (B+H) := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  obtain ⟨β,t,c',a,ha,hc',hg⟩ := h'
  refine ⟨α ⊕ β,s.disjSum t,Sum.elim c c',Sum.elim e a,?_,?_,?_⟩
  · rintro (i|j) hi
    · exact he i (by simpa using hi)
    · exact ha j (by simpa using hi)
  · simpa only [sum_disjSum,Sum.elim_inl,Sum.elim_inr] using add_le_add hc hc'
  · intro v
    simp only [sum_disjSum,Sum.elim_inl,Sum.elim_inr,hf,hg]

theorem Poly.neg (h : Poly f d B) : Poly (fun v => - f v) d B := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  exact ⟨α,s,fun i => -c i,e,he,by simpa using hc,by intro v; simp [hf,sum_neg_distrib]⟩

theorem Poly.sub (h : Poly f d B) (h' : Poly g d H) : Poly (fun v => f v - g v) d (B+H) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Poly.mul (h : Poly f d B) (h' : Poly g k H) : Poly (fun v => f v * g v) (d+k) (B*H) := by
  have hb := h.nonneg
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  obtain ⟨β,t,c',a,ha,hc',hg⟩ := h'
  refine ⟨α × β,s ×ˢ t,fun i => c i.1*c' i.2,fun i => e i.1+a i.2,?_,?_,?_⟩
  · intro i hi
    rw [deg_add]
    exact Nat.add_le_add (he _ (mem_product.mp hi).1) (ha _ (mem_product.mp hi).2)
  · simp only [sum_product,Int.cast_mul,abs_mul,← sum_mul_sum]
    exact mul_le_mul hc hc' (sum_nonneg fun _ _ => abs_nonneg _) hb
  · intro v
    simp only [hf,hg,sum_product,sum_mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [Int.cast_mul,mon_add]
    ring

theorem Poly.sum {α : Type} {s : Finset α} {f : α → (ι → ℝ) → ℝ} {b : α → ℝ}
    (h : ∀ i ∈ s, Poly (f i) d (b i)) :
    Poly (fun v => ∑ i ∈ s, f i v) d (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const (ι := ι) 0 d
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Poly.continuous (h : Poly f d B) : Continuous f := by
  obtain ⟨_,s,c,e,_,_,hf⟩ := h
  rw [funext hf]
  unfold mon
  fun_prop
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}

def lower (e : ι → ℕ) (i : ι) := Function.update e i (e i - 1)

theorem deg_lower (e : ι → ℕ) (i : ι) : deg (lower e i) ≤ deg e := by
  apply sum_le_sum
  intro j _
  by_cases h : j = i
  · simp [lower,h]
  · simp [lower,h]

theorem mon_update (e : ι → ℕ) (i : ι) (v : ι → ℝ) (t : ℝ) :
    mon e (Function.update v i t) = t^(e i) * ∏ j ∈ univ.erase i, v j^e j := by
  unfold mon
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem lower_rule (e : ι → ℕ) (i : ι) (v : ι → ℝ) :
    HasDerivAt (fun t => mon e (Function.update v i t))
      ((e i:ℝ) * mon (lower e i) v) (v i) := by
  simp only [mon_update]
  have ht : mon (lower e i) v = v i ^ (e i-1) * ∏ j ∈ univ.erase i, v j^e j := by
    unfold mon lower
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [ht,← mul_assoc]
  exact (hasDerivAt_pow _ _).mul_const _

def part (f : (ι → ℝ) → ℝ) (i : ι) (v : ι → ℝ) :=
  deriv (fun t : ℝ => f (Function.update v i t)) (v i)

theorem Poly.rule (h : Poly f d B) (i : ι) :
    Poly (part f i) d (B*d) ∧ ∀ v, HasDerivAt (fun t => f (Function.update v i t))
      (part f i v) (v i) := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  let g (v : ι → ℝ) := ∑ j ∈ s, (((c j*(e j i:ℤ):ℤ):ℝ))*mon (lower (e j) i) v
  have h (v : ι → ℝ) : HasDerivAt (fun t => f (Function.update v i t)) (g v) (v i) := by
    simp only [hf,g]
    apply HasDerivAt.fun_sum
    intro j _
    rw [Int.cast_mul,Int.cast_natCast,mul_assoc]
    exact (lower_rule (e j) i v).const_mul _
  rw [show part f i = g from funext fun v => (h v).deriv]
  refine ⟨⟨α,s,fun j => c j*(e j i:ℤ),fun j => lower (e j) i,
    fun j hj => (deg_lower _ _).trans (he _ hj),?_,fun _ => rfl⟩,h⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (e j i) : (0:ℝ) ≤ _)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((exp_le _ _).trans (he _ hj))) (abs_nonneg _)
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}

def penalty (v : ι → ℝ) := ∑ i, (v i)^18
def perturbed (f : (ι → ℝ) → ℝ) (s : ℝ) (v : ι → ℝ) := 18*f v + s * penalty v

theorem penalty_nonneg (v : ι → ℝ) : 0 ≤ penalty v :=
  sum_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 18) _

theorem penalty_rule (i : ι) (v : ι → ℝ) :
    HasDerivAt (fun t => penalty (Function.update v i t)) (18*v i^17) (v i) := by
  have he (t : ℝ) : penalty (Function.update v i t) =
      t^18 + ∑ j ∈ univ.erase i, v j^18 := by
    rw [penalty,← add_sum_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [he]
  simpa using (hasDerivAt_pow 18 (v i)).add_const (∑ j ∈ univ.erase i, v j^18)

theorem Poly.critical (hf : Poly f d B) (h : IsLocalMin (perturbed f x) v) (i : ι) :
    x * v i ^ 17 = -part f i v := by
  let g : ℝ → ι → ℝ := fun t => Function.update v i t
  have hg : Continuous g := (continuous_update (A := fun _ => ℝ) i).comp
    ((continuous_const (y := v)).prodMk continuous_id)
  have hw : g (v i) = v := Function.update_eq_self i v
  have h' : IsLocalMin (perturbed f x) (g (v i)) := by rwa [hw]
  have ht := (h'.comp_continuous hg.continuousAt).hasDerivAt_eq_zero
    ((((hf.rule i).2 v).const_mul 18).add ((penalty_rule i v).const_mul x))
  linarith

/-- A zero separated from a small sphere can be approached by critical
points of a polynomial with a pure power in each derivative. -/
theorem nearby_minimum (hf : Continuous f) (hv : f v = 0)
    (hr : 0 < x) (h : ∀ w, dist w v = x → 0 < f w) :
    ∃ s : ℝ, 0 < s ∧ s < x ∧ ∃ w, dist w v < x ∧ IsLocalMin (perturbed f s) w := by
  have hu : ∃ a : ℝ, 0 < a ∧ ∀ w, dist w v = x → a ≤ f w := by
    by_cases hs : (Metric.sphere v x).Nonempty
    · obtain ⟨u,hu,hm⟩ := (isCompact_sphere v x).exists_isMinOn hs hf.continuousOn
      exact ⟨f u,h _ hu,fun _ hw => hm hw⟩
    · exact ⟨1,zero_lt_one,fun w hw => (hs ⟨w,hw⟩).elim⟩
  obtain ⟨a,ha,hu⟩ := hu
  have ht := penalty_nonneg v
  obtain ⟨s,hs,he⟩ := exists_between (show (0:ℝ) < min x (a/(penalty v+1)) by positivity)
  obtain ⟨hs',hb⟩ := lt_min_iff.mp he
  have hl := (lt_div_iff₀ (by positivity)).mp hb
  have hp : Continuous (perturbed f s) := by unfold perturbed penalty; fun_prop
  have hc : v ∈ Metric.closedBall v x := Metric.mem_closedBall_self hr.le
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall v x).exists_isMinOn ⟨v,hc⟩ hp.continuousOn
  have hi : dist w v < x := by
    apply (Metric.mem_closedBall.mp hw).lt_of_ne
    intro h
    have ht : perturbed f s w ≤ perturbed f s v := hm hc
    unfold perturbed at ht
    rw [hv] at ht
    linarith [mul_nonneg hs.le (penalty_nonneg w),hu w h]
  exact ⟨s,hs,hs',w,hi,hm.isLocalMin
    (mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))
      Metric.ball_subset_closedBall)⟩
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}

def Thin (f : (ι → ℝ) → ℝ) (v : ι → ℝ) :=
  ∃ T : Set (ι → ℝ), T.Countable ∧ ∀ᶠ w in 𝓝 v, f w = 0 → w ∈ T

theorem Poly.approach (hf : Poly f d B) (h : Thin f v) (hv : f v = 0)
    (hn : ∀ w, 0 ≤ f w) (j : ι) :
    ∃ᶠ u : ℝ × ℝ in 𝓝 (0,v j), u.1 ≠ 0 ∧ ∃ w, u.2 = w j ∧
      ∀ i, u.1*w i ^ 17 = -part f i w := by
  obtain ⟨T,hT,hg⟩ := h
  obtain ⟨δ,hδ,ht⟩ := Metric.mem_nhds_iff.mp hg
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r,hr,h₁,h₂⟩ := ((hT.image (fun w => dist w v)).dense_compl ℝ).exists_between
    (show 0 < min δ ε from lt_min hδ hε)
  obtain ⟨hδ',hε'⟩ := lt_min_iff.mp h₂
  have h₃ (w) (hw : dist w v = r) : 0 < f w := by
    apply (hn w).lt_of_ne
    intro h₀
    exact hr ⟨w,ht (Metric.mem_ball.mpr (hw.trans_lt hδ')) h₀.symm,hw⟩
  obtain ⟨s,hs,hs',w,hw,hm⟩ := nearby_minimum hf.continuous hv h₁ h₃
  refine ⟨(s,w j),he ?_,hs.ne',w,rfl,hf.critical hm⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (by simpa [Real.dist_eq,abs_of_pos hs] using hs'.trans hε')
    ((dist_le_pi_dist w v j).trans_lt (hw.trans hε'))
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}

structure Index (ι : Type) [Fintype ι] (n : ℕ) where
  pow : ι → ℕ
  le : deg pow ≤ n

def Index.compact (e : Index ι n) : ι → Fin (n+1) :=
  fun i => ⟨e.pow i,Nat.lt_succ_of_le ((exp_le _ i).trans e.le)⟩

theorem Index.inj : Function.Injective (compact (ι := ι) (n := n)) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ he
  have : a = b := funext fun i => congrArg Fin.val (congrFun he i)
  subst b
  rfl

instance : Fintype (Index ι n) := Fintype.ofInjective _ Index.inj

theorem index_size : Fintype.card (Index ι n) ≤ (n+1)^Fintype.card ι := by
  simpa [Fintype.card_fun] using (Fintype.card_le_of_injective _ (Index.inj (ι := ι) (n := n)))

def powers (n : ℕ) (v : ι → ℝ) (e : Index ι n) := mon e.pow v

theorem powers_ne (n : ℕ) (v : ι → ℝ) : powers n v ≠ 0 := by
  intro h
  have he := congrFun h (⟨0,by simp [deg]⟩ : Index ι n)
  simp [powers,mon] at he

theorem Poly.monom (e : ι → ℕ) : Poly (mon e) (deg e) 1 := by
  refine ⟨Unit,univ,fun _ => 1,fun _ => e,?_,?_,?_⟩ <;> simp

theorem Poly.coefficients (hf : Poly f d B) (hd : d ≤ n) :
    ∃ c : Index ι n → ℤ, (∀ i, |(c i:ℝ)| ≤ B) ∧
      ∀ v, f v = ∑ i, (c i:ℝ) * powers n v i := by
  obtain ⟨α,s,c,e,he,hc,hh⟩ := hf
  let g : α → Index ι n := fun j => if hj : j ∈ s then ⟨e j,(he j hj).trans hd⟩
    else ⟨0,by simp [deg]⟩
  refine ⟨fun i => ∑ j ∈ s with g j = i, c j,?_,?_⟩
  · intro i
    simp only [Int.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => abs_nonneg _)).trans hc)
  · intro v
    rw [hh,← sum_fiberwise s g]
    apply sum_congr rfl
    intro i _
    simp only [Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj',rfl⟩ := mem_filter.mp hj
    simp [powers,g,hj']

theorem split_index (a : Index ι (17*Fintype.card ι+1)) :
    (∃ b : ι → ℕ, ∃ i : ι, a.pow = b + Pi.single i 17) ∨
    deg a.pow + 1 ≤ 17*Fintype.card ι+1 := by
  by_cases h : ∃ i, 17 ≤ a.pow i
  · obtain ⟨i,hi⟩ := h
    left
    refine ⟨a.pow - Pi.single i 17,i,?_⟩
    ext j
    rw [Pi.add_apply,Pi.sub_apply,Pi.single_apply]
    split <;> simp_all
  · push Not at h
    right
    refine Nat.add_le_add_right ?_ _
    have hle : ∑ j, a.pow j ≤ ∑ _ : ι, 17 := sum_le_sum fun _ _ => (h _).le
    simpa [deg,mul_comm] using hle
end Erdos89.Elim

end

noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators

namespace Erdos89.Elim
set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}

variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}

abbrev Rows (ι : Type) [Fintype ι] := Index ι (17*Fintype.card ι+1)

theorem Poly.row (h : Poly f 16 B) (j : ι) (a : Rows ι) :
    ∃ (mark : Prop) (c : Rows ι → ℤ), (∀ b, |(c b:ℝ)| ≤ 1+B*16) ∧
      ∀ (x : ℝ) (v : ι → ℝ), (∀ i, x*v i^17 = -part f i v) →
      (if mark then x else v j)*powers _ v a = ∑ b, (c b:ℝ) * powers _ v b := by
  have hb := h.nonneg
  rcases split_index a with ⟨b,i,he⟩|he
  · have hd : deg b + 16 ≤ 17*Fintype.card ι+1 := by
      have hu := a.le
      rw [he,deg_add,deg_single] at hu
      omega
    obtain ⟨c,h₁,h₂⟩ := ((Poly.monom b).mul (h.rule i).1.neg).coefficients hd
    refine ⟨True,c,fun a => (h₁ a).trans (by push_cast; linarith),?_⟩
    intro x v hv
    rw [← h₂,powers,he,mon_add,mon_single]
    simp only [if_true,← hv i]
    ring
  · obtain ⟨c,h₁,h₂⟩ := ((Poly.monom a.pow).mul (Poly.var j)).coefficients he
    refine ⟨False,c,fun b => (h₁ b).trans (by linarith),?_⟩
    intro x v _
    rw [← h₂,powers,if_neg not_false,mul_comm]

def cost (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℝ) := matrixCost (Fintype.card (Rows ι)) (1+B*16)

/-- Effective elimination at a real zero whose nearby zero set is countable.
The diagonal perturbation gives a nonzero determinant even when the Jacobian
of the original equations is singular. -/
theorem Poly.eliminate (h : Poly f 16 B) (hv : f v = 0) (hp : ∀ w, 0 ≤ f w) (ht : Thin f v)
    (j : ι) : Root (v j) (cost ι B) := by
  choose mark A hA ha using h.row j
  let M : Matrix (Rows ι) (Rows ι) ℤ := Matrix.of A
  refine two_root (A := M) (mark := mark) (x := v j) hA (by linarith [h.nonneg]) ?_
  apply (h.approach ht hv hp j).mono
  rintro ⟨s,t⟩ ⟨hs,w,he,hw⟩
  change t = w j at he
  subst t
  exact ⟨hs,_,powers_ne _ w,fun i => ha i s w hw⟩

theorem matrix_cost_le (h : k ≤ n) (hb : 0 ≤ B) (hn : 0 < n) :
    matrixCost k B ≤ matrixCost n B := by
  have hl : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold matrixCost
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hl (by linarith)) h)

theorem cost_le (ι : Type) [Fintype ι] [DecidableEq ι] (hb : 0 ≤ B) :
    cost ι B ≤ matrixCost ((17*Fintype.card ι+2)^Fintype.card ι) (1+B*16) :=
  matrix_cost_le index_size (by positivity) (by positivity)

theorem Root.mono (h : Root x B) (hh : B ≤ H) : Root x H := by
  obtain ⟨p,hp,he,hc⟩ := h
  exact ⟨p,hp,he,fun i => (hc i).trans hh⟩
end Erdos89.Elim

end
