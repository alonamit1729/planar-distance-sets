module

public import Erdos89.Eliminate

@[expose] public section

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}

def split (v : ι → ℂ) : ι × Bool → ℝ := fun i =>
  if i.2 then (v i.1).im else (v i.1).re

def collect (x : ι × Bool → ℝ) : ι → ℂ := fun i => ⟨x (i,false),x (i,true)⟩

@[simp] theorem split_collect (x : ι × Bool → ℝ) : split (collect x) = x := by
  funext i
  rcases i with ⟨i,_|_⟩ <;> rfl

@[simp] theorem collect_split (v : ι → ℂ) : collect (split v) = v := rfl

theorem continuous_collect : Continuous (collect (ι := ι)) := by
  refine continuous_pi fun i => ?_
  have he (x : ι × Bool → ℝ) : collect x i =
      (x (i,false):ℂ) + (x (i,true):ℂ) * Complex.I := (Complex.re_add_im (collect x i)).symm
  simp_rw [he]
  fun_prop

def CPoly (f : (ι → ℂ) → ℂ) (d : ℕ) (X : ℝ) :=
  Poly (fun x => (f (collect x)).re) d X ∧ Poly (fun x => (f (collect x)).im) d X

theorem CPoly.lin {a : ι → ℤ} (ha : Sized a X) :
    CPoly (fun v => form v a) 1 (Fintype.card ι*X) := by
  have h (b : Bool) : Poly
      (fun x : ι × Bool → ℝ => ∑ i, (a i:ℝ)*x (i,b)) 1 (Fintype.card ι*X) := by
    have h₀ (i : ι) : Poly (fun x : ι × Bool → ℝ => (a i:ℝ)*x (i,b)) 1 X := by
      have hh := (Elim.Poly.const (ι := ι × Bool) (a i) 0).mul (Poly.var (i,b))
      simpa using hh.mono (le_refl _) ((mul_one _).le.trans (ha i))
    simpa using (Poly.sum (s := univ) (b := fun _ : ι => X)
      (f := fun i x => (a i:ℝ)*x (i,b)) (fun i _ => h₀ i))
  constructor
  · simpa [form,Complex.re_sum,collect] using h false
  · simpa [form,Complex.im_sum,collect] using h true

theorem CPoly.sub (hf : CPoly f d X) (hg : CPoly g d Y) :
    CPoly (fun v => f v - g v) d (X+Y) := by
  constructor
  · simpa only [Complex.sub_re] using hf.1.sub hg.1
  · simpa only [Complex.sub_im] using hf.2.sub hg.2

theorem CPoly.mul (hf : CPoly f d X) (hg : CPoly g k Y) :
    CPoly (fun v => f v * g v) (d+k) (2*(X*Y)) := by
  rw [two_mul]
  constructor
  · simpa only [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2)
  · simpa only [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)

theorem CPoly.norm (hf : CPoly f d X) :
    Poly (fun x => ‖f (collect x)‖^2) (d+d) (2*X^2) := by
  rw [two_mul,sq X]
  simpa only [Complex.sq_norm,Complex.normSq_apply] using (hf.1.mul hf.1).add (hf.2.mul hf.2)

theorem CPoly.raise (hf : CPoly f d X) (hd : d ≤ k) (hx : X ≤ Y) :
    CPoly f k Y := ⟨hf.1.mono hd hx,hf.2.mono hd hx⟩

theorem CPoly.pin (i : ι) (n : ℕ) :
    CPoly (fun v => v i - n) 1 (1+n) := by
  apply CPoly.sub
  · exact ⟨Poly.var (i,false),Poly.var (i,true)⟩
  · constructor
    · simpa using Elim.Poly.const (ι := ι × Bool) (n:ℤ) 1
    · simpa using (Elim.Poly.const (ι := ι × Bool) 0 1).mono le_rfl (show |((0:ℤ):ℝ)| ≤ n by simp)
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}


namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

def bot (m : Model Q ι X) (s : Segment) (v : ι → ℂ) :=
  form v (m.den s.1) * form v (m.den s.2)

def top (m : Model Q ι X) (s : Segment) (v : ι → ℂ) :=
  form v (m.num s.1) * form v (m.den s.2) - form v (m.num s.2) * form v (m.den s.1)

def cross (m : Model Q ι X) (s t : Segment) (v : ι → ℂ) := m.top s v * m.bot t v

def residual (m : Model Q ι X) (c : Comparison) (v : ι → ℂ) : ℝ :=
  (‖m.cross c.1 c.2 v‖^2 - ‖m.cross c.2 c.1 v‖^2)^2

theorem Valid.bot (h : m₀.Valid y₀ v) (hs : s ∈ Q.offDiag) : m₀.bot s v ≠ 0 := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  exact mul_ne_zero (h _ h₁).1 (h _ h₂).1

theorem Valid.top (h : m₀.Valid y₀ v) (hs : s ∈ Q.offDiag) :
    m₀.top s v = (y₀ s.1 - y₀ s.2) * m₀.bot s v := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  rw [Model.top,Model.bot,(h _ h₁).2,(h _ h₂).2]
  ring

theorem Valid.residual (h : m₀.Valid y₀ v) (hc : c ∈ Motion.all Q) :
    m₀.residual c v = 0 ↔ dist (y₀ c.1.1) (y₀ c.1.2) = dist (y₀ c.2.1) (y₀ c.2.2) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  rw [Model.residual,sq_eq_zero_iff,sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),cross,cross,h.top hs,h.top ht,
    mul_assoc,mul_assoc,mul_comm (m₀.bot c.2 v),norm_mul,norm_mul (y₀ c.2.1 - y₀ c.2.2),
    mul_left_inj' (norm_ne_zero_iff.mpr (mul_ne_zero (h.bot hs) (h.bot ht))),
    dist_eq_norm,dist_eq_norm]

def fee (K : ℝ) : ℝ := 2*((2*K^2+2*K^2)*(2*K^2))
def equationCost (K : ℝ) := (2*fee K^2+2*fee K^2)^2

theorem bot_poly (m : Model Q ι X) (hs : s ∈ Q.offDiag) :
    CPoly (m.bot s) 2 (2 * (Fintype.card ι*X)^2) := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  rw [sq]
  exact (CPoly.lin (m.den_le _ h₁)).mul (CPoly.lin (m.den_le _ h₂))

theorem cross_poly (m : Model Q ι X) {t : Segment} (hs : s ∈ Q.offDiag) (ht : t ∈ Q.offDiag) :
    CPoly (m.cross s t) 4 (fee (Fintype.card ι*X)) := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  have hu := (CPoly.lin (m.num_le _ h₁)).mul (CPoly.lin (m.den_le _ h₂))
  have hv := (CPoly.lin (m.num_le _ h₂)).mul (CPoly.lin (m.den_le _ h₁))
  unfold cross top
  simpa only [fee,sq] using (hu.sub hv).mul (m.bot_poly ht)

theorem residual_poly (m : Model Q ι X) (hc : c ∈ Motion.all Q) :
    Poly (fun x => m.residual c (collect x)) 16 (equationCost (Fintype.card ι*X)) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  have h := (m.cross_poly hs ht).norm.sub (m.cross_poly ht hs).norm
  simpa only [residual,equationCost,sq] using h.mul h


end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}


namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

def energy (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) : ℝ :=
  ‖form w (m.num p)‖^2 +
  ‖form w (m.num t) - form w (m.den t)‖^2 +
  (∑ i ∈ I, ‖w i - v i‖^2) +
  ∑ c ∈ Motion.all Q, m.residual c w

theorem energy_nonneg (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) :
    0 ≤ m.energy I v p t w := by
  unfold energy residual
  positivity

theorem Anchored.energy_iff (h : m₀.Anchored I v p t) (hw : m₀.Valid (m₀.output w) w) :
    m₀.energy I v p t w = 0 ↔ m₀.Constraints I v p t w := by
  have hz (c : Comparison) (_ : c ∈ Motion.all Q) : 0 ≤ m₀.residual c w := sq_nonneg _
  rw [energy,add_eq_zero_iff_of_nonneg (by positivity) (sum_nonneg hz),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),sum_eq_zero_iff_of_nonneg hz,
    (hw _ h.first).2,(hw _ h.second).2]
  simp only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,mul_eq_zero,(hw _ h.first).1,or_false,
    mul_eq_right₀ (hw _ h.second).1]
  simp only [Constraints,Preserves]
  have ht : (∀ c ∈ Motion.all Q, m₀.residual c w = 0) ↔ Preserves Q (m₀.output w) :=
    forall_congr' (fun _ => forall_congr' fun hc => hw.residual hc)
  rw [ht]
  unfold Preserves
  tauto

theorem Anchored.energy_zero (h : m₀.Anchored I v p t) :
    m₀.energy I v p t (collect (split v)) = 0 :=
  (h.energy_iff h.good).mpr ⟨fun _ _ => rfl,h.zero,h.one,h.equal⟩

theorem Anchored.thin (h : m₀.Anchored I v p t) :
    Thin (fun x => m₀.energy I v p t (collect x)) (split v) := by
  refine ⟨_, (Set.countable_pi (fun _ : ι => Algebraic.countable ℚ ℂ)).image split, ?_⟩
  have hc : Tendsto collect (𝓝 (split v)) (𝓝 v) := continuous_collect.continuousAt
  filter_upwards [hc.eventually h.nearby] with x hx hz
  exact ⟨collect x,hx.2 ((h.energy_iff hx.1).mp hz),split_collect x⟩


end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}


namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}

def energyCost (r n X : ℝ) :=
  2*(r*X)^2 + 2*(r*X+r*X)^2 + r*(2*(1+n)^2) + n^4 * equationCost (r*X)

theorem energyCost_nonneg (r n X : ℝ) (hr : 0 ≤ r) : 0 ≤ energyCost r n X := by
  unfold energyCost equationCost
  positivity

theorem all_card (Q : Finset ℂ) : (Motion.all Q).card ≤ Q.card^4 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,offDiag_card,show Q.card^4 = Q.card^2 * Q.card^2 by ring,sq]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem Anchored.energy_poly (h : m₀.Anchored I v p t) :
    Poly (fun x => m₀.energy I v p t (collect x)) 16 (energyCost (Fintype.card ι) Q.card X) := by
  have h₁ := (CPoly.lin (m₀.num_le p h.first)).norm
  have h₂ := ((CPoly.lin (m₀.num_le t h.second)).sub (CPoly.lin (m₀.den_le t h.second))).norm
  have h₃ : Poly (fun x => ∑ i ∈ I, ‖collect x i - v i‖^2)
      16 (Fintype.card ι*(2*(1+(Q.card:ℝ))^2)) := by
    refine (Poly.sum (s := I) (f := fun i x => ‖collect x i - v i‖^2)
      (b := fun _ => 2*(1+(Q.card:ℝ))^2) (d := 16) ?_).mono le_rfl ?_
    · intro i hi
      obtain ⟨n, hn, he⟩ := h.pins i hi
      rw [he]
      exact (CPoly.pin i n).norm.mono (by decide) (by gcongr)
    · rw [sum_const,nsmul_eq_mul]
      gcongr
      exact card_le_univ _
  have h₄ : Poly (fun x => ∑ c ∈ Motion.all Q, m₀.residual c (collect x))
      16 ((Q.card:ℝ)^4 * equationCost (Fintype.card ι*X)) := by
    refine (Poly.sum (s := Motion.all Q) (f := fun c x => m₀.residual c (collect x))
      (b := fun _ => equationCost (Fintype.card ι*X))
      (fun c hc => m₀.residual_poly hc)).mono le_rfl ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast all_card Q) (sq_nonneg _)
  exact (((h₁.add h₂).mono (by decide) le_rfl).add h₃).add h₄

def rootBound (r n : ℕ) (X : ℝ) : ℝ :=
  matrixCost ((17 * (r*2) + 2) ^ (r*2)) (1 + energyCost r n X * 16)

theorem Anchored.roots (h : m₀.Anchored I v p t) (j : ι × Bool) :
    Root (split v j) (rootBound (Fintype.card ι) Q.card X) := by
  obtain ⟨a,ha,hz,hs⟩ := h.energy_poly.eliminate h.energy_zero
    (fun _ => m₀.energy_nonneg ..) h.thin j
  refine ⟨a,ha,hz,fun k => (hs k).trans ?_⟩
  simpa only [Fintype.card_prod,Fintype.card_bool,rootBound] using
    (cost_le (ι × Bool) (energyCost_nonneg (Fintype.card ι) Q.card X (by positivity)))


end Model
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}

theorem root_eval {K : Type} [Field K] (σ : K →+* ℂ) {z : K} (hz : σ z = a)
    (hp : P₀.eval₂ (Int.castRingHom ℝ) a = 0) :
    P₀.eval₂ (Int.castRingHom K) z = 0 := by
  apply σ.injective
  rw [hom_eval₂,hz,map_zero]
  have hh := congrArg Complex.ofRealHom hp
  rw [hom_eval₂,map_zero] at hh
  convert hh using 2
  exact Subsingleton.elim _ _

theorem Root_clear (h : Root a H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H ∧ IsIntegral ℤ ((m:ℂ) * a) := by
  obtain ⟨p,hp,hz,hh⟩ := h
  refine ⟨p.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hh _
  have hu : aeval (a:ℂ) p = 0 := root_eval (RingHom.id ℂ) rfl hz
  have hi := isIntegral_leadingCoeff_smul _ _ hu
  rw [zsmul_eq_mul] at hi
  rcases Int.natAbs_eq p.leadingCoeff with h | h
  · rwa [h,Int.cast_natCast] at hi
  · rwa [h,Int.cast_neg,Int.cast_natCast,neg_mul,IsIntegral.neg_iff] at hi

theorem Root_conjugate (h : Root a H) {K : Type} [Field K] (σ τ : K →+* ℂ) {z : K}
    (hz : σ z = a) : ‖τ z‖ ≤ H+1 := by
  obtain ⟨p,hp,h₀,hh⟩ := h
  let q := p.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hr : q.IsRoot (τ z) := by
    unfold q
    rw [IsRoot,eval_map]
    have hu := congrArg τ (root_eval σ hz h₀)
    rw [hom_eval₂,map_zero] at hu
    convert hu using 2
    exact Subsingleton.elim _ _
  have hx := hr.norm_lt_cauchyBound hq
  have h₁ : (1:ℝ) ≤ ‖q.leadingCoeff‖ := by
    unfold q
    rw [leadingCoeff_map_of_injective hinj,
      Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have h₂ : (↑((range q.natDegree).sup fun i => ‖q.coeff i‖₊):ℝ) ≤ H := by
    have hh₀ := (abs_nonneg _).trans (hh 0)
    rw [← Real.coe_toNNReal H hh₀,NNReal.coe_le_coe]
    apply Finset.sup_le
    intro i _
    unfold q
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hh₀,coe_nnnorm,coeff_map,Int.coe_castRingHom,
      Complex.norm_intCast]
    exact hh _
  refine (NNReal.coe_le_coe.mpr hx.le).trans ?_
  rw [cauchyBound,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,coe_nnnorm]
  exact add_le_add_left ((div_le_self (by positivity) h₁).trans h₂) _
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}

def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H

theorem Capped.bound (h : Capped F x H) (hx : x ∈ F.K) (σ : F.K →+* ℂ) :
    ‖σ ⟨x,hx⟩‖ ≤ H := by
  obtain ⟨z, rfl, h⟩ := h
  exact h σ

theorem Capped.mem (h : Capped F x H) : x ∈ F.K := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property

theorem integral_I : IsIntegral ℤ Complex.I :=
  IsIntegral.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isIntegral_one.neg)

theorem cap_complex (hx : x ∈ F.K) (hr : Root x.re H) (hi : Root x.im H) :
    Capped F x (2*(H+1)) := by
  let L := algebraicClosure F.K ℂ
  have hm : x ∈ L := L.algebraMap_mem ⟨x,hx⟩
  have hm' : conj x ∈ L := L.algebraMap_mem ⟨_,F.stable x hx⟩
  have hi' : Complex.I ∈ L := mem_algebraicClosure_iff.mpr
    (IsIntegral.isAlgebraic (integral_I.tower_top (A := F.K)))
  have ht : (2:ℂ) ∈ L := by simpa using L.natCast_mem 2
  have hr' : (x.re:ℂ) ∈ L := by
    rw [Complex.re_eq_add_conj]
    exact L.div_mem (L.add_mem hm hm') ht
  have hs' : (x.im:ℂ) ∈ L := by
    rw [Complex.im_eq_sub_conj]
    exact L.div_mem (L.sub_mem hm hm') (L.mul_mem ht hi')
  let r : L := ⟨_,hr'⟩
  let s : L := ⟨_,hs'⟩
  let i : L := ⟨_,hi'⟩
  refine ⟨⟨x,hx⟩,rfl,fun σ => ?_⟩
  obtain ⟨τ,hτ⟩ := extend_to_complex (L := L) σ
  have hi₂ : i^2 = -1 := by
    apply L.val.injective
    rw [map_pow,map_neg,map_one]
    exact Complex.I_sq
  have hi₁ : ‖τ i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow,← map_pow,hi₂,map_neg,map_one,norm_neg,norm_one,one_pow]
  have he : algebraMap F.K L ⟨x,hx⟩ = r + s*i := by
    apply L.val.injective
    rw [map_add,map_mul]
    exact (Complex.re_add_im x).symm
  rw [← hτ,he,map_add,map_mul,two_mul]
  refine (norm_add_le _ _).trans (add_le_add (Root_conjugate hr L.val.toRingHom τ rfl) ?_)
  rw [norm_mul,hi₁,mul_one]
  exact Root_conjugate hi L.val.toRingHom τ rfl
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive
set_option linter.unusedSectionVars false

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}

theorem integral_mul_of_dvd {m n : ℕ} (hd : m ∣ n) (hx : IsIntegral ℤ ((m:ℂ)*x)) :
    IsIntegral ℤ ((n:ℂ)*x) := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.cast_mul,mul_comm _ (k:ℂ),mul_assoc]
  exact (isIntegral_natCast k).mul hx

theorem Capped.scale (h : Capped F x H) (n : ℕ) :
    Capped F ((n:ℂ)*x) (n*H) := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)

theorem Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_,rfl,fun σ => (hz σ).trans he⟩

theorem tuple_clear (hv : ∀ j, Root (split β j) H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H^(Fintype.card ι * 2) ∧
      ∀ i, IsIntegral ℤ ((m:ℂ)*β i) := by
  choose d hd h₁ h₂ using fun j => Root_clear (hv j)
  let m := ∏ i, d i
  refine ⟨m,prod_pos fun i _ => hd i,?_,fun i => ?_⟩
  · calc
      _ = ∏ i, (d i:ℝ) := by simp [m]
      _ ≤ ∏ _ : ι × Bool, H := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h₁ i
      _ = _ := by simp
  · have hs (j) : IsIntegral ℤ ((m:ℂ) * (split β j:ℂ)) :=
      integral_mul_of_dvd (dvd_prod_of_mem d (mem_univ _)) (h₂ j)
    have he := (hs (i,false)).add ((hs (i,true)).mul integral_I)
    rw [mul_assoc,← mul_add] at he
    exact (show (split β (i,false):ℂ) + (split β (i,true):ℂ)*Complex.I = β i from
      Complex.re_add_im _ ) ▸ he

theorem scale_tuple (hv : ∀ j, Root (split β j) H) (hh : 0 ≤ H) (hf : ∀ i, β i ∈ F.K) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, IsIntegral ℤ ((m:ℂ)*β i) ∧
      Capped F ((m:ℂ)*β i) (H^(Fintype.card ι*2) * (2*(H+1))) := by
  obtain ⟨m, hm, hm',ht⟩ := tuple_clear hv
  refine ⟨m,hm,fun i => ⟨ht i,?_⟩⟩
  have h := cap_complex (hf i) (hv (i,false)) (hv (i,true))
  exact (h.scale m).mono (mul_le_mul_of_nonneg_right hm' (by positivity))
end Erdos89.Progress

end
