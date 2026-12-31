module
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Independent functions with low-degree restrictions to graph lines

A bivariate polynomial of bidegree less than `(t,t)` that vanishes at
`2t` distinct points on each of `t` distinct lines vanishes identically.
First count roots over the field, then count the line polynomials as
roots over the integral domain of polynomials in the first variable.
-/

@[expose] public noncomputable section
namespace Polynomial
variable {ι K : Type*} [Field K]

/-- Functions on the indexed sample `(z,w)` that agree with a polynomial
of degree at most `d` in `z` on each graph line with slope and intercept
in `L`. Different lines may use different polynomials. -/
def lineRestriction (z w : ι → K) (L : Finset (K × K)) (d : ℕ) : Submodule K (ι → K) where
  carrier := {f | ∀ l ∈ L, ∃ p : K[X], p.natDegree ≤ d ∧
    ∀ i, w i = l.1 * z i + l.2 → f i = p.eval (z i)}
  zero_mem' _ _ := ⟨0, by simp, fun _ _ => eval_zero.symm⟩
  add_mem' := by
    intro f g hf hg l hl
    obtain ⟨p, hp, hfp⟩ := hf l hl
    obtain ⟨q, hq, hgq⟩ := hg l hl
    exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun i hi => by
      rw [Pi.add_apply, hfp i hi, hgq i hi, eval_add]⟩
  smul_mem' := by
    intro c f hf l hl
    obtain ⟨p, hp, hfp⟩ := hf l hl
    exact ⟨c • p, (natDegree_smul_le _ _).trans hp, fun i hi => by
      rw [Pi.smul_apply, hfp i hi, eval_smul]⟩

variable [DecidableEq K]

private def graphPoly (l : K × K) : K[X] := C l.1 * X + C l.2

omit [DecidableEq K] in
private theorem graphPoly_injective : Function.Injective (graphPoly (K := K)) := by
  intro l k h
  have h0 : l.2 = k.2 := by simpa [graphPoly] using congrArg (eval 0) h
  exact Prod.ext (by simpa [graphPoly, h0] using congrArg (eval 1) h) h0

private def boxEval (z w : ι → K) (t : ℕ) : (Fin t × Fin t → K) →ₗ[K] (ι → K) where
  toFun c i := ∑ j : Fin t, (ofFn t (fun k => c (j, k))).eval (z i) * w i ^ j.val
  map_add' c d := by
    funext i
    have hadd (j : Fin t) : (fun k => (c + d) (j, k)) =
        (fun k => c (j, k)) + (fun k => d (j, k)) := rfl
    simp only [hadd, map_add, eval_add, add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' a c := by
    funext i
    have hsmul (j : Fin t) : (fun k => (a • c) (j, k)) = a • (fun k => c (j, k)) := rfl
    simp only [hsmul, map_smul, eval_smul]
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

private def boxPoly {t : ℕ} (c : Fin t × Fin t → K) : K[X][X] :=
  ofFn t (fun j => ofFn t (fun k => c (j, k)))

private theorem graphDegree {t : ℕ} (ht : 1 ≤ t) (c : Fin t × Fin t → K) (l : K × K) :
    ((boxPoly c).eval (graphPoly l)).natDegree ≤ 2 * t - 1 := by
  have hl : (graphPoly l).natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le (natDegree_mul_le.trans (by simp)) (by simp)
  rw [boxPoly, ofFn_eq_sum_monomial, eval_finsetSum]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [eval_monomial]
  refine natDegree_mul_le.trans ?_
  have hp := ofFn_natDegree_lt ht (fun k => c (j, k))
  have hq : (graphPoly l ^ j.val).natDegree ≤ j.val :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hl).trans_eq (mul_one _))
  omega

private theorem graphEval {t : ℕ} (z w : ι → K) (c : Fin t × Fin t → K) (l : K × K)
    (i : ι) (hi : w i = l.1 * z i + l.2) :
    boxEval z w t c i = ((boxPoly c).eval (graphPoly l)).eval (z i) := by
  rw [boxPoly, ofFn_eq_sum_monomial, eval_finsetSum, eval_finsetSum]
  simp only [boxEval, LinearMap.coe_mk, AddHom.coe_mk, eval_monomial, eval_mul, eval_pow,
    graphPoly, eval_add, eval_C, eval_X, hi]

private theorem graphPoly_eq_zero [Fintype ι] (z w : ι → K)
    (hi : Function.Injective fun i => (z i, w i))
    {t : ℕ} (ht : 1 ≤ t) (c : Fin t × Fin t → K)
    (hc : boxEval z w t c = 0) (l : K × K)
    (hr : 2 * t ≤ (Finset.univ.filter fun i => w i = l.1 * z i + l.2).card) :
    (boxPoly c).eval (graphPoly l) = 0 := by
  let S := Finset.univ.filter fun i => w i = l.1 * z i + l.2
  have hm (i : S) : w i = l.1 * z i + l.2 := (Finset.mem_filter.mp i.property).2
  have hz : Function.Injective (fun i : S => z i) := by
    intro i j h
    apply Subtype.ext
    apply hi
    exact Prod.ext h (by change w i = w j; rw [hm i, hm j, show z i = z j from h])
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hz
  · intro i
    exact (graphEval z w c l i (hm i)).symm.trans (congrFun hc i)
  · rw [Fintype.card_coe]
    exact lt_of_le_of_lt (graphDegree ht c l) (lt_of_lt_of_le (by omega) hr)

/-- At least `t` distinct lines with `2t` sample points apiece give `t²`
independent functions of restriction degree at most `2t−1`. The sample may
have repeated first coordinates. -/
theorem sq_le_finrank_lineRestriction [Fintype ι] (z w : ι → K) (L : Finset (K × K))
    (t : ℕ) (hi : Function.Injective fun i => (z i, w i)) (hL : t ≤ L.card)
    (hr : ∀ l ∈ L, 2 * t ≤ (Finset.univ.filter fun i => w i = l.1 * z i + l.2).card) :
    t ^ 2 ≤ Module.finrank K (lineRestriction z w L (2 * t - 1)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  let T := (boxEval z w t).codRestrict (lineRestriction z w L (2 * t - 1))
    (fun c l _ => ⟨_, graphDegree ht c l, graphEval z w c l⟩)
  have hker (c : Fin t × Fin t → K) (hc : boxEval z w t c = 0) : c = 0 := by
    have hinj : Function.Injective (fun l : L => graphPoly l.val) :=
      graphPoly_injective.comp Subtype.val_injective
    have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (boxPoly c) hinj
      (fun l => graphPoly_eq_zero z w hi ht c hc l (hr l l.property))
      ((ofFn_natDegree_lt ht _).trans_le (hL.trans_eq (Fintype.card_coe L).symm))
    unfold boxPoly at he
    rw [← ofFn_zero t] at he
    have h := injective_ofFn t he
    funext p
    have hp := congrFun h p.1
    rw [Pi.zero_apply, ← ofFn_zero t] at hp
    exact congrFun (injective_ofFn t hp) p.2
  have hj : Function.Injective T := by
    intro c d h
    apply sub_eq_zero.mp
    apply hker
    exact congrArg Subtype.val (show T (c - d) = 0 by rw [map_sub, h, sub_self])
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq] using
    LinearMap.finrank_le_finrank_of_injective hj

end Polynomial
