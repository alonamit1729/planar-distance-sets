module

public import Erdos89.Welch
public import Erdos89.Motions

@[expose] public section

/-!
# Polynomial coordinates on a complex affine graph

The coordinates x^i y^j, 0 ≤ i,j < t, span a space of dimension t².
Their restriction to a line lies in dimension at most 2t. A proper
subspace can contain their values on many points of only a bounded
number of rich lines through each point.
-/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Beck

abbrev Idx (t : ℕ) := Fin t × Fin t
abbrev Space (t : ℕ) := EuclideanSpace ℂ (Idx t)

variable {t : ℕ}

def basis (t : ℕ) := (EuclideanSpace.basisFun (Idx t) ℂ).toBasis

theorem dim_space (t : ℕ) : Module.finrank ℂ (Space t) = t^2 := by
  rw [Module.finrank_eq_card_basis (basis t)]
  simp [Idx,sq]

def lift (t : ℕ) (x y : ℂ) : Space t :=
  ∑ i : Idx t, (x^i.1.val * y^i.2.val) • basis t i

def linePoly (g : Motion) (i : Idx t) : ℂ[X] := X^i.1.val * (C g.u * X+C g.v)^i.2.val

theorem line_degree (g : Motion) (i : Idx t) : (linePoly g i).natDegree < 2*t := by
  have h : (C g.u * X+C g.v).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      simp
    · simp
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow,natDegree_pow]
  have := Nat.mul_le_mul_left i.2.val h
  omega

@[simp] theorem line_eval (g : Motion) (i : Idx t) (x : ℂ) :
    (linePoly g i).eval x = x^i.1.val * (g.act x)^i.2.val := by
  simp [linePoly,Motion.act]

def col (t : ℕ) (g : Motion) (k : ℕ) : Space t :=
  ∑ i : Idx t, (linePoly g i).coeff k • basis t i

theorem expand (g : Motion) (x : ℂ) :
    lift t x (g.act x) = ∑ k ∈ range (2*t), x^k • col t g k := by
  unfold col lift
  simp_rw [Finset.smul_sum]
  rw [sum_comm (s:=range (2*t))]
  apply sum_congr rfl
  intro i _
  rw [← line_eval,eval_eq_sum_range' (line_degree g i),sum_smul]
  apply sum_congr rfl
  intro k _
  rw [smul_smul,mul_comm]

theorem line_space (A : Space t →ₗ[ℂ] Space t) (g : Motion) :
    ∃ W : Submodule ℂ (Space t), Module.finrank ℂ W ≤ 2*t ∧
      ∀ x : ℂ, direction (A (lift t x (g.act x))) ∈ W := by
  let S := (range (2*t)).image (fun k => A (col t g k))
  let W := Submodule.span ℂ (S : Set (Space t))
  have hs : S.card ≤ 2*t := card_image_le.trans (card_range _).le
  refine ⟨W,(finrank_span_finset_le_card _).trans hs,?_⟩
  intro x
  unfold direction
  apply W.smul_mem
  rw [expand,map_sum]
  apply W.sum_mem
  intro k hk
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hk))

def testPoly (a : Space t →ₗ[ℂ] ℂ) (g : Motion) :=
  ∑ i : Idx t, C (a (basis t i)) * linePoly g i

theorem test_degree (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (ht : 0 < t) :
    (testPoly a g).natDegree < 2*t := by
  apply lt_of_le_of_lt (b:=2*t-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  have := line_degree g i
  omega

theorem test_eval (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (x : ℂ) :
    (testPoly a g).eval x = a (lift t x (g.act x)) := by
  simp [testPoly,lift,eval_finsetSum,mul_comm]

theorem identically_zero (a : Space t →ₗ[ℂ] ℂ) (g : Motion)
    {S : Finset ℂ} (h : 2*t < S.card) (ht : 0 < t)
    (hS : ∀ x ∈ S, a (lift t x (g.act x)) = 0) (z : ℂ) : a (lift t z (g.act z)) = 0 := by
  have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (testPoly a g) S
    (fun x hx => by rw [test_eval,hS x hx]) ((test_degree a g ht).trans h)
  rw [← test_eval,he,eval_zero]

def series (f : Fin t → ℂ) : ℂ[X] := ∑ i, C (f i) * X^i.val

theorem series_degree (f : Fin t → ℂ) : (series f).natDegree ≤ t := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact i.isLt.le

theorem series_coeff {f : Fin t → ℂ} (h : series f = 0) (i : Fin t) : f i = 0 := by
  have hh := congrArg (fun p : ℂ[X] => p.coeff i.val) h
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    if_neg (fun e => hji (Fin.ext e.symm))),if_pos rfl] at hh
  exact hh

def rowPoly (a : Space t →ₗ[ℂ] ℂ) (j : Fin t) : ℂ[X] :=
  series (fun i => a (basis t (i,j)))

def vertical (a : Space t →ₗ[ℂ] ℂ) (x : ℂ) : ℂ[X] :=
  series (fun j => (rowPoly a j).eval x)

theorem vertical_eval (a : Space t →ₗ[ℂ] ℂ) (x y : ℂ) :
    (vertical a x).eval y = a (lift t x y) := by
  simp only [vertical,rowPoly,series,lift,eval_finsetSum,eval_mul,eval_C,eval_pow,
    eval_X,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
  rw [sum_comm (f:= fun i : Fin t => fun j : Fin t =>
    x^i.val * y^j.val * a (basis t (i,j)))]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem few_lines_through (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0)
    {x y : ℂ} (G : Finset Motion) (hg : ∀ g ∈ G, g.act x = y)
    (hz : ∀ g ∈ G, ∀ z, a (lift t z (g.act z)) = 0) : G.card ≤ t := by
  by_contra! ht
  have hv (z : ℂ) (hzx : z ≠ x) : vertical a z = 0 := by
    let f (g : G) := g.val.act z
    have hinj : Function.Injective f := by
      intro g h he
      exact Subtype.ext (Motion.eq_of_agree hzx he
        ((hg g.val g.property).trans (hg h.val h.property).symm))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro g
      rw [vertical_eval]
      exact hz _ g.property z
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (series_degree _) ht
  have hr (j : Fin t) : rowPoly a j = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton x).infinite_compl.mono
    intro z hzx
    rw [Set.mem_ofPred,eval_zero]
    exact series_coeff (hv z hzx) j
  apply ha
  apply (basis t).ext
  rintro ⟨i,j⟩
  exact series_coeff (hr j) i

end Erdos89.Beck
