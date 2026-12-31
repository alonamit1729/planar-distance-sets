/-
Section 20.1 of Price's manuscript (Hexagon 2612.03581v1), second part: the rational
specializations of the moving product.

"20.1. Rational specializations. For each of at most `m` choices of `j`, consider the system
                         `M(c, d₁) = Q(T),   c_j = 1.`                         (20.4)
For an actual factorization take `c = w/w_j`, `d₁ = w_j w′` where `w_j ≠ 0`. Write the coordinates
in the rational basis of `k` from §19.2, using separate rational variables for each basis
coefficient, with one common `T`. [...] In each complexified fiber the embedding matrix effects an
invertible change of variables to the product of systems (20.4), one for each embedding of `k`.
Indeed it takes multiplication in the rational basis to coordinatewise multiplication. Each
embedded system has finite fibers by §19.4 and independence in (20.1). Thus all solutions in each
fiber are isolated."

"Thus for all remaining integer parameters every rational coordinate of an actual solution comes
from some factor linear in `Y`, giving a rational function. Combining them gives at most
`e^{O((m′)²)}` candidate tuples of functions in `k(T)`, with numerator and denominator degrees
`≤ e^{O(m′)}`. For each tuple failing (20.4) identically as a system, in the sense of not
satisfying the system over `k(T)`, discard the zeros of one nonzero residual equation after
clearing denominators. There are at most `e^{O(m′)}` per tuple. These omissions and all
denominator zeros fit (20.2). We have proved that every solution of interest outside the
exceptions specializes a rational-function solution of (20.4)."

Here the moving product is any bilinear map `M(c, d)_u = ∑_{i,j} μ_{ij}(u) c_i d_j` over `k` on
vectors supported on a set `S` of indices, with no zero divisors through every embedding of `k`
(Lemma 19.1, `ZeroDivisors.lean`), and `Q(T)` is any vector of polynomials of degree at most `4`
that vanishes at no complex `T` through any embedding. The system (20.4) becomes a quadratic
system over `k` in the unknowns `(c, d)`, with the support conditions and the normalization
`c_{j₀} = 1` as linear equations. Its complex fibers are finite, so the elimination of Section
19.1 with the Weil restriction (`Elimination.lean`) and the specialization of one coordinate
(`FactorBounds.lean`) apply to each rational coordinate. A candidate tuple is kept with a common
denominator, `c̃_i(T) = 𝔄(T) ∑_β y_{i,β}(T) ω_β` with `y_{i,β} = −P_{i,β}(T)/A_{i,β}(T)` and
`𝔄 = ∏ A_{i,β}`, so that it is a vector of polynomials. The count of exceptions,
`exp(C (N + 1)²) (1 + log W + log 2B)^{11} √B` with `N` the number of rational unknowns of one
factor and `W` the bound for the cleared rational coefficients, is of the form
`e^{O((m′)⁴)} (1 + h)^{O(1)} B^{1/2}` of (20.2).

* `finite_supported_fiber`: the fibers of a bilinear map without zero divisors on vectors
  supported on `S`, normalized by `c_{j₀} = 1`, are finite (Section 19.4).
* `mpQ`, `mpL`, `mpC`, `quadEvalk_mp_iff`, `quadEvalσ_mp_iff`: **the system (20.4)** as a
  quadratic system, over `k` and through an embedding `σ`.
* `finite_mp_fibre`: its complex fibers are finite ("each embedded system has finite fibers").
* `candDen`, `candVec`, `candVec_eval`: a candidate tuple, as polynomial vectors with a common
  denominator, and its value at an integer `t`.
* `candRes`, `candRes_eval`, `intRoots`, `card_intRoots_le`: the residual equations and their
  integer zeros.
* `mp_coord_arith`, `mp_total_arith`: the arithmetic of the count.
* `exists_moving_specializations`: **the conclusion of Section 20.1**: outside the exceptional
  integers, every solution of (20.4) specializes one of finitely many polynomial solutions of
  (20.4) over `k[T]`, with nonzero denominators at `t`.
-/
import ArithmeticRigidity.AssertionB.Elimination
import ArithmeticRigidity.AssertionB.FactorBounds
import ArithmeticRigidity.AssertionB.FiniteFibers

open Finset Polynomial Module
open scoped Polynomial.Bivariate

namespace ArithmeticRigidity.AssertionB

section Supported

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
theorem sum_eq_sum_subtype {M : Type*} [AddCommMonoid M] (S : Finset ι) (g : ι → M)
    (hg : ∀ i ∉ S, g i = 0) : ∑ i, g i = ∑ i : S, g i := by
  rw [Finset.sum_coe_sort S g]
  exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hg i hi).symm

/-- The extension by zero of a vector on `S`. -/
def extZero (S : Finset ι) (c : S → ℂ) : ι → ℂ := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0

omit [Fintype ι] in
theorem extZero_of_not_mem (S : Finset ι) (c : S → ℂ) {i : ι} (hi : i ∉ S) :
    extZero S c i = 0 := by simp [extZero, hi]

omit [Fintype ι] in
theorem extZero_val (S : Finset ι) (c : S → ℂ) (i : S) : extZero S c i = c i := by
  simp [extZero, i.2]

omit [Fintype κ] in
theorem bil_extZero (S : Finset ι) (μ : ι → ι → κ → ℂ) (c d : S → ℂ) :
    bil μ (extZero S c) (extZero S d) = bil (fun i j : S => μ i j) c d := by
  funext l
  simp only [bil]
  rw [sum_eq_sum_subtype S _ fun i hi => by
    simp [extZero_of_not_mem S c hi]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_eq_sum_subtype S _ fun j hj => by simp [extZero_of_not_mem S d hj]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extZero_val, extZero_val]

/-- **Finite fibers for supported vectors (Section 19.4)**: if the bilinear map has no zero
divisors among vectors supported on `S`, then the pairs of vectors supported on `S` with a
prescribed nonzero product and the first factor normalized at `j₀ ∈ S` are finitely many. -/
theorem finite_supported_fiber (S : Finset ι) (μ : ι → ι → κ → ℂ)
    (hμ : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) → bil μ c d = 0 →
      c = 0 ∨ d = 0) (f : κ → ℂ) (hf : f ≠ 0) {j₀ : ι} (hj₀ : j₀ ∈ S) :
    {p : (ι → ℂ) × (ι → ℂ) | (∀ i ∉ S, p.1 i = 0) ∧ (∀ i ∉ S, p.2 i = 0) ∧ p.1 j₀ = 1 ∧
      bil μ p.1 p.2 = f}.Finite := by
  have hμ' : ∀ c d : S → ℂ, bil (fun i j : S => μ i j) c d = 0 → c = 0 ∨ d = 0 := by
    intro c d h
    rw [← bil_extZero] at h
    rcases hμ _ _ (fun i hi => extZero_of_not_mem S c hi) (fun i hi => extZero_of_not_mem S d hi)
      h with h1 | h1
    · left
      funext i
      have h2 := congrFun h1 (i : ι)
      rw [Pi.zero_apply, extZero_val] at h2
      exact h2
    · right
      funext i
      have h2 := congrFun h1 (i : ι)
      rw [Pi.zero_apply, extZero_val] at h2
      exact h2
  have hfin := finite_fiber (fun i j : S => μ i j) hμ' f hf ⟨j₀, hj₀⟩
  refine Set.Finite.of_finite_image (f := fun p => ((fun i : S => p.1 i), (fun i : S => p.2 i)))
    (hfin.subset ?_) ?_
  · rintro _ ⟨p, ⟨hp1, hp2, hp3, hp4⟩, rfl⟩
    refine ⟨hp3, ?_⟩
    rw [← hp4, ← bil_extZero]
    congr 1 <;> funext i <;> by_cases hi : i ∈ S
    · simp [extZero, hi]
    · rw [extZero_of_not_mem S _ hi, hp1 i hi]
    · simp [extZero, hi]
    · rw [extZero_of_not_mem S _ hi, hp2 i hi]
  · rintro ⟨c, d⟩ ⟨hc, hd, -, -⟩ ⟨c', d'⟩ ⟨hc', hd', -, -⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Prod.mk.injEq]
    constructor
    · funext i
      by_cases hi : i ∈ S
      · exact congrFun h1 ⟨i, hi⟩
      · exact (hc i hi).trans (hc' i hi).symm
    · funext i
      by_cases hi : i ∈ S
      · exact congrFun h2 ⟨i, hi⟩
      · exact (hd i hi).trans (hd' i hi).symm

end Supported


/-! ### The system (20.4) -/

section System

variable {k : Type*} [Field k] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The quadratic part of the system (20.4): `M(c, d)_u = ∑_{i,j} μ_{i,j,u} c_i d_j`, in the
unknowns `c` (left copy of `ι`) and `d` (right copy). -/
def mpQ (μ : ι → ι → κ → k) : κ ⊕ Option (ι ⊕ ι) → ι ⊕ ι → ι ⊕ ι → k
  | Sum.inl u, Sum.inl i, Sum.inr j => μ i j u
  | _, _, _ => 0

/-- The linear part of the system (20.4): the normalization `c_{j₀} = 1` and the supports. -/
def mpL (S : Finset ι) (j₀ : ι) : κ ⊕ Option (ι ⊕ ι) → ι ⊕ ι → k
  | Sum.inr none, a => if a = Sum.inl j₀ then 1 else 0
  | Sum.inr (some (Sum.inl i)), a => if a = Sum.inl i ∧ i ∉ S then 1 else 0
  | Sum.inr (some (Sum.inr i)), a => if a = Sum.inr i ∧ i ∉ S then 1 else 0
  | Sum.inl _, _ => 0

/-- The constant terms of the system (20.4): `−Q_u(T)` and `−1`. -/
noncomputable def mpC (Q : κ → k[X]) : κ ⊕ Option (ι ⊕ ι) → k[X]
  | Sum.inl u => -Q u
  | Sum.inr none => -1
  | Sum.inr (some _) => 0

variable (μ : ι → ι → κ → k) (S : Finset ι) (j₀ : ι) (Q : κ → k[X])

omit [DecidableEq ι] [Fintype κ] in
theorem sum_mpQ {R : Type*} [CommRing R] (f : k →+* R) (u : κ) (z : ι ⊕ ι → R) :
    ∑ a, ∑ b, f (mpQ μ (Sum.inl u) a b) * (z a * z b) =
      ∑ i, ∑ j, f (μ i j u) * (z (Sum.inl i) * z (Sum.inr j)) := by
  simp [Fintype.sum_sum_type, mpQ]

omit [DecidableEq ι] [Fintype κ] in
theorem sum_mpQ_inr {R : Type*} [CommRing R] (f : k →+* R) (o : Option (ι ⊕ ι)) (z : ι ⊕ ι → R) :
    ∑ a, ∑ b, f (mpQ μ (Sum.inr o) a b) * (z a * z b) = 0 := by
  simp [mpQ]

omit [Fintype κ] in
theorem sum_mpL {R : Type*} [CommRing R] (f : k →+* R) (e : κ ⊕ Option (ι ⊕ ι)) (z : ι ⊕ ι → R) :
    ∑ a, f (mpL S j₀ e a) * z a = match e with
      | Sum.inr none => z (Sum.inl j₀)
      | Sum.inr (some (Sum.inl i)) => if i ∈ S then 0 else z (Sum.inl i)
      | Sum.inr (some (Sum.inr i)) => if i ∈ S then 0 else z (Sum.inr i)
      | Sum.inl _ => 0 := by
  rcases e with u | _ | i | i
  · simp [mpL]
  · simp [mpL]
  · by_cases hi : i ∈ S <;> simp [mpL, hi]
  · by_cases hi : i ∈ S <;> simp [mpL, hi]

omit [Fintype κ] in
/-- The system (20.4) through an embedding `σ`: `M^σ(c, d) = Q^σ(t)`, `c_{j₀} = 1`, and `c`, `d`
supported on `S`. -/
theorem quadEvalσ_mp_iff (σ : k →+* ℂ) (t : ℂ) (c d : ι → ℂ) :
    (∀ e, quadEvalσ σ (mpQ μ) (mpL S j₀) (mpC Q) t (Sum.elim c d) e = 0) ↔
      (∀ i ∉ S, c i = 0) ∧ (∀ i ∉ S, d i = 0) ∧ c j₀ = 1 ∧
        bil (fun i j u => σ (μ i j u)) c d = fun u => (Q u).eval₂ σ t := by
  have hval : ∀ e, quadEvalσ σ (mpQ μ) (mpL S j₀) (mpC Q) t (Sum.elim c d) e =
      match e with
      | Sum.inl u => bil (fun i j u => σ (μ i j u)) c d u - (Q u).eval₂ σ t
      | Sum.inr none => c j₀ - 1
      | Sum.inr (some (Sum.inl i)) => if i ∈ S then 0 else c i
      | Sum.inr (some (Sum.inr i)) => if i ∈ S then 0 else d i := by
    intro e
    rw [quadEvalσ, sum_mpL]
    rcases e with u | _ | i | i
    · rw [sum_mpQ]
      simp [bil, mpC, eval₂_neg, sub_eq_add_neg]
    · rw [sum_mpQ_inr]
      simp [mpC, sub_eq_add_neg]
    · rw [sum_mpQ_inr]
      simp [mpC]
    · rw [sum_mpQ_inr]
      simp [mpC]
  simp only [hval]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
    · have := h (Sum.inr (some (Sum.inl i)))
      simpa [hi] using this
    · have := h (Sum.inr (some (Sum.inr i)))
      simpa [hi] using this
    · have := h (Sum.inr none)
      simpa [sub_eq_zero] using this
    · funext u
      have := h (Sum.inl u)
      simpa [sub_eq_zero] using this
  · rintro ⟨hc, hd, h1, hM⟩ e
    rcases e with u | _ | i | i
    · simp [hM]
    · simp [h1]
    · by_cases hi : i ∈ S <;> simp [hi, hc]
    · by_cases hi : i ∈ S <;> simp [hi, hd]

omit [Fintype κ] in
/-- The system (20.4) over `k`. -/
theorem quadEvalk_mp_iff (t : k) (c d : ι → k) :
    (∀ e, quadEvalk (mpQ μ) (mpL S j₀) (mpC Q) t (Sum.elim c d) e = 0) ↔
      (∀ i ∉ S, c i = 0) ∧ (∀ i ∉ S, d i = 0) ∧ c j₀ = 1 ∧
        ∀ u, ∑ i, ∑ j, μ i j u * (c i * d j) = (Q u).eval t := by
  have hval : ∀ e, quadEvalk (mpQ μ) (mpL S j₀) (mpC Q) t (Sum.elim c d) e =
      match e with
      | Sum.inl u => ∑ i, ∑ j, μ i j u * (c i * d j) - (Q u).eval t
      | Sum.inr none => c j₀ - 1
      | Sum.inr (some (Sum.inl i)) => if i ∈ S then 0 else c i
      | Sum.inr (some (Sum.inr i)) => if i ∈ S then 0 else d i := by
    intro e
    have h1 := sum_mpL S j₀ (RingHom.id k) e (Sum.elim c d)
    simp only [RingHom.id_apply] at h1
    rw [quadEvalk, h1]
    rcases e with u | _ | i | i
    · have h2 := sum_mpQ μ (RingHom.id k) u (Sum.elim c d)
      simp only [RingHom.id_apply] at h2
      rw [h2]
      simp [mpC, sub_eq_add_neg]
    · have h2 := sum_mpQ_inr μ (RingHom.id k) none (Sum.elim c d)
      simp only [RingHom.id_apply] at h2
      rw [h2]
      simp [mpC, sub_eq_add_neg]
    · have h2 := sum_mpQ_inr μ (RingHom.id k) (some (Sum.inl i)) (Sum.elim c d)
      simp only [RingHom.id_apply] at h2
      rw [h2]
      simp [mpC]
    · have h2 := sum_mpQ_inr μ (RingHom.id k) (some (Sum.inr i)) (Sum.elim c d)
      simp only [RingHom.id_apply] at h2
      rw [h2]
      simp [mpC]
  simp only [hval]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun u => ?_⟩
    · have := h (Sum.inr (some (Sum.inl i)))
      simpa [hi] using this
    · have := h (Sum.inr (some (Sum.inr i)))
      simpa [hi] using this
    · have := h (Sum.inr none)
      simpa [sub_eq_zero] using this
    · have := h (Sum.inl u)
      simpa [sub_eq_zero] using this
  · rintro ⟨hc, hd, h1, hM⟩ e
    rcases e with u | _ | i | i
    · simp [hM]
    · simp [h1]
    · by_cases hi : i ∈ S <;> simp [hi, hc]
    · by_cases hi : i ∈ S <;> simp [hi, hd]

/-- **The fibers of the system (20.4) are finite** (Section 20.1, "Each embedded system has finite
fibers by §19.4 and independence in (20.1)"), when the bilinear map has no zero divisors on
vectors supported on `S` and `Q^σ(t) ≠ 0`. -/
theorem finite_mp_fibre (σ : k →+* ℂ) (hj₀ : j₀ ∈ S)
    (hzd : ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0) (t : ℂ)
    (hQ : (fun u => (Q u).eval₂ σ t) ≠ 0) :
    {z : ι ⊕ ι → ℂ | ∀ e, quadEvalσ σ (mpQ μ) (mpL S j₀) (mpC Q) t z e = 0}.Finite := by
  have hfin := finite_supported_fiber S (fun i j u => σ (μ i j u)) hzd _ hQ hj₀
  refine Set.Finite.of_finite_image (f := fun z => (fun i => z (Sum.inl i), fun i => z (Sum.inr i)))
    (hfin.subset ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z = Sum.elim (fun i => z (Sum.inl i)) (fun i => z (Sum.inr i)) := by
      funext a; rcases a with i | i <;> rfl
    rw [hz'] at hz
    exact (quadEvalσ_mp_iff μ S j₀ Q σ t _ _).1 hz
  · intro z _ z' _ h
    simp only [Prod.mk.injEq] at h
    funext a
    rcases a with i | i
    · exact congrFun h.1 i
    · exact congrFun h.2 i

end System


/-! ### Candidate tuples -/

section Candidates

variable {k : Type*} [Field k] [CharZero k] {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  [DecidableEq J]

/-- The common denominator `𝔄(T) = ∏ A_a(T)` of a candidate tuple. -/
noncomputable def candDen (A : ι × J → ℤ[X]) : k[X] := (∏ a, A a).map (Int.castRingHom k)

/-- The polynomial vector of a candidate tuple: the coordinate `i` of `𝔄(T) ∑_β y_{i,β} ω_β` for
`y_{i,β} = −P_{i,β}(T)/A_{i,β}(T)`, set to zero off `S`. -/
noncomputable def candVec (S : Finset ι) (ω : J → k) (A P : ι × J → ℤ[X]) (i : ι) : k[X] :=
  if i ∈ S then ∑ β, Polynomial.C (ω β) *
    ((-(P (i, β)) * ∏ a ∈ univ.erase (i, β), A a).map (Int.castRingHom k)) else 0

/-- A rational-function solution value: if `A_a(t) ≠ 0` and `y_a = −P_a(t)/A_a(t)` for all `a`,
then the vector `∑_β y_{i,β} ω_β` (supported on `S`) is `c̃(t)/𝔄(t)`. -/
theorem candVec_eval (S : Finset ι) (ω : J → k) (A P : ι × J → ℤ[X]) (t : ℤ) (y : ι × J → ℚ)
    (hA : ∀ a, (A a).eval t ≠ 0)
    (hy : ∀ a, y a = -(((P a).eval t : ℤ) : ℚ) / (((A a).eval t : ℤ) : ℚ))
    (c : ι → k) (hc : ∀ i, c i = if i ∈ S then ∑ β, (y (i, β) : k) * ω β else 0) (i : ι) :
    (candDen A).eval (t : k) * c i = (candVec S ω A P i).eval (t : k) := by
  have hev : ∀ p : ℤ[X], (p.map (Int.castRingHom k)).eval (t : k) = ((p.eval t : ℤ) : k) := by
    intro p
    rw [eval_map, ← eq_intCast (Int.castRingHom k) t, eval₂_at_apply, eq_intCast]
  rw [hc i, candVec]
  split_ifs with hi
  · rw [Finset.mul_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [eval_mul, eval_C, hev, candDen, hev, eval_mul, eval_neg, eval_prod]
    have h1 : ∏ a, (A a).eval t = (∏ a ∈ univ.erase (i, β), (A a).eval t) * (A (i, β)).eval t :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
    rw [h1, hy (i, β)]
    have h2 : (((A (i, β)).eval t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hA (i, β)
    have h3 : (((A (i, β)).eval t : ℤ) : k) ≠ 0 := by exact_mod_cast hA (i, β)
    push_cast
    field_simp
    rw [eval_prod]
    push_cast
    ring
  · rw [mul_zero, eval_zero]

omit [DecidableEq ι] [DecidableEq J] in
theorem candDen_ne_zero {A : ι × J → ℤ[X]} (hA : ∀ a, A a ≠ 0) : (candDen A : k[X]) ≠ 0 := by
  rw [candDen, Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]
  exact Finset.prod_ne_zero_iff.2 fun a _ => hA a

omit [CharZero k] [DecidableEq ι] [DecidableEq J] in
theorem candDen_eval (A : ι × J → ℤ[X]) (t : ℤ) :
    (candDen A : k[X]).eval (t : k) = ((∏ a, (A a).eval t : ℤ) : k) := by
  rw [candDen, eval_map, ← eq_intCast (Int.castRingHom k) t, eval₂_at_apply, eq_intCast, eval_prod]

omit [CharZero k] [DecidableEq ι] [DecidableEq J] in
theorem natDegree_candDen_le {A : ι × J → ℤ[X]} {E : ℕ} (hA : ∀ a, (A a).natDegree ≤ E) :
    (candDen A : k[X]).natDegree ≤ Fintype.card (ι × J) * E := by
  refine natDegree_map_le.trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ a, (A a).natDegree ≤ ∑ _a : ι × J, E := Finset.sum_le_sum fun a _ => hA a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [CharZero k] in
theorem natDegree_candVec_le (S : Finset ι) (ω : J → k) {A P : ι × J → ℤ[X]} {E Pd : ℕ}
    (hA : ∀ a, (A a).natDegree ≤ E) (hP : ∀ a, (P a).natDegree ≤ Pd) (i : ι) :
    (candVec S ω A P i).natDegree ≤ Pd + Fintype.card (ι × J) * E := by
  rw [candVec]
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun β _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ((natDegree_mul_le).trans ?_))
    rw [natDegree_neg]
    refine Nat.add_le_add (hP _) ((natDegree_prod_le _ _).trans ?_)
    calc ∑ a ∈ univ.erase (i, β), (A a).natDegree ≤ ∑ _a ∈ univ.erase (i, β), E :=
          Finset.sum_le_sum fun a _ => hA a
      _ ≤ ∑ _a : ι × J, E := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · rw [natDegree_zero]; exact Nat.zero_le _

end Candidates

section Residual

variable {k : Type*} [Field k] [CharZero k] {ι κ : Type*} [Fintype ι]

/-- The residual `M(c̃, d̃) − 𝔄_c 𝔄_d Q` of a candidate in the equation `u`. -/
noncomputable def candRes (μ : ι → ι → κ → k) (Q : κ → k[X]) (cv dv : ι → k[X]) (Dc Dd : k[X])
    (u : κ) : k[X] :=
  ∑ i, ∑ j, Polynomial.C (μ i j u) * (cv i * dv j) - Dc * Dd * Q u

omit [CharZero k] in
theorem candRes_eval (μ : ι → ι → κ → k) (Q : κ → k[X]) (cv dv : ι → k[X]) (Dc Dd : k[X]) (u : κ)
    (t : k) (c d : ι → k) (hc : ∀ i, Dc.eval t * c i = (cv i).eval t)
    (hd : ∀ i, Dd.eval t * d i = (dv i).eval t) :
    (candRes μ Q cv dv Dc Dd u).eval t =
      Dc.eval t * Dd.eval t * (∑ i, ∑ j, μ i j u * (c i * d j) - (Q u).eval t) := by
  simp only [candRes, eval_sub, eval_finsetSum, eval_mul, eval_C, ← hc, ← hd]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [CharZero k] in
theorem natDegree_candRes_le (μ : ι → ι → κ → k) (Q : κ → k[X]) {cv dv : ι → k[X]} {Dc Dd : k[X]}
    {n m : ℕ} (hcv : ∀ i, (cv i).natDegree ≤ n) (hdv : ∀ i, (dv i).natDegree ≤ n)
    (hDc : Dc.natDegree ≤ m) (hDd : Dd.natDegree ≤ m) (hQ : ∀ u, (Q u).natDegree ≤ 4) (u : κ) :
    (candRes μ Q cv dv Dc Dd u).natDegree ≤ 2 * n + 2 * m + 4 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _
      fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := hcv i
    have := hdv j
    omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_mul_le (p := Dc) (q := Dd)
    have := hQ u
    omega

variable [DecidableEq k]

/-- The integers `t` with `r(t) = 0`. -/
noncomputable def intRoots (r : k[X]) : Finset ℤ :=
  r.roots.toFinset.preimage (fun t : ℤ => (t : k)) (Int.cast_injective.injOn)

theorem mem_intRoots {r : k[X]} (hr : r ≠ 0) {t : ℤ} : t ∈ intRoots r ↔ r.eval (t : k) = 0 := by
  rw [intRoots, Finset.mem_preimage, Multiset.mem_toFinset, mem_roots hr, IsRoot.def]

theorem card_intRoots_le (r : k[X]) : #(intRoots r) ≤ r.natDegree := by
  refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : k)) (fun t ht => ?_)
    (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans (card_roots' r))
  rw [intRoots, Finset.mem_coe, Finset.mem_preimage] at ht
  exact ht

end Residual


/-! ### The count of exceptional parameters -/

/-- The bound for one coordinate (Section 20.3 applied to one specialized factor), with the degrees
and heights of Section 20.1 inserted. -/
theorem mp_coord_arith {K Λ lW lB s : ℝ} (hK : 0 ≤ K) (hΛ : 1 ≤ Λ) (hlW : 0 ≤ lW) (hlB : 0 ≤ lB)
    (hs : 1 ≤ s) {l E : ℕ} (hl : (l : ℝ) ≤ Λ) (hE : (E : ℝ) ≤ Λ) :
    (E : ℝ) + l * (K * (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * (Λ * (1 + lW)) + lB) ^ 11 * s)
      ≤ Λ * (1 + 6 ^ 11 * K) * (Λ + 1) ^ 44 * (1 + lW + lB) ^ 11 * s := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + lW + lB := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Λ + 1) ^ 4 := ⟨_, rfl⟩
  rw [← hL]
  have hL1 : 1 ≤ L := by linarith
  have hΛ1 : 1 ≤ (Λ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hsq : Λ ^ 2 ≤ P := by
    have h1 : Λ ^ 2 ≤ (Λ + 1) ^ 2 := by gcongr; linarith
    have h2 : (Λ + 1) ^ 2 ≤ ((Λ + 1) ^ 2) ^ 2 := by
      rw [sq ((Λ + 1) ^ 2)]; exact le_mul_of_one_le_left (by positivity) hΛ1
    rw [hP]
    calc Λ ^ 2 ≤ ((Λ + 1) ^ 2) ^ 2 := h1.trans h2
      _ = (Λ + 1) ^ 4 := by rw [← pow_mul]
  have a1 : (((l : ℝ) + 1) * (E + 1)) ^ 2 ≤ P := by
    have h1 : ((l : ℝ) + 1) * (E + 1) ≤ (Λ + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw [hP]
    calc (((l : ℝ) + 1) * (E + 1)) ^ 2 ≤ ((Λ + 1) ^ 2) ^ 2 := by gcongr
      _ = (Λ + 1) ^ 4 := by rw [← pow_mul]
  have a2 : (l : ℝ) * (Λ * (1 + lW)) ≤ P * (1 + lW) := by
    have : (l : ℝ) * Λ ≤ Λ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hl hΛ0
    calc (l : ℝ) * (Λ * (1 + lW)) = (l * Λ) * (1 + lW) := by ring
      _ ≤ P * (1 + lW) := by gcongr; exact this.trans hsq
  have hin : 1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * (Λ * (1 + lW)) + lB ≤ 6 * P * L := by
    have b1 : (1 : ℝ) ≤ P * L := one_le_mul_of_one_le_of_one_le hP1 hL1
    have b2 : P ≤ P * L := le_mul_of_one_le_right (by linarith) hL1
    have b3 : lB ≤ P * lB := le_mul_of_one_le_left hlB hP1
    have b4 : P * L = P * (1 + lW) + P * lB := by rw [hL]; ring
    linarith
  have hin0 : 0 ≤ 1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * (Λ * (1 + lW)) + lB := by positivity
  have hU1' : 1 ≤ (Λ + 1) ^ 44 := one_le_pow₀ (by linarith)
  have hs0 : 0 ≤ s := by linarith
  have hV0 : 0 ≤ (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * (Λ * (1 + lW)) + lB) ^ 11 :=
    pow_nonneg hin0 11
  have hpow : (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * (Λ * (1 + lW)) + lB) ^ 11 ≤
      6 ^ 11 * (Λ + 1) ^ 44 * L ^ 11 := by
    calc _ ≤ (6 * P * L) ^ 11 := pow_le_pow_left₀ hin0 hin 11
      _ = 6 ^ 11 * P ^ 11 * L ^ 11 := by rw [mul_pow, mul_pow]
      _ = 6 ^ 11 * (Λ + 1) ^ 44 * L ^ 11 := by rw [hP, ← pow_mul]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (Λ + 1) ^ 44 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ,
      V = (1 + 4 * (((l : ℝ) + 1) * (E + 1)) ^ 2 + l * (Λ * (1 + lW)) + lB) ^ 11 :=
    ⟨_, rfl⟩
  rw [← hU, ← hV]
  rw [← hU, ← hV] at hpow
  rw [← hV] at hV0
  rw [← hU] at hU1'
  clear hU hV
  have hQ1 : 1 ≤ U * L ^ 11 * s :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU1' (one_le_pow₀ hL1)) hs
  have hinner : K * V * s ≤ K * (6 ^ 11 * U * L ^ 11) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK) hs0
  have hl' : (l : ℝ) * (K * V * s) ≤ Λ * (K * (6 ^ 11 * U * L ^ 11) * s) :=
    mul_le_mul hl hinner (mul_nonneg (mul_nonneg hK hV0) hs0) hΛ0
  have hE' : (E : ℝ) ≤ Λ * (U * L ^ 11 * s) := hE.trans (le_mul_of_one_le_right hΛ0 hQ1)
  calc (E : ℝ) + l * (K * V * s) ≤ Λ * (U * L ^ 11 * s) + Λ * (K * (6 ^ 11 * U * L ^ 11) * s) :=
        add_le_add hE' hl'
    _ = Λ * (1 + 6 ^ 11 * K) * U * L ^ 11 * s := by ring

/-- The total count of exceptional parameters: the coordinates and the residuals. -/
theorem mp_total_arith {C₁ K : ℝ} (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (N : ℕ) {Lp s : ℝ} (hLp : 1 ≤ Lp)
    (hs : 1 ≤ s) :
    (N : ℝ) * (Real.exp (C₁ * (N + 1)) * (1 + K) * (Real.exp (C₁ * (N + 1)) + 1) ^ 44 * Lp * s) +
      Real.exp (C₁ * (N + 1)) ^ N * (1 + ((N : ℝ) + 1) ^ 2) *
        (2 * Real.exp (C₁ * (N + 1)) ^ 2 + 4 * N * Real.exp (C₁ * (N + 1)) + 4) ≤
      Real.exp ((46 + 45 * C₁ + K) * ((N : ℝ) + 1) ^ 2) * Lp * s := by
  set x : ℝ := (N : ℝ) + 1 with hx
  set Λ : ℝ := Real.exp (C₁ * x) with hΛ
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hN : (N : ℝ) ≤ x := by rw [hx]; linarith
  have hΛ1 : 1 ≤ Λ := Real.one_le_exp (by positivity)
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hx2 : 1 ≤ x ^ 2 := le_trans hx1 hxx
  have hLs : 1 ≤ Lp * s := one_le_mul_of_one_le_of_one_le hLp hs
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hC₁x : C₁ * x ≤ C₁ * x ^ 2 := mul_le_mul_of_nonneg_left hxx hC₁
  have hKx : K * 1 ≤ K * x ^ 2 := mul_le_mul_of_nonneg_left hx2 hK
  have hA : 0 ≤ 45 + 45 * C₁ + K := by positivity
  -- the residuals
  have f1 : Λ ^ N ≤ Real.exp (C₁ * x ^ 2) := by
    rw [hΛ, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    have h1 : (N : ℝ) * (C₁ * x) ≤ x * (C₁ * x) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : x * (C₁ * x) = C₁ * x ^ 2 := by ring
    linarith only [h1, h2]
  have f2 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith only [Real.add_one_le_exp (x ^ 2)]
  have f3 : 2 * Λ ^ 2 + 4 * N * Λ + 4 ≤ Real.exp (4 + x + 2 * C₁ * x) := by
    have k1 : Λ ≤ Λ ^ 2 := by nlinarith
    have k2 : (N : ℝ) * Λ ≤ x * Λ ^ 2 := by
      calc (N : ℝ) * Λ ≤ x * Λ := by gcongr
        _ ≤ x * Λ ^ 2 := by gcongr
    have k3 : 1 ≤ x * Λ ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hΛ1)
    have k4 : Λ ^ 2 ≤ x * Λ ^ 2 := le_mul_of_one_le_left (by positivity) hx1
    have g1 : 2 * Λ ^ 2 + 4 * N * Λ + 4 ≤ 16 * x * Λ ^ 2 := by
      linarith only [k2, k3, k4]
    have g2 : (16 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
    have g4 : Λ ^ 2 = Real.exp (2 * C₁ * x) := by
      rw [hΛ, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc 2 * Λ ^ 2 + 4 * N * Λ + 4 ≤ 16 * x * Λ ^ 2 := g1
      _ ≤ Real.exp 4 * Real.exp x * Real.exp (2 * C₁ * x) := by rw [g4]; gcongr
      _ = Real.exp (4 + x + 2 * C₁ * x) := by rw [← Real.exp_add, ← Real.exp_add]
  have t2 : Λ ^ N * (1 + x ^ 2) * (2 * Λ ^ 2 + 4 * N * Λ + 4) ≤
      Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s) := by
    calc Λ ^ N * (1 + x ^ 2) * (2 * Λ ^ 2 + 4 * N * Λ + 4)
        ≤ Real.exp (C₁ * x ^ 2) * Real.exp (x ^ 2) * Real.exp (4 + x + 2 * C₁ * x) := by
          gcongr
      _ = Real.exp (C₁ * x ^ 2 + x ^ 2 + (4 + x + 2 * C₁ * x)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp ((45 + 45 * C₁ + K) * x ^ 2) :=
          Real.exp_le_exp.2
            (by linarith only [hxx, hx2, hC₁x, hKx, hK, mul_nonneg hC₁ (sq_nonneg x)])
      _ ≤ Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s) :=
          le_mul_of_one_le_right (Real.exp_pos _).le hLs
  -- the coordinates
  have e2 : 1 + K ≤ Real.exp K := by linarith only [Real.add_one_le_exp K]
  have e3 : Λ + 1 ≤ Real.exp (1 + C₁ * x) := by
    rw [Real.exp_add]
    nlinarith
  have e4 : (Λ + 1) ^ 44 ≤ Real.exp (44 * (1 + C₁ * x)) := by
    rw [show (44 : ℝ) * (1 + C₁ * x) = ((44 : ℕ) : ℝ) * (1 + C₁ * x) by norm_num,
      Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) e3 44
  have t1 : (N : ℝ) * (Λ * (1 + K) * (Λ + 1) ^ 44 * Lp * s) ≤
      Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s) := by
    have h1 : (N : ℝ) * Λ * (1 + K) * (Λ + 1) ^ 44 ≤
        Real.exp x * Real.exp (C₁ * x) * Real.exp K * Real.exp (44 * (1 + C₁ * x)) := by
      gcongr
      exact hN.trans hxe
    have h2 : Real.exp x * Real.exp (C₁ * x) * Real.exp K * Real.exp (44 * (1 + C₁ * x)) ≤
        Real.exp ((45 + 45 * C₁ + K) * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hxx, hx2, hC₁x, hKx])
    have h3 : 0 ≤ Lp * s := by linarith only [hLs]
    calc (N : ℝ) * (Λ * (1 + K) * (Λ + 1) ^ 44 * Lp * s)
        = ((N : ℝ) * Λ * (1 + K) * (Λ + 1) ^ 44) * (Lp * s) := by
          simp only [mul_assoc]
      _ ≤ Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s) := by gcongr; exact h1.trans h2
  have hsum := add_le_add t1 t2
  have hE0 : 0 ≤ Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s) :=
    mul_nonneg (Real.exp_pos _).le (by linarith only [hLs])
  calc (N : ℝ) * (Λ * (1 + K) * (Λ + 1) ^ 44 * Lp * s) +
        Λ ^ N * (1 + x ^ 2) * (2 * Λ ^ 2 + 4 * N * Λ + 4)
      ≤ Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s) +
          Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s) := hsum
    _ = 2 * (Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s)) := by ring
    _ ≤ Real.exp 1 * (Real.exp ((45 + 45 * C₁ + K) * x ^ 2) * (Lp * s)) :=
        mul_le_mul_of_nonneg_right he1 hE0
    _ = Real.exp (1 + (45 + 45 * C₁ + K) * x ^ 2) * Lp * s := by
        rw [Real.exp_add]; simp only [mul_assoc]
    _ ≤ Real.exp ((46 + 45 * C₁ + K) * x ^ 2) * Lp * s := by
        gcongr
        linarith only [hx2]

/-! ### Rational specializations of the moving product -/

/-- The bound `exp(C (N + 1)²) (1 + log W + log 2B)^{11} √B` for the exceptional parameters of
Section 20.1. -/
noncomputable def mpBound (C : ℝ) (N : ℕ) (W B : ℝ) : ℝ :=
  Real.exp (C * ((N : ℝ) + 1) ^ 2) * (1 + Real.log W + Real.log (2 * B)) ^ 11 * √B

theorem mp_card_arith (n m : ℕ) (hn : 1 ≤ n) (hm : (m : ℝ) ≤ (n + 1) ^ 2) :
    ((m + (n + n + 1) : ℕ) : ℝ) ≤ 2 * (((n + n : ℕ) : ℝ) + 1) ^ 4 := by
  push_cast
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n + n + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ (n + n + 1) ^ 2 := by gcongr; linarith
  have h3 : ((n : ℝ) + n + 1) ^ 2 ≤ (n + n + 1) ^ 4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : (n : ℝ) + n + 1 ≤ (n + n + 1) ^ 2 := by nlinarith
  linarith

section Main

variable {k : Type} [Field k] {ι κ : Type} (μ : ι → ι → κ → k) (S : Finset ι) (j₀ : ι)
  (Q : κ → k[X])

omit [Field k] in
theorem mpL_cases [DecidableEq ι] [Field k] (e : κ ⊕ Option (ι ⊕ ι)) (a : ι ⊕ ι) :
    mpL (k := k) S j₀ e a = 0 ∨ mpL (k := k) S j₀ e a = 1 := by
  rcases e with u | _ | i | i <;> simp only [mpL] <;> (try split_ifs) <;> simp

end Main

/-- **Section 20.1, rational specializations.** Outside at most
`exp(C (N + 1)²) (1 + log W + log 2B)^{11} √B` integers `|t| ≤ B`, with `N = |ι| |J|` and `W` the
bound of Section 19.1 for the coefficients, every solution `(c, d)` of the system (20.4)
`M(c, d) = Q(t)`, `c_{j₀} = 1`, supported on `S`, is `c = c̃(t)/𝔄_c(t)`, `d = d̃(t)/𝔄_d(t)` for one
of finitely many polynomial solutions `M(c̃, d̃) = 𝔄_c 𝔄_d Q`, `c̃_{j₀} = 𝔄_c` of (20.4) over
`k[T]`, supported on `S`. -/
theorem exists_moving_specializations (hE : EliminationEstimate) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {k : Type} [Field k] [NumberField k] {J : Type} [Fintype J] [DecidableEq J]
    (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) → ∀ {G : ℝ}, 1 ≤ G →
    (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ G) →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (μ : ι → ι → κ → k) (Q : κ → k[X])
    (S : Finset ι) (j₀ : ι) (D₀ : ℤ) (X : ℝ), j₀ ∈ S → D₀ ≠ 0 → (|D₀| : ℝ) ≤ X →
    (Fintype.card κ : ℝ) ≤ (Fintype.card ι + 1) ^ 2 → (∀ u, (Q u).natDegree ≤ 4) →
    (∀ i j u, IsIntegral ℤ ((D₀ : k) * μ i j u) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * μ i j u)‖ ≤ X) →
    (∀ u n, IsIntegral ℤ ((D₀ : k) * (Q u).coeff n) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * (Q u).coeff n)‖ ≤ X) →
    (∀ σ : k →+* ℂ, ∀ c d : ι → ℂ, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
      bil (fun i j u => σ (μ i j u)) c d = 0 → c = 0 ∨ d = 0) →
    (∀ (σ : k →+* ℂ) (t : ℂ), (fun u => (Q u).eval₂ σ t) ≠ 0) →
    ∀ B : ℕ, 1 ≤ B → ∃ (Xc : Finset ℤ) (T : Finset ((ι → k[X]) × (ι → k[X]) × k[X] × k[X])),
      (#Xc : ℝ) ≤ mpBound C (Fintype.card ι * Fintype.card J) (weilBound (Fintype.card J) G X) B ∧
      (∀ p ∈ T, p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 ∧ (∀ i ∉ S, p.1 i = 0) ∧ (∀ i ∉ S, p.2.1 i = 0) ∧
        p.1 j₀ = p.2.2.1 ∧
        ∀ u, ∑ i, ∑ j, Polynomial.C (μ i j u) * (p.1 i * p.2.1 j) = p.2.2.1 * p.2.2.2 * Q u) ∧
      ∀ t : ℤ, |t| ≤ B → t ∉ Xc → ∀ c d : ι → k, (∀ i ∉ S, c i = 0) → (∀ i ∉ S, d i = 0) →
        c j₀ = 1 → (∀ u, ∑ i, ∑ j, μ i j u * (c i * d j) = (Q u).eval (t : k)) →
        ∃ p ∈ T, p.2.2.1.eval (t : k) ≠ 0 ∧ p.2.2.2.eval (t : k) ≠ 0 ∧
          (∀ i, p.2.2.1.eval (t : k) * c i = (p.1 i).eval (t : k)) ∧
          (∀ i, p.2.2.2.eval (t : k) * d i = (p.2.1 i).eval (t : k)) := by
  obtain ⟨Cel, hCel⟩ := exists_weil_elimination hE 2
  obtain ⟨Cfb, hCfb0, hCfb⟩ := exists_rational_specializations
  set C₁ : ℝ := max Cel 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  refine ⟨4 * (46 + 45 * C₁ + 6 ^ 11 * Cfb), by positivity, ?_⟩
  intro k _ _ J _ _ ω hint G hG1 hG ι κ _ _ _ μ Q S j₀ D₀ X hj₀ hD₀ hD₀X hκ hQdeg hμ hQc hzd hQ
    B hB
  classical
  have hD₀1 : (1 : ℝ) ≤ |(D₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hD₀
  have hX1 : 1 ≤ X := by
    have : |(D₀ : ℝ)| ≤ X := by simpa [Int.cast_abs] using hD₀X
    linarith
  have hJ : 1 ≤ Fintype.card J := by
    have : Nonempty J := ω.index_nonempty
    exact Fintype.card_pos
  have : Nonempty ι := ⟨j₀⟩
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos
  -- the system (20.4)
  have hcard : (Fintype.card (κ ⊕ Option (ι ⊕ ι)) : ℝ) ≤ 2 * (Fintype.card (ι ⊕ ι) + 1) ^ 4 := by
    have := mp_card_arith (Fintype.card ι) (Fintype.card κ) hι hκ
    simp only [Fintype.card_sum, Fintype.card_option]
    convert this using 2
  have hdeg : ∀ e, (mpC (ι := ι) Q e).natDegree ≤ 4 := by
    rintro (u | _ | _)
    · simp only [mpC, natDegree_neg]; exact hQdeg u
    · simp [mpC]
    · simp [mpC]
  have hD₀k : IsIntegral ℤ ((D₀ : k)) ∧ ∀ σ : k →+* ℂ, ‖σ ((D₀ : k))‖ ≤ X := by
    refine ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := D₀), fun σ => ?_⟩
    rw [map_intCast, Complex.norm_intCast]
    simpa [Int.cast_abs] using hD₀X
  have h0k : IsIntegral ℤ (0 : k) ∧ ∀ σ : k →+* ℂ, ‖σ (0 : k)‖ ≤ X :=
    ⟨isIntegral_zero, fun σ => by rw [map_zero, norm_zero]; linarith⟩
  have hq : ∀ e a b, IsIntegral ℤ ((D₀ : k) * mpQ μ e a b) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * mpQ μ e a b)‖ ≤ X := by
    rintro (u | o) (i | i) (j | j) <;> simp only [mpQ, mul_zero] <;>
      first | exact h0k | exact hμ i j u
  have hl : ∀ e a, IsIntegral ℤ ((D₀ : k) * mpL (κ := κ) S j₀ e a) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * mpL (κ := κ) S j₀ e a)‖ ≤ X := by
    intro e a
    rcases mpL_cases (k := k) S j₀ e a with h | h <;> rw [h]
    · rw [mul_zero]; exact h0k
    · rw [mul_one]; exact hD₀k
  have hc : ∀ e n, IsIntegral ℤ ((D₀ : k) * (mpC (ι := ι) Q e).coeff n) ∧
      ∀ σ : k →+* ℂ, ‖σ ((D₀ : k) * (mpC (ι := ι) Q e).coeff n)‖ ≤ X := by
    rintro (u | _ | _) n
    · simp only [mpC, coeff_neg, mul_neg, map_neg, norm_neg]
      exact ⟨(hQc u n).1.neg, (hQc u n).2⟩
    · simp only [mpC, coeff_neg, coeff_one, mul_neg, map_neg, norm_neg]
      split_ifs
      · rw [mul_one]; exact ⟨hD₀k.1.neg, hD₀k.2⟩
      · rw [mul_zero, neg_zero]; exact h0k
    · simp only [mpC, coeff_zero, mul_zero]; exact h0k
  have hF := fun (a : ι ⊕ ι) (β : J) => hCel ω hint hG1 hG (mpQ μ) (mpL S j₀) (mpC Q) D₀ X hD₀ hX1
    hcard hdeg hq hl hc a β
  choose F hF0 hFdeg hFcdeg hFc hFv using hF
  -- the bounds of Section 20.1
  set N : ℕ := Fintype.card (ι ⊕ ι) * Fintype.card J with hN
  set Λ : ℝ := Real.exp (C₁ * ((N : ℝ) + 1)) with hΛ
  set W : ℝ := weilBound (Fintype.card J) G X with hW
  set H : ℝ := Real.exp (Λ * (1 + Real.log W)) with hH
  set E : ℕ := ⌊Λ⌋₊ with hEdef
  have hΛ1 : 1 ≤ Λ := Real.one_le_exp (by positivity)
  have hW1 : 1 ≤ W := one_le_weilBound hJ hG1 hX1
  have hlogW : 0 ≤ Real.log W := Real.log_nonneg hW1
  have hH1 : 1 ≤ H := Real.one_le_exp (by positivity)
  have hexp : Real.exp (Cel * ((Fintype.card (ι ⊕ ι) : ℝ) * Fintype.card J + 1)) ≤ Λ := by
    rw [hΛ, hN]
    push_cast
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hFdeg' : ∀ a β, (F a β).natDegree ≤ E := fun a β => Nat.le_floor ((hFdeg a β).trans hexp)
  have hFcdeg' : ∀ a β n, ((F a β).coeff n).natDegree ≤ E :=
    fun a β n => Nat.le_floor ((hFcdeg a β n).trans hexp)
  have hFc' : ∀ a β n n', |(((F a β).coeff n).coeff n' : ℝ)| ≤ H := by
    intro a β n n'
    refine (hFc a β n n').trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right hexp (by show 0 ≤ 1 + Real.log W; linarith)
  have hspec := fun (p : (ι ⊕ ι) × J) => hCfb (F p.1 p.2) (F p.1 p.2).natDegree E B H (hF0 _ _)
    le_rfl (hFcdeg' _ _) (hFc' _ _) hH1 hB
  choose Xc R hXc hR hRdeg hRv using hspec
  -- candidate tuples
  set Ac : ι × J → ℤ[X] := fun p => (F (Sum.inl p.1) p.2).leadingCoeff with hAc
  set Ad : ι × J → ℤ[X] := fun p => (F (Sum.inr p.1) p.2).leadingCoeff with hAd
  have hAc0 : ∀ a, Ac a ≠ 0 := fun a => leadingCoeff_ne_zero.2 (hF0 _ _)
  have hAd0 : ∀ a, Ad a ≠ 0 := fun a => leadingCoeff_ne_zero.2 (hF0 _ _)
  set cand : ((ι ⊕ ι) × J → ℤ[X]) → (ι → k[X]) × (ι → k[X]) × k[X] × k[X] := fun φ =>
    (candVec S (⇑ω) Ac (fun p => φ (Sum.inl p.1, p.2)),
      candVec S (⇑ω) Ad (fun p => φ (Sum.inr p.1, p.2)), candDen Ac, candDen Ad) with hcand
  set T₀ := (Fintype.piFinset R).image cand with hT₀
  set res : (ι → k[X]) × (ι → k[X]) × k[X] × k[X] → Finset k[X] := fun p =>
    insert (p.1 j₀ - p.2.2.1) (univ.image fun u => candRes μ Q p.1 p.2.1 p.2.2.1 p.2.2.2 u)
    with hres
  set T := T₀.filter fun p => ∀ r ∈ res p, r = 0 with hT
  set Xres := T₀.biUnion fun p => (res p).biUnion intRoots with hXres
  refine ⟨(univ.biUnion fun p : (ι ⊕ ι) × J => Xc p) ∪ Xres, T, ?_, ?_, ?_⟩
  · -- the count of exceptional parameters
    have hN' : Fintype.card ((ι ⊕ ι) × J) = N := by rw [Fintype.card_prod]
    set Dr : ℕ := 2 * (E * E + Fintype.card (ι × J) * E) + 2 * (Fintype.card (ι × J) * E) + 4
      with hDr
    have hresdeg : ∀ p ∈ T₀, ∀ r ∈ res p, r.natDegree ≤ Dr := by
      intro p hp r hr
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hp
      have hAcd : ∀ a, (Ac a).natDegree ≤ E := fun a => hFcdeg' _ _ _
      have hAdd : ∀ a, (Ad a).natDegree ≤ E := fun a => hFcdeg' _ _ _
      have hPc : ∀ a : ι × J, (φ (Sum.inl a.1, a.2)).natDegree ≤ E * E := fun a =>
        (hRdeg _ _ (Fintype.mem_piFinset.1 hφ _)).trans (Nat.mul_le_mul_right _ (hFdeg' _ _))
      have hPd : ∀ a : ι × J, (φ (Sum.inr a.1, a.2)).natDegree ≤ E * E := fun a =>
        (hRdeg _ _ (Fintype.mem_piFinset.1 hφ _)).trans (Nat.mul_le_mul_right _ (hFdeg' _ _))
      have hcv := natDegree_candVec_le S (⇑ω) hAcd hPc
      have hdv := natDegree_candVec_le S (⇑ω) hAdd hPd
      have hcD := natDegree_candDen_le (k := k) hAcd
      have hdD := natDegree_candDen_le (k := k) hAdd
      rcases Finset.mem_insert.1 hr with rfl | hr'
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (hcv j₀).trans (by omega)
        · exact hcD.trans (by omega)
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hr'
        exact natDegree_candRes_le μ Q hcv hdv hcD hdD hQdeg u
    have hres_card : ∀ p, #(res p) ≤ 1 + Fintype.card κ := by
      intro p
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_image_le (s := (univ : Finset κ))
        (f := fun u => candRes μ Q p.1 p.2.1 p.2.2.1 p.2.2.2 u)
      rw [Finset.card_univ] at this
      omega
    have hT₀card : #T₀ ≤ E ^ N := by
      refine Finset.card_image_le.trans ?_
      rw [Fintype.card_piFinset]
      calc ∏ p, #(R p) ≤ ∏ _p : (ι ⊕ ι) × J, E :=
            Finset.prod_le_prod fun p _ => (hR p).trans (hFdeg' _ _)
        _ = E ^ N := by rw [Finset.prod_const, Finset.card_univ, hN']
    have hXres : #Xres ≤ E ^ N * ((1 + Fintype.card κ) * Dr) := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p ∈ T₀, #((res p).biUnion intRoots) ≤ ∑ _p ∈ T₀, (1 + Fintype.card κ) * Dr := by
            refine Finset.sum_le_sum fun p hp => Finset.card_biUnion_le.trans ?_
            calc ∑ r ∈ res p, #(intRoots r) ≤ ∑ _r ∈ res p, Dr :=
                  Finset.sum_le_sum fun r hr => (card_intRoots_le r).trans (hresdeg p hp r hr)
              _ = #(res p) * Dr := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ (1 + Fintype.card κ) * Dr := Nat.mul_le_mul_right _ (hres_card p)
        _ = #T₀ * ((1 + Fintype.card κ) * Dr) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ E ^ N * ((1 + Fintype.card κ) * Dr) := Nat.mul_le_mul_right _ hT₀card
    have htot : #((univ.biUnion fun p : (ι ⊕ ι) × J => Xc p) ∪ Xres) ≤
        ∑ p : (ι ⊕ ι) × J, #(Xc p) + E ^ N * ((1 + Fintype.card κ) * Dr) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le hXres)
    -- the real bound
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hlB : 0 ≤ Real.log (2 * (B : ℝ)) := Real.log_nonneg (by linarith)
    have hs : 1 ≤ √(B : ℝ) := Real.one_le_sqrt.2 hB1
    have hΛ0 : 0 ≤ Λ := by linarith
    have hEΛ : (E : ℝ) ≤ Λ := Nat.floor_le hΛ0
    have hιN : Fintype.card ι ≤ N := by
      rw [hN, Fintype.card_sum]
      nlinarith
    have hMN : Fintype.card (ι × J) ≤ N := by
      rw [hN, Fintype.card_sum, Fintype.card_prod]
      nlinarith
    have hκ' : (1 + Fintype.card κ : ℝ) ≤ 1 + ((N : ℝ) + 1) ^ 2 := by
      have : ((Fintype.card ι : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
        gcongr
      linarith
    have hDr' : (Dr : ℝ) ≤ 2 * Λ ^ 2 + 4 * N * Λ + 4 := by
      rw [hDr]
      push_cast
      have h1 : (Fintype.card (ι × J) : ℝ) ≤ N := by exact_mod_cast hMN
      have h2 : (E : ℝ) * E ≤ Λ ^ 2 := by
        rw [sq]; exact mul_le_mul hEΛ hEΛ (Nat.cast_nonneg _) hΛ0
      have h3 : (Fintype.card (ι × J) : ℝ) * E ≤ N * Λ :=
        mul_le_mul h1 hEΛ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hres' : ((E ^ N * ((1 + Fintype.card κ) * Dr) : ℕ) : ℝ) ≤
        Λ ^ N * (1 + ((N : ℝ) + 1) ^ 2) * (2 * Λ ^ 2 + 4 * N * Λ + 4) := by
      have hcast : ((E ^ N * ((1 + Fintype.card κ) * Dr) : ℕ) : ℝ) =
          (E : ℝ) ^ N * ((1 + (Fintype.card κ : ℝ)) * (Dr : ℝ)) := by push_cast; ring
      rw [hcast]
      have h1 : (E : ℝ) ^ N ≤ Λ ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hEΛ N
      have h2 : (0 : ℝ) ≤ 1 + (Fintype.card κ : ℝ) := by positivity
      have h3 : (0 : ℝ) ≤ 1 + ((N : ℝ) + 1) ^ 2 := by positivity
      have h4 : (0 : ℝ) ≤ Λ ^ N := pow_nonneg hΛ0 N
      calc (E : ℝ) ^ N * ((1 + (Fintype.card κ : ℝ)) * (Dr : ℝ))
          ≤ Λ ^ N * ((1 + ((N : ℝ) + 1) ^ 2) * (2 * Λ ^ 2 + 4 * N * Λ + 4)) :=
            mul_le_mul h1 (mul_le_mul hκ' hDr' (Nat.cast_nonneg _) h3)
              (mul_nonneg h2 (Nat.cast_nonneg _)) h4
        _ = Λ ^ N * (1 + ((N : ℝ) + 1) ^ 2) * (2 * Λ ^ 2 + 4 * N * Λ + 4) := by ring
    have hL1 : 1 ≤ (1 + Real.log W + Real.log (2 * (B : ℝ))) ^ 11 :=
      one_le_pow₀ (by linarith)
    have hN2 : ((N : ℝ) + 1) ^ 2 ≤ 4 * (((Fintype.card ι * Fintype.card J : ℕ) : ℝ) + 1) ^ 2 := by
      rw [hN, Fintype.card_sum]
      push_cast
      have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * Fintype.card J := by positivity
      nlinarith
    have hA0 : (0 : ℝ) ≤ 46 + 45 * C₁ + 6 ^ 11 * Cfb := by positivity
    have hcoord : ∀ p : (ι ⊕ ι) × J, (#(Xc p) : ℝ) ≤ Λ * (1 + 6 ^ 11 * Cfb) * (Λ + 1) ^ 44 *
        (1 + Real.log W + Real.log (2 * (B : ℝ))) ^ 11 * √(B : ℝ) := by
      intro p
      have h1 := hXc p
      rw [hH, Real.log_exp] at h1
      exact h1.trans (mp_coord_arith hCfb0 hΛ1 hlogW hlB hs ((hFdeg p.1 p.2).trans hexp) hEΛ)
    have hsum : (∑ p : (ι ⊕ ι) × J, (#(Xc p) : ℝ)) ≤ (N : ℝ) * (Λ * (1 + 6 ^ 11 * Cfb) *
        (Λ + 1) ^ 44 * (1 + Real.log W + Real.log (2 * (B : ℝ))) ^ 11 * √(B : ℝ)) := by
      refine (Finset.sum_le_sum fun p _ => hcoord p).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, hN', nsmul_eq_mul]
    have hfin := mp_total_arith hC₁0 (by positivity : (0 : ℝ) ≤ 6 ^ 11 * Cfb) N hL1 hs
    calc (#((univ.biUnion fun p : (ι ⊕ ι) × J => Xc p) ∪ Xres) : ℝ)
        ≤ ∑ p : (ι ⊕ ι) × J, (#(Xc p) : ℝ) + ((E ^ N * ((1 + Fintype.card κ) * Dr) : ℕ) : ℝ) := by
          exact_mod_cast htot
      _ ≤ _ := add_le_add hsum hres'
      _ ≤ Real.exp ((46 + 45 * C₁ + 6 ^ 11 * Cfb) * ((N : ℝ) + 1) ^ 2) *
            (1 + Real.log W + Real.log (2 * (B : ℝ))) ^ 11 * √(B : ℝ) := hfin
      _ ≤ mpBound (4 * (46 + 45 * C₁ + 6 ^ 11 * Cfb)) (Fintype.card ι * Fintype.card J) W B := by
          rw [mpBound, mul_assoc, mul_assoc]
          have hexp2 : Real.exp ((46 + 45 * C₁ + 6 ^ 11 * Cfb) * ((N : ℝ) + 1) ^ 2) ≤
              Real.exp (4 * (46 + 45 * C₁ + 6 ^ 11 * Cfb) *
                (((Fintype.card ι * Fintype.card J : ℕ) : ℝ) + 1) ^ 2) := by
            apply Real.exp_le_exp.2
            calc (46 + 45 * C₁ + 6 ^ 11 * Cfb) * ((N : ℝ) + 1) ^ 2
                ≤ (46 + 45 * C₁ + 6 ^ 11 * Cfb) *
                    (4 * (((Fintype.card ι * Fintype.card J : ℕ) : ℝ) + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_left hN2 hA0
              _ = _ := by ring
          exact mul_le_mul_of_nonneg_right hexp2
            (mul_nonneg (le_trans zero_le_one hL1) (Real.sqrt_nonneg _))
  · intro p hp
    obtain ⟨hp0, hpres⟩ := Finset.mem_filter.1 hp
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hp0
    refine ⟨candDen_ne_zero hAc0, candDen_ne_zero hAd0, fun i hi => ?_, fun i hi => ?_, ?_,
      fun u => ?_⟩
    · simp [hcand, candVec, hi]
    · simp [hcand, candVec, hi]
    · exact sub_eq_zero.1 (hpres _ (Finset.mem_insert_self _ _))
    · have h := hpres _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩))
      rw [candRes, sub_eq_zero] at h
      exact h
  · intro t ht htX c d hcS hdS hc₀ heq
    have htXc : ∀ p, t ∉ Xc p := fun p hp =>
      htX (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, hp⟩))
    have hz : ∀ e, quadEvalk (mpQ μ) (mpL S j₀) (mpC Q) (t : k) (Sum.elim c d) e = 0 :=
      (quadEvalk_mp_iff μ S j₀ Q (t : k) c d).2 ⟨hcS, hdS, hc₀, heq⟩
    have hfin : ∀ σ : k →+* ℂ, {z : ι ⊕ ι → ℂ |
        ∀ e, quadEvalσ σ (mpQ μ) (mpL S j₀) (mpC Q) (t : ℂ) z e = 0}.Finite :=
      fun σ => finite_mp_fibre μ S j₀ Q σ hj₀ (hzd σ) (t : ℂ) (hQ σ t)
    have hroot : ∀ p : (ι ⊕ ι) × J,
        aeval (ω.coord p.2 (Sum.elim c d p.1)) ((F p.1 p.2).map (evalRingHom t)) = 0 :=
      fun p => hFv p.1 p.2 t hfin (Sum.elim c d) hz
    have hlc : ∀ p : (ι ⊕ ι) × J, (F p.1 p.2).leadingCoeff.eval t ≠ 0 :=
      fun p => (hRv p t ht (htXc p)).1
    have hφex : ∀ p : (ι ⊕ ι) × J, ∃ q ∈ R p, ω.coord p.2 (Sum.elim c d p.1) =
        -((q.eval t : ℤ) : ℚ) / (((F p.1 p.2).leadingCoeff.eval t : ℤ) : ℚ) :=
      fun p => (hRv p t ht (htXc p)).2 _ (hroot p)
    choose φ hφR hφ using hφex
    have hT₀φ : cand φ ∈ T₀ := Finset.mem_image.2 ⟨φ, Fintype.mem_piFinset.2 hφR, rfl⟩
    have hrepr : ∀ x : ι → k, (∀ i ∉ S, x i = 0) → ∀ i,
        x i = if i ∈ S then ∑ β, ((ω.coord β (x i) : ℚ) : k) * ω β else 0 := by
      intro x hx i
      split_ifs with hi
      · conv_lhs => rw [← ω.sum_repr (x i)]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Rat.smul_def, Basis.coord_apply]
      · exact hx i hi
    have hcv : ∀ i, (candDen Ac : k[X]).eval (t : k) * c i =
        (candVec S (⇑ω) Ac (fun p => φ (Sum.inl p.1, p.2)) i).eval (t : k) :=
      candVec_eval S (⇑ω) Ac _ t (fun p => ω.coord p.2 (c p.1)) (fun a => hlc (Sum.inl a.1, a.2))
        (fun a => hφ (Sum.inl a.1, a.2)) c (hrepr c hcS)
    have hdv : ∀ i, (candDen Ad : k[X]).eval (t : k) * d i =
        (candVec S (⇑ω) Ad (fun p => φ (Sum.inr p.1, p.2)) i).eval (t : k) :=
      candVec_eval S (⇑ω) Ad _ t (fun p => ω.coord p.2 (d p.1)) (fun a => hlc (Sum.inr a.1, a.2))
        (fun a => hφ (Sum.inr a.1, a.2)) d (hrepr d hdS)
    have hdenc : (candDen Ac : k[X]).eval (t : k) ≠ 0 := by
      rw [candDen_eval]
      exact_mod_cast Finset.prod_ne_zero_iff.2 fun (a : ι × J) _ => hlc (Sum.inl a.1, a.2)
    have hdend : (candDen Ad : k[X]).eval (t : k) ≠ 0 := by
      rw [candDen_eval]
      exact_mod_cast Finset.prod_ne_zero_iff.2 fun (a : ι × J) _ => hlc (Sum.inr a.1, a.2)
    have hres0 : ∀ r ∈ res (cand φ), r = 0 := by
      intro r hr
      by_contra hr0
      apply htX
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨cand φ, hT₀φ,
        Finset.mem_biUnion.2 ⟨r, hr, (mem_intRoots hr0).2 ?_⟩⟩)
      rcases Finset.mem_insert.1 hr with rfl | hr'
      · show ((candVec S (⇑ω) Ac (fun p => φ (Sum.inl p.1, p.2)) j₀) - candDen Ac).eval (t : k) = 0
        rw [eval_sub, ← hcv j₀, hc₀, mul_one, sub_self]
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hr'
        rw [candRes_eval μ Q _ _ _ _ u (t : k) c d hcv hdv, heq u, sub_self, mul_zero]
    exact ⟨cand φ, Finset.mem_filter.2 ⟨hT₀φ, hres0⟩, hdenc, hdend, hcv, hdv⟩

end ArithmeticRigidity.AssertionB
