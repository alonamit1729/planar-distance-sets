module
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! # Dimension of the space of polynomials of bounded total degree

The difference between the degree bound and the degree of a monomial gives
one extra exponent. Stars and bars then counts the basis monomials.
-/

public section
namespace MvPolynomial

variable (σ : Type*) [Fintype σ]

private def addSlack (d : ℕ) :
    {f : σ → ℕ // ∑ i, f i ≤ d} ≃ {g : Option σ → ℕ // ∑ j, g j = d} where
  toFun f := ⟨fun j => j.elim (d - ∑ i, f.val i) f.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel f.property⟩
  invFun g := ⟨fun i => g.val (some i), by
    have h := g.property
    rw [Fintype.sum_option] at h
    exact (Nat.le_add_left _ _).trans_eq h⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    funext j
    cases j with
    | none =>
      have h := g.property
      rw [Fintype.sum_option] at h
      exact Nat.sub_eq_of_eq_add h.symm
    | some _ => rfl

/-- The rank of the submodule spanned by all monomials of total degree at
most `d` in `n` variables is `(n + d).choose d`. -/
theorem finrank_restrictTotalDegree (R : Type*) [CommSemiring R] [StrongRankCondition R]
    (d : ℕ) :
    Module.finrank R (restrictTotalDegree σ R d) = (Fintype.card σ + d).choose d := by
  classical
  let s : Set (σ →₀ ℕ) := {m | m.sum (fun _ k => k) ≤ d}
  let e : s ≃ Sym (Option σ) d :=
    (Finsupp.equivFunOnFinite.subtypeEquiv (p := fun m => m ∈ s)
      (q := fun f => ∑ i, f i ≤ d) (by
        intro m
        change (m.sum (fun _ k => k) ≤ d) ↔ (∑ i, m i) ≤ d
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)])).trans
        ((addSlack σ d).trans (Sym.equivNatSumOfFintype (Option σ) d).symm)
  let := Fintype.ofEquiv (Sym (Option σ) d) e.symm
  change Module.finrank R (restrictSupport R s) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport R s), Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_option, Nat.add_right_comm _ 1, Nat.add_sub_cancel]

end MvPolynomial
