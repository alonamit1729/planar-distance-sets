/-
# Part IV, `nc:thm:NKinf`, adelic step: approximation in `∏_p ℤ_p^ι`

Auxiliary file for `AdlMaps.lean`. For a free `ℤ`-module `A` with basis `b` and the diagonal
`dg b p : A → ℤ_p^ι`:

* `padic_approx` (Chinese remainder theorem), `exists_approx`: every element of
  `∏_p ℤ_p^ι` is congruent modulo `n` to the diagonal of an element of `A`, at all primes of a
  finite set `S`;
* `int_dvd_of_padic`, `exists_eq_nsmul`: an element of `A` whose diagonal is divisible by `n`
  at all `p ∣ n` is divisible by `n`;
* `hatMap`: for an additive map `π : A → Λ` with kernel `nA`, the induced map
  `∏_p ℤ_p^ι → Λ`; `hatMap_eq_iff` (its fibres are the classes modulo `n` at the primes of
  `S`), `hatMap_sub`, `hatMap_surjective`, `hatMap_dg`, `hatMap_eq_of_approx`.

No `sorry`.
-/
import ArithmeticRigidity.PartIV.AdlLimit

open Set
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Adl

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Integers and `p`-adic integers -/

theorem natCast_unit {p : ℕ} [Fact p.Prime] {u : ℕ} (hu : ¬ p ∣ u) :
    ∃ w : ℤ_[p], (u : ℤ_[p]) * w = 1 := by
  have h1 : ‖(u : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.1 ((PadicInt.norm_natCast_lt_one_iff (p := p) (n := u)).not.2 hu))
  exact (PadicInt.isUnit_iff.2 h1).exists_right_inv

theorem pow_factorization_eq {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ∃ w : ℤ_[p], (p : ℤ_[p]) ^ n.factorization p = n * w := by
  have h := Nat.ordProj_mul_ordCompl_eq_self n p
  have hu := Nat.not_dvd_ordCompl (Fact.out : p.Prime) hn
  obtain ⟨w, hw⟩ := natCast_unit hu
  refine ⟨w, ?_⟩
  have e : (n : ℤ_[p]) =
      (p : ℤ_[p]) ^ n.factorization p * ((n / p ^ n.factorization p : ℕ) : ℤ_[p]) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) h.symm
  rw [e, mul_assoc, hw, mul_one]

/-- The Chinese remainder theorem: a family of `p`-adic integers, `p ∈ S`, is approximated
modulo `n` by one natural number. -/
theorem padic_approx (n : ℕ) (hn : n ≠ 0) (S : Finset Nat.Primes)
    (x : ∀ p : Nat.Primes, ℤ_[(p : ℕ)]) :
    ∃ m : ℕ, ∀ p ∈ S, ∃ z : ℤ_[(p : ℕ)], x p - m = n * z := by
  let s : Nat.Primes → ℕ := fun p => (p : ℕ) ^ n.factorization p
  let a : Nat.Primes → ℕ := fun p => (x p).appr (n.factorization p)
  have hs : ∀ p ∈ S, s p ≠ 0 := fun p _ => pow_ne_zero _ p.2.ne_zero
  have pp : Set.Pairwise (S : Set Nat.Primes) (Function.onFun Nat.Coprime s) := by
    intro p _ q _ hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes p.2 q.2).2 fun h => hpq (Subtype.ext h))
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset a s S hs pp
  refine ⟨m, fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := pow_factorization_eq (p := (p : ℕ)) hn
  have h1 := PadicInt.appr_spec (n.factorization p) (x p)
  rw [Ideal.mem_span_singleton] at h1
  obtain ⟨t1, ht1⟩ := h1
  have h2 : ((s p : ℕ) : ℤ) ∣ (a p : ℤ) - m := Nat.modEq_iff_dvd.1 (hm p hp)
  obtain ⟨t2, ht2⟩ := h2
  have ht2' : ((a p : ℕ) : ℤ_[(p : ℕ)]) - m =
      (p : ℤ_[(p : ℕ)]) ^ n.factorization p * t2 := by
    have := congrArg (Int.cast : ℤ → ℤ_[(p : ℕ)]) ht2
    push_cast at this
    simpa [s] using this
  refine ⟨w * (t1 + t2), ?_⟩
  calc x p - m = (x p - a p) + (a p - m) := by ring
    _ = (p : ℤ_[(p : ℕ)]) ^ n.factorization p * t1 +
        (p : ℤ_[(p : ℕ)]) ^ n.factorization p * t2 := by rw [ht1, ht2']
    _ = n * (w * (t1 + t2)) := by rw [hw]; ring

/-- An integer that is divisible by `n` in `ℤ_p` for every `p ∣ n` is divisible by `n`. -/
theorem int_dvd_of_padic {n : ℕ} (hn : n ≠ 0) (c : ℤ)
    (h : ∀ p : Nat.Primes, (p : ℕ) ∣ n → ∃ z : ℤ_[(p : ℕ)], (c : ℤ_[(p : ℕ)]) = n * z) :
    (n : ℤ) ∣ c := by
  have hg : 0 < Int.gcd c n := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hn)
  obtain ⟨c', n', hcop, hc, hn'⟩ := Int.exists_gcd_one hg
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd c n : ℤ) := ⟨_, rfl⟩
  rw [← hgdef] at hc hn'
  have hg0 : g ≠ 0 := by rw [hgdef]; exact_mod_cast hg.ne'
  by_cases h1 : n'.natAbs = 1
  · have hu : IsUnit n' := Int.isUnit_iff_natAbs_eq.2 h1
    have : n' * g ∣ c' * g := mul_dvd_mul_right hu.dvd g
    rwa [← hn', ← hc] at this
  · exfalso
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨P, hP⟩ : ∃ P : Nat.Primes, (P : ℕ) = p := ⟨⟨p, hp⟩, rfl⟩
    rw [← hP] at hpn
    have hpn' : ((P : ℕ) : ℤ) ∣ n' := Int.natCast_dvd.2 hpn
    have hpn'' : (P : ℕ) ∣ n := by
      have : ((P : ℕ) : ℤ) ∣ (n : ℤ) := by rw [hn']; exact Dvd.dvd.mul_right hpn' _
      exact_mod_cast this
    obtain ⟨z, hz⟩ := h P hpn''
    have hg0' : (g : ℤ_[(P : ℕ)]) ≠ 0 := by exact_mod_cast hg0
    have ec : (c : ℤ_[(P : ℕ)]) = (c' : ℤ_[(P : ℕ)]) * (g : ℤ_[(P : ℕ)]) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℤ_[(P : ℕ)]) hc
    have en : (n : ℤ_[(P : ℕ)]) = (n' : ℤ_[(P : ℕ)]) * (g : ℤ_[(P : ℕ)]) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℤ_[(P : ℕ)]) hn'
    have e1 : (c' : ℤ_[(P : ℕ)]) * (g : ℤ_[(P : ℕ)]) =
        (n' : ℤ_[(P : ℕ)]) * z * (g : ℤ_[(P : ℕ)]) := by
      rw [← ec, hz, en]
      ring
    have e2 : (c' : ℤ_[(P : ℕ)]) = (n' : ℤ_[(P : ℕ)]) * z := mul_right_cancel₀ hg0' e1
    have hlt : ‖(c' : ℤ_[(P : ℕ)])‖ < 1 := by
      rw [e2, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one z))
        ((PadicInt.norm_int_lt_one_iff_dvd n').2 hpn')
    have hpc' : ((P : ℕ) : ℤ) ∣ c' := (PadicInt.norm_int_lt_one_iff_dvd c').1 hlt
    have : ((P : ℕ) : ℤ) ∣ (Int.gcd c' n' : ℤ) := Int.dvd_coe_gcd hpc' hpn'
    rw [hcop] at this
    have h1' : (P : ℕ) ∣ 1 := by exact_mod_cast this
    exact P.2.one_lt.ne' (Nat.dvd_one.1 h1')

/-! ## Free `ℤ`-modules: the diagonal, approximation, divisibility -/

section Free

variable {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ A)

/-- The diagonal `A → A ⊗ ℤ_p = ℤ_p^ι` in the coordinates of `b`. -/
def dg (p : ℕ) [Fact p.Prime] (y : A) : ι → ℤ_[p] := fun i => ((b.repr y i : ℤ) : ℤ_[p])

theorem dg_sub (p : ℕ) [Fact p.Prime] (y y' : A) : dg b p (y - y') = dg b p y - dg b p y' := by
  funext i
  simp [dg]

theorem dg_nsmul_mem (p : ℕ) [Fact p.Prime] (n : ℕ) (y : A) : dg b p (n • y) ∈ lvl p n := by
  refine ⟨dg b p y, funext fun i => ?_⟩
  simp [dg]

theorem exists_approx (n : ℕ) (hn : n ≠ 0) (S : Finset Nat.Primes)
    (x : ∀ p : Nat.Primes, ι → ℤ_[(p : ℕ)]) :
    ∃ y : A, ∀ p ∈ S, x p - dg b p y ∈ lvl (p : ℕ) n := by
  choose m hm using fun i => padic_approx n hn S (fun p => x p i)
  refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun i => (m i : ℤ)), fun p hp => ?_⟩
  choose z hz using fun i => hm i p hp
  refine ⟨z, funext fun i => ?_⟩
  simp only [dg, Pi.sub_apply, LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    Pi.smul_apply, nsmul_eq_mul, Int.cast_natCast]
  exact hz i

theorem exists_eq_nsmul {n : ℕ} (hn : n ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ S) (y : A)
    (h : ∀ p ∈ S, dg b p y ∈ lvl (p : ℕ) n) : ∃ y' : A, y = n • y' := by
  have hd : ∀ i, (n : ℤ) ∣ b.repr y i := fun i => int_dvd_of_padic hn _ fun p hp => by
    obtain ⟨z, hz⟩ := h p (hS p hp)
    exact ⟨z i, by simpa [dg] using congrFun hz i⟩
  choose c hc using hd
  refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), ?_⟩
  apply b.repr.injective
  ext i
  simp [hc i]

/-! ## The map `Â → Λ` induced by a map `A → Λ` with kernel `nA` -/

variable {Λ : Type*} [AddCommGroup Λ] (π : A →+ Λ) {n : ℕ} (hn : n ≠ 0) (S : Finset Nat.Primes)

/-- The map `∏_p ℤ_p^ι → Λ` induced by `π : A → Λ`: the value of `π` at an element of `A`
that approximates `x` modulo `n` at the primes of `S`. -/
def hatMap (x : ∀ p : Nat.Primes, ι → ℤ_[(p : ℕ)]) : Λ :=
  π (exists_approx b n hn S x).choose

variable (hS : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ S) (hker : ∀ y, π y = 0 ↔ ∃ y' : A, y = n • y')

include hS hker

theorem hatMap_eq_of_approx (x : ∀ p : Nat.Primes, ι → ℤ_[(p : ℕ)]) (y : A)
    (hy : ∀ p ∈ S, x p - dg b p y ∈ lvl (p : ℕ) n) : hatMap b π hn S x = π y := by
  have h0 := (exists_approx b n hn S x).choose_spec
  unfold hatMap
  set y0 := (exists_approx b n hn S x).choose
  have : π (y0 - y) = 0 := (hker _).2 (exists_eq_nsmul b hn S hS _ fun p hp => by
    rw [dg_sub]
    have := sub_mem_lvl (hy p hp) (h0 p hp)
    simpa using this)
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem hatMap_dg (y : A) : hatMap b π hn S (fun p => dg b p y) = π y :=
  hatMap_eq_of_approx b π hn S hS hker _ y fun p _ => by simpa using zero_mem_lvl n

theorem hatMap_eq_iff (x x' : ∀ p : Nat.Primes, ι → ℤ_[(p : ℕ)]) :
    hatMap b π hn S x = hatMap b π hn S x' ↔ ∀ p ∈ S, x p - x' p ∈ lvl (p : ℕ) n := by
  have h0 := (exists_approx b n hn S x).choose_spec
  have h0' := (exists_approx b n hn S x').choose_spec
  unfold hatMap
  set y0 := (exists_approx b n hn S x).choose
  set y0' := (exists_approx b n hn S x').choose
  rw [← sub_eq_zero, ← map_sub, hker]
  constructor
  · rintro ⟨y', hy'⟩ p hp
    have h1 : dg b p y0 - dg b p y0' ∈ lvl (p : ℕ) n := by
      rw [← dg_sub, hy']
      exact dg_nsmul_mem b p n y'
    have := sub_mem_lvl (add_mem_lvl (h0 p hp) h1) (h0' p hp)
    have e : x p - dg b p y0 + (dg b p y0 - dg b p y0') - (x' p - dg b p y0') = x p - x' p := by
      abel
    rwa [e] at this
  · intro h
    refine exists_eq_nsmul b hn S hS _ fun p hp => ?_
    rw [dg_sub]
    have := sub_mem_lvl (add_mem_lvl (h p hp) (h0' p hp)) (h0 p hp)
    have e : x p - x' p + (x' p - dg b p y0') - (x p - dg b p y0) = dg b p y0 - dg b p y0' := by
      abel
    rwa [e] at this

theorem hatMap_sub (x x' : ∀ p : Nat.Primes, ι → ℤ_[(p : ℕ)]) :
    hatMap b π hn S (x - x') = hatMap b π hn S x - hatMap b π hn S x' := by
  have h0 := (exists_approx b n hn S x).choose_spec
  have h0' := (exists_approx b n hn S x').choose_spec
  rw [hatMap_eq_of_approx b π hn S hS hker (x - x')
    ((exists_approx b n hn S x).choose - (exists_approx b n hn S x').choose), map_sub]
  · rfl
  · intro p hp
    rw [dg_sub]
    have := sub_mem_lvl (h0 p hp) (h0' p hp)
    have e : x p - dg b p (exists_approx b n hn S x).choose -
        (x' p - dg b p (exists_approx b n hn S x').choose) =
        (x - x') p - (dg b p (exists_approx b n hn S x).choose -
          dg b p (exists_approx b n hn S x').choose) := by
      rw [Pi.sub_apply]
      abel
    rwa [e] at this

theorem hatMap_surjective (hπ : Function.Surjective π) :
    Function.Surjective (hatMap b π hn S) := fun l => by
  obtain ⟨y, rfl⟩ := hπ l
  exact ⟨_, hatMap_dg b π hn S hS hker y⟩

end Free

end

end Adl
end PartIV
end ArithmeticRigidity
