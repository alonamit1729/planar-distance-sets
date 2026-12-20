/-
# Part IV: the norms of units at a wildly ramified prime, the approximation argument

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local` and the fact (LC) it quotes in the ramified
case: `N(𝒪_{K,v}^×)` has index 2 in `𝒪_v^×`, "including wildly ramified ones". This file proves
the algebraic core of that fact for residue characteristic 2, without local class field theory,
completions, or a uniformiser of the global prime; `WildMain.lean` does the counting.

Setting: a Dedekind domain `A`, a prime `P` with finite residue field and `2 ∈ P`, `2 ≠ 0`, and a
multiplicatively closed set `Nm ⊆ A` (the norms from `𝒪_K`) that contains the squares `a²` and
the values `1 + t b + n b²` (`= N(1 + bϖ)`, `n = N ϖ` of exact valuation 1, `t = Tr ϖ ∈ P`).

* `Good P Nm i`: every `u ≡ 1 (P^i)` is `≡` an element of `Nm` modulo `P^{i+1}`;
  `Half P Nm i g0`: every such `u` is `≡ h` or `≡ h g0` modulo `P^{i+1}`, `h ∈ Nm`.
* A family `1 + α b + β b²` in `Nm` gives: `good_of_sq` (`v(β) = i < v(α)`: squaring is onto
  the residue field), `good_of_lin` (`v(α) = i < v(β)`), `half_of_tie` (`v(β) = i ≤ v(α)`,
  `i ≥ 1`: the additive map `x ↦ x² + a₀ x` of the residue field has kernel of order `≤ 2`).
* **`levels`**: with `e = v(2)`, `m = v(t)`: the families `(1 + n^j c)²` and `N(1 + n^j b ϖ)`
  make every level good except one, `i0 = 2e` if `m > e` and `i0 = 2m - 1` if `m ≤ e`, which is
  half good. (`i0` is the break of the ramification filtration, `i0 + 1` the conductor exponent.)
* **`approx`**: hence there is `g0` such that every `u ∉ P` is `≡ h` or `≡ h g0` modulo `P^k`
  with `h ∈ Nm`, for every `k`: the classes of `Nm` have index at most 2 in `(A/P^k)^×`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.NKLevelTame

open NumberField IsDedekindDomain

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel
namespace Wild

section Dedekind

set_option linter.unusedSectionVars false

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (P : HeightOneSpectrum A)

/-- `x` has `P`-adic valuation exactly `a`. -/
def Exact (x : A) (a : ℕ) : Prop := x ∈ P.asIdeal ^ a ∧ x ∉ P.asIdeal ^ (a + 1)

theorem exact_iff_val {x : A} {a : ℕ} :
    Exact P x a ↔ P.intValuation x = WithZero.exp (-(a : ℤ)) := by
  unfold Exact
  rw [← P.intValuation_le_pow_iff_mem, ← P.intValuation_le_pow_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by
      rintro rfl
      exact h2 (by simp)
    rw [P.intValuation_if_neg hx] at h1 h2 ⊢
    rw [WithZero.exp_le_exp] at h1 h2
    congr 1
    push_cast at h2
    omega
  · intro h
    rw [h, WithZero.exp_le_exp, WithZero.exp_le_exp]
    push_cast
    constructor <;> omega

theorem exact_mul {x y : A} {a b : ℕ} (hx : Exact P x a) (hy : Exact P y b) :
    Exact P (x * y) (a + b) := by
  rw [exact_iff_val] at hx hy ⊢
  rw [map_mul, hx, hy, ← WithZero.exp_add]
  congr 1
  push_cast
  ring

theorem exact_one : Exact P (1 : A) 0 := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, pow_one]
  exact fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem exact_pow {x : A} (hx : Exact P x 1) (j : ℕ) : Exact P (x ^ j) j := by
  induction j with
  | zero => simpa using exact_one P
  | succ j ih => rw [pow_succ]; exact exact_mul P ih hx

theorem exists_exact {x : A} (hx : x ≠ 0) : ∃ e, Exact P x e :=
  ⟨_, (exact_iff_val P).2 (P.intValuation_if_neg hx)⟩

theorem pow_le_of_le {a b : ℕ} (h : a ≤ b) : P.asIdeal ^ b ≤ P.asIdeal ^ a :=
  Ideal.pow_le_pow_right h

theorem mul_mem_pow_add {x y : A} {a b : ℕ} (hx : x ∈ P.asIdeal ^ a) (hy : y ∈ P.asIdeal ^ b) :
    x * y ∈ P.asIdeal ^ (a + b) := by
  rw [pow_add]; exact Ideal.mul_mem_mul hx hy

theorem exists_inv_mod_pow' (k : ℕ) {s0 : A} (hs0 : s0 ∉ P.asIdeal) :
    ∃ t0, s0 * t0 - 1 ∈ P.asIdeal ^ k := by
  have h1 : Ideal.span {s0} ⊔ P.asIdeal = ⊤ := by
    by_contra hne
    have := P.isMaximal.eq_of_le hne le_sup_right
    exact hs0 (this ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
  have h2 : Ideal.span {s0} ⊔ P.asIdeal ^ k = ⊤ := Ideal.sup_pow_eq_top h1
  have h3 : (1 : A) ∈ Ideal.span {s0} ⊔ P.asIdeal ^ k := by rw [h2]; trivial
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.1 h3
  refine ⟨a, ?_⟩
  have : s0 * a - 1 = -b := by rw [← hab]; ring
  rw [this]; exact neg_mem hb

/-! ## Approximating by elements of a multiplicative set -/

variable (Nm : Set A)

/-- Every `u ≡ 1 (P^i)` is a norm modulo `P^{i+1}`. -/
def Good (i : ℕ) : Prop :=
  ∀ u : A, u - 1 ∈ P.asIdeal ^ i → ∃ h ∈ Nm, h - u ∈ P.asIdeal ^ (i + 1)

/-- Every `u ≡ 1 (P^i)` is a norm or `g0` times a norm modulo `P^{i+1}`. -/
def Half (i : ℕ) (g0 : A) : Prop :=
  ∀ u : A, u - 1 ∈ P.asIdeal ^ i →
    ∃ h ∈ Nm, h - u ∈ P.asIdeal ^ (i + 1) ∨ h * g0 - u ∈ P.asIdeal ^ (i + 1)

variable {Nm}

theorem exists_sq_sub_mem [Finite (A ⧸ P.asIdeal)] (h2 : (2 : A) ∈ P.asIdeal) (c : A) :
    ∃ b : A, b ^ 2 - c ∈ P.asIdeal := by
  have := P.isMaximal
  let _ := Ideal.Quotient.field P.asIdeal
  have h20 : (2 : A ⧸ P.asIdeal) = 0 := by
    have : Ideal.Quotient.mk P.asIdeal 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rwa [map_ofNat] at this
  have : CharP (A ⧸ P.asIdeal) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h20
  have hchar : ringChar (A ⧸ P.asIdeal) = 2 := ringChar.eq _ 2
  obtain ⟨a, ha⟩ := FiniteField.isSquare_of_char_two hchar (Ideal.Quotient.mk P.asIdeal c)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨r, ?_⟩
  rw [← map_mul] at ha
  rw [pow_two]
  exact Ideal.Quotient.eq.1 ha.symm

/-- The quadratic term dominates. -/
theorem good_of_sq [Finite (A ⧸ P.asIdeal)] (h2 : (2 : A) ∈ P.asIdeal) {α β : A} {i : ℕ}
    (hfam : ∀ b, 1 + α * b + β * b ^ 2 ∈ Nm) (hβ : Exact P β i)
    (hα : α ∈ P.asIdeal ^ (i + 1)) : Good P Nm i := by
  intro u hu
  obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot β (u - 1) hβ.1 hβ.2 hu
  obtain ⟨b, hb⟩ := exists_sq_sub_mem P h2 d
  refine ⟨_, hfam b, ?_⟩
  have e1 : 1 + α * b + β * b ^ 2 - u = α * b + β * (b ^ 2 - d) - e := by
    have : u = β * d + e + 1 := by rw [hde]; ring
    rw [this]; ring
  rw [e1]
  refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hα) ?_) he
  have := mul_mem_pow_add P hβ.1 (show b ^ 2 - d ∈ P.asIdeal ^ 1 by rwa [pow_one])
  exact this

/-- The linear term dominates. -/
theorem good_of_lin {α β : A} {i : ℕ}
    (hfam : ∀ b, 1 + α * b + β * b ^ 2 ∈ Nm) (hα : Exact P α i)
    (hβ : β ∈ P.asIdeal ^ (i + 1)) : Good P Nm i := by
  intro u hu
  obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot α (u - 1) hα.1 hα.2 hu
  refine ⟨_, hfam d, ?_⟩
  have e1 : 1 + α * d + β * d ^ 2 - u = β * d ^ 2 - e := by
    have : u = α * d + e + 1 := by rw [hde]; ring
    rw [this]; ring
  rw [e1]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hβ) he

/-- Both terms have the same valuation: the norms have index at most two at this level. -/
theorem half_of_tie [Finite (A ⧸ P.asIdeal)] (h2 : (2 : A) ∈ P.asIdeal) {α β : A} {i : ℕ}
    (hi : 1 ≤ i) (hfam : ∀ b, 1 + α * b + β * b ^ 2 ∈ Nm) (hβ : Exact P β i)
    (hα : α ∈ P.asIdeal ^ i) :
    ∃ g0, g0 - 1 ∈ P.asIdeal ^ i ∧ Half P Nm i g0 := by
  obtain ⟨a0, e0, he0, hae⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot β α hβ.1 hβ.2 hα
  have := P.isMaximal
  let _ := Ideal.Quotient.field P.asIdeal
  have h20 : (2 : A ⧸ P.asIdeal) = 0 := by
    have : Ideal.Quotient.mk P.asIdeal 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rwa [map_ofNat] at this
  let φ : (A ⧸ P.asIdeal) →+ (A ⧸ P.asIdeal) :=
    AddMonoidHom.mk' (fun x => x ^ 2 + Ideal.Quotient.mk P.asIdeal a0 * x) (by
      intro x y
      show (x + y) ^ 2 + Ideal.Quotient.mk P.asIdeal a0 * (x + y)
        = x ^ 2 + Ideal.Quotient.mk P.asIdeal a0 * x + (y ^ 2 + Ideal.Quotient.mk P.asIdeal a0 * y)
      linear_combination (x * y) * h20)
  have hφ : ∀ x, φ x = x ^ 2 + Ideal.Quotient.mk P.asIdeal a0 * x := fun x => rfl
  have hker : Nat.card φ.ker ≤ 2 := by
    have hsub : (φ.ker : Set (A ⧸ P.asIdeal)) ⊆ {0, -Ideal.Quotient.mk P.asIdeal a0} := by
      intro x hx
      have h1 : x ^ 2 + Ideal.Quotient.mk P.asIdeal a0 * x = 0 := hx
      have h3 : x * (x + Ideal.Quotient.mk P.asIdeal a0) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h3 with h | h
      · left; exact h
      · right; exact eq_neg_of_add_eq_zero_left h
    calc Nat.card φ.ker = (φ.ker : Set (A ⧸ P.asIdeal)).ncard := Nat.card_coe_set_eq _
      _ ≤ ({0, -Ideal.Quotient.mk P.asIdeal a0} : Set (A ⧸ P.asIdeal)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
          refine le_trans (Set.ncard_insert_le _ _) ?_
          rw [Set.ncard_singleton]
  have hidx : φ.range.index = Nat.card φ.ker := AddSubgroup.index_range
  have hc0 : ∃ c0 : A ⧸ P.asIdeal, ∀ c, c ∈ φ.range ∨ c + c0 ∈ φ.range := by
    have hne : φ.range.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    rcases (by omega : φ.range.index = 1 ∨ φ.range.index = 2) with h | h
    · refine ⟨0, fun c => Or.inl ?_⟩
      rw [AddSubgroup.index_eq_one.1 h]; trivial
    · obtain ⟨a, ha⟩ := AddSubgroup.index_eq_two_iff.1 h
      refine ⟨a, fun c => ?_⟩
      rcases ha c with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr h1
      · exact Or.inl h1
  obtain ⟨c0, hc0⟩ := hc0
  obtain ⟨C0, rfl⟩ := Ideal.Quotient.mk_surjective c0
  have hP1 : P.asIdeal ^ i ≤ P.asIdeal := by
    have := pow_le_of_le P hi; rwa [pow_one] at this
  refine ⟨1 + β * C0, ?_, ?_⟩
  · have : 1 + β * C0 - 1 = β * C0 := by ring
    rw [this]; exact Ideal.mul_mem_right _ _ hβ.1
  intro u hu
  obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ P.ne_bot β (u - 1) hβ.1 hβ.2 hu
  have hu' : u = β * d + e + 1 := by rw [hde]; ring
  have hmul : ∀ y : A, y ∈ P.asIdeal → β * y ∈ P.asIdeal ^ (i + 1) := fun y hy =>
    mul_mem_pow_add P hβ.1 (show y ∈ P.asIdeal ^ 1 by rwa [pow_one])
  rcases hc0 (Ideal.Quotient.mk P.asIdeal d) with h | h
  · obtain ⟨x, hx⟩ := h
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hφ, ← map_pow, ← map_mul, ← map_add, Ideal.Quotient.eq] at hx
    refine ⟨_, hfam b, Or.inl ?_⟩
    have e1 : 1 + α * b + β * b ^ 2 - u = β * (b ^ 2 + a0 * b - d) + e0 * b - e := by
      rw [hu', ← hae]; ring
    rw [e1]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (hmul _ hx) (Ideal.mul_mem_right _ _ he0)) he
  · obtain ⟨x, hx⟩ := h
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hφ, ← map_pow, ← map_mul, ← map_add, ← map_add, Ideal.Quotient.eq] at hx
    refine ⟨_, hfam b, Or.inr ?_⟩
    have e1 : (1 + α * b + β * b ^ 2) * (1 + β * C0) - u
        = β * (b ^ 2 + a0 * b - (d + C0)) + β * (2 * C0) + e0 * b - e
          + β * (C0 * (α * b + β * b ^ 2)) := by
      rw [hu', ← hae]; ring
    rw [e1]
    refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (hmul _ hx)
      (hmul _ (Ideal.mul_mem_right _ _ h2))) (Ideal.mul_mem_right _ _ he0)) he) (hmul _ ?_)
    exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hP1 hα))
      (Ideal.mul_mem_right _ _ (hP1 hβ.1)))

/-! ## Climbing the levels -/

theorem half_step (hmul : ∀ x ∈ Nm, ∀ y ∈ Nm, x * y ∈ Nm) {i : ℕ} {g0 : A}
    (hG : Half P Nm i g0) {u h : A} (hh : h ∈ Nm) (hhP : h ∉ P.asIdeal)
    (hhu : h - u ∈ P.asIdeal ^ i) :
    ∃ h' ∈ Nm, h' - u ∈ P.asIdeal ^ (i + 1) ∨ h' * g0 - u ∈ P.asIdeal ^ (i + 1) := by
  obtain ⟨t, ht⟩ := exists_inv_mod_pow' P (i + 1) hhP
  have hu' : u * t - 1 ∈ P.asIdeal ^ i := by
    have : u * t - 1 = (h * t - 1) - (h - u) * t := by ring
    rw [this]
    exact Ideal.sub_mem _ (pow_le_of_le P (Nat.le_succ i) ht) (Ideal.mul_mem_right _ _ hhu)
  obtain ⟨h'', hh'', hor⟩ := hG (u * t) hu'
  refine ⟨h'' * h, hmul _ hh'' _ hh, ?_⟩
  rcases hor with h1 | h1
  · left
    have : h'' * h - u = (h'' - u * t) * h + u * (h * t - 1) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ ht)
  · right
    have : h'' * h * g0 - u = (h'' * g0 - u * t) * h + u * (h * t - 1) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ ht)

theorem good_step (hmul : ∀ x ∈ Nm, ∀ y ∈ Nm, x * y ∈ Nm) {i : ℕ}
    (hG : Good P Nm i) {u h : A} (hh : h ∈ Nm) (hhP : h ∉ P.asIdeal)
    (hhu : h - u ∈ P.asIdeal ^ i) :
    ∃ h' ∈ Nm, h' - u ∈ P.asIdeal ^ (i + 1) := by
  have hH : Half P Nm i 1 := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := hG v hv
    exact ⟨x, hx, Or.inl hxv⟩
  obtain ⟨h', hh', hor⟩ := half_step P hmul hH hh hhP hhu
  refine ⟨h', hh', ?_⟩
  rcases hor with h1 | h1
  · exact h1
  · rwa [mul_one] at h1

theorem not_mem_of_sub {u h : A} {i : ℕ} (hi : 1 ≤ i) (hu : u ∉ P.asIdeal)
    (hhu : h - u ∈ P.asIdeal ^ i) : h ∉ P.asIdeal := by
  intro hh
  apply hu
  have h1 : h - u ∈ P.asIdeal := by
    have := pow_le_of_le P hi hhu; rwa [pow_one] at this
  have : u = h - (h - u) := by ring
  rw [this]; exact Ideal.sub_mem _ hh h1

theorem good_chain (hmul : ∀ x ∈ Nm, ∀ y ∈ Nm, x * y ∈ Nm) {a : ℕ} (b : ℕ) (hab : a ≤ b)
    (hG : ∀ i, a ≤ i → i < b → Good P Nm i) {u h : A} (hu : u ∉ P.asIdeal) (hh : h ∈ Nm)
    (hhP : h ∉ P.asIdeal) (hhu : h - u ∈ P.asIdeal ^ a) :
    ∃ h' ∈ Nm, h' ∉ P.asIdeal ∧ h' - u ∈ P.asIdeal ^ b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact ⟨h, hh, hhP, hhu⟩
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨h, hh, hhP, hhu⟩
    · obtain ⟨h1, hh1, h1P, h1u⟩ := ih (by omega) (fun i hi hib => hG i hi (by omega))
      obtain ⟨h2, hh2, h2u⟩ := good_step P hmul (hG b (by omega) (by omega)) hh1 h1P h1u
      exact ⟨h2, hh2, not_mem_of_sub P (by omega) hu h2u, h2u⟩

/-- **Index at most two**: if all levels but one are good and the exceptional level `i0 ≥ 1` is
half good, every `u ∉ P` is, modulo `P^k`, an element of `Nm` or `g0` times one. -/
theorem approx (hmul : ∀ x ∈ Nm, ∀ y ∈ Nm, x * y ∈ Nm) (h1 : (1 : A) ∈ Nm) {i0 : ℕ}
    (hi0 : 1 ≤ i0) {g0 : A} (hg0 : g0 - 1 ∈ P.asIdeal ^ i0) (hH : Half P Nm i0 g0)
    (hG : ∀ i, i ≠ i0 → Good P Nm i) (k : ℕ) {u : A} (hu : u ∉ P.asIdeal) :
    ∃ h ∈ Nm, h ∉ P.asIdeal ∧ (h - u ∈ P.asIdeal ^ k ∨ h * g0 - u ∈ P.asIdeal ^ k) := by
  have h1P : (1 : A) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have start : (1 : A) - u ∈ P.asIdeal ^ 0 := by simp
  rcases le_or_gt k i0 with hk | hk
  · obtain ⟨h, hh, hhP, hhu⟩ := good_chain P hmul k (Nat.zero_le k)
      (fun i _ hi => hG i (by omega)) hu h1 h1P start
    exact ⟨h, hh, hhP, Or.inl hhu⟩
  · obtain ⟨ha, hha, hhaP, hhau⟩ := good_chain P hmul i0 (Nat.zero_le _)
      (fun i _ hi => hG i (by omega)) hu h1 h1P start
    obtain ⟨hb, hhb, hor⟩ := half_step P hmul hH hha hhaP hhau
    rcases hor with hc | hc
    · have hbP := not_mem_of_sub P (by omega) hu hc
      obtain ⟨h, hh, hhP, hhu⟩ := good_chain P hmul k hk
        (fun i hi _ => hG i (by omega)) hu hhb hbP hc
      exact ⟨h, hh, hhP, Or.inl hhu⟩
    · have hg0P : g0 ∉ P.asIdeal := not_mem_of_sub P hi0 h1P hg0
      obtain ⟨s, hs⟩ := exists_inv_mod_pow' P k hg0P
      have hsP : s ∉ P.asIdeal := by
        intro hs'
        have h3 : g0 * s ∈ P.asIdeal := Ideal.mul_mem_left _ _ hs'
        exact not_mem_of_sub P (show 1 ≤ k by omega) h1P hs h3
      have hu2 : u * s ∉ P.asIdeal := fun h =>
        (P.isPrime.mem_or_mem h).elim hu hsP
      have hb2 : hb - u * s ∈ P.asIdeal ^ (i0 + 1) := by
        have : hb - u * s = (hb * g0 - u) * s - hb * (g0 * s - 1) := by ring
        rw [this]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hc)
          (Ideal.mul_mem_left _ _ (pow_le_of_le P hk hs))
      have hbP := not_mem_of_sub P (by omega) hu2 hb2
      obtain ⟨h, hh, hhP, hhu⟩ := good_chain P hmul k hk
        (fun i hi _ => hG i (by omega)) hu2 hhb hbP hb2
      refine ⟨h, hh, hhP, Or.inr ?_⟩
      have : h * g0 - u = (h - u * s) * g0 + u * (g0 * s - 1) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hhu) (Ideal.mul_mem_left _ _ hs)

theorem exact_mul' {x y : A} {a b c : ℕ} (hx : Exact P x a) (hy : Exact P y b)
    (h : a + b = c) : Exact P (x * y) c := h ▸ exact_mul P hx hy

theorem mem_mul' {x y : A} {a b c : ℕ} (hx : x ∈ P.asIdeal ^ a) (hy : y ∈ P.asIdeal ^ b)
    (h : c ≤ a + b) : x * y ∈ P.asIdeal ^ c := pow_le_of_le P h (mul_mem_pow_add P hx hy)

/-- **The levels of a ramified quadratic extension in residue characteristic 2.** Let `Nm`
contain the squares and the values `1 + t b + n b²` of the norm form (`n` a uniformiser,
`t ∈ P`). Then there is one level `i0 ≥ 1` (`2 v(2)` if `v(t) > v(2)`, `2 v(t) - 1` otherwise)
at which `Nm` is half good, and all other levels are good. -/
theorem levels [Finite (A ⧸ P.asIdeal)] (h2 : (2 : A) ∈ P.asIdeal) (h2ne : (2 : A) ≠ 0)
    {n t : A} (hn : Exact P n 1) (ht : t ∈ P.asIdeal) (hsq : ∀ a : A, a ^ 2 ∈ Nm)
    (hfam : ∀ b : A, 1 + t * b + n * b ^ 2 ∈ Nm) :
    ∃ i0 g0, 1 ≤ i0 ∧ g0 - 1 ∈ P.asIdeal ^ i0 ∧ Half P Nm i0 g0 ∧
      ∀ i, i ≠ i0 → Good P Nm i := by
  have famA : ∀ j : ℕ, ∀ b : A, 1 + (t * n ^ j) * b + n ^ (2 * j + 1) * b ^ 2 ∈ Nm := by
    intro j b
    have := hfam (n ^ j * b)
    have e : 1 + t * (n ^ j * b) + n * (n ^ j * b) ^ 2
        = 1 + (t * n ^ j) * b + n ^ (2 * j + 1) * b ^ 2 := by ring
    rwa [e] at this
  have famB : ∀ j : ℕ, ∀ c : A, 1 + (2 * n ^ j) * c + n ^ (2 * j) * c ^ 2 ∈ Nm := by
    intro j c
    have := hsq (1 + n ^ j * c)
    have e : (1 + n ^ j * c) ^ 2 = 1 + (2 * n ^ j) * c + n ^ (2 * j) * c ^ 2 := by ring
    rwa [e] at this
  have hnj : ∀ j, Exact P (n ^ j) j := exact_pow P hn
  obtain ⟨e, he⟩ := exists_exact P h2ne
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · exact absurd (by rwa [zero_add, pow_one]) he.2
    · exact h
  have evenB : ∀ j, j < e → Good P Nm (2 * j) := fun j hj =>
    good_of_sq P h2 (famB j) (hnj (2 * j)) (mem_mul' P he.1 (hnj j).1 (by omega))
  by_cases htA : t ∈ P.asIdeal ^ (e + 1)
  · refine ⟨2 * e, ?_⟩
    obtain ⟨g0, hg0, hH⟩ := half_of_tie P h2 (show 1 ≤ 2 * e by omega) (famB e) (hnj (2 * e))
      (mem_mul' P he.1 (hnj e).1 (by omega))
    refine ⟨g0, by omega, hg0, hH, ?_⟩
    intro i hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · exact evenB j (by omega)
      · exact good_of_sq P h2 (famA j) (hnj (2 * j + 1)) (mem_mul' P htA (hnj j).1 (by omega))
    · exact good_of_lin P (famB (i - e)) (exact_mul' P he (hnj (i - e)) (by omega))
        (pow_le_of_le P (by omega) (hnj (2 * (i - e))).1)
  · have ht0 : t ≠ 0 := by rintro rfl; exact htA (Ideal.zero_mem _)
    obtain ⟨m, hm⟩ := exists_exact P ht0
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd (by rwa [zero_add, pow_one]) hm.2
      · exact h
    have hme : m ≤ e := by
      by_contra hcon
      exact htA (pow_le_of_le P (by omega) hm.1)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨2 * m' + 1, ?_⟩
    obtain ⟨g0, hg0, hH⟩ := half_of_tie P h2 (show 1 ≤ 2 * m' + 1 by omega) (famA m')
      (hnj (2 * m' + 1)) (mem_mul' P hm.1 (hnj m').1 (by omega))
    refine ⟨g0, by omega, hg0, hH, ?_⟩
    intro i hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · exact evenB j (by omega)
      · exact good_of_sq P h2 (famA j) (hnj (2 * j + 1))
          (mem_mul' P hm.1 (hnj j).1 (by omega))
    · exact good_of_lin P (famA (i - (m' + 1))) (exact_mul' P hm (hnj (i - (m' + 1))) (by omega))
        (pow_le_of_le P (by omega) (hnj (2 * (i - (m' + 1)) + 1)).1)

end Dedekind

end Wild
end NKLevel
end PartIV
end ArithmeticRigidity
