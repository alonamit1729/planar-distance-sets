import ArithmeticRigidity.PartII.Eis.PropFProof
import ArithmeticRigidity.PartII.Eis.LocalGlobal
import ArithmeticRigidity.PartII.MainProofCounting
import Mathlib.NumberTheory.MulChar.Duality

/-!
# Part II, Section 6 for `ℤ[ω]`: Steps 1, 2, 5 of Proposition F

The port of `PartII/PropFFourier.lean` to the Eisenstein integers: `fibreFiniteLevel`, the
hypothesis `Eis.PropFProof.FibreFiniteLevel` (peeling of the split primes that divide `n` exactly
once, characters of `(ℤ[ω]/M)^×`, the Grössencharacters `ψ♯`). No `sorry`, no `axiom`.

## Changes from the `ℤ[i]` file

* `not_dvd_star`: for `N ϖ = q` prime, `q ≠ 3`, `ϖ ∤ ϖ̄` (the excluded ramified prime is `3`, not
  `2`). Proof: `ϖ ∣ ϖ̄` gives `q ∣ tr ϖ = 2a - b` and `q ∣ N(ϖ - ϖ̄) = 3b²`, so `q² ∣ 4q`.
* The units enter only through `IsUnit`, so the averaging over the units (`sum_Zn_unit`,
  `sum_zero_of_not_unitCond`) is unchanged; `UnitCond c k` is `χ(u) u^k = 1` for the six units.
* `nontrivial_sharp` (`ψ♯` is nontrivial for `k ≠ 0`): the element is `α = 1 + Tω`,
  `T = M(|k| + 1)`; `α ≡ ᾱ ≡ 1 (mod M)`, and the coefficient of `ω` in `α^K` is `T(K + T y)`
  (`pow_one_T`), not zero, so `α^K` is not real. This is the formalization's own element, as in
  the `ℤ[i]` file (`1 + iT`); the paper's `α = 1 + 3M + Mω` is checked separately
  (`paper_alpha`, with `paper_alpha_simple_fails` for the paper's remark on `1 + M + Mω`).
* `diag_tri`: `diag (a + bω) = dg a b` for the rounding embedding of `Eis/Fibres.lean`. The
  elements `dg a b` of `Ô` and their lemmas are those of `PartII/MainProofCounting.lean` (the type
  `Ohat` is the same for both rings).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.Eis.PropFFourier

open ArithmeticRigidity ArithmeticRigidity.PartII
open ArithmeticRigidity.PartII.Eis.Fibres ArithmeticRigidity.PartII.Eis.FibreSums
open ArithmeticRigidity.PartII.Eis.PropFProof ArithmeticRigidity.PartII.Eis.LocalGlobal

noncomputable section

open ArithmeticRigidity.PartII.MainProof (dg dg_add nsmul_dg)

open _root_.Classical

attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one QuadraticAlgebra.re_zero
  QuadraticAlgebra.im_zero QuadraticAlgebra.re_ofNat QuadraticAlgebra.im_ofNat

/-! ## The fibre `Φ_n` as a finite set of Eisenstein integers -/

theorem Zn_finite (n : ℕ) : {z : EisInt | z.norm = (n : ℤ)}.Finite := by
  refine Set.Finite.of_finite_image (f := EisInt.toComplex) ((Phi_fin n).subset ?_)
    (EisInt.toComplex_injective.injOn)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨mem_gauss_iff.mpr ⟨z, rfl⟩, ?_⟩
  rw [N_toComplex, hz]; simp

/-- `{z ∈ ℤ[ω] : N z = n}`. -/
def Zn (n : ℕ) : Finset EisInt := (Zn_finite n).toFinset

theorem mem_Zn {n : ℕ} {z : EisInt} : z ∈ Zn n ↔ z.norm = (n : ℤ) := by
  simp [Zn]

theorem Phi_eq_image (n : ℕ) :
    Phi triLattice n = EisInt.toComplex '' (Zn n : Set EisInt) := by
  ext d
  constructor
  · rintro ⟨hd, hN⟩
    obtain ⟨z, rfl⟩ := mem_gauss_iff.mp hd
    refine ⟨z, ?_, rfl⟩
    rw [Finset.mem_coe, mem_Zn]
    rw [N_toComplex] at hN
    exact_mod_cast hN
  · rintro ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, mem_Zn] at hz
    refine ⟨mem_gauss_iff.mpr ⟨z, rfl⟩, ?_⟩
    rw [N_toComplex, hz]; simp

theorem finsum_Phi {E : Type*} [AddCommMonoid E] (n : ℕ) (f : ℂ → E) :
    ∑ᶠ d ∈ Phi triLattice n, f d = ∑ z ∈ Zn n, f (EisInt.toComplex z) := by
  rw [Phi_eq_image, finsum_mem_image (EisInt.toComplex_injective.injOn),
    finsum_mem_coe_finset]

theorem r_eq_Zn (n : ℕ) : r triLattice n = (Zn n).card := by
  unfold r
  rw [Phi_eq_image, Set.ncard_image_of_injective _ EisInt.toComplex_injective,
    Set.ncard_coe_finset]

/-! ## Step 1: peeling a split prime that divides `n` exactly once -/

theorem not_dvd_star {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 3) {ϖ : EisInt}
    (hϖ : ϖ.norm = q) : ¬ ϖ ∣ star ϖ := by
  rintro ⟨c, hc⟩
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  -- the trace
  have h1 : ((2 * ϖ.re - ϖ.im : ℤ) : EisInt) = ϖ * (1 + c) := by
    rw [mul_add, mul_one, ← hc]
    ext <;> simp; ring
  have h2 := congrArg QuadraticAlgebra.norm h1
  rw [EisInt.norm_intCast, EisInt.norm_mul, hϖ] at h2
  have h4 : (q : ℤ) ∣ 2 * ϖ.re - ϖ.im := by
    rcases hqp.dvd_or_dvd (⟨_, h2⟩ : (q : ℤ) ∣ (2 * ϖ.re - ϖ.im) * (2 * ϖ.re - ϖ.im)) with h | h <;>
      exact h
  -- the difference
  have h1' : (⟨ϖ.im, 2 * ϖ.im⟩ : EisInt) = ϖ * (1 - c) := by
    rw [mul_sub, mul_one, ← hc]
    ext <;> simp; ring
  have h2' := congrArg QuadraticAlgebra.norm h1'
  rw [EisInt.norm_mul, hϖ, EisInt.norm_def] at h2'
  simp only at h2'
  have h3' : (q : ℤ) ∣ 3 * (ϖ.im * ϖ.im) := ⟨_, by rw [← h2']; ring⟩
  have h5 : (q : ℤ) ∣ ϖ.im := by
    rcases hqp.dvd_or_dvd h3' with h | h
    · exfalso
      have : q ∣ 3 := by exact_mod_cast h
      rcases (Nat.dvd_prime Nat.prime_three).mp this with h | h
      · exact hq.one_lt.ne' h
      · exact hq2 h
    · rcases hqp.dvd_or_dvd h with h | h <;> exact h
  have hn : (2 * ϖ.re - ϖ.im) ^ 2 + 3 * ϖ.im ^ 2 = 4 * q := by
    rw [← hϖ, EisInt.four_mul_norm]
  obtain ⟨t, ht⟩ := h4
  obtain ⟨s, hs⟩ := h5
  rw [ht, hs] at hn
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.one_lt
  have h6 : (q : ℤ) * (t ^ 2 + 3 * s ^ 2) = 4 := by
    apply mul_left_cancel₀ hq0.ne'
    linear_combination hn
  have h7 : 0 < t ^ 2 + 3 * s ^ 2 := by
    by_contra h
    have : t ^ 2 + 3 * s ^ 2 = 0 := le_antisymm (not_lt.mp h) (by positivity)
    rw [this] at h6; simp at h6
  have hq4 : (q : ℤ) ≤ 4 := by nlinarith
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have ht1 : t ^ 2 ≤ 2 := by nlinarith [sq_nonneg s]
  have hs2 : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith
  have ht2 : -1 ≤ t ∧ t ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hs3, hs4⟩ := hs2
  obtain ⟨ht3, ht4⟩ := ht2
  have hq' : q = 4 := by
    have : (q : ℤ) = 4 := by
      interval_cases s <;> interval_cases t <;> norm_num at h6 <;> omega
    exact_mod_cast this
  rw [hq'] at hq
  norm_num at hq

theorem peel_one {E : Type*} [AddCommMonoid E] {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 3)
    (hqm : ¬ q ∣ m) {ϖ : EisInt} (hϖ : ϖ.norm = q) (F : EisInt → E) :
    ∑ z ∈ Zn (q * m), F z = ∑ z ∈ Zn m, (F (ϖ * z) + F (star ϖ * z)) := by
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    simp at hϖ
    exact hq.ne_zero (by exact_mod_cast hϖ.symm)
  have hs0 : star ϖ ≠ 0 := by simpa using hϖ0
  have hsn : (star ϖ).norm = q := by rw [EisInt.norm_conj, hϖ]
  have hP := prime_of_norm_prime hϖ hq
  have hset : Zn (q * m) = (Zn m).image (fun z => ϖ * z) ∪ (Zn m).image (fun z => star ϖ * z) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, mem_Zn]
    constructor
    · intro hz
      have hz' : z.norm = ((q * m : ℕ) : ℤ) := hz
      rcases dvd_or_star_dvd hz' hϖ hq (dvd_mul_right q m) with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · refine Or.inl ⟨c, ?_, rfl⟩
        rw [EisInt.norm_mul, hϖ] at hz
        push_cast at hz
        exact mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) hz
      · refine Or.inr ⟨c, ?_, rfl⟩
        rw [EisInt.norm_mul, hsn] at hz
        push_cast at hz
        exact mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) hz
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · rw [EisInt.norm_mul, hϖ, hc]; push_cast; ring
      · rw [EisInt.norm_mul, hsn, hc]; push_cast; ring
  have hdisj : Disjoint ((Zn m).image (fun z => ϖ * z)) ((Zn m).image (fun z => star ϖ * z)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z', hz', h⟩ := Finset.mem_image.mp hx'
    rw [mem_Zn] at hz'
    have hd : ϖ ∣ star ϖ * z' := ⟨z, h⟩
    rcases hP.dvd_or_dvd hd with h1 | ⟨c, rfl⟩
    · exact not_dvd_star hq hq2 hϖ h1
    · rw [EisInt.norm_mul, hϖ] at hz'
      exact hqm (Int.natCast_dvd_natCast.mp ⟨c.norm, hz'.symm⟩)
  rw [hset, Finset.sum_union hdisj, Finset.sum_add_distrib,
    Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ hϖ0 h),
    Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ hs0 h)]

theorem card_peel {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 3) (hqm : ¬ q ∣ m) {ϖ : EisInt}
    (hϖ : ϖ.norm = q) : (Zn (q * m)).card = 2 * (Zn m).card := by
  have h := peel_one hq hq2 hqm hϖ (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h]; ring

/-- Peeling a set `Q` of primes that divide `n` exactly once, for a function that is multiplied
by `a q`, `b q` under multiplication by `ϖ_q`, `ϖ̄_q`. -/
theorem peel_bound (F : EisInt → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) (ϖ : ℕ → EisInt)
    (a b : ℕ → ℂ) (Q : Finset ℕ) :
    ∀ n : ℕ, (∀ q ∈ Q, q.Prime ∧ q ≠ 3 ∧ n.factorization q = 1 ∧ (ϖ q).norm = q ∧
        (∀ z, F (ϖ q * z) = a q * F z) ∧ (∀ z, F (star (ϖ q) * z) = b q * F z)) →
      ‖∑ z ∈ Zn n, F z‖ ≤ (∏ q ∈ Q, (‖a q + b q‖ / 2)) * (Zn n).card := by
  induction Q using Finset.induction_on with
  | empty =>
    intro n _
    rw [Finset.prod_empty, one_mul]
    calc ‖∑ z ∈ Zn n, F z‖ ≤ ∑ z ∈ Zn n, ‖F z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ Zn n, (1 : ℝ) := Finset.sum_le_sum fun z _ => hF z
      _ = (Zn n).card := by simp
  | insert q Q hqQ ih =>
    intro n hn
    obtain ⟨hq, hq2, hfac, hϖ, ha, hb⟩ := hn q (Finset.mem_insert_self q Q)
    have hn0 : n ≠ 0 := by rintro rfl; simp at hfac
    have hqn : q ∣ n := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at hfac
      exact zero_ne_one hfac
    obtain ⟨m, rfl⟩ := hqn
    have hm0 : m ≠ 0 := by rintro rfl; exact hn0 (mul_zero q)
    have hfm : ∀ p, (q * m).factorization p = (if p = q then 1 else 0) + m.factorization p := by
      intro p
      rw [Nat.factorization_mul hq.ne_zero hm0, Finsupp.add_apply, hq.factorization,
        Finsupp.single_apply]
    have hqm : ¬ q ∣ m := by
      intro h
      have h1 := hq.factorization_pos_of_dvd hm0 h
      have h2 := hfm q
      rw [if_pos rfl, hfac] at h2
      omega
    have hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 3 ∧ m.factorization p = 1 ∧ (ϖ p).norm = p ∧
        (∀ z, F (ϖ p * z) = a p * F z) ∧ (∀ z, F (star (ϖ p) * z) = b p * F z) := by
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := hn p (Finset.mem_insert_of_mem hp)
      refine ⟨h1, h2, ?_, h4⟩
      have hpq : p ≠ q := by rintro rfl; exact hqQ hp
      rw [hfm p, if_neg hpq, zero_add] at h3
      exact h3
    have h := ih m hQ
    rw [peel_one hq hq2 hqm hϖ F, card_peel hq hq2 hqm hϖ, Finset.prod_insert hqQ]
    have : ∑ z ∈ Zn m, (F (ϖ q * z) + F (star (ϖ q) * z)) = (a q + b q) * ∑ z ∈ Zn m, F z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [ha, hb]; ring
    rw [this, norm_mul]
    push_cast
    have h0 : 0 ≤ ‖a q + b q‖ := norm_nonneg _
    calc ‖a q + b q‖ * ‖∑ z ∈ Zn m, F z‖
        ≤ ‖a q + b q‖ * ((∏ q ∈ Q, (‖a q + b q‖ / 2)) * (Zn m).card) :=
          mul_le_mul_of_nonneg_left h h0
      _ = ‖a q + b q‖ / 2 * (∏ q ∈ Q, (‖a q + b q‖ / 2)) * (2 * (Zn m).card) := by ring

/-! ## Characters of `(ℤ[ω]/M)^×` -/

/-- `ℤ[ω]/M`. -/
abbrev RM (M : ℕ) : Type := EisInt ⧸ gI M

instance (M : ℕ) [NeZero M] : Finite (RM M) := by
  refine Finite.of_surjective (fun p : ZMod M × ZMod M => gπ M (glift M p)) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨gred M x, gπ_glift_gred M x⟩

instance (M : ℕ) [NeZero M] : Fintype (RM M) := Fintype.ofFinite _

instance (M : ℕ) [NeZero M] : Fintype (MulChar (RM M) ℂ) := Fintype.ofFinite _

theorem isUnit_gπ_iff (M : ℕ) (a : EisInt) :
    IsUnit (gπ M a) ↔ IsCoprime a (M : EisInt) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (gπ M), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
    obtain ⟨c, hc⟩ := hb
    refine ⟨b, -c, ?_⟩
    push_cast at hc
    linear_combination hc
  · rintro ⟨u, v, h⟩
    apply IsUnit.of_mul_eq_one (gπ M u)
    rw [← map_mul, ← map_one (gπ M), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-v, ?_⟩
    push_cast
    linear_combination h

theorem gπ_add_mul (M : ℕ) (a b : EisInt) : gπ M (a + (M : EisInt) * b) = gπ M a := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨b, by push_cast; ring⟩

/-- `z / |z|`. -/
def ang (a : EisInt) : ℂ := EisInt.toComplex a / (‖EisInt.toComplex a‖ : ℂ)

theorem ang_mul (a b : EisInt) : ang (a * b) = ang a * ang b := by
  unfold ang
  rw [map_mul, norm_mul]
  push_cast
  rw [mul_div_mul_comm]

theorem conj_ang_star (a : EisInt) : (starRingEnd ℂ) (ang (star a)) = ang a := by
  unfold ang
  rw [EisInt.toComplex_star, map_div₀, Complex.conj_conj, Complex.conj_ofReal,
    RCLike.norm_conj]

theorem norm_ang_le (a : EisInt) : ‖ang a‖ ≤ 1 := by
  unfold ang
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self_le_one _

theorem norm_ang_zpow_le (a : EisInt) (k : ℤ) (ha : a ≠ 0) : ‖ang a ^ k‖ = 1 := by
  have h0 : ‖EisInt.toComplex a‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact ha (EisInt.toComplex_injective (by rw [h, map_zero]))
  have : ‖ang a‖ = 1 := by
    unfold ang
    rw [norm_div, Complex.norm_real, norm_norm, div_self h0]
  rw [norm_zpow, this, one_zpow]

theorem psi_eq (χ : EisInt → ℂ) (ℓ : ℤ) (a : EisInt) : psi χ ℓ a = χ a * ang a ^ ℓ := rfl

section Char

variable {M : ℕ} [NeZero M]

theorem norm_char_unit (c : MulChar (RM M) ℂ) {x : RM M} (hx : IsUnit x) : ‖c x‖ = 1 := by
  have h1 : hx.unit ^ Nat.card (RM M)ˣ = 1 := pow_card_eq_one'
  have h2 : x ^ Nat.card (RM M)ˣ = 1 := by
    have := congrArg (Units.val) h1
    rw [Units.val_pow_eq_pow_val, Units.val_one, hx.unit_spec] at this
    exact this
  have h3 : c x ^ Nat.card (RM M)ˣ = 1 := by rw [← map_pow, h2, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one h3 Nat.card_pos.ne'

theorem norm_char_le (c : MulChar (RM M) ℂ) (x : RM M) : ‖c x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · exact (norm_char_unit c hx).le
  · rw [c.map_nonunit hx, norm_zero]; exact zero_le_one

/-- `χ` as a function on `ℤ[ω]`. -/
def chi (c : MulChar (RM M) ℂ) (a : EisInt) : ℂ := c (gπ M a)

/-- `χ♯(α) = χ(α) conj χ(ᾱ)`. -/
def chiSharp (c : MulChar (RM M) ℂ) (a : EisInt) : ℂ :=
  c (gπ M a) * (starRingEnd ℂ) (c (gπ M (star a)))

omit [NeZero M] in
theorem isUnit_gπ_star {a : EisInt} (h : IsUnit (gπ M a)) : IsUnit (gπ M (star a)) := by
  rw [isUnit_gπ_iff] at h ⊢
  obtain ⟨u, v, h⟩ := h
  refine ⟨star u, star v, ?_⟩
  have := congrArg star h
  simpa using this

/-- The unit condition for `(χ, k)`. -/
def UnitCond (c : MulChar (RM M) ℂ) (k : ℤ) : Prop :=
  ∀ u : EisInt, IsUnit u → chi c u * (EisInt.toComplex u) ^ k = 1

theorem isGrossen_sharp (c : MulChar (RM M) ℂ) (k : ℤ) (hu : UnitCond c k) :
    IsGrossen M (chiSharp c) (2 * k) where
  mul a b := by
    unfold chiSharp
    simp only [star_mul', map_mul]; ring
  periodic a b := by
    unfold chiSharp
    have : star (a + (M : EisInt) * b) = star a + (M : EisInt) * star b := by
      rw [star_add, star_mul']; simp
    rw [this, gπ_add_mul, gπ_add_mul]
  norm_one a ha := by
    unfold chiSharp
    have h1 := (isUnit_gπ_iff M a).mpr ha
    rw [norm_mul, RCLike.norm_conj, norm_char_unit c h1, norm_char_unit c (isUnit_gπ_star h1),
      one_mul]
  zero a ha := by
    unfold chiSharp
    rw [c.map_nonunit (fun h => ha ((isUnit_gπ_iff M a).mp h)), zero_mul]
  units u hu' := by
    have h1 := hu u hu'
    have hus : IsUnit (star u) := hu'.star
    have hgu : IsUnit (gπ M (star u)) := hus.map (gπ M)
    have hn : u * star u = 1 := by
      have h := EisInt.norm_eq_mul_conj u
      rw [← h]
      have : u.norm = 1 := by
        have := EisInt.norm_eq_one_iff.mpr hu'
        exact this
      rw [this]; simp
    have h2 : c (gπ M u) * c (gπ M (star u)) = 1 := by
      rw [← map_mul, ← map_mul, hn, map_one, map_one]
    have h3 : (starRingEnd ℂ) (c (gπ M (star u))) = c (gπ M u) := by
      have hnorm := norm_char_unit c hgu
      have h4 : c (gπ M (star u)) * (starRingEnd ℂ) (c (gπ M (star u))) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
      have h5 : c (gπ M (star u)) ≠ 0 := by
        intro h; rw [h, zero_mul] at h4; exact zero_ne_one h4
      apply mul_left_cancel₀ h5
      rw [h4, mul_comm, h2]
    unfold chiSharp
    rw [h3, two_mul, zpow_add₀]
    · unfold chi at h1
      calc c (gπ M u) * c (gπ M u) * (EisInt.toComplex u ^ k * EisInt.toComplex u ^ k)
          = (c (gπ M u) * EisInt.toComplex u ^ k) ^ 2 := by ring
        _ = 1 := by rw [h1]; simp
    · intro h
      rw [h] at h1
      rcases eq_or_ne k 0 with rfl | hk
      · simp at h1
        have := hu'.ne_zero
        exact this (EisInt.toComplex_injective (by rw [h, map_zero]))
      · rw [zero_zpow k hk, mul_zero] at h1
        exact zero_ne_one h1

/-! ## Step 2: the sum of an equivariant function over `Φ_n` -/

omit [NeZero M] in
theorem norm_of_isUnit {u : EisInt} (hu : IsUnit u) : u.norm = 1 := by
  exact EisInt.norm_eq_one_iff.mpr hu

omit [NeZero M] in
theorem norm_toComplex_unit {u : EisInt} (hu : IsUnit u) :
    ‖EisInt.toComplex u‖ = 1 := by
  have h := N_toComplex u
  rw [N_eq, norm_of_isUnit hu] at h
  rw [← Real.sqrt_sq (norm_nonneg (EisInt.toComplex u)), h]; simp

omit [NeZero M] in
theorem sum_Zn_unit {E : Type*} [AddCommMonoid E] (n : ℕ) {ε : EisInt} (hε : IsUnit ε)
    (F : EisInt → E) : ∑ z ∈ Zn n, F (ε * z) = ∑ z ∈ Zn n, F z := by
  obtain ⟨ε', hε'⟩ := hε.exists_left_inv
  have hu' : IsUnit ε' := IsUnit.of_mul_eq_one _ hε'
  refine Finset.sum_nbij' (fun z => ε * z) (fun z => ε' * z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_Zn] at hz ⊢
    rw [EisInt.norm_mul, norm_of_isUnit hε, hz, one_mul]
  · intro z hz
    rw [mem_Zn] at hz ⊢
    rw [EisInt.norm_mul, norm_of_isUnit hu', hz, one_mul]
  · intro z _
    rw [← mul_assoc, hε', one_mul]
  · intro z _
    rw [← mul_assoc, mul_comm ε, hε', one_mul]
  · intro z _; rfl

/-- `F(z) = G(z mod M) (z/|z|)^k`. -/
def Fk (G : RM M → ℂ) (k : ℤ) (z : EisInt) : ℂ := G (gπ M z) * ang z ^ k

/-- `G(γ y) = χ(γ) G(y)` for `γ ∈ (ℤ[ω]/M)^×`. -/
def Equivariant (c : MulChar (RM M) ℂ) (G : RM M → ℂ) : Prop :=
  ∀ x y : RM M, IsUnit x → G (x * y) = c x * G y

omit [NeZero M] in
theorem Fk_mul {c : MulChar (RM M) ℂ} {G : RM M → ℂ} (hG : Equivariant c G) (k : ℤ)
    {w : EisInt} (hw : IsUnit (gπ M w)) (z : EisInt) :
    Fk G k (w * z) = psi (chi c) k w * Fk G k z := by
  unfold Fk
  rw [psi_eq, map_mul, hG _ _ hw, ang_mul, mul_zpow]
  unfold chi
  ring

omit [NeZero M] in
theorem norm_ang_zpow_le' (a : EisInt) (k : ℤ) : ‖ang a ^ k‖ ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have : ang 0 = 0 := by simp [ang]
      rw [this, zero_zpow k hk, norm_zero]; exact zero_le_one
  · exact (norm_ang_zpow_le a k ha).le

omit [NeZero M] in
theorem norm_Fk_le {G : RM M → ℂ} (hG : ∀ y, ‖G y‖ ≤ 1) (k : ℤ) (z : EisInt) :
    ‖Fk G k z‖ ≤ 1 := by
  unfold Fk
  rw [norm_mul]
  exact mul_le_one₀ (hG _) (norm_nonneg _) (norm_ang_zpow_le' z k)

theorem norm_psi_chi_le (c : MulChar (RM M) ℂ) (k : ℤ) (a : EisInt) :
    ‖psi (chi c) k a‖ ≤ 1 := by
  rw [psi_eq, norm_mul]
  exact mul_le_one₀ (norm_char_le c _) (norm_nonneg _) (norm_ang_zpow_le' a k)

omit [NeZero M] in
/-- The characters that are not trivial on the units of `ℤ[ω]` do not contribute. -/
theorem sum_zero_of_not_unitCond {c : MulChar (RM M) ℂ} {G : RM M → ℂ} (hG : Equivariant c G)
    (k : ℤ) (h : ¬ UnitCond c k) (n : ℕ) : ∑ z ∈ Zn n, Fk G k z = 0 := by
  unfold UnitCond at h
  push Not at h
  obtain ⟨ε, hε, hne⟩ := h
  have h1 := sum_Zn_unit n hε (Fk G k)
  have h2 : ∀ z, Fk G k (ε * z) = (chi c ε * EisInt.toComplex ε ^ k) * Fk G k z := by
    intro z
    rw [Fk_mul hG k (hε.map (gπ M)), psi_eq]
    unfold ang
    rw [norm_toComplex_unit hε]; simp
  rw [Finset.sum_congr rfl (fun z _ => h2 z), ← Finset.mul_sum] at h1
  have h3 : (chi c ε * EisInt.toComplex ε ^ k - 1) * ∑ z ∈ Zn n, Fk G k z = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

/-- `|ψ(ϖ) + ψ(ϖ̄)| ≤ √3` at the primes of `𝒫_{ψ♯}`. -/
theorem factor_bound (c : MulChar (RM M) ℂ) (k : ℤ) {π : EisInt}
    (h : (psi (chiSharp c) (2 * k) π).re + (psi (chiSharp c) (2 * k) (star π)).re ≤ 1) :
    ‖psi (chi c) k π + psi (chi c) k (star π)‖ / 2 ≤ Real.sqrt 3 / 2 := by
  set A := psi (chi c) k π with hA
  set B := psi (chi c) k (star π) with hB
  have hang : (starRingEnd ℂ) (ang π) = ang (star π) := by
    have := conj_ang_star (star π)
    rwa [star_star] at this
  have e1 : psi (chiSharp c) (2 * k) π = A * (starRingEnd ℂ) B := by
    rw [hA, hB, psi_eq, psi_eq, psi_eq, map_mul, map_zpow₀, conj_ang_star, zpow_mul]
    unfold chiSharp chi
    rw [zpow_two, mul_zpow]; ring
  have e2 : psi (chiSharp c) (2 * k) (star π) = (starRingEnd ℂ) A * B := by
    rw [hA, hB, psi_eq, psi_eq, psi_eq, map_mul, map_zpow₀, hang, zpow_mul]
    unfold chiSharp chi
    rw [zpow_two, mul_zpow, star_star]; ring
  have e3 : ((starRingEnd ℂ) A * B).re = (A * (starRingEnd ℂ) B).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [e1, e2, e3] at h
  have hA1 : Complex.normSq A ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_psi_chi_le c k π
    nlinarith [norm_nonneg A]
  have hB1 : Complex.normSq B ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_psi_chi_le c k (star π)
    nlinarith [norm_nonneg B]
  have h3 : ‖A + B‖ ^ 2 ≤ 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    linarith
  have h4 : ‖A + B‖ ≤ Real.sqrt 3 := (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr h3
  linarith

/-- **Steps 1, 2 for one character.** -/
theorem char_bound (c : MulChar (RM M) ℂ) {G : RM M → ℂ} (hG : Equivariant c G)
    (hG1 : ∀ y, ‖G y‖ ≤ 1) (k : ℤ) (n k₁ : ℕ)
    (hω : k₁ ≤ omegaStarP (Ppsi M (chiSharp c) (2 * k)) n) :
    ‖∑ z ∈ Zn n, Fk G k z‖ ≤ (Real.sqrt 3 / 2) ^ k₁ * (Zn n).card := by
  set P := Ppsi M (chiSharp c) (2 * k) with hP
  set Q := n.primeFactors.filter (fun p => p ∈ P ∧ n.factorization p = 1) with hQ
  have hω' : k₁ ≤ Q.card := hω
  let ϖ : ℕ → EisInt := fun q => if h : q ∈ P then h.2.2.2.choose else 0
  have hϖ : ∀ q ∈ P, (ϖ q).norm = (q : ℤ) ∧
      (psi (chiSharp c) (2 * k) (ϖ q)).re + (psi (chiSharp c) (2 * k) (star (ϖ q))).re ≤ 1 := by
    intro q hq
    have : ϖ q = hq.2.2.2.choose := dif_pos hq
    rw [this]
    exact hq.2.2.2.choose_spec
  have hs3 : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hs0 : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have h1 := peel_bound (Fk G k) (norm_Fk_le hG1 k) ϖ (fun q => psi (chi c) k (ϖ q))
    (fun q => psi (chi c) k (star (ϖ q))) Q n (by
      intro q hq
      obtain ⟨-, hqP, hfac⟩ := Finset.mem_filter.mp hq
      obtain ⟨hn, -⟩ := hϖ q hqP
      have hqp : q.Prime := hqP.1
      have hq2 : q ≠ 3 := by
        have := hqP.2.1
        omega
      have hsn : (star (ϖ q)).norm = (q : ℤ) := by rw [EisInt.norm_conj, hn]
      exact ⟨hqp, hq2, hfac, hn,
        fun z => Fk_mul hG k (isUnit_gπ M (gunit_of_norm_prime M hn hqp hqP.2.2.1)) z,
        fun z => Fk_mul hG k (isUnit_gπ M (gunit_of_norm_prime M hsn hqp hqP.2.2.1)) z⟩)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  calc ∏ q ∈ Q, (‖psi (chi c) k (ϖ q) + psi (chi c) k (star (ϖ q))‖ / 2)
      ≤ ∏ _q ∈ Q, (Real.sqrt 3 / 2) := by
        refine Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q hq => ?_)
        obtain ⟨-, hqP, -⟩ := Finset.mem_filter.mp hq
        exact factor_bound c k (hϖ q hqP).2
    _ = (Real.sqrt 3 / 2) ^ Q.card := by rw [Finset.prod_const]
    _ ≤ (Real.sqrt 3 / 2) ^ k₁ := pow_le_pow_of_le_one hs0 hs3 hω'

theorem char_bound_scaled (c : MulChar (RM M) ℂ) {G : RM M → ℂ} (hG : Equivariant c G)
    {B : ℝ} (hB : 0 < B) (hG1 : ∀ y, ‖G y‖ ≤ B) (k : ℤ) (n k₁ : ℕ)
    (hω : k₁ ≤ omegaStarP (Ppsi M (chiSharp c) (2 * k)) n) :
    ‖∑ z ∈ Zn n, Fk G k z‖ ≤ B * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card) := by
  have hG' : Equivariant c (fun y => G y / B) := by
    intro x y hx
    change G (x * y) / B = c x * (G y / B)
    rw [hG x y hx]; ring
  have hb : ∀ y, ‖G y / B‖ ≤ 1 := by
    intro y
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le, div_le_one hB]
    exact hG1 y
  have h := char_bound c hG' hb k n k₁ hω
  have he : ∑ z ∈ Zn n, Fk G k z = (B : ℂ) * ∑ z ∈ Zn n, Fk (fun y => G y / B) k z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold Fk
    have : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    field_simp
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  exact mul_le_mul_of_nonneg_left h hB.le

/-! ## Step 5: the expansion in characters -/

/-- The `χ`-component of `G` (not normalised). -/
def proj (c : MulChar (RM M) ℂ) (G : RM M → ℂ) (y : RM M) : ℂ :=
  ∑ γ : (RM M)ˣ, c ((γ⁻¹ : (RM M)ˣ) : RM M) * G ((γ : RM M) * y)

theorem proj_equivariant (c : MulChar (RM M) ℂ) (G : RM M → ℂ) : Equivariant c (proj c G) := by
  intro x y hx
  unfold proj
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight hx.unit) _ _ (fun γ => ?_)
  have hxu : ((hx.unit : (RM M)ˣ) : RM M) = x := hx.unit_spec
  have h1 : c x * c ((hx.unit⁻¹ : (RM M)ˣ) : RM M) = 1 := by
    rw [← map_mul, hx.mul_val_inv, map_one]
  simp only [Equiv.coe_mulRight, mul_inv_rev, Units.val_mul, hxu]
  rw [map_mul, mul_assoc (γ : RM M) x y, ← mul_assoc (c x), ← mul_assoc (c x), h1, one_mul]

theorem sum_char_eq_zero {a : RM M} (ha : a ≠ 1) : ∑ c : MulChar (RM M) ℂ, c a = 0 := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (RM M) ℂ ha
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' ↦ rfl

theorem sum_proj (G : RM M → ℂ) (y : RM M) :
    ∑ c : MulChar (RM M) ℂ, proj c G y = (Fintype.card (MulChar (RM M) ℂ) : ℂ) * G y := by
  unfold proj
  rw [Finset.sum_comm, Finset.sum_eq_single (1 : (RM M)ˣ)]
  · simp
  · intro γ _ hγ
    rw [← Finset.sum_mul, sum_char_eq_zero, zero_mul]
    intro h
    apply hγ
    have : γ⁻¹ = 1 := Units.ext h
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_proj_le (c : MulChar (RM M) ℂ) {G : RM M → ℂ} (hG : ∀ y, ‖G y‖ ≤ 1) (y : RM M) :
    ‖proj c G y‖ ≤ Fintype.card (RM M)ˣ := by
  unfold proj
  calc ‖∑ γ : (RM M)ˣ, c ((γ⁻¹ : (RM M)ˣ) : RM M) * G ((γ : RM M) * y)‖
      ≤ ∑ γ : (RM M)ˣ, ‖c ((γ⁻¹ : (RM M)ˣ) : RM M) * G ((γ : RM M) * y)‖ := norm_sum_le _ _
    _ ≤ ∑ _γ : (RM M)ˣ, (1 : ℝ) := Finset.sum_le_sum fun γ _ => by
        rw [norm_mul]
        exact mul_le_one₀ (norm_char_le c _) (norm_nonneg _) (hG _)
    _ = Fintype.card (RM M)ˣ := by simp

/-! ## The characters with `ψ♯` trivial -/

omit [NeZero M] in
theorem pow_one_T (T : ℤ) (K : ℕ) : ∃ x y : ℤ,
    ((⟨1, T⟩ : EisInt)) ^ K = ⟨1 + T ^ 2 * x, T * (K + T * y)⟩ := by
  induction K with
  | zero => exact ⟨0, 0, by ext <;> simp⟩
  | succ K ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨x - K - T * y, T * x + y - K - T * y, ?_⟩
    rw [pow_succ, h]
    ext
    · simp; ring
    · simp; ring

/-- For `k ≠ 0` the character `ψ♯ = χ♯ · (α/|α|)^{2k}` is not trivial. -/
theorem nontrivial_sharp (c : MulChar (RM M) ℂ) {k : ℤ} (hk : k ≠ 0) :
    GrossenNontrivial M (chiSharp c) (2 * k) := by
  set K := k.natAbs with hK
  have hK0 : 0 < K := Int.natAbs_pos.mpr hk
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set T : ℤ := (M : ℤ) * (K + 1) with hT
  set a : EisInt := ⟨1, T⟩ with ha'
  have ha : a = 1 + (M : EisInt) * ⟨0, K + 1⟩ := by
    ext <;> simp [a, T]
  have hsa : star a = 1 + (M : EisInt) * ⟨-(K + 1), -(K + 1)⟩ := by
    ext
    · simp [a, T]; ring
    · simp [a, T]; ring
  have hg1 : gπ M a = 1 := by rw [ha, gπ_add_mul, map_one]
  have hg2 : gπ M (star a) = 1 := by rw [hsa, gπ_add_mul, map_one]
  refine ⟨a, (isUnit_gπ_iff M a).mp (by rw [hg1]; exact isUnit_one), ?_⟩
  rw [psi_eq]
  unfold chiSharp
  rw [hg1, hg2, map_one, map_one, one_mul, one_mul]
  intro h
  set w := EisInt.toComplex a with hw
  have hw0 : w ≠ 0 := by
    intro h0
    have : a = 0 := EisInt.toComplex_injective (by rw [← hw, h0, map_zero])
    have := congrArg QuadraticAlgebra.re this
    simp [a] at this
  have hρ : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hw0)
  have h1 : ang a ^ (2 * K) = 1 := by
    have hkK : k = (K : ℤ) ∨ k = -(K : ℤ) := Int.natAbs_eq k
    rcases hkK with hk' | hk'
    · rw [hk'] at h
      have : (2 * (K : ℤ)) = ((2 * K : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_natCast] at h
      exact h
    · rw [hk'] at h
      have : (2 * -(K : ℤ)) = -((2 * K : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast, inv_eq_one] at h
      exact h
  have h2 : w ^ (2 * K) = (‖w‖ : ℂ) ^ (2 * K) := by
    unfold ang at h1
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hρ)] at h1
    exact h1
  have h3 : (‖w‖ : ℂ) ^ (2 * K) = w ^ K * (starRingEnd ℂ) w ^ K := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast; rfl
  have h4 : w ^ K = (starRingEnd ℂ) (w ^ K) := by
    have : w ^ K * w ^ K = w ^ K * (starRingEnd ℂ) w ^ K := by
      rw [← h3, ← h2]; ring
    rw [map_pow]
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) this
  have h5 : (w ^ K).im = 0 := Complex.conj_eq_iff_im.mp h4.symm
  obtain ⟨x, y, hxy⟩ := pow_one_T T K
  have h6 : (w ^ K).im = ((T * (K + T * y) : ℤ) : ℝ) * (Real.sqrt 3 / 2) := by
    have him : ∀ u v : ℤ, ((u : ℂ) + (v : ℂ) * ω).im = (v : ℝ) * (Real.sqrt 3 / 2) := by
      intro u v; simp [ω]
    rw [hw, ← map_pow, hxy, EisInt.toComplex_def, him]
  rw [h6] at h5
  have h7 : T * (K + T * y) = 0 := by
    have h3 : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast (mul_eq_zero.mp h5).resolve_right h3
  have hT1 : (K : ℤ) + 1 ≤ T := by
    have : (1 : ℤ) ≤ M := by exact_mod_cast hM0
    rw [hT]; nlinarith
  have hT0 : T ≠ 0 := by
    have : (0 : ℤ) ≤ K := Int.natCast_nonneg K
    omega
  rcases mul_eq_zero.mp h7 with h8 | h8
  · exact hT0 h8
  · have hdvd : T ∣ (K : ℤ) := ⟨-y, by linear_combination h8⟩
    have hle := Int.le_of_dvd (by exact_mod_cast hK0) hdvd
    omega

omit [NeZero M] in
theorem inUplus_rel {v : EisInt} (hv : InUplus M v) :
    ∃ w ε : EisInt, IsUnit (gπ M w) ∧ IsUnit ε ∧
      gπ M v * gπ M w = gπ M ε * gπ M (star w) := by
  obtain ⟨w, ε, hw, hε, hd⟩ := hv
  refine ⟨w, ε, (isUnit_gπ_iff M w).mpr hw, hε, ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  simpa using hd

omit [NeZero M] in
theorem inUplus_unit {v : EisInt} (hv : InUplus M v) : IsUnit (gπ M v) := by
  obtain ⟨w, ε, hw, hε, h⟩ := inUplus_rel hv
  have : IsUnit (gπ M v * gπ M w) := by
    rw [h]; exact (hε.map (gπ M)).mul (isUnit_gπ_star hw)
  exact isUnit_of_mul_isUnit_left this

/-- If `ψ♯` is trivial for `(χ, 0)`, then `χ` is trivial on `U_M⁺`. -/
theorem char_trivial_on_Uplus (c : MulChar (RM M) ℂ) (hu : UnitCond c 0)
    (hT : ¬ GrossenNontrivial M (chiSharp c) (2 * 0)) {v : EisInt} (hv : InUplus M v) :
    c (gπ M v) = 1 := by
  obtain ⟨w, ε, hw, hε, h⟩ := inUplus_rel hv
  unfold GrossenNontrivial at hT
  push Not at hT
  have h1 := hT w ((isUnit_gπ_iff M w).mp hw)
  rw [psi_eq, mul_zero, zpow_zero, mul_one] at h1
  unfold chiSharp at h1
  have hws := isUnit_gπ_star hw
  have hn := norm_char_unit c hws
  have h2 : c (gπ M (star w)) * (starRingEnd ℂ) (c (gπ M (star w))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have h3 : (starRingEnd ℂ) (c (gπ M (star w))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
  have h4 : c (gπ M w) = c (gπ M (star w)) :=
    mul_right_cancel₀ h3 (by rw [h1, h2])
  have h5 : c (gπ M ε) = 1 := by
    have := hu ε hε
    simpa [chi] using this
  have h6 := congrArg c h
  rw [map_mul, map_mul, h5, one_mul, ← h4] at h6
  have h7 : c (gπ M w) ≠ 0 := by
    intro h0
    have := norm_char_unit c hw
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact mul_right_cancel₀ h7 (by rw [h6, one_mul])

theorem proj_shift (c : MulChar (RM M) ℂ) (G : RM M → ℂ) {x : RM M} (hx : IsUnit x) (y : RM M) :
    proj c (fun y => G (x * y)) y = c x * proj c G y := by
  rw [← proj_equivariant c G x y hx]
  unfold proj
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [mul_left_comm]

/-! ## Steps 1, 2, 5 in `ℤ[ω]` -/

theorem core (M k₀ : ℕ) (δ : ℝ) [NeZero M] (hδ : 0 < δ) :
    ∃ (Ξ : List ((EisInt → ℂ) × ℤ)) (k₁ : ℕ),
      (∀ ξ ∈ Ξ, IsGrossen M ξ.1 ξ.2 ∧ GrossenNontrivial M ξ.1 ξ.2) ∧
      ∀ n : ℕ, (∀ ξ ∈ Ξ, k₁ ≤ omegaStarP (Ppsi M ξ.1 ξ.2) n) →
        (∀ k : ℤ, k ≠ 0 → |k| ≤ k₀ → ∀ G : RM M → ℂ, (∀ y, ‖G y‖ ≤ 1) →
          ‖∑ z ∈ Zn n, Fk G k z‖ ≤ δ * (Zn n).card) ∧
        (∀ v : EisInt, InUplus M v → ∀ G : RM M → ℂ, (∀ y, ‖G y‖ ≤ 1) →
          ‖∑ z ∈ Zn n, G (gπ M z) - ∑ z ∈ Zn n, G (gπ M (v * z))‖ ≤ δ * (Zn n).card) := by
  set NΓ : ℝ := ((Fintype.card (RM M)ˣ : ℕ) : ℝ) with hNΓ
  have hNΓ0 : 0 < NΓ := by rw [hNΓ]; exact_mod_cast Fintype.card_pos
  set NX : ℝ := ((Fintype.card (MulChar (RM M) ℂ) : ℕ) : ℝ) with hNX
  have hNX0 : 0 < NX := by
    have : Nonempty (MulChar (RM M) ℂ) := ⟨1⟩
    rw [hNX]; exact_mod_cast Fintype.card_pos
  have hNXc : (NX : ℂ) ≠ 0 := by exact_mod_cast hNX0.ne'
  have hs0 : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hs1 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * NΓ) by positivity) hs1
  have hk₁' : 2 * (NΓ * (Real.sqrt 3 / 2) ^ k₁) ≤ δ := by
    rw [lt_div_iff₀ (by positivity)] at hk₁
    linarith
  have hsk : 0 ≤ NΓ * (Real.sqrt 3 / 2) ^ k₁ := mul_nonneg hNΓ0.le (pow_nonneg hs0 k₁)
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : List ((EisInt → ℂ) × ℤ), ∀ ξ, ξ ∈ Ξ ↔
      ∃ p : MulChar (RM M) ℂ × ℤ, (|p.2| ≤ k₀ ∧ UnitCond p.1 p.2 ∧
        GrossenNontrivial M (chiSharp p.1) (2 * p.2)) ∧ (chiSharp p.1, 2 * p.2) = ξ := by
    refine ⟨(((Finset.univ ×ˢ Finset.Icc (-(k₀ : ℤ)) k₀).filter
      (fun p : MulChar (RM M) ℂ × ℤ => UnitCond p.1 p.2 ∧
        GrossenNontrivial M (chiSharp p.1) (2 * p.2))).toList).map
          (fun p => (chiSharp p.1, 2 * p.2)), fun ξ => ?_⟩
    rw [List.mem_map]
    refine exists_congr fun p => and_congr_left fun _ => ?_
    rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
    simp
  refine ⟨Ξ, k₁, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨p, hp, rfl⟩ := (hΞ ξ).mp hξ
    exact ⟨isGrossen_sharp p.1 p.2 hp.2.1, hp.2.2⟩
  intro n hω
  have hcard : (0 : ℝ) ≤ (Zn n).card := Nat.cast_nonneg _
  have key : ∀ (c : MulChar (RM M) ℂ) (k : ℤ), |k| ≤ k₀ →
      (UnitCond c k → GrossenNontrivial M (chiSharp c) (2 * k)) →
      ∀ G : RM M → ℂ, (∀ y, ‖G y‖ ≤ 1) →
        ‖∑ z ∈ Zn n, Fk (proj c G) k z‖ ≤ NΓ * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card) := by
    intro c k hk hnt G hG
    by_cases hu : UnitCond c k
    · have hmem : (chiSharp c, 2 * k) ∈ Ξ := (hΞ _).mpr ⟨(c, k), ⟨hk, hu, hnt hu⟩, rfl⟩
      have h1 : ∀ y, ‖proj c G y‖ ≤ NΓ := norm_proj_le c hG
      have h2 : k₁ ≤ omegaStarP (Ppsi M (chiSharp c) (2 * k)) n := hω (chiSharp c, 2 * k) hmem
      have h3 := proj_equivariant c G
      exact char_bound_scaled c h3 hNΓ0 h1 k n k₁ h2
    · rw [sum_zero_of_not_unitCond (proj_equivariant c G) k hu n, norm_zero]
      positivity
  have decomp : ∀ (G : RM M → ℂ) (k : ℤ), ∑ z ∈ Zn n, Fk G k z
      = (NX : ℂ)⁻¹ * ∑ c : MulChar (RM M) ℂ, ∑ z ∈ Zn n, Fk (proj c G) k z := by
    intro G k
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold Fk
    have hc : ((Fintype.card (MulChar (RM M) ℂ) : ℕ) : ℂ) = (NX : ℂ) := by
      rw [hNX]; push_cast; rfl
    rw [← Finset.sum_mul, sum_proj, hc]
    field_simp
  have fin : ∀ (A : ℝ) (T : ℂ), ‖T‖ ≤ NX * (A * (NΓ * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card))) →
      0 ≤ A → A ≤ 2 → ‖(NX : ℂ)⁻¹ * T‖ ≤ δ * (Zn n).card := by
    intro A T hT hA0 hA2
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNX0.le]
    calc NX⁻¹ * ‖T‖ ≤ NX⁻¹ * (NX * (A * (NΓ * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card)))) :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hNX0.le)
      _ = A * (NΓ * (Real.sqrt 3 / 2) ^ k₁) * (Zn n).card := by field_simp
      _ ≤ δ * (Zn n).card := by
          refine mul_le_mul_of_nonneg_right ?_ hcard
          nlinarith
  refine ⟨?_, ?_⟩
  · intro k hk hk' G hG
    rw [decomp]
    refine fin 1 _ ?_ zero_le_one one_le_two
    calc ‖∑ c : MulChar (RM M) ℂ, ∑ z ∈ Zn n, Fk (proj c G) k z‖
        ≤ ∑ c : MulChar (RM M) ℂ, ‖∑ z ∈ Zn n, Fk (proj c G) k z‖ := norm_sum_le _ _
      _ ≤ ∑ _c : MulChar (RM M) ℂ, NΓ * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card) :=
          Finset.sum_le_sum fun c _ => key c k hk' (fun _ => nontrivial_sharp c hk) G hG
      _ = NX * (1 * (NΓ * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
  · intro v hv G hG
    have hvu := inUplus_unit hv
    have e1 : ∑ z ∈ Zn n, G (gπ M z) = ∑ z ∈ Zn n, Fk G 0 z := by simp [Fk]
    have e2 : ∑ z ∈ Zn n, G (gπ M (v * z)) = ∑ z ∈ Zn n, Fk (fun y => G (gπ M v * y)) 0 z := by
      simp [Fk]
    have e3 : ∑ z ∈ Zn n, G (gπ M z) - ∑ z ∈ Zn n, G (gπ M (v * z))
        = (NX : ℂ)⁻¹ * ∑ c : MulChar (RM M) ℂ,
            ((1 - c (gπ M v)) * ∑ z ∈ Zn n, Fk (proj c G) 0 z) := by
      rw [e1, e2, decomp, decomp, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have : ∀ z, Fk (proj c fun y => G (gπ M v * y)) 0 z = c (gπ M v) * Fk (proj c G) 0 z := by
        intro z
        unfold Fk
        rw [proj_shift c G hvu]; ring
      rw [Finset.sum_congr rfl (fun z _ => this z), ← Finset.mul_sum]
      ring
    rw [e3]
    refine fin 2 _ ?_ zero_le_two le_rfl
    calc ‖∑ c : MulChar (RM M) ℂ, ((1 - c (gπ M v)) * ∑ z ∈ Zn n, Fk (proj c G) 0 z)‖
        ≤ ∑ c : MulChar (RM M) ℂ, ‖(1 - c (gπ M v)) * ∑ z ∈ Zn n, Fk (proj c G) 0 z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _c : MulChar (RM M) ℂ, 2 * (NΓ * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases h : UnitCond c 0 → GrossenNontrivial M (chiSharp c) (2 * 0)
          · rw [norm_mul]
            have h1 : ‖1 - c (gπ M v)‖ ≤ 2 := by
              calc ‖1 - c (gπ M v)‖ ≤ ‖(1 : ℂ)‖ + ‖c (gπ M v)‖ := norm_sub_le _ _
                _ ≤ 1 + 1 := by rw [norm_one]; linarith [norm_char_le c (gπ M v)]
                _ = 2 := by norm_num
            exact mul_le_mul h1 (key c 0 (by simp) h G hG) (norm_nonneg _) zero_le_two
          · push Not at h
            rw [char_trivial_on_Uplus c h.1 h.2 hv, sub_self, zero_mul, norm_zero]
            positivity
      _ = NX * (2 * (NΓ * ((Real.sqrt 3 / 2) ^ k₁ * (Zn n).card))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Char

/-! ## Functions of level `M` on `Ô` -/

theorem diag_tri (a b : ℤ) : diag ((a : ℂ) + b * ω) = dg a b := by
  have h3 : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have e1 : ((a : ℂ) + b * ω).re + ((a : ℂ) + b * ω).im / Real.sqrt 3 = (a : ℝ) := by
    simp [ω]; field_simp; ring
  have e2 : 2 * ((a : ℂ) + b * ω).im / Real.sqrt 3 = (b : ℝ) := by
    simp [ω]; field_simp
  unfold diag dg
  rw [e1, e2]
  simp

theorem level_factor {α : Type*} (M : ℕ) (g : Ohat → α) (hg : ∀ y z : Ohat, g (y + M • z) = g y) :
    ∃ G : RM M → α, (∀ z : EisInt, g (diag (EisInt.toComplex z)) = G (gπ M z)) ∧
      ∀ y, ∃ x, G y = g x := by
  have hd : ∀ z : EisInt, diag (EisInt.toComplex z) = dg z.re z.im :=
    fun z => by rw [EisInt.toComplex_def, diag_tri]
  let out : RM M → EisInt := Function.surjInv Ideal.Quotient.mk_surjective
  refine ⟨fun y => g (dg (out y).re (out y).im), fun z => ?_, fun y => ⟨_, rfl⟩⟩
  have h1 : gπ M (out (gπ M z)) = gπ M z := Function.surjInv_eq _ _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  obtain ⟨w, hw⟩ := h1
  have hre := congrArg QuadraticAlgebra.re hw
  have him := congrArg QuadraticAlgebra.im hw
  simp at hre him
  have : dg z.re z.im
      = dg (out (gπ M z)).re (out (gπ M z)).im + M • dg (-w.re) (-w.im) := by
    rw [nsmul_dg, dg_add]
    congr 1 <;> linarith
  rw [hd, this, hg]

/-! ## Steps 1, 2, 5 -/

/-- **Steps 1, 2, 5 of the proof of `ds:prop:F`.** -/
theorem fibreFiniteLevel : FibreFiniteLevel := by
  intro M k₀ δ hM hδ
  have : NeZero M := ⟨by omega⟩
  obtain ⟨Ξ, k₁, hΞ, hc⟩ := core M k₀ δ hδ
  refine ⟨Ξ, k₁, hΞ, fun n _ hω => ⟨?_, ?_⟩⟩
  · intro k hk hk' g hgl hgb
    obtain ⟨G, hG, hGx⟩ := level_factor M g hgl
    have hG1 : ∀ y, ‖G y‖ ≤ 1 := fun y => by
      obtain ⟨x, hx⟩ := hGx y
      rw [hx]; exact hgb x
    rw [finsum_Phi, r_eq_Zn]
    have := (hc n hω).1 k hk hk' G hG1
    refine le_of_eq_of_le ?_ this
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hG]; rfl
  · intro v hv g hgl hgb
    obtain ⟨G, hG, hGx⟩ := level_factor M g hgl
    have hG1 : ∀ y, ‖((G y : ℝ) : ℂ)‖ ≤ 1 := fun y => by
      obtain ⟨x, hx⟩ := hGx y
      rw [Complex.norm_real, Real.norm_eq_abs, hx]; exact hgb x
    rw [finsum_Phi, finsum_Phi, r_eq_Zn]
    have := (hc n hω).2 v hv (fun y => ((G y : ℝ) : ℂ)) hG1
    refine le_of_eq_of_le ?_ this
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    congr 2
    · exact Finset.sum_congr rfl fun z _ => hG z
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [← map_mul, hG]

/-! ## The paper's element `α = 1 + 3M + Mω` -/

/-- The paper's argument in `ds:sec:eis` that `ψ_ξ` trivial implies `k = 0`: for
`α = 1 + 3M + Mω` (`≡ 1` modulo `M`, as is `ᾱ`), `α/ᾱ` is not a root of unity. (The proof of
`nontrivial_sharp` uses another element, `1 + M(|k| + 1)ω`, which depends on `k`.) Here: if
`α^k = ᾱ^k` with `k ≠ 0`, then `α` and `ᾱ` are associated (unique factorisation), and none of
the six units works. -/
theorem paper_alpha {M : ℕ} (hM : 1 ≤ M) {k : ℕ} (hk : k ≠ 0) :
    (EisInt.toComplex ⟨1 + 3 * M, M⟩ / (starRingEnd ℂ) (EisInt.toComplex ⟨1 + 3 * M, M⟩)) ^ k
      ≠ 1 := by
  set a : EisInt := ⟨1 + 3 * M, M⟩ with ha
  have ha0 : a ≠ 0 := by
    intro h
    have := congrArg QuadraticAlgebra.re h
    simp [a] at this
    omega
  have hc0 : (starRingEnd ℂ) (EisInt.toComplex a) ≠ 0 := by
    rw [← EisInt.toComplex_star, Ne, EisInt.toComplex_eq_zero]
    simpa using ha0
  intro h
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hc0), ← EisInt.toComplex_star, ← map_pow,
    ← map_pow] at h
  have h' : a ^ k = star a ^ k := EisInt.toComplex_injective h
  have hdvd : a ∣ star a := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hk).mp (h' ▸ dvd_rfl)
  obtain ⟨c, hc⟩ := hdvd
  have hn : c.norm = 1 := by
    have h1 := congrArg QuadraticAlgebra.norm hc
    rw [EisInt.norm_conj, EisInt.norm_mul] at h1
    have h2 : a.norm ≠ 0 := fun h => ha0 (EisInt.norm_eq_zero.mp h)
    exact mul_left_cancel₀ h2 (by rw [← h1, mul_one])
  have hre := congrArg QuadraticAlgebra.re hc
  have him := congrArg QuadraticAlgebra.im hc
  have hM' : (1 : ℤ) ≤ M := by exact_mod_cast hM
  rcases EisInt.eq_of_norm_eq_one hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ <;>
    simp [a, h1, h2] at hre him <;> omega

/-- The paper's remark: the simpler choice `1 + M + Mω` fails for `M = 1`, because
`(2 + ω)/(2 + ω̄) = -ω̄` is a sixth root of unity. -/
theorem paper_alpha_simple_fails : star (⟨2, 1⟩ : EisInt) = ⟨2, 1⟩ * ⟨0, -1⟩ ∧
    (⟨0, -1⟩ : EisInt) ^ 6 = 1 := by
  constructor
  · ext <;> simp
  · ext <;> simp [pow_succ]

end

end ArithmeticRigidity.PartII.Eis.PropFFourier

#print axioms ArithmeticRigidity.PartII.Eis.PropFFourier.fibreFiniteLevel
#print axioms ArithmeticRigidity.PartII.Eis.PropFFourier.paper_alpha
