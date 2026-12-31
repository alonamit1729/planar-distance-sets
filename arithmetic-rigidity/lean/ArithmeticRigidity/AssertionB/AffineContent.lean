/-
Section 21.1 of Price's manuscript (Hexagon 2612.03581v1), first part: the contents of the values
of an affine form on a box of integers.

"Take the parameters, field and subfield of Section 19. Put `σ_0 = τ/2`, `ω_0 = τ/8`. For a
vector-valued affine form `F_1(x) = A_0 + ∑_{j=1}^r x_j A_j` over `O_k`, assume `r ≤ L^ε`, that the
coefficient vectors including the constant have rank at least two over `k`, and that every
coefficient at every embedding has log absolute value `≤ exp(L^γ)`, using `log 0 = −∞`. On an
integer box `|x_j| ≤ M_j`, `e^{L^τ} ≤ M_j ≤ e^{2L}`, except for a fraction at most
`exp(−L^{ω_0}/2)`, the vector is nonzero and its content, the ideal of its entries, takes at most
`exp(L^{2τ})` (21.2) values. The bounds are uniform. At each prime ideal subtract the minimum order
of all coefficients [...]. Call an additional positive order a hit, also counting the zero vector as
hitting. If all variable coefficients now vanish in the residue field, a hit is impossible by the
constant. Otherwise, fixing the other variables, a hit determines at most one residue of some
integer variable modulo the rational prime `p` since the integers map onto the prime subfield."

This file proves the two facts behind (21.2) with explicit constants; `AffineScalars.lean` puts in
the parameters of the manuscript. The proof follows the manuscript, with these changes.

* Nothing is localized. With `I₀` the ideal of all the coefficients, a hit at `P` means that all
  entries of `F(x)` lie in `P I₀`.
* The manuscript treats the variable coefficients of rank one and of rank at least two apart. Here
  one minor, of `F(x)` and a nonzero coefficient `A_i`, serves for both.
* For many hits at small primes the manuscript uses the Chinese remainder theorem in all
  variables. Here every prime ideal has its own variable, the one that a hit determines, and the
  hits with the same variable are counted along the lines in its direction.
* The sum over sets of `l` primes is bounded by the generating function,
  `e_l(w) ≤ exp(z ∑ w)/z^l`, and only the harmonic sum is needed for `∑ 1/p`.

* `resChar`: the rational prime below a prime ideal; `card_primes_above_le`: at most `[k : ℚ]`
  prime ideals lie above it; `two_pow_card_primes_le`: at most `log₂ |N(m)|` prime ideals contain
  a nonzero `m`.
* `card_mul_width_le`, `card_le_of_line_congr`: counting in a box by its lines.
* `affForm`, `vecContent`, `formContent`, `Hit`; `exists_hit_variable`: each prime ideal has its
  variable.
* `card_minorAt_zero_le`, `card_hits_list_le`, `card_hits_minor_le`, `card_small_hits_le`: the four
  kinds of exceptional points.
* `exists_good_points`: outside a small exceptional set the vector `F(x)` is not zero, all hits are
  above rational primes up to `Z`, and there are at most `[k : ℚ] r l` of them.
* `card_contents_le`: the number of ideals with a bounded norm and a bounded number of hits.
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import ArithmeticRigidity.AssertionB.Evaluations

open Finset Module NumberField
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

section Primes

variable {k : Type*} [Field k] [NumberField k]

/-- The rational prime below a nonzero prime ideal: the characteristic of its residue ring. -/
noncomputable def resChar (P : Ideal (𝓞 k)) : ℕ := ringChar (𝓞 k ⧸ P)

omit [NumberField k] in
theorem natCast_mem_iff (P : Ideal (𝓞 k)) (n : ℕ) : (n : 𝓞 k) ∈ P ↔ resChar P ∣ n := by
  rw [resChar, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]

omit [NumberField k] in
theorem intCast_mem_iff (P : Ideal (𝓞 k)) (z : ℤ) : (z : 𝓞 k) ∈ P ↔ (resChar P : ℤ) ∣ z := by
  rw [Int.natCast_dvd, ← natCast_mem_iff]
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

theorem resChar_prime {P : Ideal (𝓞 k)} (hP : P.IsPrime) (h0 : P ≠ ⊥) : (resChar P).Prime := by
  have _ : IsDomain (𝓞 k ⧸ P) := Ideal.Quotient.isDomain P
  rcases CharP.char_is_prime_or_zero (𝓞 k ⧸ P) (ringChar (𝓞 k ⧸ P)) with h | h
  · exact h
  · exfalso
    have h2 : ((Ideal.absNorm P : ℕ) : 𝓞 k) ∈ P := Ideal.absNorm_mem P
    rw [natCast_mem_iff, resChar, h, zero_dvd_iff, Ideal.absNorm_eq_zero_iff] at h2
    exact h0 h2

/-- A nonzero prime ideal has norm at least the prime below it. -/
theorem resChar_le_absNorm {P : Ideal (𝓞 k)} (h0 : P ≠ ⊥) :
    resChar P ≤ Ideal.absNorm P := by
  have h1 : resChar P ∣ Ideal.absNorm P := (natCast_mem_iff P _).1 (Ideal.absNorm_mem P)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => h0 (Ideal.absNorm_eq_zero_iff.1 h)) h1

/-- Distinct prime ideals that contain a nonzero element: the product of their norms divides the
norm of the element. -/
theorem prod_absNorm_dvd {m : 𝓞 k} (S : Finset (Ideal (𝓞 k)))
    (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ m ∈ P) :
    ∏ P ∈ S, Ideal.absNorm P ∣ (Algebra.norm ℤ m).natAbs := by
  rw [← Ideal.absNorm_span_singleton, ← map_prod]
  refine map_dvd _ (Finset.prod_primes_dvd _ (fun P hP => ?_) fun P hP => ?_)
  · exact Ideal.prime_of_isPrime (hS P hP).2.1 (hS P hP).1
  · rw [Ideal.dvd_span_singleton]
    exact (hS P hP).2.2

/-- The number of prime ideals that contain a nonzero element is at most the logarithm of its
norm. -/
theorem two_pow_card_primes_le {m : 𝓞 k} (hm : m ≠ 0) (S : Finset (Ideal (𝓞 k)))
    (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ m ∈ P) : 2 ^ #S ≤ (Algebra.norm ℤ m).natAbs := by
  refine le_trans ?_ (Nat.le_of_dvd ?_ (prod_absNorm_dvd S hS))
  · rw [← prod_const]
    exact prod_le_prod fun P hP => (resChar_prime (hS P hP).1 (hS P hP).2.1).two_le.trans
      (resChar_le_absNorm (hS P hP).2.1)
  · exact Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 hm)

/-- At most `[k : ℚ]` prime ideals lie above a rational prime. -/
theorem card_primes_above_le {p : ℕ} (S : Finset (Ideal (𝓞 k)))
    (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ resChar P = p) : #S ≤ finrank ℚ k := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  have hp : p.Prime := (hS P₀ hP₀).2.2 ▸ resChar_prime (hS P₀ hP₀).1 (hS P₀ hP₀).2.1
  have h1 := prod_absNorm_dvd (m := (p : 𝓞 k)) S fun P hP =>
    ⟨(hS P hP).1, (hS P hP).2.1, (natCast_mem_iff P p).2 (hS P hP).2.2.dvd⟩
  have h2 : (Algebra.norm ℤ (p : 𝓞 k)).natAbs = p ^ finrank ℚ k := by
    have h3 : (p : 𝓞 k) = algebraMap ℤ (𝓞 k) p := by simp
    rw [h3, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [h2] at h1
  have h4 : p ^ #S ≤ p ^ finrank ℚ k := by
    refine le_trans ?_ (Nat.le_of_dvd (pow_pos hp.pos _) h1)
    rw [← prod_const]
    refine prod_le_prod fun P hP => ?_
    have := resChar_le_absNorm (hS P hP).2.1
    rwa [(hS P hP).2.2] at this
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 h4

end Primes

section Boxes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Counting in a box by its lines.**  If every line in the direction `j` meets `X` in at most
`N` points, then `X` has at most the proportion `N / (2 M_j + 1)` of the box. -/
theorem card_mul_width_le (M : ι → ℕ) (j : ι) {X : Finset (ι → ℤ)} (hX : X ⊆ intBox M) {N : ℕ}
    (h : ∀ x ∈ X, #{y ∈ X | ∀ i ≠ j, y i = x i} ≤ N) :
    #X * (2 * M j + 1) ≤ N * #(intBox M) := by
  have h1 : #X ≤ N * #(intBox (Function.update M j 0)) := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => Function.update x j 0)
      (fun x hx => ?_) N fun c _ => ?_
    · rw [mem_intBox]
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [Function.update_of_ne hij, Function.update_of_ne hij]
        exact mem_intBox.1 (hX hx) i
    · rcases Finset.eq_empty_or_nonempty {x ∈ X | Function.update x j 0 = c} with h0 | ⟨x, hx⟩
      · rw [h0, card_empty]; exact Nat.zero_le _
      rw [mem_filter] at hx
      refine (card_le_card fun y hy => ?_).trans (h x hx.1)
      rw [mem_filter] at hy ⊢
      refine ⟨hy.1, fun i hij => ?_⟩
      have h2 := congrFun (hy.2.trans hx.2.symm) i
      rwa [Function.update_of_ne hij, Function.update_of_ne hij] at h2
  have h2 : #(intBox (Function.update M j 0)) * (2 * M j + 1) = #(intBox M) := by
    rw [card_intBox, card_intBox, ← mul_prod_erase univ _ (mem_univ j),
      ← mul_prod_erase univ (fun i => 2 * M i + 1) (mem_univ j), Function.update_self]
    have h3 : ∏ i ∈ univ.erase j, (2 * Function.update M j 0 i + 1) =
        ∏ i ∈ univ.erase j, (2 * M i + 1) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [h3]
    ring
  calc #X * (2 * M j + 1) ≤ N * #(intBox (Function.update M j 0)) * (2 * M j + 1) :=
        Nat.mul_le_mul_right _ h1
    _ = N * #(intBox M) := by rw [mul_assoc, h2]

/-- An interval of length `2 M` contains at most `2 M / q + 1` integers of one class modulo
`q`. -/
theorem card_le_of_dvd_sub {M q : ℕ} (hq : 0 < q) (S : Finset ℤ) (hS : ∀ z ∈ S, |z| ≤ M)
    (h : ∀ z ∈ S, ∀ z' ∈ S, (q : ℤ) ∣ z - z') : #S ≤ 2 * M / q + 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [← card_range (2 * M / q + 1)]
  refine card_le_card_of_injOn (fun z => ((z + M) / q).toNat) (fun z hz => ?_)
    (fun z hz z' hz' hzz => ?_)
  · have h1 := abs_le.1 (hS z hz)
    rw [mem_coe, mem_range, Nat.lt_succ_iff]
    have h2 : (z + M) / (q : ℤ) ≤ ((2 * M / q : ℕ) : ℤ) := by
      push_cast
      exact Int.ediv_le_ediv hq' (by lia)
    lia
  · have h1 := abs_le.1 (hS z hz)
    have h1' := abs_le.1 (hS z' hz')
    have h2 : 0 ≤ (z + M) / (q : ℤ) := Int.ediv_nonneg (by lia) hq'.le
    have h3 : 0 ≤ (z' + M) / (q : ℤ) := Int.ediv_nonneg (by lia) hq'.le
    have h4 : (z + M) / (q : ℤ) = (z' + M) / (q : ℤ) := by
      have h5 : ((z + M) / (q : ℤ)).toNat = ((z' + M) / (q : ℤ)).toNat := hzz
      lia
    obtain ⟨c, hc⟩ := h z hz z' hz'
    have h5 := Int.emod_add_mul_ediv (z + M) q
    have h6 := Int.emod_add_mul_ediv (z' + M) q
    have h7 : (z + M) % (q : ℤ) = (z' + M) % (q : ℤ) := by
      rw [show z + M = (z' + M) + q * c by linarith, Int.add_mul_emod_self_left]
    rw [h4, h7] at h5
    linarith

/-- The members of a line in the direction `j` are determined by their coordinate `j`; so a set
of them with that coordinate in one class modulo `q` has at most `2 M_j / q + 1` elements. -/
theorem card_line_le {M : ι → ℕ} {j : ι} {q : ℕ} (hq : 0 < q) {Y : Finset (ι → ℤ)}
    (hY : Y ⊆ intBox M) (x : ι → ℤ) (hline : ∀ y ∈ Y, ∀ i ≠ j, y i = x i)
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, (q : ℤ) ∣ y j - y' j) : #Y ≤ 2 * M j / q + 1 := by
  have h1 : #(Y.image fun y => y j) = #Y := by
    refine card_image_of_injOn fun y hy y' hy' hyy => ?_
    funext i
    rcases eq_or_ne i j with rfl | hij
    · exact hyy
    · rw [hline y hy i hij, hline y' hy' i hij]
  rw [← h1]
  refine card_le_of_dvd_sub hq _ (fun z hz => ?_) fun z hz z' hz' => ?_
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    exact mem_intBox.1 (hY hy) j
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨y', hy', rfl⟩ := mem_image.1 hz'
    exact h y hy y' hy'

/-- One congruence condition on the coordinate `j`: the proportion is at most
`1/q + 1/(2 M_j + 1)`. -/
theorem card_le_of_line_congr (M : ι → ℕ) (j : ι) {q : ℕ} (hq : 0 < q) {X : Finset (ι → ℤ)}
    (hX : X ⊆ intBox M)
    (h : ∀ x ∈ X, ∀ y ∈ X, (∀ i ≠ j, y i = x i) → (q : ℤ) ∣ y j - x j) :
    (#X : ℝ) ≤ (1 / q + 1 / (2 * M j + 1)) * #(intBox M) := by
  have h1 := card_mul_width_le M j hX (N := 2 * M j / q + 1) fun x hx => by
    refine card_line_le hq ((filter_subset _ _).trans hX) x (fun y hy => (mem_filter.1 hy).2) ?_
    intro y hy y' hy'
    rw [mem_filter] at hy hy'
    have h2 := h x hx y hy.1 hy.2
    have h3 := h x hx y' hy'.1 hy'.2
    have h4 := dvd_sub h2 h3
    rwa [sub_sub_sub_cancel_right] at h4
  have h2 : (0 : ℝ) < 2 * M j + 1 := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h3 : (#X : ℝ) * (2 * M j + 1) ≤ ((2 * M j / q : ℕ) + 1) * #(intBox M) := by
    exact_mod_cast h1
  have h4 : ((2 * M j / q : ℕ) : ℝ) ≤ (2 * M j + 1) / q := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    gcongr
    linarith
  rw [← le_div_iff₀ h2] at h3
  refine h3.trans ?_
  rw [div_le_iff₀ h2]
  have h5 : (0 : ℝ) ≤ #(intBox M) := Nat.cast_nonneg _
  calc ((2 * M j / q : ℕ) + 1 : ℝ) * #(intBox M)
      ≤ ((2 * M j + 1) / q + 1) * #(intBox M) := by gcongr
    _ = _ := by field_simp

end Boxes

section Forms

variable {k : Type*} [Field k] [NumberField k] {ι ν : Type*} [Fintype ι]

/-- The vector-valued affine form `F(x) = A₀ + ∑_j x_j A_j` of Section 21.1. -/
def affForm (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (x : ι → ℤ) : ν → 𝓞 k :=
  fun a => A₀ a + ∑ j, (x j : 𝓞 k) * A j a

/-- The content of an integral vector: the ideal generated by its entries. -/
def vecContent (v : ν → 𝓞 k) : Ideal (𝓞 k) := Ideal.span (Set.range v)

/-- The common content of all coefficients of the form. -/
def formContent (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) : Ideal (𝓞 k) :=
  vecContent A₀ ⊔ ⨆ j, vecContent (A j)

/-- A *hit* at `P`: the content of `F(x)` has a larger order at `P` than the coefficients. -/
def Hit (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (P : Ideal (𝓞 k)) (x : ι → ℤ) : Prop :=
  vecContent (affForm A₀ A x) ≤ P * formContent A₀ A

omit [NumberField k] in
theorem mem_vecContent (v : ν → 𝓞 k) (a : ν) : v a ∈ vecContent v :=
  Ideal.subset_span ⟨a, rfl⟩

omit [NumberField k] in
theorem vecContent_le {v : ν → 𝓞 k} {I : Ideal (𝓞 k)} : vecContent v ≤ I ↔ ∀ a, v a ∈ I := by
  rw [vecContent, Ideal.span_le]
  exact ⟨fun h a => h ⟨a, rfl⟩, fun h _ ⟨a, ha⟩ => ha ▸ h a⟩

omit [NumberField k] [Fintype ι] in
theorem const_mem_formContent (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (a : ν) :
    A₀ a ∈ formContent A₀ A :=
  Ideal.mem_sup_left (mem_vecContent A₀ a)

omit [NumberField k] [Fintype ι] in
theorem coeff_mem_formContent (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (j : ι) (a : ν) :
    A j a ∈ formContent A₀ A :=
  Ideal.mem_sup_right (Ideal.mem_iSup_of_mem j (mem_vecContent (A j) a))

omit [NumberField k] [Fintype ι] in
theorem formContent_le {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {I : Ideal (𝓞 k)}
    (h₀ : ∀ a, A₀ a ∈ I) (h : ∀ j a, A j a ∈ I) : formContent A₀ A ≤ I :=
  sup_le (vecContent_le.2 h₀) (iSup_le fun j => vecContent_le.2 (h j))

omit [NumberField k] in
theorem affForm_mem {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {I : Ideal (𝓞 k)}
    (h₀ : ∀ a, A₀ a ∈ I) (h : ∀ j a, A j a ∈ I) (x : ι → ℤ) (a : ν) : affForm A₀ A x a ∈ I :=
  I.add_mem (h₀ a) (I.sum_mem fun j _ => I.mul_mem_left _ (h j a))

omit [NumberField k] in
theorem vecContent_affForm_le (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (x : ι → ℤ) :
    vecContent (affForm A₀ A x) ≤ formContent A₀ A :=
  vecContent_le.2 (affForm_mem (const_mem_formContent A₀ A) (coeff_mem_formContent A₀ A) x)

omit [NumberField k] in
/-- Two points on a line in the direction `j`. -/
theorem affForm_sub [DecidableEq ι] (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) {x y : ι → ℤ} {j : ι}
    (h : ∀ i ≠ j, y i = x i) (a : ν) :
    affForm A₀ A y a - affForm A₀ A x a = ((y j - x j : ℤ) : 𝓞 k) * A j a := by
  simp only [affForm, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · push_cast; ring
  · intro i _ hij
    rw [h i hij, sub_self]
  · exact fun h => absurd (mem_univ j) h

/-- If an integer multiple of an element of `I` lies in `P I`, then the element does, or `P`
contains the integer. -/
theorem dvd_or_mem_mul {P I : Ideal (𝓞 k)} (hP : P.IsPrime) (h0 : P ≠ ⊥) {c : 𝓞 k} (hc : c ∈ I)
    {z : ℤ} (h : (z : 𝓞 k) * c ∈ P * I) : (resChar P : ℤ) ∣ z ∨ c ∈ P * I := by
  by_cases hz : (resChar P : ℤ) ∣ z
  · exact Or.inl hz
  right
  have h1 : IsCoprime z (resChar P : ℤ) :=
    ((Nat.prime_iff_prime_int.1 (resChar_prime hP h0)).irreducible.coprime_iff_not_dvd.2 hz).symm
  obtain ⟨u, v, huv⟩ := h1
  have h2 : c = (u : 𝓞 k) * ((z : 𝓞 k) * c) + (v : 𝓞 k) * (((resChar P : ℕ) : 𝓞 k) * c) := by
    have h3 : ((u * z + v * (resChar P : ℤ) : ℤ) : 𝓞 k) = 1 := by rw [huv, Int.cast_one]
    push_cast at h3
    linear_combination (-c) * h3
  rw [h2]
  refine (P * I).add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ ?_)
  exact Ideal.mul_mem_mul ((natCast_mem_iff P _).2 dvd_rfl) hc

/-- **One variable is determined by a hit** along a line, if its coefficient does not vanish to
the higher order. -/
theorem dvd_sub_of_hits [DecidableEq ι] {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {P : Ideal (𝓞 k)}
    (hP : P.IsPrime) (h0 : P ≠ ⊥) {j : ι} {a : ν} (ha : A j a ∉ P * formContent A₀ A)
    {x y : ι → ℤ} (hx : Hit A₀ A P x) (hy : Hit A₀ A P y) (h : ∀ i ≠ j, y i = x i) :
    (resChar P : ℤ) ∣ y j - x j := by
  have h1 : ((y j - x j : ℤ) : 𝓞 k) * A j a ∈ P * formContent A₀ A := by
    rw [← affForm_sub A₀ A h a]
    exact Ideal.sub_mem _ (vecContent_le.1 hy a) (vecContent_le.1 hx a)
  exact (dvd_or_mem_mul hP h0 (coeff_mem_formContent A₀ A j a) h1).resolve_right ha

/-- **Each prime ideal has its variable**: for every nonzero prime ideal `P` there is a variable
`j` that a hit at `P` determines modulo the rational prime below `P`, when the other variables
are fixed. -/
theorem exists_hit_variable [DecidableEq ι] [Nonempty ι] {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k}
    (hne : formContent A₀ A ≠ ⊥) {P : Ideal (𝓞 k)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ∃ j : ι, ∀ x y : ι → ℤ, Hit A₀ A P x → Hit A₀ A P y → (∀ i ≠ j, y i = x i) →
      (resChar P : ℤ) ∣ y j - x j := by
  by_cases hcase : ∃ j a, A j a ∉ P * formContent A₀ A
  · obtain ⟨j, a, ha⟩ := hcase
    exact ⟨j, fun x y hx hy h => dvd_sub_of_hits hP h0 ha hx hy h⟩
  push Not at hcase
  refine ⟨Classical.arbitrary ι, fun x y hx _ _ => ?_⟩
  exfalso
  have h1 : formContent A₀ A ≤ P * formContent A₀ A := by
    refine formContent_le (fun a => ?_) hcase
    have h2 := vecContent_le.1 hx a
    have h3 : ∑ j, (x j : 𝓞 k) * A j a ∈ P * formContent A₀ A :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hcase j a)
    have h4 := Ideal.sub_mem _ h2 h3
    rwa [affForm, add_sub_cancel_right] at h4
  have h2 : P * formContent A₀ A = formContent A₀ A := le_antisymm Ideal.mul_le_right h1
  have h3 : P = 1 := by
    have h4 : P * formContent A₀ A = 1 * formContent A₀ A := by rw [h2, one_mul]
    exact mul_right_cancel₀ hne h4
  exact hP.ne_top (h3.trans Ideal.one_eq_top)

end Forms

section Exceptions

variable {k : Type*} [Field k] [NumberField k]

open scoped Classical in
/-- The finite set of the prime ideals that contain a nonzero element. -/
noncomputable def primeSet (m : 𝓞 k) : Finset (Ideal (𝓞 k)) :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {m})).toFinset

theorem mem_primeSet {m : 𝓞 k} (hm : m ≠ 0) {P : Ideal (𝓞 k)} :
    P ∈ primeSet m ↔ P.IsPrime ∧ P ≠ ⊥ ∧ m ∈ P := by
  classical
  have h0 : Ideal.span {m} ≠ (⊥ : Ideal (𝓞 k)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [primeSet, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff h0,
    Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, h2⟩
    rintro rfl
    exact hm (Ideal.mem_bot.1 h2)
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

/-- The nonzero prime ideals above the rational primes up to `Z`. -/
noncomputable def smallPrimes (k : Type*) [Field k] [NumberField k] (Z : ℕ) :
    Finset (Ideal (𝓞 k)) :=
  primeSet ((Nat.factorial Z : ℕ) : 𝓞 k)

theorem mem_smallPrimes {Z : ℕ} {P : Ideal (𝓞 k)} :
    P ∈ smallPrimes k Z ↔ P.IsPrime ∧ P ≠ ⊥ ∧ resChar P ≤ Z := by
  rw [smallPrimes, mem_primeSet (by exact_mod_cast (Nat.factorial_pos Z).ne'), natCast_mem_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (resChar_prime h1 h2).dvd_factorial.1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (resChar_prime h1 h2).dvd_factorial.2 h3⟩

/-- A set of prime ideals has at most `[k : ℚ]` members above each rational prime. -/
theorem card_le_finrank_mul_card_image (S : Finset (Ideal (𝓞 k)))
    (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥) : #S ≤ finrank ℚ k * #(S.image resChar) := by
  refine card_le_mul_card_image _ _ fun p _ => card_primes_above_le (p := p) _ fun P hP => ?_
  rw [mem_filter] at hP
  exact ⟨(hS P hP.1).1, (hS P hP.1).2, hP.2⟩

theorem card_smallPrimes_le (Z : ℕ) : #(smallPrimes k Z) ≤ finrank ℚ k * Z := by
  refine (card_le_finrank_mul_card_image _ fun P hP =>
    ⟨(mem_smallPrimes.1 hP).1, (mem_smallPrimes.1 hP).2.1⟩).trans (Nat.mul_le_mul_left _ ?_)
  calc #((smallPrimes k Z).image resChar) ≤ #(Icc 1 Z) := by
        refine card_le_card fun p hp => ?_
        obtain ⟨P, hP, rfl⟩ := mem_image.1 hp
        have h1 := mem_smallPrimes.1 hP
        exact mem_Icc.2 ⟨(resChar_prime h1.1 h1.2.1).one_le, h1.2.2⟩
    _ = Z := by simp

/-- The sum of the reciprocals of the rational primes below the small prime ideals. -/
theorem sum_inv_resChar_le (Z : ℕ) :
    ∑ P ∈ smallPrimes k Z, (1 / resChar P : ℝ) ≤ finrank ℚ k * (1 + Real.log Z) := by
  have hmap : ∀ P ∈ smallPrimes k Z, resChar P ∈ Icc 1 Z := fun P hP => by
    have h1 := mem_smallPrimes.1 hP
    exact mem_Icc.2 ⟨(resChar_prime h1.1 h1.2.1).one_le, h1.2.2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  calc ∑ p ∈ Icc 1 Z, ∑ P ∈ smallPrimes k Z with resChar P = p, (1 / resChar P : ℝ)
      ≤ ∑ p ∈ Icc 1 Z, (finrank ℚ k : ℝ) * (p : ℝ)⁻¹ := by
        refine sum_le_sum fun p _ => ?_
        have h1 : ∑ P ∈ smallPrimes k Z with resChar P = p, (1 / resChar P : ℝ) =
            ∑ P ∈ smallPrimes k Z with resChar P = p, (p : ℝ)⁻¹ :=
          sum_congr rfl fun P hP => by rw [(mem_filter.1 hP).2, one_div]
        rw [h1, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_primes_above_le (p := p) _ fun P hP => by
          rw [mem_filter] at hP
          have h2 := mem_smallPrimes.1 hP.1
          exact ⟨h2.1, h2.2.1, hP.2⟩
    _ = finrank ℚ k * (harmonic Z : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Z) (Nat.cast_nonneg _)

/-- **Elementary symmetric functions by their generating function**, in place of the bound
`S ^ l / l!`. -/
theorem sum_powersetCard_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (l : ℕ) {z : ℝ} (hz : 0 < z) :
    ∑ Q ∈ powersetCard l S, ∏ a ∈ Q, w a ≤ Real.exp (z * ∑ a ∈ S, w a) / z ^ l := by
  rw [le_div_iff₀ (pow_pos hz _), sum_mul]
  calc ∑ Q ∈ powersetCard l S, (∏ a ∈ Q, w a) * z ^ l
      = ∑ Q ∈ powersetCard l S, ∏ a ∈ Q, z * w a := by
        refine sum_congr rfl fun Q hQ => ?_
        rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hQ).2, mul_comm]
    _ ≤ ∑ Q ∈ S.powerset, ∏ a ∈ Q, z * w a := by
        refine sum_le_sum_of_subset_of_nonneg (fun Q hQ =>
          mem_powerset.2 (mem_powersetCard.1 hQ).1) fun Q hQ _ => prod_nonneg fun a ha => ?_
        exact mul_nonneg hz.le (hw a (mem_powerset.1 hQ ha))
    _ = ∏ a ∈ S, (1 + z * w a) := (prod_one_add S).symm
    _ ≤ ∏ a ∈ S, Real.exp (z * w a) := by
        refine prod_le_prod₀ (fun a ha => ?_) fun a _ => ?_
        · have := mul_nonneg hz.le (hw a ha)
          linarith
        · have := Real.add_one_le_exp (z * w a)
          linarith
    _ = _ := by rw [← Real.exp_sum, mul_sum]

end Exceptions

section Exceptional

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `card_mul_width_le` with a real proportion. -/
theorem card_le_of_line_le (M : ι → ℕ) (j : ι) {X : Finset (ι → ℤ)} (hX : X ⊆ intBox M) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ X, (#{y ∈ X | ∀ i ≠ j, y i = x i} : ℝ) ≤ c * (2 * M j + 1)) :
    (#X : ℝ) ≤ c * #(intBox M) := by
  have hw : (0 : ℝ) < 2 * M j + 1 := by positivity
  have h1 := card_mul_width_le M j hX (N := ⌊c * (2 * M j + 1)⌋₊) fun x hx =>
    Nat.le_floor (h x hx)
  have h2 : (#X : ℝ) * (2 * M j + 1) ≤ (⌊c * (2 * M j + 1)⌋₊ : ℝ) * #(intBox M) := by
    exact_mod_cast h1
  have h3 : (⌊c * (2 * M j + 1)⌋₊ : ℝ) ≤ c * (2 * M j + 1) := Nat.floor_le (by positivity)
  have h4 : (#X : ℝ) * (2 * M j + 1) ≤ c * #(intBox M) * (2 * M j + 1) := by
    calc (#X : ℝ) * (2 * M j + 1) ≤ (⌊c * (2 * M j + 1)⌋₊ : ℝ) * #(intBox M) := h2
      _ ≤ c * (2 * M j + 1) * #(intBox M) :=
          mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 hw

variable {k : Type*} [Field k] [NumberField k] {ν : Type*}

/-- The minor of `F(x)` and of the coefficient `A_i` in the coordinates `a`, `b`. -/
def minorAt (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (i : ι) (a b : ν) (x : ι → ℤ) : 𝓞 k :=
  affForm A₀ A x b * A i a - affForm A₀ A x a * A i b

omit [NumberField k] in
theorem minorAt_sub (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (i : ι) (a b : ν) {x y : ι → ℤ} {j : ι}
    (h : ∀ i' ≠ j, y i' = x i') :
    minorAt A₀ A i a b y - minorAt A₀ A i a b x =
      ((y j - x j : ℤ) : 𝓞 k) * (A j b * A i a - A j a * A i b) := by
  have h1 := affForm_sub A₀ A h a
  have h2 := affForm_sub A₀ A h b
  simp only [minorAt]
  linear_combination (A i a) * h2 - (A i b) * h1

omit [NumberField k] [DecidableEq ι] in
theorem minorAt_eq (A₀ : ν → 𝓞 k) (A : ι → ν → 𝓞 k) (i : ι) (a b : ν) (x : ι → ℤ) :
    minorAt A₀ A i a b x = (A₀ b * A i a - A₀ a * A i b) +
      ∑ j, (x j : 𝓞 k) * (A j b * A i a - A j a * A i b) := by
  simp only [minorAt, affForm, mul_sub, sum_sub_distrib, add_mul, sum_mul]
  have h1 : ∀ a b : ν, ∑ j, (x j : 𝓞 k) * A j a * A i b = ∑ j, (x j : 𝓞 k) * (A j a * A i b) :=
    fun a b => sum_congr rfl fun j _ => by ring
  rw [h1, h1]
  ring

/-- **The zeros of the minor.** -/
theorem card_minorAt_zero_le {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {M : ι → ℕ} {i : ι} {a b : ν}
    (h : A₀ b * A i a - A₀ a * A i b ≠ 0 ∨ ∃ j, A j b * A i a - A j a * A i b ≠ 0) {T : ℝ}
    (hT : 0 < T) (hM : ∀ j, T ≤ 2 * M j + 1) {X : Finset (ι → ℤ)} (hX : X ⊆ intBox M)
    (h0 : ∀ x ∈ X, minorAt A₀ A i a b x = 0) : (#X : ℝ) ≤ 1 / T * #(intBox M) := by
  by_cases hj : ∃ j, A j b * A i a - A j a * A i b ≠ 0
  · obtain ⟨j, hj⟩ := hj
    refine card_le_of_line_le M j hX (by positivity) fun x hx => ?_
    have h1 : #{y ∈ X | ∀ i' ≠ j, y i' = x i'} ≤ 1 := by
      refine card_le_one.2 fun y hy y' hy' => ?_
      rw [mem_filter] at hy hy'
      have hyy : ∀ i' ≠ j, y i' = y' i' := fun i' hi' => (hy.2 i' hi').trans (hy'.2 i' hi').symm
      have h2 := minorAt_sub A₀ A i a b hyy
      rw [h0 y hy.1, h0 y' hy'.1, sub_zero, eq_comm, mul_eq_zero, or_iff_left hj,
        Int.cast_eq_zero, sub_eq_zero] at h2
      funext i'
      by_cases hi' : i' = j
      · rw [hi', h2]
      · exact hyy i' hi'
    calc (#{y ∈ X | ∀ i' ≠ j, y i' = x i'} : ℝ) ≤ 1 := by exact_mod_cast h1
      _ = 1 / T * T := by field_simp
      _ ≤ 1 / T * (2 * M j + 1) := mul_le_mul_of_nonneg_left (hM j) (by positivity)
  · push Not at hj
    have h1 : X = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      have h2 := h0 x hx
      rw [minorAt_eq, sum_eq_zero fun j _ => by rw [hj j, mul_zero], add_zero] at h2
      exact h.elim (fun h => h h2) fun ⟨j, h⟩ => h (hj j)
    rw [h1]
    simp only [card_empty, Nat.cast_zero]
    positivity

/-- **Hits at a fixed list of large primes.** -/
theorem card_hits_list_le {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} (hne : formContent A₀ A ≠ ⊥)
    {M : ι → ℕ} {T : ℝ} (hT : 0 < T) (hM : ∀ j, T ≤ 2 * M j + 1) {Z : ℕ} (hZ : 0 < Z)
    [Nonempty ι] (ℒ : Finset (Ideal (𝓞 k)))
    (hℒ : ∀ P ∈ ℒ, P.IsPrime ∧ P ≠ ⊥) {X : Finset (ι → ℤ)}
    (hX : X ⊆ intBox M) (h : ∀ x ∈ X, ∃ P ∈ ℒ, Z < resChar P ∧ Hit A₀ A P x) :
    (#X : ℝ) ≤ #ℒ * (1 / Z + 1 / T) * #(intBox M) := by
  classical
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have h1 : X ⊆ ℒ.biUnion fun P => {x ∈ X | Z < resChar P ∧ Hit A₀ A P x} := by
    intro x hx
    obtain ⟨P, hP, h2⟩ := h x hx
    exact mem_biUnion.2 ⟨P, hP, mem_filter.2 ⟨hx, h2⟩⟩
  have h2 : ∀ P ∈ ℒ, (#{x ∈ X | Z < resChar P ∧ Hit A₀ A P x} : ℝ) ≤
      (1 / Z + 1 / T) * #(intBox M) := by
    intro P hP
    obtain ⟨j, hj⟩ := exists_hit_variable hne (hℒ P hP).1 (hℒ P hP).2
    rcases Finset.eq_empty_or_nonempty {x ∈ X | Z < resChar P ∧ Hit A₀ A P x} with h0 | ⟨x₀, hx₀⟩
    · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
    have hZP : Z < resChar P := (mem_filter.1 hx₀).2.1
    refine (card_le_of_line_congr M j (hZ.trans hZP) ((filter_subset _ _).trans hX)
      fun x hx y hy hxy => ?_).trans ?_
    · exact hj x y (mem_filter.1 hx).2.2 (mem_filter.1 hy).2.2 hxy
    · refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (Nat.cast_nonneg _)
      · exact one_div_le_one_div_of_le hZ' (by exact_mod_cast hZP.le)
      · exact one_div_le_one_div_of_le hT (hM j)
  calc (#X : ℝ) ≤ #(ℒ.biUnion fun P => {x ∈ X | Z < resChar P ∧ Hit A₀ A P x}) := by
        exact_mod_cast card_le_card h1
    _ ≤ ∑ P ∈ ℒ, (#{x ∈ X | Z < resChar P ∧ Hit A₀ A P x} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _P ∈ ℒ, (1 / Z + 1 / T) * #(intBox M) := sum_le_sum h2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Hits at the primes of the minor.**  Off the primes of the entry `A_i a`, a hit at a large
prime divides the minor, which does not depend on `x_i`, and determines `x_i`. -/
theorem card_hits_minor_le {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {M : ι → ℕ} {T : ℝ} (hT : 0 < T)
    (hM : ∀ j, T ≤ 2 * M j + 1) {Z : ℕ} (hZ : 0 < Z) {i : ι} {a b : ν} {N : ℕ}
    (hN : ∀ x ∈ intBox M, minorAt A₀ A i a b x ≠ 0 →
      (Algebra.norm ℤ (minorAt A₀ A i a b x)).natAbs ≤ 2 ^ N)
    {X : Finset (ι → ℤ)} (hX : X ⊆ intBox M)
    (h : ∀ x ∈ X, minorAt A₀ A i a b x ≠ 0 ∧ ∃ P : Ideal (𝓞 k), P.IsPrime ∧ P ≠ ⊥ ∧
      Z < resChar P ∧ A i a ∉ P ∧ Hit A₀ A P x) :
    (#X : ℝ) ≤ N * (1 / Z + 1 / T) * #(intBox M) := by
  classical
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  refine card_le_of_line_le M i hX (by positivity) fun x hx => ?_
  set m := minorAt A₀ A i a b x with hm
  have hm0 : m ≠ 0 := (h x hx).1
  -- the minor is constant on the line
  have hconst : ∀ y : ι → ℤ, (∀ i' ≠ i, y i' = x i') → minorAt A₀ A i a b y = m := by
    intro y hy
    have h1 := minorAt_sub A₀ A i a b hy
    rw [show A i b * A i a - A i a * A i b = 0 by ring, mul_zero, sub_eq_zero] at h1
    exact h1
  have hcard : #(primeSet m) ≤ N := by
    have h1 := two_pow_card_primes_le hm0 (primeSet m) fun P hP => (mem_primeSet hm0).1 hP
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1.trans (hN x (hX hx) hm0))
  have hsub : ({y ∈ X | ∀ i' ≠ i, y i' = x i'} : Finset (ι → ℤ)) ⊆
      (primeSet m).biUnion fun P => {y ∈ X | (∀ i' ≠ i, y i' = x i') ∧ Z < resChar P ∧
        A i a ∉ P ∧ Hit A₀ A P y} := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨-, P, hP, hP0, hPZ, hPa, hit⟩ := h y hy.1
    refine mem_biUnion.2 ⟨P, (mem_primeSet hm0).2 ⟨hP, hP0, ?_⟩,
      mem_filter.2 ⟨hy.1, hy.2, hPZ, hPa, hit⟩⟩
    rw [← hconst y hy.2, minorAt]
    have h1 : ∀ c, affForm A₀ A y c ∈ P := fun c =>
      Ideal.mul_le_left (vecContent_le.1 hit c)
    exact P.sub_mem (P.mul_mem_right _ (h1 b)) (P.mul_mem_right _ (h1 a))
  have hone : ∀ P ∈ primeSet m, (#{y ∈ X | (∀ i' ≠ i, y i' = x i') ∧ Z < resChar P ∧
      A i a ∉ P ∧ Hit A₀ A P y} : ℝ) ≤ (1 / Z + 1 / T) * (2 * M i + 1) := by
    intro P hP
    obtain ⟨hP1, hP0, -⟩ := (mem_primeSet hm0).1 hP
    rcases Finset.eq_empty_or_nonempty {y ∈ X | (∀ i' ≠ i, y i' = x i') ∧ Z < resChar P ∧
      A i a ∉ P ∧ Hit A₀ A P y} with h0 | ⟨x₀, hx₀⟩
    · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
    obtain ⟨-, -, hPZ, hPa, -⟩ := mem_filter.1 hx₀
    have hPa' : A i a ∉ P * formContent A₀ A := fun h1 => hPa (Ideal.mul_le_left h1)
    have h1 := card_line_le (M := M) (j := i) (hZ.trans hPZ) (Y := {y ∈ X |
      (∀ i' ≠ i, y i' = x i') ∧ Z < resChar P ∧ A i a ∉ P ∧ Hit A₀ A P y})
      ((filter_subset _ _).trans hX) x (fun y hy => (mem_filter.1 hy).2.1) fun y hy y' hy' => by
        have h2 := (mem_filter.1 hy).2
        have h3 := (mem_filter.1 hy').2
        exact dvd_sub_of_hits hP1 hP0 hPa' h3.2.2.2 h2.2.2.2 fun i' hi' =>
          (h2.1 i' hi').trans (h3.1 i' hi').symm
    have h2 : ((2 * M i / resChar P : ℕ) : ℝ) ≤ (2 * M i + 1) / Z := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      refine div_le_div₀ (by positivity) (by linarith) hZ' (by exact_mod_cast hPZ.le)
    calc (#{y ∈ X | (∀ i' ≠ i, y i' = x i') ∧ Z < resChar P ∧ A i a ∉ P ∧ Hit A₀ A P y} : ℝ)
        ≤ (2 * M i / resChar P : ℕ) + 1 := by exact_mod_cast h1
      _ ≤ (2 * M i + 1) / Z + (2 * M i + 1) / T :=
          add_le_add h2 ((one_le_div hT).2 (hM i))
      _ = _ := by ring
  calc (#{y ∈ X | ∀ i' ≠ i, y i' = x i'} : ℝ)
      ≤ ∑ P ∈ primeSet m, (#{y ∈ X | (∀ i' ≠ i, y i' = x i') ∧ Z < resChar P ∧
        A i a ∉ P ∧ Hit A₀ A P y} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _P ∈ primeSet m, (1 / Z + 1 / T) * (2 * M i + 1) := sum_le_sum hone
    _ = #(primeSet m) * ((1 / Z + 1 / T) * (2 * M i + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * ((1 / Z + 1 / T) * (2 * M i + 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- **Many hits at small primes.**  Points with hits at `l` prime ideals above distinct rational
primes up to `Z`, all with the variable `j`. -/
theorem card_small_hits_le {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {M : ι → ℕ} {Z l : ℕ} {j : ι}
    (J : Ideal (𝓞 k) → ι)
    (hJ : ∀ P : Ideal (𝓞 k), P.IsPrime → P ≠ ⊥ → ∀ x y : ι → ℤ, Hit A₀ A P x → Hit A₀ A P y →
      (∀ i ≠ J P, y i = x i) → (resChar P : ℤ) ∣ y (J P) - x (J P))
    (hZl : (Z : ℝ) ^ l ≤ 2 * M j + 1) {z : ℝ} (hz : 0 < z)
    {X : Finset (ι → ℤ)} (hX : X ⊆ intBox M)
    (h : ∀ x ∈ X, ∃ Q ⊆ smallPrimes k Z, #Q = l ∧ Set.InjOn resChar (Q : Set (Ideal (𝓞 k))) ∧
      ∀ P ∈ Q, J P = j ∧ Hit A₀ A P x) :
    (#X : ℝ) ≤ 2 * (Real.exp (z * (finrank ℚ k * (1 + Real.log Z))) / z ^ l) * #(intBox M) := by
  classical
  refine card_le_of_line_le M j hX (by positivity) fun x _ => ?_
  set W : ℝ := 2 * M j + 1 with hW
  have hW0 : 0 < W := by positivity
  set 𝒬 : Finset (Finset (Ideal (𝓞 k))) := {Q ∈ powersetCard l (smallPrimes k Z) |
    Set.InjOn resChar (Q : Set (Ideal (𝓞 k)))} with h𝒬
  have hsub : ({y ∈ X | ∀ i ≠ j, y i = x i} : Finset (ι → ℤ)) ⊆
      𝒬.biUnion fun Q => {y ∈ X | (∀ i ≠ j, y i = x i) ∧ ∀ P ∈ Q, J P = j ∧ Hit A₀ A P y} := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨Q, hQ, hQl, hQi, hQh⟩ := h y hy.1
    exact mem_biUnion.2 ⟨Q, mem_filter.2 ⟨mem_powersetCard.2 ⟨hQ, hQl⟩, hQi⟩,
      mem_filter.2 ⟨hy.1, hy.2, hQh⟩⟩
  have hone : ∀ Q ∈ 𝒬, (#{y ∈ X | (∀ i ≠ j, y i = x i) ∧ ∀ P ∈ Q, J P = j ∧ Hit A₀ A P y} : ℝ) ≤
      2 * W * ∏ P ∈ Q, (1 / resChar P : ℝ) := by
    intro Q hQ
    obtain ⟨hQ1, hQi⟩ := mem_filter.1 hQ
    obtain ⟨hQs, hQl⟩ := mem_powersetCard.1 hQ1
    have hprime : ∀ P ∈ Q, (resChar P).Prime := fun P hP =>
      resChar_prime (mem_smallPrimes.1 (hQs hP)).1 (mem_smallPrimes.1 (hQs hP)).2.1
    set q := ∏ P ∈ Q, resChar P with hq
    have hq0 : 0 < q := prod_pos fun P hP => (hprime P hP).pos
    have hqZ : (q : ℝ) ≤ W := by
      refine le_trans ?_ hZl
      rw [hq, ← hQl, ← prod_const]
      push_cast
      exact prod_le_prod₀ (fun P _ => Nat.cast_nonneg _) fun P hP => by
        exact_mod_cast (mem_smallPrimes.1 (hQs hP)).2.2
    have h1 := card_line_le (M := M) (j := j) hq0 (Y := {y ∈ X | (∀ i ≠ j, y i = x i) ∧
      ∀ P ∈ Q, J P = j ∧ Hit A₀ A P y}) ((filter_subset _ _).trans hX) x
      (fun y hy => (mem_filter.1 hy).2.1) fun y hy y' hy' => by
        have h2 := (mem_filter.1 hy).2
        have h3 := (mem_filter.1 hy').2
        rw [hq, Nat.cast_prod]
        refine Finset.prod_dvd_of_coprime (fun P hP P' hP' hne => ?_) fun P hP => ?_
        · have h4 : resChar P ≠ resChar P' := fun h5 => hne (hQi hP hP' h5)
          exact Nat.isCoprime_iff_coprime.2
            ((Nat.coprime_primes (hprime P hP) (hprime P' hP')).2 h4)
        · have h4 := mem_smallPrimes.1 (hQs hP)
          have h5 := hJ P h4.1 h4.2.1 y' y (h3.2 P hP).2 (h2.2 P hP).2
          rw [(h2.2 P hP).1] at h5
          exact h5 fun i hi => (h2.1 i hi).trans (h3.1 i hi).symm
    have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
    have h2 : ((2 * M j / q : ℕ) : ℝ) ≤ W / q := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      gcongr
      rw [hW]; linarith
    calc (#{y ∈ X | (∀ i ≠ j, y i = x i) ∧ ∀ P ∈ Q, J P = j ∧ Hit A₀ A P y} : ℝ)
        ≤ (2 * M j / q : ℕ) + 1 := by exact_mod_cast h1
      _ ≤ W / q + W / q := add_le_add h2 ((one_le_div hq0').2 hqZ)
      _ = 2 * W * ∏ P ∈ Q, (1 / resChar P : ℝ) := by
          rw [prod_div_distrib, prod_const_one, hq, Nat.cast_prod]; ring
  calc (#{y ∈ X | ∀ i ≠ j, y i = x i} : ℝ)
      ≤ ∑ Q ∈ 𝒬, (#{y ∈ X | (∀ i ≠ j, y i = x i) ∧ ∀ P ∈ Q, J P = j ∧ Hit A₀ A P y} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ Q ∈ 𝒬, 2 * W * ∏ P ∈ Q, (1 / resChar P : ℝ) := sum_le_sum hone
    _ ≤ ∑ Q ∈ powersetCard l (smallPrimes k Z), 2 * W * ∏ P ∈ Q, (1 / resChar P : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Q _ _ => by positivity
    _ = 2 * W * ∑ Q ∈ powersetCard l (smallPrimes k Z), ∏ P ∈ Q, (1 / resChar P : ℝ) :=
        (mul_sum _ _ _).symm
    _ ≤ 2 * W * (Real.exp (z * ∑ P ∈ smallPrimes k Z, (1 / resChar P : ℝ)) / z ^ l) :=
        mul_le_mul_of_nonneg_left
          (sum_powersetCard_prod_le _ _ (fun P _ => by positivity) l hz) (by positivity)
    _ ≤ 2 * W * (Real.exp (z * (finrank ℚ k * (1 + Real.log Z))) / z ^ l) := by
        have := sum_inv_resChar_le (k := k) Z
        gcongr
    _ = _ := by ring

end Exceptional

section Contents

variable {k : Type*} [Field k] [NumberField k]

theorem prod_mem_finset_pow {α β : Type*} [CommMonoid β] [DecidableEq β] {T : Finset β}
    (S : Finset α) (f : α → β) (h : ∀ a ∈ S, f a ∈ T) : ∏ a ∈ S, f a ∈ T ^ #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact mul_mem_mul (h a (mem_insert_self _ _))
      (ih fun a' ha' => h a' (mem_insert_of_mem ha'))

/-- **The number of contents.**  The nonzero ideals `I ≤ I₀` of norm at most `2 ^ E`, such that
at most `D` prime ideals `P` have `I ≤ P I₀`, all of them above rational primes up to `Z`. -/
theorem card_contents_le {I₀ : Ideal (𝓞 k)} {Z D E : ℕ} (𝒞 : Finset (Ideal (𝓞 k)))
    (h0 : ∀ I ∈ 𝒞, I ≠ ⊥ ∧ I ≤ I₀ ∧ Ideal.absNorm I ≤ 2 ^ E)
    (hP : ∀ I ∈ 𝒞, ∀ P : Ideal (𝓞 k), P.IsPrime → P ≠ ⊥ → I ≤ P * I₀ → P ∈ smallPrimes k Z)
    (hD : ∀ I ∈ 𝒞, ∀ S ⊆ smallPrimes k Z, (∀ P ∈ S, I ≤ P * I₀) → #S ≤ D) :
    #𝒞 ≤ (1 + #(smallPrimes k Z) * E) ^ D := by
  classical
  set T : Finset (Ideal (𝓞 k)) :=
    insert 1 ((smallPrimes k Z ×ˢ Icc 1 E).image fun x => x.1 ^ x.2) with hT
  have hTcard : #T ≤ 1 + #(smallPrimes k Z) * E := by
    refine (card_insert_le _ _).trans ?_
    rw [add_comm]
    refine Nat.add_le_add_left (card_image_le.trans ?_) _
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
  have hsub : 𝒞 ⊆ (T ^ D).image fun J => J * I₀ := by
    intro I hI
    obtain ⟨hI0, hIle, hIN⟩ := h0 I hI
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hIle
    have hJ0 : J ≠ 0 := by
      rintro rfl
      exact hI0 (by rw [hJ, mul_zero]; rfl)
    refine mem_image.2 ⟨J, ?_, by rw [hJ, mul_comm]⟩
    set S := (UniqueFactorizationMonoid.normalizedFactors J).toFinset with hS
    have hmem : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ I ≤ P * I₀ := by
      intro P hPS
      rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hJ0] at hPS
      refine ⟨hPS.1, ?_, ?_⟩
      · rintro rfl
        exact hJ0 (le_bot_iff.1 hPS.2)
      · rw [hJ, mul_comm]
        exact Ideal.mul_mono_left hPS.2
    have hSs : S ⊆ smallPrimes k Z := fun P hPS =>
      hP I hI P (hmem P hPS).1 (hmem P hPS).2.1 (hmem P hPS).2.2
    have hSD : #S ≤ D := hD I hI S hSs fun P hPS => (hmem P hPS).2.2
    have hprod : J = ∏ P ∈ S, P ^ (UniqueFactorizationMonoid.normalizedFactors J).count P := by
      conv_lhs => rw [← associated_iff_eq.1
        (UniqueFactorizationMonoid.prod_normalizedFactors hJ0)]
      exact Finset.prod_multiset_count _
    have hmemT : J ∈ T ^ #S := by
      rw [hprod]
      refine prod_mem_finset_pow S _ fun P hPS => ?_
      refine mem_insert_of_mem (mem_image.2 ⟨(P, (UniqueFactorizationMonoid.normalizedFactors
        J).count P), mem_product.2 ⟨hSs hPS, mem_Icc.2 ⟨?_, ?_⟩⟩, rfl⟩)
      · rw [Nat.one_le_iff_ne_zero, Multiset.count_ne_zero]
        exact Multiset.mem_toFinset.1 hPS
      · have h1 : P ^ (UniqueFactorizationMonoid.normalizedFactors J).count P ∣ J := by
          conv_rhs => rw [hprod]
          exact dvd_prod_of_mem _ hPS
        have h2 : Ideal.absNorm P ^ (UniqueFactorizationMonoid.normalizedFactors J).count P ∣
            Ideal.absNorm I := by
          rw [← map_pow]
          exact map_dvd _ (h1.trans ⟨I₀, by rw [hJ, mul_comm]⟩)
        have hN0 : 0 < Ideal.absNorm I :=
          Nat.pos_of_ne_zero fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
        have h3 : 2 ≤ Ideal.absNorm P :=
          (resChar_prime (hmem P hPS).1 (hmem P hPS).2.1).two_le.trans
            (resChar_le_absNorm (hmem P hPS).2.1)
        have h4 : 2 ^ (UniqueFactorizationMonoid.normalizedFactors J).count P ≤ 2 ^ E :=
          (Nat.pow_le_pow_left h3 _).trans ((Nat.le_of_dvd hN0 h2).trans hIN)
        exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h4
    exact pow_subset_pow_right (mem_insert_self _ _) hSD hmemT
  calc #𝒞 ≤ #(T ^ D) := (card_le_card hsub).trans card_image_le
    _ ≤ #T ^ D := card_pow_le
    _ ≤ _ := Nat.pow_le_pow_left hTcard _

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι]

/-- **The good points of the box**, with explicit constants. -/
theorem exists_good_points {A₀ : ν → 𝓞 k} {A : ι → ν → 𝓞 k} {M : ι → ℕ} {T : ℝ} (hT : 0 < T)
    (hM : ∀ j, T ≤ 2 * M j + 1) {Z l : ℕ} (hZ : 0 < Z) (hZl : (Z : ℝ) ^ l ≤ T) {z : ℝ}
    (hz : 0 < z) {i : ι} {a b : ν} (ha : A i a ≠ 0)
    (hab : A₀ b * A i a - A₀ a * A i b ≠ 0 ∨ ∃ j, A j b * A i a - A j a * A i b ≠ 0) {N : ℕ}
    (hNa : (Algebra.norm ℤ (A i a)).natAbs ≤ 2 ^ N)
    (hN : ∀ x ∈ intBox M, minorAt A₀ A i a b x ≠ 0 →
      (Algebra.norm ℤ (minorAt A₀ A i a b x)).natAbs ≤ 2 ^ N) :
    ∃ G ⊆ intBox M, (#(intBox M \ G) : ℝ) ≤ (1 / T + 2 * N * (1 / Z + 1 / T) +
        Fintype.card ι * (2 * (Real.exp (z * (finrank ℚ k * (1 + Real.log Z))) / z ^ l))) *
          #(intBox M) ∧
      ∀ x ∈ G, vecContent (affForm A₀ A x) ≠ ⊥ ∧
        (∀ P : Ideal (𝓞 k), P.IsPrime → P ≠ ⊥ → Hit A₀ A P x → P ∈ smallPrimes k Z) ∧
        ∀ S ⊆ smallPrimes k Z, (∀ P ∈ S, Hit A₀ A P x) →
          #S ≤ finrank ℚ k * (Fintype.card ι * l) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hne : formContent A₀ A ≠ ⊥ := by
    intro h
    have h1 := coeff_mem_formContent A₀ A i a
    rw [h] at h1
    exact ha (Ideal.mem_bot.1 h1)
  -- the variable of each prime
  have hJ' : ∀ P : Ideal (𝓞 k), ∃ j : ι, P.IsPrime → P ≠ ⊥ → ∀ x y : ι → ℤ, Hit A₀ A P x →
      Hit A₀ A P y → (∀ i ≠ j, y i = x i) → (resChar P : ℤ) ∣ y j - x j := by
    intro P
    by_cases h : P.IsPrime ∧ P ≠ ⊥
    · obtain ⟨j, hj⟩ := exists_hit_variable hne h.1 h.2
      exact ⟨j, fun _ _ => hj⟩
    · exact ⟨i, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose J hJ using hJ'
  -- the four kinds of exceptions
  set X₀ : Finset (ι → ℤ) := {x ∈ intBox M | minorAt A₀ A i a b x = 0} with hX₀
  set X₁ : Finset (ι → ℤ) := {x ∈ intBox M | ∃ P ∈ primeSet (A i a), Z < resChar P ∧
    Hit A₀ A P x} with hX₁
  set X₂ : Finset (ι → ℤ) := {x ∈ intBox M | minorAt A₀ A i a b x ≠ 0 ∧
    ∃ P : Ideal (𝓞 k), P.IsPrime ∧ P ≠ ⊥ ∧ Z < resChar P ∧ A i a ∉ P ∧ Hit A₀ A P x} with hX₂
  set X₃ : ι → Finset (ι → ℤ) := fun j => {x ∈ intBox M | ∃ Q ⊆ smallPrimes k Z, #Q = l ∧
    Set.InjOn resChar (Q : Set (Ideal (𝓞 k))) ∧ ∀ P ∈ Q, J P = j ∧ Hit A₀ A P x} with hX₃
  have h₀ := card_minorAt_zero_le hab hT hM (filter_subset _ _ : X₀ ⊆ intBox M)
    fun x hx => (mem_filter.1 hx).2
  have h₁ : (#X₁ : ℝ) ≤ N * (1 / Z + 1 / T) * #(intBox M) := by
    refine (card_hits_list_le hne hT hM hZ (primeSet (A i a))
      (fun P hP => ⟨((mem_primeSet ha).1 hP).1, ((mem_primeSet ha).1 hP).2.1⟩)
      (filter_subset _ _ : X₁ ⊆ intBox M) fun x hx => (mem_filter.1 hx).2).trans ?_
    have h1 : #(primeSet (A i a)) ≤ N := by
      have h2 := two_pow_card_primes_le ha (primeSet (A i a)) fun P hP => (mem_primeSet ha).1 hP
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h2.trans hNa)
    gcongr
  have h₂ := card_hits_minor_le hT hM hZ hN (filter_subset _ _ : X₂ ⊆ intBox M)
    fun x hx => (mem_filter.1 hx).2
  have h₃ : ∀ j, (#(X₃ j) : ℝ) ≤ 2 * (Real.exp (z * (finrank ℚ k * (1 + Real.log Z))) / z ^ l) *
      #(intBox M) := fun j =>
    card_small_hits_le J hJ (hZl.trans (hM j)) hz (filter_subset _ _ : X₃ j ⊆ intBox M)
      fun x hx => (mem_filter.1 hx).2
  refine ⟨intBox M \ (X₀ ∪ X₁ ∪ X₂ ∪ univ.biUnion X₃), sdiff_subset, ?_, fun x hx => ?_⟩
  · have h1 : intBox M \ (intBox M \ (X₀ ∪ X₁ ∪ X₂ ∪ univ.biUnion X₃)) ⊆
        X₀ ∪ X₁ ∪ X₂ ∪ univ.biUnion X₃ := by
      intro x hx
      rw [mem_sdiff, mem_sdiff] at hx
      by_contra h
      exact hx.2 ⟨hx.1, h⟩
    have h2 : (#(univ.biUnion X₃) : ℝ) ≤ Fintype.card ι *
        (2 * (Real.exp (z * (finrank ℚ k * (1 + Real.log Z))) / z ^ l) * #(intBox M)) := by
      calc (#(univ.biUnion X₃) : ℝ) ≤ ∑ j, (#(X₃ j) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _j : ι, 2 * (Real.exp (z * (finrank ℚ k * (1 + Real.log Z))) / z ^ l) *
            #(intBox M) := sum_le_sum fun j _ => h₃ j
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
    have h3 : (#(X₀ ∪ X₁ ∪ X₂ ∪ univ.biUnion X₃) : ℝ) ≤
        #X₀ + #X₁ + #X₂ + #(univ.biUnion X₃) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    calc (#(intBox M \ (intBox M \ (X₀ ∪ X₁ ∪ X₂ ∪ univ.biUnion X₃))) : ℝ)
        ≤ #(X₀ ∪ X₁ ∪ X₂ ∪ univ.biUnion X₃) := by exact_mod_cast card_le_card h1
      _ ≤ _ := h3
      _ ≤ 1 / T * #(intBox M) + N * (1 / Z + 1 / T) * #(intBox M) +
          N * (1 / Z + 1 / T) * #(intBox M) + Fintype.card ι *
          (2 * (Real.exp (z * (finrank ℚ k * (1 + Real.log Z))) / z ^ l) * #(intBox M)) :=
          add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h2
      _ = _ := by ring
  rw [mem_sdiff, mem_union, mem_union, mem_union, not_or, not_or, not_or] at hx
  obtain ⟨hxB, ⟨⟨hx₀, hx₁⟩, hx₂⟩, hx₃⟩ := hx
  have hm : minorAt A₀ A i a b x ≠ 0 := fun h => hx₀ (mem_filter.2 ⟨hxB, h⟩)
  have hlarge : ∀ P : Ideal (𝓞 k), P.IsPrime → P ≠ ⊥ → Hit A₀ A P x → P ∈ smallPrimes k Z := by
    intro P hP hP0 hit
    rw [mem_smallPrimes]
    refine ⟨hP, hP0, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    by_cases haP : A i a ∈ P
    · exact hx₁ (mem_filter.2 ⟨hxB, P, (mem_primeSet ha).2 ⟨hP, hP0, haP⟩, hlt, hit⟩)
    · exact hx₂ (mem_filter.2 ⟨hxB, hm, P, hP, hP0, hlt, haP, hit⟩)
  refine ⟨fun h => hm ?_, hlarge, fun S hS hSh => ?_⟩
  · have h1 : ∀ c, affForm A₀ A x c = 0 := fun c => by
      have h2 := mem_vecContent (affForm A₀ A x) c
      rwa [h, Ideal.mem_bot] at h2
    rw [minorAt, h1, h1, zero_mul, zero_mul, sub_zero]
  · refine (card_le_finrank_mul_card_image S fun P hP =>
      ⟨(mem_smallPrimes.1 (hS hP)).1, (mem_smallPrimes.1 (hS hP)).2.1⟩).trans
        (Nat.mul_le_mul_left _ ?_)
    -- for each variable fewer than `l` rational primes
    have h1 : ∀ j, #(({P ∈ S | J P = j} : Finset (Ideal (𝓞 k))).image resChar) ≤ l := by
      intro j
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨𝒯, h𝒯, h𝒯l⟩ := exists_subset_card_eq hlt.le
      obtain ⟨Q, hQ, hQi, hQ𝒯⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
        (({P ∈ S | J P = j} : Finset (Ideal (𝓞 k))) : Set (Ideal (𝓞 k))) 𝒯 (f := resChar)
        (fun p hp => by
          obtain ⟨P, hP, hPp⟩ := mem_image.1 (h𝒯 hp)
          exact ⟨P, hP, hPp⟩)
      have hQS : ∀ P ∈ Q, P ∈ S ∧ J P = j := fun P hP => mem_filter.1 (hQ hP)
      refine hx₃ (mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hxB, Q, fun P hP => hS (hQS P hP).1,
        ?_, hQi, fun P hP => ⟨(hQS P hP).2, hSh P (hQS P hP).1⟩⟩⟩)
      rw [← h𝒯l, ← hQ𝒯, card_image_of_injOn hQi]
    have h2 : S.image resChar ⊆
        univ.biUnion fun j => ({P ∈ S | J P = j} : Finset (Ideal (𝓞 k))).image resChar := by
      intro p hp
      obtain ⟨P, hP, rfl⟩ := mem_image.1 hp
      exact mem_biUnion.2 ⟨J P, mem_univ _, mem_image_of_mem _ (mem_filter.2 ⟨hP, rfl⟩)⟩
    refine (card_le_card h2).trans ((card_biUnion_le_card_mul _ _ l fun j _ => h1 j).trans ?_)
    rw [card_univ]

end Contents

end ArithmeticRigidity.AssertionB
