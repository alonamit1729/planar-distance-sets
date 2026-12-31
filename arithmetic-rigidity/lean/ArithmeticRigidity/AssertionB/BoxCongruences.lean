/-
The second exceptional count of Section 22.5 of Price's manuscript (Hexagon 2612.03581v1),
"At least two long directions, zero projection": the count in the box.

"Fixing all other long variables, each of the two selected integers is prescribed modulo
`p^{j_p}` if possible […]. The constraint depends only on residues of all the long variables
modulo `p^{j_p}`. Thus its density there is at most `p^{−2j_p}`. The chosen generators can
vary with `p`. By the Chinese remainder theorem and `M_i ≥ e^{R⁸}` on long variables, the
number of possible source displacements is at most
`n e^{O(r + R^{0.01})} ∏_{p ∤ m₀D₀} p^{−2j_p}`. (22.11)
Indeed the entire displacement box has the indicated prefactor, and counting uniform residues
in the long intervals loses at most a factor `2^r`."

This file is the combinatorial part, about integer vectors only. Let `X` be a set of integer
vectors `x` with `|x_i| ≤ L_i`, let `S` be a set of coordinates (the short ones) and
`Q = ∏_p p^{j_p}` a positive integer. Suppose that for every prime `p ∣ Q` there are two
coordinates `a_p ≠ b_p` outside `S` such that two members of `X` that agree on `S` and are
congruent modulo `p^{j_p}` in the coordinates outside `S` other than `a_p`, `b_p` are
congruent modulo `p^{j_p}` in `a_p` and `b_p` too. Then

  `#X · Q² ≤ ∏_{i ∈ S} (2L_i + 1) · ∏_{i ∉ S} (2L_i + Q)`

(`card_mul_sq_le_of_congruences`). The coordinates `a_p`, `b_p` may depend on `p`.

The proof is one injection. A member `x` of `X` is determined by: its coordinates in `S`;
for `i ∉ S`, the residue of `x_i` modulo `N_i`, the product of the `p^{j_p}` over the primes
`p` with `i ≠ a_p, b_p` (`coordModulus`); and for `i ∉ S` the quotient of `x_i + L_i` by `Q`.
Indeed the residues give the congruences modulo `p^{j_p}` outside `a_p`, `b_p`, the
hypothesis gives them at `a_p`, `b_p`, the Chinese remainder theorem gives `x_i` modulo `Q`,
and the quotient then gives `x_i`. The number of such data is
`∏_{i ∈ S} (2L_i + 1) · ∏_{i ∉ S} N_i (⌊2L_i/Q⌋ + 1)`, and `∏_{i ∉ S} N_i · Q² = Q^n` for the
number `n` of coordinates outside `S` (`prod_coordModulus_mul_sq`), because each `p^{j_p}`
is left out of exactly 2 of the `N_i`.
-/
import ArithmeticRigidity.AssertionB.Evaluations

open Finset

namespace ArithmeticRigidity.AssertionB

section BoxCongruences

variable {ι : Type*} [DecidableEq ι]

/-- The modulus `N_i` of the coordinate `i`: the product of the prime powers `p^{j_p}` of `Q`
over the primes `p` for which `i` is not one of the 2 selected coordinates `a_p`, `b_p`. -/
def coordModulus (Q : ℕ) (a b : ℕ → ι) (i : ι) : ℕ :=
  ∏ p ∈ Q.primeFactors, if i = a p ∨ i = b p then 1 else p ^ Q.factorization p

theorem coordModulus_pos (Q : ℕ) (a b : ℕ → ι) (i : ι) : 0 < coordModulus Q a b i := by
  refine Finset.prod_pos fun p hp => ?_
  split_ifs
  · exact Nat.one_pos
  · exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem pow_dvd_coordModulus {Q : ℕ} (a b : ℕ → ι) {i : ι} {p : ℕ} (hp : p ∈ Q.primeFactors)
    (ha : i ≠ a p) (hb : i ≠ b p) : p ^ Q.factorization p ∣ coordModulus Q a b i := by
  have h : (if i = a p ∨ i = b p then 1 else p ^ Q.factorization p) ∣ coordModulus Q a b i :=
    Finset.dvd_prod_of_mem
      (fun p => if i = a p ∨ i = b p then 1 else p ^ Q.factorization p) hp
  rwa [ite_eq_right (not_or.2 ⟨ha, hb⟩)] at h

/-- A product over a set of `n` coordinates in which 2 of the factors are 1 and the others
are `q`, times `q²`, is `q^n`. -/
theorem prod_ite_two_mul_sq {F : Finset ι} {a b : ι} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (q : ℕ) : (∏ i ∈ F, if i = a ∨ i = b then 1 else q) * q ^ 2 = q ^ #F := by
  have h1 : (∏ i ∈ F, if i = a ∨ i = b then 1 else q) = q ^ #((F.erase a).erase b) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have h2 : #((F.erase a).erase b) + 2 = #F := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    have h3 : 1 < #F := Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩
    omega
  rw [h1, ← pow_add, h2]

/-- Each prime power `p^{j_p}` of `Q` is left out of exactly 2 of the moduli `N_i`, `i ∈ F`:
`∏_{i ∈ F} N_i · Q² = Q^{#F}`. -/
theorem prod_coordModulus_mul_sq {Q : ℕ} (hQ : Q ≠ 0) (a b : ℕ → ι) (F : Finset ι)
    (h : ∀ p ∈ Q.primeFactors, a p ∈ F ∧ b p ∈ F ∧ a p ≠ b p) :
    (∏ i ∈ F, coordModulus Q a b i) * Q ^ 2 = Q ^ #F := by
  have hQe : ∏ p ∈ Q.primeFactors, p ^ Q.factorization p = Q :=
    (Nat.prod_primeFactors_pow_factorization hQ).symm
  calc (∏ i ∈ F, coordModulus Q a b i) * Q ^ 2
      = (∏ p ∈ Q.primeFactors, ∏ i ∈ F,
            if i = a p ∨ i = b p then 1 else p ^ Q.factorization p) *
          (∏ p ∈ Q.primeFactors, p ^ Q.factorization p) ^ 2 := by
        rw [hQe]
        congr 1
        unfold coordModulus
        exact Finset.prod_comm
    _ = ∏ p ∈ Q.primeFactors, ((∏ i ∈ F,
            if i = a p ∨ i = b p then 1 else p ^ Q.factorization p) *
          (p ^ Q.factorization p) ^ 2) := by
        rw [← Finset.prod_pow, Finset.prod_mul_distrib]
    _ = ∏ p ∈ Q.primeFactors, (p ^ Q.factorization p) ^ #F :=
        Finset.prod_congr rfl fun p hp =>
          prod_ite_two_mul_sq (h p hp).1 (h p hp).2.1 (h p hp).2.2 _
    _ = Q ^ #F := by rw [Finset.prod_pow, hQe]

variable [Fintype ι]

/-- **The count behind (22.11).** Let `X` be a set of integer vectors `x` with `|x_i| ≤ L_i`,
`S` a set of coordinates and `Q = ∏_p p^{j_p}` a positive integer. Suppose that for every
prime `p ∣ Q` there are two coordinates `a ≠ b` outside `S` such that two members of `X` that
agree on `S` and are congruent modulo `p^{j_p}` in the coordinates outside `S` other than
`a`, `b` are congruent modulo `p^{j_p}` in `a` and `b` too. Then
`#X · Q² ≤ ∏_{i ∈ S} (2L_i + 1) · ∏_{i ∉ S} (2L_i + Q)`. -/
theorem card_mul_sq_le_of_congruences (L : ι → ℕ) (S : Finset ι) {Q : ℕ} (hQ : Q ≠ 0)
    (X : Finset (ι → ℤ)) (hX : X ⊆ intBox L)
    (h : ∀ p ∈ Q.primeFactors, ∃ a b : ι, a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ ∀ x ∈ X, ∀ x' ∈ X,
      (∀ i ∈ S, x i = x' i) →
      (∀ i, i ∉ S → i ≠ a → i ≠ b → ((p : ℤ) ^ Q.factorization p) ∣ x i - x' i) →
      ((p : ℤ) ^ Q.factorization p) ∣ x a - x' a ∧
        ((p : ℤ) ^ Q.factorization p) ∣ x b - x' b) :
    #X * Q ^ 2 ≤ (∏ i ∈ S, (2 * L i + 1)) * ∏ i ∈ Sᶜ, (2 * L i + Q) := by
  classical
  rcases Q.primeFactors.eq_empty_or_nonempty with hP | ⟨p₀, hp₀⟩
  · -- `Q = 1`: the bound is the size of the box
    have hQ1 : Q = 1 := by
      rcases Nat.primeFactors_eq_empty.1 hP with h0 | h1
      · exact absurd h0 hQ
      · exact h1
    rw [hQ1, one_pow, mul_one, Finset.prod_mul_prod_compl S (fun i => 2 * L i + 1),
      ← card_intBox]
    exact Finset.card_le_card hX
  have hne : Nonempty ι := let ⟨a, _⟩ := h p₀ hp₀; ⟨a⟩
  choose! a b hab haS hbS hcong using h
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
  have hQi : (0 : ℤ) < Q := by exact_mod_cast hQpos
  have hNpos : ∀ i, (0 : ℤ) < (coordModulus Q a b i : ℤ) := fun i => by
    exact_mod_cast coordModulus_pos Q a b i
  -- the data that determine a member of `X`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ι → ℤ) → ι → ℤ, Φ = fun x i =>
      if i ∈ S then x i
      else x i % (coordModulus Q a b i : ℤ) +
        (coordModulus Q a b i : ℤ) * ((x i + L i) / (Q : ℤ)) := ⟨_, rfl⟩
  have hΦS : ∀ x i, i ∈ S → Φ x i = x i := fun x i hi => by
    rw [hΦ]
    exact ite_eq_left hi
  have hΦN : ∀ x i, i ∉ S → Φ x i = x i % (coordModulus Q a b i : ℤ) +
      (coordModulus Q a b i : ℤ) * ((x i + L i) / (Q : ℤ)) := fun x i hi => by
    rw [hΦ]
    exact ite_eq_right hi
  obtain ⟨Tg, hTg⟩ : ∃ Tg : Finset (ι → ℤ), Tg = Fintype.piFinset fun i =>
      if i ∈ S then Finset.Icc (-(L i : ℤ)) (L i)
      else Finset.Ico (0 : ℤ) ((coordModulus Q a b i : ℤ) * ((2 * L i / Q + 1 : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  have hmaps : ∀ x ∈ X, Φ x ∈ Tg := by
    intro x hx
    have hxL := mem_intBox.1 (hX hx)
    rw [hTg, Fintype.mem_piFinset]
    intro i
    have hx1 := abs_le.1 (hxL i)
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, hΦS x i hi, Finset.mem_Icc]
      exact hx1
    · rw [ite_eq_right hi, hΦN x i hi, Finset.mem_Ico]
      have h1 : 0 ≤ x i % (coordModulus Q a b i : ℤ) := Int.emod_nonneg _ (hNpos i).ne'
      have h2 : x i % (coordModulus Q a b i : ℤ) < coordModulus Q a b i :=
        Int.emod_lt_of_pos _ (hNpos i)
      have h3 : 0 ≤ (x i + L i) / (Q : ℤ) := Int.ediv_nonneg (by linarith [hx1.1]) hQi.le
      have h4 : (x i + L i) / (Q : ℤ) ≤ ((2 * L i / Q : ℕ) : ℤ) := by
        rw [Int.natCast_ediv]
        apply Int.ediv_le_ediv hQi
        push_cast
        linarith [hx1.2]
      refine ⟨add_nonneg h1 (mul_nonneg (hNpos i).le h3), ?_⟩
      have h5 : (coordModulus Q a b i : ℤ) * ((x i + L i) / (Q : ℤ)) ≤
          (coordModulus Q a b i : ℤ) * ((2 * L i / Q : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left h4 (hNpos i).le
      have h6 : (((2 * L i / Q + 1 : ℕ) : ℕ) : ℤ) = ((2 * L i / Q : ℕ) : ℤ) + 1 := by
        push_cast
        ring
      rw [h6, mul_add, mul_one]
      linarith
  have hinj : Set.InjOn Φ (X : Set (ι → ℤ)) := by
    intro x hx x' hx' hxx'
    have hxX : x ∈ X := hx
    have hxX' : x' ∈ X := hx'
    -- the coordinates in `S`
    have hS : ∀ i ∈ S, x i = x' i := fun i hi => by
      have h1 := congrFun hxx' i
      rwa [hΦS x i hi, hΦS x' i hi] at h1
    -- outside `S`: the same residue modulo `N_i` and the same quotient by `Q`
    have hoff : ∀ i, i ∉ S → ((coordModulus Q a b i : ℤ) ∣ x i - x' i) ∧
        (x i + L i) / (Q : ℤ) = (x' i + L i) / (Q : ℤ) := by
      intro i hi
      have h1 := congrFun hxx' i
      rw [hΦN x i hi, hΦN x' i hi] at h1
      have h2 : x i % (coordModulus Q a b i : ℤ) = x' i % (coordModulus Q a b i : ℤ) := by
        have h3 := congrArg (fun w : ℤ => w % (coordModulus Q a b i : ℤ)) h1
        simp only [Int.add_mul_emod_self_left, Int.emod_emod_of_dvd _ (dvd_refl _)] at h3
        exact h3
      refine ⟨Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h2), ?_⟩
      rw [h2] at h1
      exact mul_left_cancel₀ (hNpos i).ne' (add_left_cancel h1)
    -- every prime power of `Q` divides the differences outside `S`
    have hpp : ∀ p ∈ Q.primeFactors, ∀ i, i ∉ S →
        ((p : ℤ) ^ Q.factorization p) ∣ x i - x' i := by
      intro p hp
      have hrest : ∀ i, i ∉ S → i ≠ a p → i ≠ b p →
          ((p : ℤ) ^ Q.factorization p) ∣ x i - x' i := by
        intro i hi hia hib
        have h1 : ((p ^ Q.factorization p : ℕ) : ℤ) ∣ (coordModulus Q a b i : ℤ) :=
          Int.natCast_dvd_natCast.2 (pow_dvd_coordModulus a b hp hia hib)
        have h2 := h1.trans (hoff i hi).1
        rwa [Nat.cast_pow] at h2
      obtain ⟨h1, h2⟩ := hcong p hp x hxX x' hxX' hS hrest
      intro i hi
      by_cases hia : i = a p
      · rw [hia]
        exact h1
      by_cases hib : i = b p
      · rw [hib]
        exact h2
      exact hrest i hi hia hib
    -- so `Q` divides them: the Chinese remainder theorem
    have hQdvd : ∀ i, i ∉ S → (Q : ℤ) ∣ x i - x' i := by
      intro i hi
      rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      by_cases hk : k = 0
      · rw [hk, pow_zero]
        exact one_dvd _
      have hpQ : p ∈ Q.primeFactors :=
        Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p hk).trans hpk, hQ⟩
      have hkle : k ≤ Q.factorization p := (hp.pow_dvd_iff_le_factorization hQ).1 hpk
      have h2 : ((p ^ k : ℕ) : ℤ) ∣ x i - x' i := by
        rw [Nat.cast_pow]
        exact (pow_dvd_pow _ hkle).trans (hpp p hpQ i hi)
      exact Int.natCast_dvd.1 h2
    funext i
    by_cases hi : i ∈ S
    · exact hS i hi
    · obtain ⟨-, hq⟩ := hoff i hi
      have hr : (x i + L i) % (Q : ℤ) = (x' i + L i) % (Q : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have h1 : x i + L i - (x' i + L i) = x i - x' i := by ring
        rw [h1]
        exact Int.emod_eq_zero_of_dvd (hQdvd i hi)
      have h1 := Int.emod_add_mul_ediv (x i + L i) Q
      have h2 := Int.emod_add_mul_ediv (x' i + L i) Q
      rw [hq, hr] at h1
      linarith
  -- the number of data
  have hcardT : #Tg = (∏ i ∈ S, (2 * L i + 1)) *
      ∏ i ∈ Sᶜ, (coordModulus Q a b i * (2 * L i / Q + 1)) := by
    rw [hTg, Fintype.card_piFinset, ← Finset.prod_mul_prod_compl S]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_left hi, Int.card_Icc]
      omega
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (Finset.mem_compl.1 hi), Int.card_Ico, sub_zero, ← Nat.cast_mul,
        Int.toNat_natCast]
  have hcard : #X ≤ #Tg := Finset.card_le_card_of_injOn Φ hmaps hinj
  have hF : ∀ p ∈ Q.primeFactors, a p ∈ Sᶜ ∧ b p ∈ Sᶜ ∧ a p ≠ b p := fun p hp =>
    ⟨Finset.mem_compl.2 (haS p hp), Finset.mem_compl.2 (hbS p hp), hab p hp⟩
  have hprod := prod_coordModulus_mul_sq hQ a b Sᶜ hF
  calc #X * Q ^ 2 ≤ #Tg * Q ^ 2 := Nat.mul_le_mul_right _ hcard
    _ = (∏ i ∈ S, (2 * L i + 1)) * (((∏ i ∈ Sᶜ, coordModulus Q a b i) * Q ^ 2) *
          ∏ i ∈ Sᶜ, (2 * L i / Q + 1)) := by
        rw [hcardT, Finset.prod_mul_distrib]
        ring
    _ = (∏ i ∈ S, (2 * L i + 1)) * ∏ i ∈ Sᶜ, (Q * (2 * L i / Q + 1)) := by
        rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (∏ i ∈ S, (2 * L i + 1)) * ∏ i ∈ Sᶜ, (2 * L i + Q) := by
        refine Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ => ?_)
        have h1 := Nat.mul_div_le (2 * L i) Q
        rw [mul_add, mul_one]
        omega

end BoxCongruences

end ArithmeticRigidity.AssertionB
