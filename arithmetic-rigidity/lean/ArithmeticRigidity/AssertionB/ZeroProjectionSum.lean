/-
The second exceptional count of Section 22.5 of Price's manuscript (Hexagon 2612.03581v1),
"At least two long directions, zero projection": the sum over the rotations, for one
two-witness offset pair.

"Take the bounds (22.11) and (22.4) on `U` to powers `3/4`, `1/4` respectively and multiply.
Keep a factor `e^{−c₁F₀/(8d)}`. For primes above `p ∣ m₀D₀` outside `p ≤ R^J`, use (22.10)
with the remaining `e^{−c₁h(u)/(8d)}` since at most `R^{12}` primes are prescribed. At
`p ≤ R^J` use the list in (22.3). On all other primes the number of denominator choices with
`j_p = j` is at most `(1 + dj)^d`, and

  `∏_{p > R^J} (1 + ∑_{j ≥ 1} (1 + dj)^d p^{−3j/2}) = O(1)`,

since `(1 + dj)^d ≤ (1 + d)^{dj} ≤ p^{j/8}` for large `R`. The same fixed-ideal estimate
finishes this count."

The setting is the one of `ZeroProjection.lean`: number fields `E ⊆ K`, `d = [K : ℚ]`, the
evaluation `α : E^r → K`, integer widths `M_i`, a level `H`, a set `Lg` of long indices whose
classes span a space `W₀` of dimension at least 2 over `E`, two witnesses `u₁ ≠ u₂` of height
at most `R²`, the lifted offset `c`. `sourcesProj … u 0` is the set of source displacements
of the solutions of (22.6) for the rotation `u` whose class has zero projection. `X = R^J`,
`J = (d + 2)^{10} ⌈log R⌉`, and `m = m₀D₀ ≤ e^{R¹⁰ + R³}` is the modulus of estimate (22.11).

What is proved.

* `le_mul_rpow_mul_rpow`: from `x q² ≤ A` and `x ≤ A ε` follows `x ≤ A q^{−3/2} ε^{1/4}`:
  the two bounds to the powers `3/4` and `1/4`. `sum_Icc_rpow_le`: `∑_{Q ≤ N} Q^{−11/8} ≤ 4`.
* `PlaceAbove`, `denIdeal_eq_inf_three`: the denominator ideal of `u ∈ E` is the intersection
  of its parts at the primes of `K` above `p ≤ X`, above `p > X` with `p ∣ m`, and above
  `p > X` with `p ∤ m`. `primePart_mem_placeDen`: the part of the integer denominator of `u`
  at a set of rational primes lies in the part of the denominator ideal at the primes above
  them.
* `sum_normWeight_le_exp_one_of_pow_mem`: **the primes above `p ∣ m₀D₀`, `p > R^J`.** The
  parts of the denominators at these primes all contain one power of the part `b` of `m`
  above `X`, and the sum of `N(𝔠)^{−θ}`, `θ ≥ 1/(112 d)`, over them is at most `e`: the
  product (22.10) over the prime ideals that divide `b`, at most `2 [E:ℚ] (R¹⁰ + R³)` of them.
* `card_ideals_natCast_mem_pow_le`: **all other primes.** If the prime factors of the
  integer `Q` are above `X ≥ 2^{8[E:ℚ]}`, a set `S` of ideals of `𝒪_E` that contain `Q` has
  `#S⁸ ≤ Q`. This replaces "the number of denominator choices with `j_p = j` is at most
  `(1 + dj)^d ≤ p^{j/8}`": the choices are counted for all primes at once, by the divisors
  of the ideal `(Q)`, `Q = ∏_{p ∤ m, p > X} p^{j_p}`. `sum_rpow_le_four_of_natCast_mem`: the
  sum of `Q^{−3/2}` over the pairs (ideal, integer) that occur is at most `4`; this is the
  Euler product of the manuscript.
* `sum_rotations_roughPart_weight_le`: for a finite set `𝒰` of listed rotations of `E` of
  height at most `R²`,

    `∑_{u ∈ 𝒰} Q(u)^{−3/2} · N(den_E u)^{−θ} ≤ (2R² + 2)^{[E:ℚ]} e^{9[E:ℚ]²} · 4 e · #T`,

  where `Q(u)` is the part of the integer denominator of `u` at the primes `p > X`, `p ∤ m`.
* `sum_card_sourcesProj_zero_le`: **the second exceptional count.** For such a set `𝒰` with
  `h(u) ≥ F₀`, the number of pairs `(u, v)` with `u ∈ 𝒰` and `v` a source displacement of zero
  projection is at most

    `8^r ∏_i (2M_i + 1) · exp(9r/2 − F₀/(112 d)) · (2R² + 2)^{[E:ℚ]} e^{9[E:ℚ]²} · 4 e · #T`.

  `card_pairs_zero_le`: the same bound for any finite set of such pairs.

For a proper progression `∏_i (2M_i + 1) = |B|`. With `c₁ = 1/14` the saving `e^{−F₀/(112d)}`
is the factor `e^{−c₁F₀/(8d)}` of the manuscript, and `θ = 1/(112 d) = c₁/(8d)`. In the
manuscript `r ≤ R^{0.01}`, `#T ≤ e^{R^{0.1}}`, `F₀ = R^{0.2}` and `d = R^{o(1)}`, so the bound
is `|B| e^{−R^{0.2 − o(1)}}`. The sums over the offset pairs are not in this file.
-/
import ArithmeticRigidity.AssertionB.ZeroProjection

open Finset Module NumberField

namespace ArithmeticRigidity.AssertionB

/-! ### Two facts on real powers -/

section RealPowers

/-- From `x q² ≤ A` and `x ≤ A ε` follows `x ≤ A q^{−3/2} ε^{1/4}`: the first bound to the
power `3/4` times the second to the power `1/4`. -/
theorem le_mul_rpow_mul_rpow {x A q ε : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (hε : 0 ≤ ε)
    (h1 : x * q ^ 2 ≤ A) (h2 : x ≤ A * ε) :
    x ≤ A * (q ^ (-(3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ)) := by
  have hq2 : (0 : ℝ) < q ^ 2 := by positivity
  have hA : 0 ≤ A := le_trans (mul_nonneg hx hq2.le) h1
  have h1' : x ≤ A * q ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hq.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ hq2]
    exact h1
  have e1 : x ^ (3 / 4 : ℝ) ≤ A ^ (3 / 4 : ℝ) * q ^ (-(3 / 2 : ℝ)) := by
    calc x ^ (3 / 4 : ℝ) ≤ (A * q ^ (-(2 : ℝ))) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hx h1' (by norm_num)
      _ = A ^ (3 / 4 : ℝ) * (q ^ (-(2 : ℝ))) ^ (3 / 4 : ℝ) :=
          Real.mul_rpow hA (Real.rpow_nonneg hq.le _)
      _ = A ^ (3 / 4 : ℝ) * q ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_mul hq.le]
          norm_num
  have e2 : x ^ (1 / 4 : ℝ) ≤ A ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
    calc x ^ (1 / 4 : ℝ) ≤ (A * ε) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hx h2 (by norm_num)
      _ = A ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := Real.mul_rpow hA hε
  have e3 : ∀ y : ℝ, 0 ≤ y → y = y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by
    intro y hy
    rw [← Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num)]
    norm_num
  calc x = x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := e3 x hx
    _ ≤ (A ^ (3 / 4 : ℝ) * q ^ (-(3 / 2 : ℝ))) * (A ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ)) :=
        mul_le_mul e1 e2 (Real.rpow_nonneg hx _)
          (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hq.le _))
    _ = (A ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ)) * (q ^ (-(3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ)) := by ring
    _ = A * (q ^ (-(3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ)) := by rw [← e3 A hA]

/-- `∑_{Q = 1}^{N} Q^{−11/8} ≤ 4`, by comparison with the integral: the sum is at most
`1 + 8/3`. -/
theorem sum_Icc_rpow_le (N : ℕ) :
    ∑ Q ∈ Finset.Icc 1 N, (Q : ℝ) ^ (-(11 / 8 : ℝ)) ≤ 4 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(11 / 8 : ℝ))) (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) < x := by
      have := hx.1
      push_cast at this
      linarith
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num)
  have h1 := AntitoneOn.sum_le_integral_Ico (f := fun x : ℝ => x ^ (-(11 / 8 : ℝ))) hN hanti
  have h2 : ∫ x in ((1 : ℕ) : ℝ)..(N : ℝ), x ^ (-(11 / 8 : ℝ)) =
      ((N : ℝ) ^ (-(11 / 8 : ℝ) + 1) - ((1 : ℕ) : ℝ) ^ (-(11 / 8 : ℝ) + 1)) /
        (-(11 / 8 : ℝ) + 1) := by
    apply integral_rpow
    right
    refine ⟨by norm_num, ?_⟩
    rw [Set.uIcc_of_le (by exact_mod_cast hN)]
    intro h
    have := h.1
    push_cast at this
    linarith
  rw [h2] at h1
  have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (-(11 / 8 : ℝ) + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h4 : ((N : ℝ) ^ (-(11 / 8 : ℝ) + 1) - ((1 : ℕ) : ℝ) ^ (-(11 / 8 : ℝ) + 1)) /
      (-(11 / 8 : ℝ) + 1) ≤ 8 / 3 := by
    rw [Nat.cast_one, Real.one_rpow, div_le_iff_of_neg (by norm_num)]
    linarith
  have h5 : ∑ Q ∈ Finset.Icc 1 N, (Q : ℝ) ^ (-(11 / 8 : ℝ)) =
      1 + ∑ i ∈ Finset.Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (-(11 / 8 : ℝ)) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      Finset.sum_eq_sum_Ico_succ_bot (by omega),
      ← Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ) ^ (-(11 / 8 : ℝ))) 1 N 1]
    simp
  rw [h5]
  linarith

end RealPowers

/-! ### The part of an integer at some of its primes, continued -/

section PrimePartMore

open Classical in
/-- The part of `n` at the primes with the property `P` divides `n`. -/
theorem primePart_dvd (P : ℕ → Prop) {n : ℕ} (hn : n ≠ 0) : primePart P n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (primePart_ne_zero P n) hn, factorization_primePart]
  intro p
  rw [Finsupp.filter_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

open Classical in
/-- A prime with the property `P` does not divide the cofactor of the part of `n` at the
primes with the property `P`. -/
theorem not_dvd_div_primePart (P : ℕ → Prop) {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hP : P q) :
    ¬q ∣ n / primePart P n := by
  intro hdvd
  have hd := primePart_dvd P hn
  have h0 : n / primePart P n ≠ 0 := by
    intro h
    have h1 := Nat.div_mul_cancel hd
    rw [h, zero_mul] at h1
    exact hn h1.symm
  have h1 : 0 < (n / primePart P n).factorization q := hq.factorization_pos_of_dvd h0 hdvd
  rw [Nat.factorization_div hd, factorization_primePart] at h1
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.filter_apply_pos _ _ hP,
    Nat.sub_self, lt_self_iff_false] at h1

end PrimePartMore

/-! ### The ideals that contain an integer with large prime factors -/

section Divisors

open UniqueFactorizationMonoid

/-- A finite set of ideals that divide `I ≠ 0` has at most `2^Ω` elements, where `Ω` is the
number of prime ideal factors of `I`, counted with multiplicity. -/
theorem card_divisors_le_two_pow {A : Type*} [CommRing A] [IsDedekindDomain A] {I : Ideal A}
    (hI : I ≠ ⊥) (S : Finset (Ideal A)) (hS : ∀ J ∈ S, J ∣ I) :
    #S ≤ 2 ^ Multiset.card (normalizedFactors I) := by
  classical
  have hne : ∀ J ∈ S, J ≠ ⊥ := by
    intro J hJ hbot
    have h := hS J hJ
    rw [hbot, ← Ideal.zero_eq_bot, zero_dvd_iff] at h
    exact hI h
  have hmaps : ∀ J ∈ S, normalizedFactors J ∈ (normalizedFactors I).powerset.toFinset := by
    intro J hJ
    rw [Multiset.mem_toFinset, Multiset.mem_powerset]
    exact (dvd_iff_normalizedFactors_le_normalizedFactors (hne J hJ) hI).1 (hS J hJ)
  have hinj : Set.InjOn (fun J : Ideal A => normalizedFactors J) S := by
    intro J hJ J' hJ' h
    have h1 : normalizedFactors J = normalizedFactors J' := h
    rw [← Ideal.prod_normalizedFactors_eq_self (hne J hJ),
      ← Ideal.prod_normalizedFactors_eq_self (hne J' hJ'), h1]
  calc #S ≤ #(normalizedFactors I).powerset.toFinset :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ Multiset.card (normalizedFactors I).powerset := Multiset.toFinset_card_le _
    _ = 2 ^ Multiset.card (normalizedFactors I) := Multiset.card_powerset _

variable {E : Type*} [Field E] [NumberField E]

/-- If every prime ideal factor of `I ≠ 0` has norm at least `n`, then `n^Ω ≤ N(I)`. -/
theorem pow_card_normalizedFactors_le_absNorm {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) {n : ℕ}
    (h : ∀ 𝔭 ∈ normalizedFactors I, n ≤ Ideal.absNorm 𝔭) :
    n ^ Multiset.card (normalizedFactors I) ≤ Ideal.absNorm I := by
  have h2 : Ideal.absNorm I = ((normalizedFactors I).map Ideal.absNorm).prod := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI]
    exact map_multiset_prod Ideal.absNorm _
  rw [h2]
  have h3 : ∀ k ∈ (normalizedFactors I).map Ideal.absNorm, n ≤ k := by
    intro k hk
    obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.1 hk
    exact h 𝔭 h𝔭
  have h4 := Multiset.pow_card_le_prod h3
  rwa [Multiset.card_map] at h4

/-- **The denominators at the primes above `X` with a given integer.** Let `Q` be a positive
integer whose prime factors are above `X ≥ 2^{8[E:ℚ]}`. A finite set `S` of ideals of `𝒪_E`
that contain `Q` satisfies `#S⁸ ≤ Q`. -/
theorem card_ideals_natCast_mem_pow_le {X : ℝ} (hX : (2 : ℝ) ^ (8 * finrank ℚ E) ≤ X) {Q : ℕ}
    (hQ0 : Q ≠ 0) (hQ : ∀ p : ℕ, p.Prime → p ∣ Q → X < p) (S : Finset (Ideal (𝓞 E)))
    (hS : ∀ J ∈ S, (Q : 𝓞 E) ∈ J) : #S ^ 8 ≤ Q := by
  set I : Ideal (𝓞 E) := Ideal.span {(Q : 𝓞 E)} with hIdef
  have hQE : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hQ0
  have hI : I ≠ ⊥ := fun h => hQE (Ideal.span_singleton_eq_bot.1 h)
  have hdvd : ∀ J ∈ S, J ∣ I := fun J hJ =>
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hS J hJ))
  have hcard := card_divisors_le_two_pow hI S hdvd
  set Ω := Multiset.card (normalizedFactors I) with hΩ
  have hnorm : ∀ 𝔭 ∈ normalizedFactors I, 2 ^ (8 * finrank ℚ E) ≤ Ideal.absNorm 𝔭 := by
    intro 𝔭 h𝔭
    have hprime := prime_of_normalized_factor 𝔭 h𝔭
    have h𝔭p : 𝔭.IsPrime := Ideal.isPrime_of_prime hprime
    have hbot : 𝔭 ≠ ⊥ := hprime.ne_zero
    have hle : I ≤ 𝔭 := Ideal.le_of_dvd (dvd_of_mem_normalizedFactors h𝔭)
    have hQ𝔭 : (Q : 𝓞 E) ∈ 𝔭 := hle (Ideal.mem_span_singleton_self _)
    obtain ⟨p, hp, hpQ, hp𝔭⟩ := exists_prime_dvd_of_natCast_mem h𝔭p Q hQ0 hQ𝔭
    have hlt := lt_absNorm_of_natCast_mem h𝔭p hbot hp (hQ p hp hpQ) hp𝔭
    have h1 : ((2 ^ (8 * finrank ℚ E) : ℕ) : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have hpow := pow_card_normalizedFactors_le_absNorm hI hnorm
  rw [hIdef, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hpow
  have hm : finrank ℚ E ≠ 0 := (finrank_pos : 0 < finrank ℚ E).ne'
  have h2 : ((2 ^ Ω) ^ 8) ^ finrank ℚ E ≤ Q ^ finrank ℚ E := by
    calc ((2 ^ Ω) ^ 8) ^ finrank ℚ E = (2 ^ (8 * finrank ℚ E)) ^ Ω := by ring
      _ ≤ Q ^ finrank ℚ E := hpow
  have h3 : (2 ^ Ω) ^ 8 ≤ Q := (Nat.pow_le_pow_iff_left hm).1 h2
  exact (Nat.pow_le_pow_left hcard 8).trans h3

end Divisors

/-! ### The parts of a denominator ideal at three sets of primes -/

section PlacesAbove

open IsDedekindDomain

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- The prime `v` of `K` lies above a rational prime with the property `P`. -/
def PlaceAbove (P : ℕ → Prop) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ P p

/-- If the integer `a b` clears the denominator of `u`, and no prime factor of `a` lies under
a prime of `K` with the property `Pl`, then `b` belongs to the part of the denominator of `u`
at the primes with the property `Pl`. -/
theorem natCast_mem_placeDen {Pl : HeightOneSpectrum (𝓞 K) → Prop} {u : E} {a b : ℕ}
    (ha0 : a ≠ 0)
    (ha : ∀ v : HeightOneSpectrum (𝓞 K), Pl v → ∀ p : ℕ, p.Prime → p ∣ a →
      (p : 𝓞 K) ∉ v.asIdeal)
    (hab : (a : 𝓞 E) * (b : 𝓞 E) ∈ denIdeal E u) :
    (b : 𝓞 E) ∈ placeDen E K Pl (algebraMap E K u) := by
  intro v hv
  have hint := denIdeal_le_placeDen (K := K) Pl u hab v hv
  have hva : v.valuation K (a : K) = 1 := by
    have h1 : (a : K) = algebraMap (𝓞 K) K (a : 𝓞 K) := by rw [map_natCast]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hmem
    obtain ⟨q, hq, hqa, hqv⟩ := exists_prime_dvd_of_natCast_mem v.isPrime a ha0 hmem
    exact ha v hv q hq hqa hqv
  have hsplit : algebraMap E K (((a : 𝓞 E) * (b : 𝓞 E) : 𝓞 E) : E) * algebraMap E K u =
      (a : K) * (algebraMap E K ((b : 𝓞 E) : E) * algebraMap E K u) := by
    simp only [map_mul, map_natCast, mul_assoc]
  rw [hsplit, map_mul, hva, one_mul] at hint
  exact hint

/-- Let the positive integer `n` clear the denominator of `u`. Then its part at the primes
with the property `P` belongs to the part of the denominator of `u` at the primes of `K`
above them. -/
theorem primePart_mem_placeDen (P : ℕ → Prop) {u : E} {n : ℕ} (hn : n ≠ 0)
    (hmem : (n : 𝓞 E) ∈ denIdeal E u) :
    (primePart P n : 𝓞 E) ∈ placeDen E K (PlaceAbove P) (algebraMap E K u) := by
  have hd := primePart_dvd P hn
  have hmul : n / primePart P n * primePart P n = n := Nat.div_mul_cancel hd
  have h0 : n / primePart P n ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact hn hmul.symm
  refine natCast_mem_placeDen (a := n / primePart P n) h0 ?_ ?_
  · rintro v ⟨p₀, hp₀, hp₀v, hP⟩ q hq hqa hqv
    have hpq := prime_eq_of_natCast_mem v.isPrime.ne_top hp₀ hq hp₀v hqv
    rw [hpq] at hP
    exact not_dvd_div_primePart P hn hq hP hqa
  · rw [← Nat.cast_mul, hmul]
    exact hmem

/-- The integer denominator of `u` belongs to the denominator ideal of `u`. -/
theorem intDen_mem_denIdeal (u : E) : (intDen u : 𝓞 E) ∈ denIdeal E u := by
  rw [mem_denIdeal]
  have h := isIntegral_intDen_mul u
  simpa using h

/-- The denominator ideal of `u ∈ E` is the intersection of its parts at the primes up to
`X`, at the primes above `X` that divide `m`, and at the primes above `X` that do not. -/
theorem denIdeal_eq_inf_three (X : ℝ) (m : ℕ) (u : E) :
    denIdeal E u = smallDen E K X (algebraMap E K u) ⊓
      (placeDen E K (PlaceAbove fun p => X < (p : ℝ) ∧ p ∣ m) (algebraMap E K u) ⊓
        placeDen E K (PlaceAbove fun p => X < (p : ℝ) ∧ ¬p ∣ m) (algebraMap E K u)) := by
  apply le_antisymm
  · exact le_inf (denIdeal_le_placeDen _ u)
      (le_inf (denIdeal_le_placeDen _ u) (denIdeal_le_placeDen _ u))
  · rintro x ⟨hs, hc, hf⟩
    rw [mem_denIdeal]
    have hall : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (algebraMap E K ((x : E) * u)) ≤ 1 := by
      intro v
      rw [map_mul]
      rcases smallPlace_or_largePlace X v with h | ⟨p, hp, hpv, hpX⟩
      · exact hs v h
      · by_cases hpm : p ∣ m
        · exact hc v ⟨p, hp, hpv, hpX, hpm⟩
        · exact hf v ⟨p, hp, hpv, hpX, hpm⟩
    exact isIntegral_algebraMap_iff.1 (isIntegral_of_forall_valuation_le_one hall)

/-- **The denominators at the primes that divide the modulus.** Let `b ≠ 0` be divisible by
every prime `p > X` that divides `m`, and let `k` be at least the integer denominator of `u`.
Then `b^k` belongs to the part of the denominator of `u` at the primes of `K` above the
primes `p > X` that divide `m`. -/
theorem natCast_pow_mem_placeDen {X : ℝ} {m b : ℕ} (hb0 : b ≠ 0)
    (hb : ∀ p : ℕ, p.Prime → X < (p : ℝ) → p ∣ m → p ∣ b) {u : E} {k : ℕ}
    (hk : intDen u ≤ k) :
    ((b : 𝓞 E) ^ k) ∈
      placeDen E K (PlaceAbove fun p => X < (p : ℝ) ∧ p ∣ m) (algebraMap E K u) := by
  classical
  have hn0 : intDen u ≠ 0 := (intDen_pos u).ne'
  have hmem := primePart_mem_placeDen (K := K) (fun p => X < (p : ℝ) ∧ p ∣ m) hn0
    (intDen_mem_denIdeal u)
  have hdvd : primePart (fun p => X < (p : ℝ) ∧ p ∣ m) (intDen u) ∣ b ^ k := by
    rw [← Nat.factorization_le_iff_dvd (primePart_ne_zero _ _) (pow_ne_zero _ hb0),
      factorization_primePart, Nat.factorization_pow]
    intro p
    rw [Finsupp.filter_apply]
    split_ifs with hP
    · by_cases hp : p.Prime
      · have h1 : (intDen u).factorization p ≤ k :=
          (Nat.factorization_lt p hn0).le.trans hk
        have h2 : 1 ≤ b.factorization p :=
          hp.factorization_pos_of_dvd hb0 (hb p hp hP.1 hP.2)
        calc (intDen u).factorization p ≤ k * 1 := by rw [mul_one]; exact h1
          _ ≤ k * b.factorization p := Nat.mul_le_mul_left k h2
          _ = (k • b.factorization) p := by simp
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    · exact Nat.zero_le _
  obtain ⟨c, hc⟩ := hdvd
  have h3 : ((b : 𝓞 E) ^ k) =
      (c : 𝓞 E) * (primePart (fun p => X < (p : ℝ) ∧ p ∣ m) (intDen u) : 𝓞 E) := by
    rw [← Nat.cast_pow, hc]
    push_cast
    ring
  rw [h3]
  exact Ideal.mul_mem_left _ _ hmem

end PlacesAbove

/-! ### The primes that divide the modulus -/

section ModulusPrimes

open IsDedekindDomain UniqueFactorizationMonoid

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- The degree of `E` is at most the degree of `K`. -/
theorem finrank_le_finrank_of_algebra : finrank ℚ E ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := (IsScalarTower.toAlgHom ℚ E K).toLinearMap)
    (algebraMap E K).injective

variable (K) in
/-- The choice of `J`: for `X = R^J`, `J = (d + 2)^{10} ⌈log R⌉`, `d = [K : ℚ]`, and
`θ ≥ 1/(112 d)` one has `X^θ ≥ R^{13}`. -/
theorem pow_thirteen_le_rpow {R θ : ℝ} (hR : 7 ≤ R)
    (hθ : 1 / (112 * (finrank ℚ K : ℝ)) ≤ θ) :
    R ^ (13 : ℕ) ≤ (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) ^ θ := by
  set d := finrank ℚ K with hd
  set J := (d + 2) ^ 10 * ⌈Real.log R⌉₊ with hJ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hceil : (1 : ℝ) ≤ ⌈Real.log R⌉₊ := by
    have h : 0 < ⌈Real.log R⌉₊ := Nat.ceil_pos.2 (Real.log_pos (by linarith))
    exact_mod_cast h
  have hJθ : (13 : ℝ) ≤ (J : ℝ) * θ := by
    have h1 : ((d : ℝ) + 2) ^ 10 ≤ (J : ℝ) := by
      rw [hJ]
      push_cast
      have h0 : (0 : ℝ) ≤ ((d : ℝ) + 2) ^ 10 := by positivity
      nlinarith
    have h2 : (1456 : ℝ) * d ≤ ((d : ℝ) + 2) ^ 10 := by
      have h3 : (3 : ℝ) ^ 9 ≤ ((d : ℝ) + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
      calc (1456 : ℝ) * d ≤ 3 ^ 9 * ((d : ℝ) + 2) := by norm_num; nlinarith
        _ ≤ ((d : ℝ) + 2) ^ 9 * ((d : ℝ) + 2) := by gcongr
        _ = ((d : ℝ) + 2) ^ 10 := by ring
    calc (13 : ℝ) = (1456 * d) * (1 / (112 * d)) := by field_simp; norm_num
      _ ≤ (J : ℝ) * θ := mul_le_mul (h2.trans h1) hθ (by positivity) (Nat.cast_nonneg _)
  calc R ^ (13 : ℕ) = R ^ ((13 : ℕ) : ℝ) := (Real.rpow_natCast R 13).symm
    _ ≤ R ^ ((J : ℝ) * θ) := Real.rpow_le_rpow_of_exponent_le hR1 (by simpa using hJθ)
    _ = (R ^ (J : ℝ)) ^ θ := Real.rpow_mul hR0 _ _
    _ = (R ^ J) ^ θ := by rw [Real.rpow_natCast]

omit [Algebra E K] in
/-- **The sum over the denominators at the primes that divide the modulus**, by the product
(22.10). Let `X = R^J` and `θ ≥ 1/(112 d)` as in `sum_normWeight_denIdeal_le_exp_one`, and
let `b ≤ e^{R¹⁰ + R³}` be a positive integer whose prime factors are above `X`. For a finite
set `𝒞` of ideals of `𝒪_E` that all contain one power `b^k`, `k ≥ 1`,

  `∑_{𝔠 ∈ 𝒞} N(𝔠)^{−θ} ≤ e`.

Only the prime ideals that divide `b` enter, at most `2 [E:ℚ] (R¹⁰ + R³)` of them, so the
exponent `k` does not matter. -/
theorem sum_normWeight_le_exp_one_of_pow_mem {R θ : ℝ} (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R)
    (hθ : 1 / (112 * (finrank ℚ K : ℝ)) ≤ θ) {b : ℕ} (hb0 : b ≠ 0)
    (hbX : ∀ p : ℕ, p.Prime → p ∣ b →
      R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊) < (p : ℝ))
    (hbR : (b : ℝ) ≤ Real.exp (R ^ 10 + R ^ 3)) {k : ℕ} (hk : k ≠ 0)
    (𝒞 : Finset (Ideal (𝓞 E))) (h𝒞 : ∀ 𝔠 ∈ 𝒞, (b : 𝓞 E) ^ k ∈ 𝔠) :
    ∑ 𝔠 ∈ 𝒞, normWeight θ 𝔠 ≤ Real.exp 1 := by
  classical
  set dE := finrank ℚ E with hdE
  set X := R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊) with hX
  have hdE1 : (1 : ℝ) ≤ dE := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have hR7 : 7 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hdK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hX1 : 1 ≤ X := one_le_pow₀ hR1
  have hX0 : 0 < X := by linarith
  have hXθ : R ^ (13 : ℕ) ≤ X ^ θ := pow_thirteen_le_rpow K hR7 hθ
  have hXθ2 : 2 ≤ X ^ θ :=
    le_trans (le_trans (by linarith) (le_self_pow₀ hR1 (by norm_num))) hXθ
  set I : Ideal (𝓞 E) := Ideal.span {(b : 𝓞 E)} with hIdef
  have hbE : (b : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hb0
  have hI : I ≠ ⊥ := fun h => hbE (Ideal.span_singleton_eq_bot.1 h)
  have hIk : I ^ k ≠ ⊥ := pow_ne_zero k hI
  have hdvd : ∀ 𝔠 ∈ 𝒞, 𝔠 ∣ I ^ k := by
    intro 𝔠 h𝔠
    rw [hIdef, Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact h𝒞 𝔠 h𝔠
  have hrough : ∀ 𝔭 ∈ normalizedFactors I, X < Ideal.absNorm 𝔭 := by
    intro 𝔭 h𝔭
    have hprime := prime_of_normalized_factor 𝔭 h𝔭
    have h𝔭p : 𝔭.IsPrime := Ideal.isPrime_of_prime hprime
    have hle : I ≤ 𝔭 := Ideal.le_of_dvd (dvd_of_mem_normalizedFactors h𝔭)
    have hb𝔭 : (b : 𝓞 E) ∈ 𝔭 := hle (Ideal.mem_span_singleton_self _)
    obtain ⟨p, hp, hpb, hp𝔭⟩ := exists_prime_dvd_of_natCast_mem h𝔭p b hb0 hb𝔭
    exact lt_absNorm_of_natCast_mem h𝔭p hprime.ne_zero hp (hbX p hp hpb) hp𝔭
  have hfac : normalizedFactors (I ^ k) = k • normalizedFactors I := normalizedFactors_pow k
  have hlt : ∀ 𝔭 ∈ normalizedFactors (I ^ k), normWeight θ 𝔭 < 1 := by
    intro 𝔭 h𝔭
    rw [hfac] at h𝔭
    have h1 : (1 : ℝ) < Ideal.absNorm 𝔭 :=
      lt_of_le_of_lt hX1 (hrough 𝔭 (Multiset.mem_of_mem_nsmul h𝔭))
    rw [normWeight_apply]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  have hsum := sum_divisors_le_prod (normWeight θ) (normWeight_nonneg θ) hIk hlt 𝒞 hdvd
  rw [hfac, Multiset.toFinset_nsmul _ _ hk] at hsum
  have hprod := prod_inv_one_sub_normWeight_le (θ := θ) hX0 hθ0.le hXθ2 hrough
  -- the number of prime ideal factors of `(b)`
  set Ω := Multiset.card (normalizedFactors I) with hΩ
  have hΩle : (Ω : ℝ) ≤ 2 * dE * (R ^ 10 + R ^ 3) := by
    have h1 := two_pow_card_normalizedFactors_le hI
    rw [hIdef, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h1
    have h4 : (2 : ℝ) ^ Ω ≤ Real.exp (dE * (R ^ 10 + R ^ 3)) := by
      have h5 : ((2 ^ Ω : ℕ) : ℝ) ≤ ((b ^ dE : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h5
      refine h5.trans ?_
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbR _
    have h6 : (Ω : ℝ) * Real.log 2 ≤ dE * (R ^ 10 + R ^ 3) := by
      have h7 := Real.log_le_log (by positivity) h4
      rwa [Real.log_pow, Real.log_exp] at h7
    have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hΩ0 : (0 : ℝ) ≤ Ω := Nat.cast_nonneg _
    nlinarith
  have hexp : 2 * (Ω : ℝ) * X ^ (-θ) ≤ 1 := by
    have hR13 : (0 : ℝ) < R ^ (13 : ℕ) := by positivity
    have hXinv : X ^ (-θ) ≤ (R ^ (13 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hX0.le]
      exact inv_anti₀ hR13 hXθ
    have h6 : 2 * (Ω : ℝ) ≤ R ^ (13 : ℕ) := by
      have h10 : (0 : ℝ) ≤ R ^ 10 := by positivity
      have h3 : R ^ 3 ≤ R ^ 10 := pow_le_pow_right₀ hR1 (by norm_num)
      calc 2 * (Ω : ℝ) ≤ 4 * dE * (R ^ 10 + R ^ 3) := by linarith
        _ ≤ 8 * dE * R ^ 10 := by nlinarith
        _ ≤ R ^ 3 * R ^ 10 := by
            apply mul_le_mul_of_nonneg_right _ h10
            have h49 : (49 : ℝ) ≤ R ^ 2 := by nlinarith
            calc 8 * (dE : ℝ) ≤ 2 * R := by linarith
              _ ≤ R ^ 2 * R := by nlinarith
              _ = R ^ 3 := by ring
        _ = R ^ (13 : ℕ) := by ring
    calc 2 * (Ω : ℝ) * X ^ (-θ) ≤ R ^ (13 : ℕ) * (R ^ (13 : ℕ))⁻¹ :=
          mul_le_mul h6 hXinv (Real.rpow_nonneg hX0.le _) hR13.le
      _ = 1 := mul_inv_cancel₀ hR13.ne'
  exact hsum.trans (hprod.trans (Real.exp_le_exp.2 hexp))

end ModulusPrimes

/-! ### The sum over the pairs of an ideal and an integer -/

section RoughPairs

variable {E : Type*} [Field E] [NumberField E]

/-- **The Euler product over the other primes.** Let `𝒢` be a finite set of pairs `(𝔣, Q)` of
an ideal of `𝒪_E` and a positive integer `Q ∈ 𝔣` whose prime factors are above
`X ≥ 2^{8[E:ℚ]}`. Then `∑_{(𝔣, Q) ∈ 𝒢} Q^{−3/2} ≤ 4`: an integer `Q` occurs with at most
`Q^{1/8}` ideals, and `∑_Q Q^{−11/8} ≤ 4`. -/
theorem sum_rpow_le_four_of_natCast_mem {X : ℝ} (hX : (2 : ℝ) ^ (8 * finrank ℚ E) ≤ X)
    (𝒢 : Finset (Ideal (𝓞 E) × ℕ))
    (h𝒢 : ∀ q ∈ 𝒢, q.2 ≠ 0 ∧ (∀ p : ℕ, p.Prime → p ∣ q.2 → X < (p : ℝ)) ∧
      (q.2 : 𝓞 E) ∈ q.1) :
    ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 := by
  classical
  set 𝒬 : Finset ℕ := 𝒢.image Prod.snd with h𝒬
  have hcomp : ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ)) =
      ∑ Q ∈ 𝒬, #{q ∈ 𝒢 | q.2 = Q} • (Q : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_comp (fun Q : ℕ => (Q : ℝ) ^ (-(3 / 2 : ℝ))) Prod.snd
  have hterm : ∀ Q ∈ 𝒬, #{q ∈ 𝒢 | q.2 = Q} • (Q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (Q : ℝ) ^ (-(11 / 8 : ℝ)) := by
    intro Q hQ
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hQ0, hQX, -⟩ := h𝒢 q₀ hq₀
    set S : Finset (Ideal (𝓞 E)) := ({q ∈ 𝒢 | q.2 = q₀.2}).image Prod.fst with hS
    have hcard : #{q ∈ 𝒢 | q.2 = q₀.2} = #S := by
      rw [hS, Finset.card_image_of_injOn]
      intro q hq q' hq' h
      have h2 : q.2 = q₀.2 := (Finset.mem_filter.1 hq).2
      have h2' : q'.2 = q₀.2 := (Finset.mem_filter.1 hq').2
      exact Prod.ext h (h2.trans h2'.symm)
    have hSmem : ∀ J ∈ S, (q₀.2 : 𝓞 E) ∈ J := by
      intro J hJ
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hJ
      obtain ⟨hq𝒢, hq2⟩ := Finset.mem_filter.1 hq
      rw [← hq2]
      exact (h𝒢 q hq𝒢).2.2
    have h8 := card_ideals_natCast_mem_pow_le hX hQ0 hQX S hSmem
    have hQpos : (0 : ℝ) < (q₀.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ0
    have hSle : (#S : ℝ) ≤ (q₀.2 : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : (#S : ℝ) ^ (8 : ℕ) ≤ (q₀.2 : ℝ) := by exact_mod_cast h8
      calc (#S : ℝ) = ((#S : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num
        _ ≤ (q₀.2 : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [nsmul_eq_mul, hcard]
    calc (#S : ℝ) * (q₀.2 : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ (q₀.2 : ℝ) ^ (1 / 8 : ℝ) * (q₀.2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hSle (Real.rpow_nonneg hQpos.le _)
      _ = (q₀.2 : ℝ) ^ (-(11 / 8 : ℝ)) := by
          rw [← Real.rpow_add hQpos]
          norm_num
  have hpos : ∀ Q ∈ 𝒬, 1 ≤ Q := by
    intro Q hQ
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hQ
    exact Nat.one_le_iff_ne_zero.2 (h𝒢 q₀ hq₀).1
  have hsub : 𝒬 ⊆ Finset.Icc 1 (𝒬.sup id) := fun Q hQ =>
    Finset.mem_Icc.2 ⟨hpos Q hQ, Finset.le_sup (f := id) hQ⟩
  calc ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ))
      = ∑ Q ∈ 𝒬, #{q ∈ 𝒢 | q.2 = Q} • (Q : ℝ) ^ (-(3 / 2 : ℝ)) := hcomp
    _ ≤ ∑ Q ∈ 𝒬, (Q : ℝ) ^ (-(11 / 8 : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ Q ∈ Finset.Icc 1 (𝒬.sup id), (Q : ℝ) ^ (-(11 / 8 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ 4 := sum_Icc_rpow_le _

end RoughPairs

/-! ### The sum over the rotations -/

section RotationSum

open IsDedekindDomain

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- **Section 22.5 of the manuscript: the sum over the rotations in the second count.** Let
`X = R^J`, `J = (d + 2)^{10} ⌈log R⌉`, `d = [K : ℚ]`, let `θ ≥ 1/(112 d)`, and let
`1 ≤ m ≤ e^{R¹⁰ + R³}` be an integer. For a rotation `u` let `Q(u)` be the part of its integer
denominator at the primes `p > X` that do not divide `m`. Let `𝒰` be a finite set of
rotations of `E` of height at most `R²` in `K`, each with the orders of some `w ∈ T` at the
primes up to `X`. Then

  `∑_{u ∈ 𝒰} Q(u)^{−3/2} · N(den_E u)^{−θ} ≤ (2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · 4 e · #T`.

The denominator ideal of `u` is determined by the entry of the list, by its part at the
primes `p > X` that divide `m`, and by its part at the primes `p > X` that do not. The first
is one of `#T`; the sum of `N^{−θ}` over the second parts is at most `e` by (22.10); the
third parts contain `Q(u)`, and the sum of `Q^{−3/2}` over them is at most `4`. At a fixed
ideal the rotations are counted as in `FixedIdeal.lean`. -/
theorem sum_rotations_roughPart_weight_le (τ : E ≃+* E) {R θ : ℝ}
    (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R) (hθ : 1 / (112 * (finrank ℚ K : ℝ)) ≤ θ) {m : ℕ}
    (hm0 : m ≠ 0) (hm : (m : ℝ) ≤ Real.exp (R ^ 10 + R ^ 3)) (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
      SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w) :
    ∑ u ∈ 𝒰, ((primePart (fun p =>
        R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊) < (p : ℝ) ∧ ¬p ∣ m) (intDen u) : ℕ) : ℝ) ^
          (-(3 / 2 : ℝ)) * normWeight θ (denIdeal E u) ≤
      (2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
        (4 * (Real.exp 1 * #T)) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊) := ⟨_, rfl⟩
  rw [← hX] at h𝒰 ⊢
  obtain ⟨Fib, hFib⟩ : ∃ Fib : ℝ, Fib =
      (2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) := ⟨_, rfl⟩
  rw [← hFib]
  have hdE1 : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have hR7 : 7 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hθ0 : 0 < θ := by
    have hdK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
    exact lt_of_lt_of_le (by positivity) hθ
  have hFib0 : 0 ≤ Fib := by
    rw [hFib]
    have h1 : (0 : ℝ) ≤ 2 * R ^ 2 + 2 := by positivity
    exact mul_nonneg (pow_nonneg h1 _) (Real.exp_pos _).le
  -- `X ≥ 2^{8[E:ℚ]}`
  have h2X : (2 : ℝ) ^ (8 * finrank ℚ E) ≤ X := by
    have hdle : finrank ℚ E ≤ finrank ℚ K := finrank_le_finrank_of_algebra
    have hceil : 1 ≤ ⌈Real.log R⌉₊ := Nat.ceil_pos.2 (Real.log_pos (by linarith))
    have h8 : 8 * finrank ℚ K ≤ (finrank ℚ K + 2) ^ 10 := by
      calc 8 * finrank ℚ K ≤ (finrank ℚ K + 2) * 2 ^ 9 := by omega
        _ ≤ (finrank ℚ K + 2) * (finrank ℚ K + 2) ^ 9 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 9)
        _ = (finrank ℚ K + 2) ^ 10 := by ring
    have hJ : 8 * finrank ℚ E ≤ (finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊ :=
      calc 8 * finrank ℚ E ≤ 8 * finrank ℚ K := Nat.mul_le_mul_left 8 hdle
        _ ≤ (finrank ℚ K + 2) ^ 10 := h8
        _ = (finrank ℚ K + 2) ^ 10 * 1 := (mul_one _).symm
        _ ≤ (finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊ := Nat.mul_le_mul_left _ hceil
    rw [hX]
    calc (2 : ℝ) ^ (8 * finrank ℚ E) ≤ R ^ (8 * finrank ℚ E) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ ≤ R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊) := pow_le_pow_right₀ hR1 hJ
  -- the part of the modulus above `X`
  obtain ⟨a, b, hab, ha, hb⟩ := exists_smooth_mul_rough X m hm0
  have hb0 : b ≠ 0 := fun h => hm0 (by rw [hab, h, mul_zero])
  have hbm : b ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) ⟨a, by rw [hab, mul_comm]⟩
  have hbR : (b : ℝ) ≤ Real.exp (R ^ 10 + R ^ 3) :=
    le_trans (by exact_mod_cast hbm) hm
  have hbdvd : ∀ p : ℕ, p.Prime → X < (p : ℝ) → p ∣ m → p ∣ b := by
    intro p hp hpX hpm
    rw [hab] at hpm
    rcases (Nat.Prime.dvd_mul hp).1 hpm with h | h
    · exact absurd (ha p hp h) (not_le.2 hpX)
    · exact h
  -- a common bound for the integer denominators
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈Real.exp (R ^ 2)⌉₊ := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := by
    rw [hk]
    exact (Nat.ceil_pos.2 (Real.exp_pos _)).ne'
  have hkden : ∀ u ∈ 𝒰, intDen u ≤ k := by
    intro u hu
    have h1 : (intDen u : ℝ) ≤ Real.exp (R ^ 2) :=
      (intDen_le_exp_rotHeight (K := K) u).trans (Real.exp_le_exp.2 (h𝒰 u hu).2.1)
    have h2 : (intDen u : ℝ) ≤ k := by
      rw [hk]
      exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  -- the data of a rotation: its entry of the list, the two parts of its denominator above
  -- `X`, and the part of its integer denominator at the primes above `X` that do not
  -- divide `m`
  let 𝔠f : E → Ideal (𝓞 E) := fun u =>
    placeDen E K (PlaceAbove fun p => X < (p : ℝ) ∧ p ∣ m) (algebraMap E K u)
  let 𝔣f : E → Ideal (𝓞 E) := fun u =>
    placeDen E K (PlaceAbove fun p => X < (p : ℝ) ∧ ¬p ∣ m) (algebraMap E K u)
  let Qf : E → ℕ := fun u => primePart (fun p => X < (p : ℝ) ∧ ¬p ∣ m) (intDen u)
  have hlist : ∀ u ∈ 𝒰, ∃ w ∈ T, SameOrdersUpTo K X (algebraMap E K u) w :=
    fun u hu => (h𝒰 u hu).2.2
  choose! wf hwT hsame using hlist
  let Φ : E → K × Ideal (𝓞 E) × Ideal (𝓞 E) × ℕ := fun u => (wf u, 𝔠f u, 𝔣f u, Qf u)
  have hden : ∀ u ∈ 𝒰, denIdeal E u = smallDen E K X (wf u) ⊓ (𝔠f u ⊓ 𝔣f u) := by
    intro u hu
    rw [← smallDen_eq_of_sameOrdersUpTo (hsame u hu)]
    exact denIdeal_eq_inf_three X m u
  let g : K × Ideal (𝓞 E) × Ideal (𝓞 E) × ℕ → ℝ := fun y =>
    (y.2.2.2 : ℝ) ^ (-(3 / 2 : ℝ)) * normWeight θ y.2.1
  have hg0 : ∀ y, 0 ≤ g y := fun y =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (normWeight_nonneg θ _)
  -- the weight of the denominator is at most the weight of its part at the primes of `m`
  have hstep1 : ∀ u ∈ 𝒰,
      (Qf u : ℝ) ^ (-(3 / 2 : ℝ)) * normWeight θ (denIdeal E u) ≤ g (Φ u) := by
    intro u _
    have hle : denIdeal E u ≤ 𝔠f u := denIdeal_le_placeDen _ u
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    have h𝔟0 : Ideal.absNorm (denIdeal E u) ≠ 0 := fun h =>
      denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos : 0 < Ideal.absNorm (𝔠f u) :=
      Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero h𝔟0)
    have hle' : Ideal.absNorm (𝔠f u) ≤ Ideal.absNorm (denIdeal E u) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h𝔟0) hdvd
    have hw : normWeight θ (denIdeal E u) ≤ normWeight θ (𝔠f u) := by
      rw [normWeight_apply, normWeight_apply]
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos) (by exact_mod_cast hle')
        (by linarith)
    exact mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- the rotations with the same data have the same denominator ideal
  have hfib : ∀ y ∈ 𝒰.image Φ, (#{u ∈ 𝒰 | Φ u = y} : ℝ) ≤ Fib := by
    intro y _
    rw [hFib]
    refine card_rotations_of_denIdeal_le_of_height (K := K) τ
      (smallDen E K X y.1 ⊓ (y.2.1 ⊓ y.2.2.1)) (sq_nonneg R) _ ?_
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨hu𝒰, hΦ⟩ := hu
    refine ⟨(h𝒰 u hu𝒰).1, ?_, (h𝒰 u hu𝒰).2.1⟩
    rw [hden u hu𝒰, ← hΦ]
  -- the data lie in a product
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞 : Finset (Ideal (𝓞 E)), 𝒞 = 𝒰.image 𝔠f := ⟨_, rfl⟩
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Finset (Ideal (𝓞 E) × ℕ), 𝒢 = 𝒰.image fun u => (𝔣f u, Qf u) :=
    ⟨_, rfl⟩
  have hsub : 𝒰.image Φ ⊆ T ×ˢ (𝒞 ×ˢ 𝒢) := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    rw [h𝒞, h𝒢]
    exact Finset.mem_product.2 ⟨hwT u hu, Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem (fun u => (𝔣f u, Qf u)) hu⟩⟩
  have hprod : ∑ y ∈ T ×ˢ (𝒞 ×ˢ 𝒢), g y =
      #T * ((∑ 𝔠 ∈ 𝒞, normWeight θ 𝔠) * ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h1 : ∀ w ∈ T, ∑ z ∈ 𝒞 ×ˢ 𝒢, g (w, z) =
        (∑ 𝔠 ∈ 𝒞, normWeight θ 𝔠) * ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      intro w _
      rw [Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun 𝔠 _ => Finset.sum_congr rfl fun q _ => ?_
      exact mul_comm _ _
    rw [Finset.sum_product, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  -- the parts at the primes that divide `m`
  have h𝒞le : ∑ 𝔠 ∈ 𝒞, normWeight θ 𝔠 ≤ Real.exp 1 := by
    refine sum_normWeight_le_exp_one_of_pow_mem (K := K) hR hθ hb0 ?_ hbR hk0 𝒞 ?_
    · intro p hp hpb
      rw [← hX]
      exact hb p hp hpb
    · intro 𝔠 h𝔠
      rw [h𝒞] at h𝔠
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h𝔠
      exact natCast_pow_mem_placeDen hb0 hbdvd (hkden u hu)
  -- the parts at the other primes above `X`
  have h𝒢le : ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 := by
    refine sum_rpow_le_four_of_natCast_mem h2X 𝒢 ?_
    intro q hq
    rw [h𝒢] at hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨primePart_ne_zero _ _, ?_, ?_⟩
    · intro p hp hpd
      exact (factorization_primePart_of_dvd _ hp hpd).1.1
    · exact primePart_mem_placeDen (K := K) _ (intDen_pos u).ne' (intDen_mem_denIdeal u)
  have h𝒞0 : 0 ≤ ∑ 𝔠 ∈ 𝒞, normWeight θ 𝔠 := Finset.sum_nonneg fun 𝔠 _ => normWeight_nonneg θ 𝔠
  have h𝒢0 : 0 ≤ ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc ∑ u ∈ 𝒰, (Qf u : ℝ) ^ (-(3 / 2 : ℝ)) * normWeight θ (denIdeal E u)
      ≤ ∑ u ∈ 𝒰, g (Φ u) := Finset.sum_le_sum hstep1
    _ = ∑ y ∈ 𝒰.image Φ, #{u ∈ 𝒰 | Φ u = y} • g y := Finset.sum_comp g Φ
    _ ≤ ∑ y ∈ 𝒰.image Φ, Fib * g y := by
        refine Finset.sum_le_sum fun y hy => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfib y hy) (hg0 y)
    _ = Fib * ∑ y ∈ 𝒰.image Φ, g y := by rw [Finset.mul_sum]
    _ ≤ Fib * ∑ y ∈ T ×ˢ (𝒞 ×ˢ 𝒢), g y :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hg0 y) hFib0
    _ = Fib * (#T * ((∑ 𝔠 ∈ 𝒞, normWeight θ 𝔠) * ∑ q ∈ 𝒢, (q.2 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
        rw [hprod]
    _ ≤ Fib * (#T * (Real.exp 1 * 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul h𝒞le h𝒢le h𝒢0 (Real.exp_pos _).le) (Nat.cast_nonneg _)) hFib0
    _ = Fib * (4 * (Real.exp 1 * #T)) := by ring

end RotationSum

/-! ### The count -/

section HeightWeight

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- The saving in the height splits into a saving in a lower bound `F₀` of the height and a
weight of the denominator ideal: `e^{−h/c} ≤ e^{−F₀/(2c)} · (N_E den_E u)^{−1/(2c)}`. -/
theorem exp_neg_height_div_le {F₀ c : ℝ} (hc : 0 < c) {u : E}
    (hF : F₀ ≤ rotHeight K (algebraMap E K u)) :
    Real.exp (-(rotHeight K (algebraMap E K u) / c)) ≤
      Real.exp (-(F₀ / (2 * c))) * normWeight (1 / (2 * c)) (denIdeal E u) := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = rotHeight K (algebraMap E K u) := ⟨_, rfl⟩
  rw [← hh] at hF ⊢
  have h0 : Ideal.absNorm (denIdeal E u) ≠ 0 := fun h =>
    denIdeal_ne_bot u (Ideal.absNorm_eq_zero_iff.1 h)
  have hN0 : (0 : ℝ) < Ideal.absNorm (denIdeal E u) := by
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hlog : Real.log (Ideal.absNorm (denIdeal E u)) ≤ h := by
    rw [hh]
    exact log_absNorm_denIdeal_le_rotHeight u
  rw [normWeight_apply, Real.rpow_def_of_pos hN0, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h2c : (0 : ℝ) ≤ 2 * c := by positivity
  have e1 : F₀ / (2 * c) ≤ h / (2 * c) := div_le_div_of_nonneg_right hF h2c
  have e2 : Real.log (Ideal.absNorm (denIdeal E u)) / (2 * c) ≤ h / (2 * c) :=
    div_le_div_of_nonneg_right hlog h2c
  have e3 : h / c = h / (2 * c) + h / (2 * c) := by
    field_simp
    ring
  have e4 : Real.log (Ideal.absNorm (denIdeal E u)) * -(1 / (2 * c)) =
      -(Real.log (Ideal.absNorm (denIdeal E u)) / (2 * c)) := by ring
  rw [e4, e3]
  linarith

end HeightWeight

section Count

variable {E K ι : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
  [DecidableEq K] [Fintype ι] [DecidableEq ι]

omit [NumberField E] [NumberField K] [DecidableEq K] [Fintype ι] in
/-- If `W₀ ≠ 0` then some long index `i` has `α e_i ≠ 0`: a standard vector with `α e_i = 0`
is itself a relation of size `H`, so its class is zero. -/
theorem exists_long_index_of_finrank_pos (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {H : ℝ}
    (hH : 1 ≤ H) {Lg : Set ι} (hlong : ∀ i, i ∈ Lg → 1 ≤ M i)
    (hdim : 0 < finrank E (longSpan α (fun i => (M i : ℝ)) H Lg)) :
    ∃ i ∈ Lg, α (Pi.single i 1) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hbot : longSpan α (fun i => (M i : ℝ)) H Lg = ⊥ := by
    rw [longSpan, Submodule.span_eq_bot]
    rintro x ⟨i, hi, rfl⟩
    rw [wCls, Submodule.Quotient.mk_eq_zero]
    apply Submodule.subset_span
    refine ⟨hcon i hi, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      refine ⟨isIntegral_one, fun σ => ?_⟩
      rw [map_one, norm_one]
      have h1 : (1 : ℝ) ≤ M j := by exact_mod_cast hlong j hi
      nlinarith
    · rw [Pi.single_eq_of_ne hj]
      refine ⟨isIntegral_zero, fun σ => ?_⟩
      rw [map_zero, norm_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [hbot, finrank_bot] at hdim
  exact lt_irrefl 0 hdim

open Classical in
/-- **Section 22.5 of the manuscript: the second exceptional count, for one two-witness
offset pair.** In the setting of estimate (22.11), where the long classes span a space of
dimension at least 2, let `𝒰` be a finite set of rotations of `E` with `F₀ ≤ h(u) ≤ R²`, each
with the orders of some `w ∈ T` at the primes above the rational primes `p ≤ R^J`. Then the
number of pairs `(u, v)` of a rotation `u ∈ 𝒰` and a source displacement `v` of zero
projection is at most

  `8^r ∏_i (2M_i + 1) · exp(9r/2 − F₀/(112d)) · (2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · 4 e · #T`.

For one rotation, estimate (22.11) to the power `3/4` and estimate (22.9) at `z = 0`, which
is (22.4) on the set `Z`, to the power `1/4` give
`8^r ∏ (2M_i + 1) · Q(u)^{−3/2} · e^{9r/2 − h(u)/(56d)}`. -/
theorem sum_card_sourcesProj_zero_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H F₀ : ℝ}
    {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i)
    (hdim : 2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg)) {u₁ u₂ : E}
    (h12 : u₁ ≠ u₂) (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂)))
    (τ : E ≃+* E) (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ F₀ ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w) :
    ∑ u ∈ 𝒰, (#(sourcesProj α M H Lg
        (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t u 0) : ℝ) ≤
      8 ^ Fintype.card ι * (∏ i, (2 * (M i : ℝ) + 1)) *
        Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
        ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
          (4 * (Real.exp 1 * #T))) := by
  obtain ⟨c, hc⟩ : ∃ c : ι → E,
      c = liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 ^ Fintype.card ι * ∏ i, (2 * (M i : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (112 * (finrank ℚ K : ℝ)) := ⟨_, rfl⟩
  have hdK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hdE1 : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have hR' : 4 * (finrank ℚ E : ℝ) + 3 ≤ R := by
    have h1 : (finrank ℚ E : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR1 : 1 ≤ R := by linarith
  have hH : 1 ≤ H := le_trans (Real.one_le_exp (by positivity)) hH1
  have hM1 : ∀ i, i ∈ Lg → 1 ≤ M i := by
    intro i hi
    have h1 : (1 : ℝ) ≤ Real.exp (R ^ 8) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ M i := h1.trans (hlong i hi)
    exact_mod_cast h2
  obtain ⟨i₀, hi₀, hα⟩ := exists_long_index_of_finrank_pos α M hH hM1 (by omega)
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  -- the modulus of estimate (22.11)
  obtain ⟨m, hm1, hmR, hall⟩ := exists_modulus_card_sourcesProj_zero_le α M Lg hd hr hR hH1 hH2
    hshort hlong hdim h12 hu₁ hu₂ hx₁ hy₁ hx₂ hy₂ h₁ h₂
  rw [← hc] at hall
  -- one rotation
  have hterm : ∀ u ∈ 𝒰, (#(sourcesProj α M H Lg c s t u 0) : ℝ) ≤
      A * Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
        (((primePart (fun p => X < (p : ℝ) ∧ ¬p ∣ m) (intDen u) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          normWeight θ (denIdeal E u)) := by
    intro u hu
    obtain ⟨hrot, hF, hh, -⟩ := h𝒰 u hu
    have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hrot
    obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = primePart (fun p => X < (p : ℝ) ∧ ¬p ∣ m) (intDen u) :=
      ⟨_, rfl⟩
    rw [← hQdef]
    have hQ0 : Q ≠ 0 := by
      rw [hQdef]
      exact primePart_ne_zero _ _
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = #(sourcesProj α M H Lg c s t u 0) := ⟨_, rfl⟩
    rw [← hx]
    have hx0 : 0 ≤ x := by
      rw [hx]
      exact Nat.cast_nonneg _
    -- estimate (22.11)
    have h11 : x * (Q : ℝ) ^ 2 ≤ A := by
      have h := hall u Q hh (fun p hp hpd => by
        rw [hQdef] at hpd ⊢
        obtain ⟨hP, hfac⟩ := factorization_primePart_of_dvd _ hp hpd
        exact ⟨hP.2, hfac⟩)
      have h' : ((#(sourcesProj α M H Lg c s t u 0) * Q ^ 2 : ℕ) : ℝ) ≤
          ((8 ^ Fintype.card ι * ∏ i, (2 * M i + 1) : ℕ) : ℝ) := by exact_mod_cast h
      rw [hx, hA]
      push_cast at h'
      exact h'
    -- estimate (22.9) at `z = 0`
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (18 * Fintype.card ι -
        rotHeight K (algebraMap E K u) / (14 * finrank ℚ K)) := ⟨_, rfl⟩
    have h9 : x ≤ A * ε := by
      have h := card_sourcesProj_mul_le_of_two_witnesses α M hR' hH1 hi₀ hα (hlong i₀ hi₀) h12
        hu0 hu₁ hu₂ hh hx₁ hy₁ hx₂ hy₂ h₁ h₂ 0
      rw [← hc, ← hx, ← hε] at h
      have hT1 : (1 : ℝ) ≤ #((intBox M).image (projInt α (fun i => (M i : ℝ)) H Lg)) := by
        exact_mod_cast card_image_intBox_pos _ M
      have hB : (#((intBox M).image (evInt α)) : ℝ) ≤ A := by
        have h1 : #((intBox M).image (evInt α)) ≤ ∏ i, (2 * M i + 1) := by
          rw [← card_intBox]
          exact Finset.card_image_le
        have h2 : (#((intBox M).image (evInt α)) : ℝ) ≤ ∏ i, (2 * (M i : ℝ) + 1) := by
          have h3 : (#((intBox M).image (evInt α)) : ℝ) ≤ ((∏ i, (2 * M i + 1) : ℕ) : ℝ) := by
            exact_mod_cast h1
          push_cast at h3
          exact h3
        have h4 : (0 : ℝ) ≤ ∏ i, (2 * (M i : ℝ) + 1) :=
          Finset.prod_nonneg fun i _ => by positivity
        have h5 : (1 : ℝ) ≤ 8 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
        rw [hA]
        nlinarith
      have hε0 : 0 ≤ ε := by
        rw [hε]
        exact (Real.exp_pos _).le
      calc x = 1 * x := (one_mul x).symm
        _ ≤ #((intBox M).image (projInt α (fun i => (M i : ℝ)) H Lg)) * x :=
            mul_le_mul_of_nonneg_right hT1 hx0
        _ ≤ #((intBox M).image (evInt α)) * ε := h
        _ ≤ A * ε := mul_le_mul_of_nonneg_right hB hε0
    have hε0 : 0 ≤ ε := by
      rw [hε]
      exact (Real.exp_pos _).le
    have hcomb := le_mul_rpow_mul_rpow hx0 hQpos hε0 h11 h9
    -- the saving in the height
    have hεpow : ε ^ (1 / 4 : ℝ) ≤ Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
        normWeight θ (denIdeal E u) := by
      have hw := exp_neg_height_div_le (K := K) (c := 56 * (finrank ℚ K : ℝ)) (by positivity) hF
      have e1 : ε ^ (1 / 4 : ℝ) = Real.exp (9 / 2 * Fintype.card ι) *
          Real.exp (-(rotHeight K (algebraMap E K u) / (56 * (finrank ℚ K : ℝ)))) := by
        rw [hε, ← Real.exp_mul, ← Real.exp_add]
        congr 1
        field_simp
        ring
      have e2 : 1 / (2 * (56 * (finrank ℚ K : ℝ))) = θ := by
        rw [hθ]
        congr 1
        ring
      have e3 : F₀ / (2 * (56 * (finrank ℚ K : ℝ))) = F₀ / (112 * finrank ℚ K) := by
        congr 1
        ring
      rw [e2, e3] at hw
      rw [e1, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
    calc x ≤ A * ((Q : ℝ) ^ (-(3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ)) := hcomb
      _ ≤ A * ((Q : ℝ) ^ (-(3 / 2 : ℝ)) *
            (Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
              normWeight θ (denIdeal E u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hεpow (Real.rpow_nonneg hQpos.le _)) hA0
      _ = A * Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
            ((Q : ℝ) ^ (-(3 / 2 : ℝ)) * normWeight θ (denIdeal E u)) := by ring
  -- the sum over the rotations
  have hsum := sum_rotations_roughPart_weight_le (K := K) τ hR' hθ.ge (Nat.one_le_iff_ne_zero.1 hm1)
    hmR T 𝒰 (fun u hu => ⟨(h𝒰 u hu).1, (h𝒰 u hu).2.2.1, (h𝒰 u hu).2.2.2⟩)
  rw [← hX] at hsum
  have hAE : 0 ≤ A * Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) :=
    mul_nonneg hA0 (Real.exp_pos _).le
  calc ∑ u ∈ 𝒰, (#(sourcesProj α M H Lg c s t u 0) : ℝ)
      ≤ ∑ u ∈ 𝒰, A * Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
          (((primePart (fun p => X < (p : ℝ) ∧ ¬p ∣ m) (intDen u) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
            normWeight θ (denIdeal E u)) := Finset.sum_le_sum hterm
    _ = A * Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
          ∑ u ∈ 𝒰, ((primePart (fun p => X < (p : ℝ) ∧ ¬p ∣ m) (intDen u) : ℕ) : ℝ) ^
            (-(3 / 2 : ℝ)) * normWeight θ (denIdeal E u) := by rw [Finset.mul_sum]
    _ ≤ A * Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
          ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
            (4 * (Real.exp 1 * #T))) := mul_le_mul_of_nonneg_left hsum hAE

open Classical in
/-- **Section 22.5 of the manuscript: "the number of distinct pairs `u`, `v` in (22.6) for
which `dim_E W₀ ≥ 2`" and `z = 0`**, for one two-witness offset pair: any finite set of pairs
`(u, v)` of a rotation `u ∈ 𝒰` and a source displacement `v` of a solution of (22.6) with
zero projection has at most
`8^r ∏_i (2M_i + 1) · exp(9r/2 − F₀/(112d)) · (2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · 4 e · #T`
elements. -/
theorem card_pairs_zero_le (α : (ι → E) →ₗ[E] K) (M : ι → ℕ) {R H F₀ : ℝ}
    {d : ℕ} (Lg : Set ι) (hd : finrank ℚ E ≤ d) (hr : 2 * ((Fintype.card ι : ℝ) * d) ≤ R)
    (hR : 8 * (d : ℝ) ≤ R) (hH1 : Real.exp (R ^ 5) ≤ H) (hH2 : H ≤ Real.exp (2 * R ^ 5))
    (hshort : ∀ i, i ∉ Lg → (M i : ℝ) ≤ Real.exp (R ^ 8))
    (hlong : ∀ i, i ∈ Lg → Real.exp (R ^ 8) ≤ M i)
    (hdim : 2 ≤ finrank E (longSpan α (fun i => (M i : ℝ)) H Lg)) {u₁ u₂ : E}
    (h12 : u₁ ≠ u₂) (hu₁ : rotHeight K (algebraMap E K u₁) ≤ R ^ 2)
    (hu₂ : rotHeight K (algebraMap E K u₂) ≤ R ^ 2) {s t : K} {x₁ y₁ x₂ y₂ : ι → ℤ}
    (hx₁ : ∀ i, |x₁ i| ≤ 4 * M i) (hy₁ : ∀ i, |y₁ i| ≤ 4 * M i)
    (hx₂ : ∀ i, |x₂ i| ≤ 4 * M i) (hy₂ : ∀ i, |y₂ i| ≤ 4 * M i)
    (h₁ : t + α (intVec E y₁) = u₁ • (s + α (intVec E x₁)))
    (h₂ : t + α (intVec E y₂) = u₂ • (s + α (intVec E x₂)))
    (τ : E ≃+* E) (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ F₀ ≤ rotHeight K (algebraMap E K u) ∧
      rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w)
    (Prs : Finset (E × K))
    (hPrs : ∀ p ∈ Prs, p.1 ∈ 𝒰 ∧ p.2 ∈ sourcesProj α M H Lg
      (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t p.1 0) :
    (#Prs : ℝ) ≤
      8 ^ Fintype.card ι * (∏ i, (2 * (M i : ℝ) + 1)) *
        Real.exp (9 / 2 * Fintype.card ι - F₀ / (112 * finrank ℚ K)) *
        ((2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
          (4 * (Real.exp 1 * #T))) := by
  have hmain := sum_card_sourcesProj_zero_le α M (F₀ := F₀) Lg hd hr hR hH1 hH2 hshort hlong
    hdim h12 hu₁ hu₂ hx₁ hy₁ hx₂ hy₂ h₁ h₂ τ T 𝒰 h𝒰
  refine le_trans ?_ hmain
  have hcard := card_pairs_le_sum 𝒰 ({0} : Finset (((ι → E) ⧸ relSpan α (fun i => (M i : ℝ)) H) ⧸
      longSpan α (fun i => (M i : ℝ)) H Lg))
    (fun u z => sourcesProj α M H Lg
      (liftC u₁ u₂ (intVec E x₁) (intVec E y₁) (intVec E x₂) (intVec E y₂)) s t u z) Prs (by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hPrs p hp
      exact ⟨hp1, 0, Finset.mem_singleton_self 0, hp2⟩)
  simp only [Finset.sum_singleton] at hcard
  exact_mod_cast hcard

end Count

end ArithmeticRigidity.AssertionB
