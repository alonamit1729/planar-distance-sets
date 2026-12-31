/-
The sum over the denominators: Section 22.5 of Price's manuscript (Hexagon 2612.03581v1),
the passage with the product (22.10).

"At `p ≤ R^J` the ideal orders in `E` are determined by those in `K`, so have a joint list
of size `≤ e^{R^{0.1}}`. At the other prescribed primes, summing the weights
`(N_E den_E u)^{−c₁/(8d)}` once per denominator choice off the small primes costs at most

  `∏_{p prescribed, p > R^J} (1 − p^{−c₁/(8d)})^{−d} = 1 + o(1)`,     (22.10)

by the choice of `J`."

Here `E ⊆ K` are number fields, `d = [K : ℚ]`, the elements `u` are in `E`, and their
denominator ideals `denIdeal E u` are ideals of the integers of `E`. The prescribed primes
come from the integer `ζ` of `ClearedProjection.lean`: every denominator ideal that occurs
contains `ζ`. The list is the one of (22.3): a finite set `T ⊆ K` such that every `u` has
the same order as some `w ∈ T` at every prime of `K` above a rational prime `p ≤ X`
(`SameOrdersUpTo`), where `X = R^J`, `J = (d + 2)^{10} ⌈log R⌉`.

What is proved.

* `exists_prime_dvd_of_natCast_mem`, `prime_eq_of_natCast_mem`: a prime ideal that contains
  a positive integer contains one of its prime factors, and a proper ideal contains at most
  one rational prime. `exists_smooth_mul_rough`: a positive integer is `a · b` with the
  prime factors of `a` at most `X` and those of `b` above `X`.
* `placeDen`, `smallDen`, `largeDen`: the integers `x` of `E` such that `x w` is integral at
  the primes of `K` above the rational primes `p ≤ X`, and at those above `p > X`. They are
  defined by the valuations of `K`, so no factorization is needed and the orders in `E`
  never appear: `denIdeal_eq_inf` says `den_E(u) = smallDen ⊓ largeDen`,
  `smallDen_eq_of_sameOrdersUpTo` says that the small part depends only on the entry of
  the list, and `natCast_mem_largeDen` puts the part of an integer denominator above `X`
  into the large part.
* `sum_divisors_le_prod`: in a Dedekind domain, for a multiplicative weight `w ≥ 0` with
  `w(𝔭) < 1` at the prime ideals `𝔭` that divide `𝔞`, the sum of `w` over any finite set of
  divisors of `𝔞` is at most `∏_{𝔭 ∣ 𝔞} (1 − w(𝔭))⁻¹`. This is the inequality behind
  (22.10).
* `two_pow_card_normalizedFactors_le`: an ideal of norm `N` has at most `log₂ N` prime
  ideal factors. `exists_rough_ideal`: there is one ideal `𝔞 ∋ ζ`, whose prime ideals all
  have norm above `X`, that is contained in the large part of every denominator ideal that
  contains `ζ`.
* `sum_normWeight_denIdeal_le`: the sum of `N(𝔟)^{−θ}` over the denominator ideals `𝔟` that
  occur is at most `#T · ∏_{𝔭 ∣ 𝔞} (1 − N(𝔭)^{−θ})⁻¹`: one factor for the list at the small
  primes, one for the divisors of `𝔞`.
* `prod_inv_one_sub_normWeight_le`: the product is at most `exp(2 Ω X^{−θ})`, where `Ω` is
  the number of prime ideal factors of `𝔞`.
* `sum_normWeight_denIdeal_le_exp_one`: **the sum over the denominators.** With `X = R^J`
  and any `θ ≥ 1/(112 d)`, which is `c₁/(8d)` for the constant `c₁ = 1/14` of
  `Overlap.lean`, and with `N(ζ) ≤ e^{[E:ℚ] R^{11}}` as in `ClearedProjection.lean`, the sum
  of `N(𝔟)^{−θ}` over the denominator ideals is at most `e · #T`. So the product (22.10) is
  at most `e`; the manuscript says `1 + o(1)`, and uses only that it is `O(1)`.
* `sum_rotations_normWeight_le`: **"Sum over `u` by (22.10)".** The sum of
  `N(den_E u)^{−θ}` over the listed rotations `u` of `E` of height at most `R²` whose
  denominator ideal contains `ζ` is at most `(2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · e · #T`: the
  count at a fixed ideal of `FixedIdeal.lean` times the sum over the denominators.

The manuscript counts "at most `R^{12}` rational primes", each with at most `d` prime
ideals above it. Here the prime ideals that divide `𝔞` are counted directly: there are at
most `log₂ N(ζ) ≤ 2 [E:ℚ] R^{11}` of them.
-/
import ArithmeticRigidity.AssertionB.FixedIdeal

open Finset

namespace ArithmeticRigidity.AssertionB

/-! ### Rational primes in ideals -/

section PrimeIdeal

variable {A : Type*} [CommRing A]

/-- A prime ideal that contains a positive integer contains one of its prime factors. -/
theorem exists_prime_dvd_of_natCast_mem {P : Ideal A} (hP : P.IsPrime) :
    ∀ n : ℕ, n ≠ 0 → (n : A) ∈ P → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : A) ∈ P := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one =>
      intro _ h
      rw [Nat.cast_one] at h
      exact absurd ((Ideal.eq_top_iff_one P).2 h) hP.ne_top
  | prime_mul p a hp ih =>
      intro h0 h
      rw [Nat.cast_mul] at h
      rcases hP.mem_or_mem h with h1 | h1
      · exact ⟨p, hp, dvd_mul_right p a, h1⟩
      · obtain ⟨p', hp', hdvd, hmem⟩ := ih (right_ne_zero_of_mul h0) h1
        exact ⟨p', hp', hdvd.mul_left p, hmem⟩

/-- A proper ideal contains at most one rational prime. -/
theorem prime_eq_of_natCast_mem {P : Ideal A} (hP : P ≠ ⊤) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpP : (p : A) ∈ P) (hqP : (q : A) ∈ P) : p = q := by
  by_contra hne
  have hco : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hco
  apply hP
  rw [Ideal.eq_top_iff_one]
  have h1 : (a : A) * (p : A) + (b : A) * (q : A) = 1 := by
    have h2 := congrArg (Int.cast : ℤ → A) hab
    push_cast at h2
    exact h2
  rw [← h1]
  exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hqP)

/-- Every positive integer is `a · b` with the prime factors of `a` at most `X` and the
prime factors of `b` above `X`. -/
theorem exists_smooth_mul_rough (X : ℝ) : ∀ n : ℕ, n ≠ 0 →
    ∃ a b : ℕ, n = a * b ∧ (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ X) ∧
      ∀ p : ℕ, p.Prime → p ∣ b → X < p := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one =>
      intro _
      exact ⟨1, 1, rfl, fun p hp hdvd => absurd (Nat.dvd_one.1 hdvd) hp.ne_one,
        fun p hp hdvd => absurd (Nat.dvd_one.1 hdvd) hp.ne_one⟩
  | prime_mul p a hp ih =>
      intro h0
      obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := ih (right_ne_zero_of_mul h0)
      by_cases hpX : (p : ℝ) ≤ X
      · refine ⟨p * a₁, b₁, (mul_assoc _ _ _).symm, ?_, hb₁⟩
        intro p' hp' hdvd
        rcases (Nat.Prime.dvd_mul hp').1 hdvd with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hp' hp).1 h]
          exact hpX
        · exact ha₁ p' hp' h
      · refine ⟨a₁, p * b₁, by ring, ha₁, ?_⟩
        intro p' hp' hdvd
        rcases (Nat.Prime.dvd_mul hp').1 hdvd with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hp' hp).1 h]
          exact not_le.1 hpX
        · exact hb₁ p' hp' h

end PrimeIdeal

/-! ### The denominator at a set of primes -/

section Places

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- An algebraic integer has valuation at most 1 at every prime. -/
theorem valuation_le_one_of_isIntegral (v : HeightOneSpectrum (𝓞 K)) {y : K}
    (hy : IsIntegral ℤ y) : v.valuation K y ≤ 1 :=
  v.valuation_le_one (⟨y, hy⟩ : 𝓞 K)

/-- An element of `K` with valuation at most 1 at every prime is an algebraic integer. -/
theorem isIntegral_of_forall_valuation_le_one {y : K}
    (h : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K y ≤ 1) : IsIntegral ℤ y := by
  obtain ⟨r, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K y h
  exact RingOfIntegers.isIntegral_coe r

/-- The prime `v` of `K` lies above a rational prime `p ≤ X`. -/
def SmallPlace (X : ℝ) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ (p : ℝ) ≤ X

/-- The prime `v` of `K` lies above a rational prime `p > X`. -/
def LargePlace (X : ℝ) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ X < p

/-- Every prime of `K` lies above a rational prime, which is at most `X` or above `X`. -/
theorem smallPlace_or_largePlace (X : ℝ) (v : HeightOneSpectrum (𝓞 K)) :
    SmallPlace X v ∨ LargePlace X v := by
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨p, hp, -, hpv⟩ := exists_prime_dvd_of_natCast_mem v.isPrime _ h0 hmem
  rcases le_or_gt (p : ℝ) X with h | h
  · exact Or.inl ⟨p, hp, hpv, h⟩
  · exact Or.inr ⟨p, hp, hpv, h⟩

variable (K) in
/-- `u` and `w` have the same order at every prime of `K` above a rational prime `p ≤ X`:
the relation that the list of (22.3) records. -/
def SameOrdersUpTo (X : ℝ) (u w : K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), ∀ p : ℕ, p.Prime → (p : 𝓞 K) ∈ v.asIdeal → (p : ℝ) ≤ X →
    v.valuation K u = v.valuation K w

variable (E K : Type*) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- The integers `x` of `E` such that `x w` has valuation at most 1 at every prime `v` of
`K` with the property `Pl`. -/
def placeDen (Pl : HeightOneSpectrum (𝓞 K) → Prop) (w : K) : Ideal (𝓞 E) where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 K), Pl v →
    v.valuation K (algebraMap E K (x : E) * w) ≤ 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro v hv
    have h : algebraMap E K ((a + b : 𝓞 E) : E) * w =
        algebraMap E K (a : E) * w + algebraMap E K (b : E) * w := by
      simp only [map_add, add_mul]
    rw [h]
    exact Valuation.map_add_le _ (ha v hv) (hb v hv)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro v _
    have h : algebraMap E K ((0 : 𝓞 E) : E) * w = 0 := by
      simp only [map_zero, zero_mul]
    rw [h, map_zero]
    exact zero_le_one
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro v hv
    have h : algebraMap E K ((c • x : 𝓞 E) : E) * w =
        algebraMap E K (c : E) * (algebraMap E K (x : E) * w) := by
      simp only [smul_eq_mul, map_mul, mul_assoc]
    rw [h, map_mul]
    exact mul_le_one (valuation_le_one_of_isIntegral v
      (map_isIntegral_int (algebraMap E K) (RingOfIntegers.isIntegral_coe c))) (hx v hv)

variable {E K}

theorem mem_placeDen {Pl : HeightOneSpectrum (𝓞 K) → Prop} {w : K} {x : 𝓞 E} :
    x ∈ placeDen E K Pl w ↔ ∀ v : HeightOneSpectrum (𝓞 K), Pl v →
      v.valuation K (algebraMap E K (x : E) * w) ≤ 1 :=
  Iff.rfl

/-- The denominator ideal of `u ∈ E` is contained in each of its parts. -/
theorem denIdeal_le_placeDen (Pl : HeightOneSpectrum (𝓞 K) → Prop) (u : E) :
    denIdeal E u ≤ placeDen E K Pl (algebraMap E K u) := by
  intro x hx v _
  rw [← map_mul]
  exact valuation_le_one_of_isIntegral v
    (map_isIntegral_int (algebraMap E K) (mem_denIdeal.1 hx))

variable (E K) in
/-- The part of the denominator of `w` at the primes above the rational primes `p ≤ X`. -/
def smallDen (X : ℝ) (w : K) : Ideal (𝓞 E) := placeDen E K (SmallPlace X) w

variable (E K) in
/-- The part of the denominator of `w` at the primes above the rational primes `p > X`. -/
def largeDen (X : ℝ) (w : K) : Ideal (𝓞 E) := placeDen E K (LargePlace X) w

/-- The denominator ideal of `u ∈ E` is the intersection of its parts at the primes up to
`X` and above `X`. -/
theorem denIdeal_eq_inf (X : ℝ) (u : E) :
    denIdeal E u = smallDen E K X (algebraMap E K u) ⊓ largeDen E K X (algebraMap E K u) := by
  apply le_antisymm
  · exact le_inf (denIdeal_le_placeDen _ u) (denIdeal_le_placeDen _ u)
  · rintro x ⟨hs, hl⟩
    rw [mem_denIdeal]
    have hall : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (algebraMap E K ((x : E) * u)) ≤ 1 := by
      intro v
      rw [map_mul]
      rcases smallPlace_or_largePlace X v with h | h
      · exact hs v h
      · exact hl v h
    exact isIntegral_algebraMap_iff.1 (isIntegral_of_forall_valuation_le_one hall)

/-- The part at the primes up to `X` depends only on the orders at these primes: it is the
same for all `u` with the same entry `w` of the list. -/
theorem smallDen_eq_of_sameOrdersUpTo {X : ℝ} {u w : K} (h : SameOrdersUpTo K X u w) :
    smallDen E K X u = smallDen E K X w := by
  ext x
  refine forall₂_congr fun v hv => ?_
  obtain ⟨p, hp, hpv, hpX⟩ := hv
  rw [map_mul, map_mul, h v p hp hpv hpX]

/-- If the integer `a · b` clears the denominator of `u` and the prime factors of `a` are
at most `X`, then `b` belongs to the part of the denominator above `X`. -/
theorem natCast_mem_largeDen {X : ℝ} {u : E} {a b : ℕ} (ha0 : a ≠ 0)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ X)
    (hab : (a : 𝓞 E) * (b : 𝓞 E) ∈ denIdeal E u) :
    (b : 𝓞 E) ∈ largeDen E K X (algebraMap E K u) := by
  intro v hv
  have hint := denIdeal_le_placeDen (K := K) (LargePlace X) u hab v hv
  obtain ⟨p, hp, hpv, hpX⟩ := hv
  have hva : v.valuation K (a : K) = 1 := by
    have h1 : (a : K) = algebraMap (𝓞 K) K (a : 𝓞 K) := by rw [map_natCast]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hmem
    obtain ⟨q, hq, hqa, hqv⟩ := exists_prime_dvd_of_natCast_mem v.isPrime a ha0 hmem
    have hpq := prime_eq_of_natCast_mem v.isPrime.ne_top hp hq hpv hqv
    have hqX := ha q hq hqa
    rw [← hpq] at hqX
    linarith
  have hsplit : algebraMap E K (((a : 𝓞 E) * (b : 𝓞 E) : 𝓞 E) : E) * algebraMap E K u =
      (a : K) * (algebraMap E K ((b : 𝓞 E) : E) * algebraMap E K u) := by
    simp only [map_mul, map_natCast, mul_assoc]
  rw [hsplit, map_mul, hva, one_mul] at hint
  exact hint

end Places

/-! ### The sum over the divisors of an ideal -/

section DivisorSum

open UniqueFactorizationMonoid

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- **The inequality behind (22.10).** In a Dedekind domain let `w ≥ 0` be multiplicative
on ideals with `w(𝔭) < 1` for the prime ideals `𝔭` that divide `𝔞 ≠ 0`. Then the sum of `w`
over any finite set of divisors of `𝔞` is at most `∏_{𝔭 ∣ 𝔞} (1 − w(𝔭))⁻¹`. -/
theorem sum_divisors_le_prod (w : Ideal A →* ℝ) (h0 : ∀ I, 0 ≤ w I) {𝔞 : Ideal A}
    (h𝔞 : 𝔞 ≠ ⊥) (hlt : ∀ 𝔭 ∈ normalizedFactors 𝔞, w 𝔭 < 1) (S : Finset (Ideal A))
    (hS : ∀ 𝔠 ∈ S, 𝔠 ∣ 𝔞) :
    ∑ 𝔠 ∈ S, w 𝔠 ≤ ∏ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, (1 - w 𝔭)⁻¹ := by
  classical
  set P := (normalizedFactors 𝔞).toFinset with hP
  have hne : ∀ 𝔠 ∈ S, 𝔠 ≠ ⊥ := by
    intro 𝔠 h𝔠 hbot
    have h := hS 𝔠 h𝔠
    rw [hbot, ← Ideal.zero_eq_bot, zero_dvd_iff] at h
    exact h𝔞 h
  have hle : ∀ 𝔠 ∈ S, normalizedFactors 𝔠 ≤ normalizedFactors 𝔞 := fun 𝔠 h𝔠 =>
    (dvd_iff_normalizedFactors_le_normalizedFactors (hne 𝔠 h𝔠) h𝔞).1 (hS 𝔠 h𝔠)
  -- every divisor is the product of the prime ideals of `𝔞` to its exponents
  have hprod : ∀ 𝔠 ∈ S, 𝔠 = ∏ 𝔭 ∈ P, 𝔭 ^ (normalizedFactors 𝔠).count 𝔭 := by
    intro 𝔠 h𝔠
    have h := Finset.prod_multiset_count_of_subset (normalizedFactors 𝔠) P
      (fun 𝔭 h𝔭 => Multiset.mem_toFinset.2
        (Multiset.mem_of_le (hle 𝔠 h𝔠) (Multiset.mem_toFinset.1 h𝔭)))
    rw [Ideal.prod_normalizedFactors_eq_self (hne 𝔠 h𝔠)] at h
    exact h
  let g : Ideal A → (↥P → ℕ) := fun 𝔠 𝔭 => (normalizedFactors 𝔠).count (𝔭 : Ideal A)
  let Tt : Finset (↥P → ℕ) :=
    Fintype.piFinset fun 𝔭 : ↥P => Finset.range ((normalizedFactors 𝔞).count (𝔭 : Ideal A) + 1)
  have hgmem : ∀ 𝔠 ∈ S, g 𝔠 ∈ Tt := by
    intro 𝔠 h𝔠
    rw [Fintype.mem_piFinset]
    intro 𝔭
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Multiset.count_le_of_le _ (hle 𝔠 h𝔠)
  have hginj : Set.InjOn g S := by
    intro 𝔠 h𝔠 𝔠' h𝔠' hgg
    rw [hprod 𝔠 h𝔠, hprod 𝔠' h𝔠']
    refine Finset.prod_congr rfl fun 𝔭 h𝔭 => ?_
    have h : (normalizedFactors 𝔠).count 𝔭 = (normalizedFactors 𝔠').count 𝔭 :=
      congrFun hgg ⟨𝔭, h𝔭⟩
    rw [h]
  have hw : ∀ 𝔠 ∈ S, w 𝔠 = ∏ 𝔭 : ↥P, w (𝔭 : Ideal A) ^ g 𝔠 𝔭 := by
    intro 𝔠 h𝔠
    conv_lhs => rw [hprod 𝔠 h𝔠]
    rw [map_prod, Finset.prod_coe_sort P fun 𝔭 => w 𝔭 ^ (normalizedFactors 𝔠).count 𝔭]
    refine Finset.prod_congr rfl fun 𝔭 _ => ?_
    rw [map_pow]
  have hgeom : ∀ 𝔭 : ↥P, ∑ j ∈ Finset.range ((normalizedFactors 𝔞).count (𝔭 : Ideal A) + 1),
      w (𝔭 : Ideal A) ^ j ≤ (1 - w (𝔭 : Ideal A))⁻¹ := by
    intro 𝔭
    have hlt1 : w (𝔭 : Ideal A) < 1 := hlt _ (Multiset.mem_toFinset.1 𝔭.2)
    have hpos : 0 < 1 - w (𝔭 : Ideal A) := by linarith
    rw [← one_div, le_div_iff₀ hpos, geom_sum_mul_neg]
    have hpow : 0 ≤ w (𝔭 : Ideal A) ^ ((normalizedFactors 𝔞).count (𝔭 : Ideal A) + 1) :=
      pow_nonneg (h0 _) _
    linarith
  calc ∑ 𝔠 ∈ S, w 𝔠 = ∑ 𝔠 ∈ S, ∏ 𝔭 : ↥P, w (𝔭 : Ideal A) ^ g 𝔠 𝔭 := Finset.sum_congr rfl hw
    _ = ∑ x ∈ S.image g, ∏ 𝔭 : ↥P, w (𝔭 : Ideal A) ^ x 𝔭 :=
        (Finset.sum_image (f := fun x : ↥P → ℕ => ∏ 𝔭 : ↥P, w (𝔭 : Ideal A) ^ x 𝔭) hginj).symm
    _ ≤ ∑ x ∈ Tt, ∏ 𝔭 : ↥P, w (𝔭 : Ideal A) ^ x 𝔭 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.prod_nonneg fun 𝔭 _ => pow_nonneg (h0 _) _
        intro x hx
        obtain ⟨𝔠, h𝔠, rfl⟩ := Finset.mem_image.1 hx
        exact hgmem 𝔠 h𝔠
    _ = ∏ 𝔭 : ↥P, ∑ j ∈ Finset.range ((normalizedFactors 𝔞).count (𝔭 : Ideal A) + 1),
          w (𝔭 : Ideal A) ^ j :=
        (Finset.prod_univ_sum (fun 𝔭 : ↥P =>
          Finset.range ((normalizedFactors 𝔞).count (𝔭 : Ideal A) + 1))
          (fun (𝔭 : ↥P) (j : ℕ) => w (𝔭 : Ideal A) ^ j)).symm
    _ ≤ ∏ 𝔭 : ↥P, (1 - w (𝔭 : Ideal A))⁻¹ :=
        Finset.prod_le_prod₀ (fun 𝔭 _ => Finset.sum_nonneg fun j _ => pow_nonneg (h0 _) _)
          fun 𝔭 _ => hgeom 𝔭
    _ = ∏ 𝔭 ∈ P, (1 - w 𝔭)⁻¹ := Finset.prod_coe_sort P fun 𝔭 => (1 - w 𝔭)⁻¹

end DivisorSum

/-! ### The denominators that contain a given integer -/

section Rough

open NumberField IsDedekindDomain UniqueFactorizationMonoid Module

variable {E K : Type*} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]

/-- An ideal of norm `N` has at most `log₂ N` prime ideal factors, counted with
multiplicity. -/
theorem two_pow_card_normalizedFactors_le {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    2 ^ Multiset.card (normalizedFactors I) ≤ Ideal.absNorm I := by
  have h2 : Ideal.absNorm I = ((normalizedFactors I).map Ideal.absNorm).prod := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI]
    exact map_multiset_prod Ideal.absNorm _
  rw [h2]
  have h3 : ∀ n ∈ (normalizedFactors I).map Ideal.absNorm, 2 ≤ n := by
    intro n hn
    obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.1 hn
    have hprime := prime_of_normalized_factor 𝔭 h𝔭
    have h0 : Ideal.absNorm 𝔭 ≠ 0 := fun h => hprime.ne_zero (Ideal.absNorm_eq_zero_iff.1 h)
    have h1 : Ideal.absNorm 𝔭 ≠ 1 := fun h =>
      (Ideal.isPrime_of_prime hprime).ne_top (Ideal.absNorm_eq_one_iff.1 h)
    omega
  have h4 := Multiset.pow_card_le_prod h3
  rwa [Multiset.card_map] at h4

/-- A nonzero prime ideal that contains a rational prime `p > X` has norm above `X`. -/
theorem lt_absNorm_of_natCast_mem {X : ℝ} {𝔭 : Ideal (𝓞 E)} (h𝔭 : 𝔭.IsPrime) (hbot : 𝔭 ≠ ⊥)
    {p : ℕ} (hp : p.Prime) (hpX : X < p) (hmem : (p : 𝓞 E) ∈ 𝔭) : X < Ideal.absNorm 𝔭 := by
  have h0 : Ideal.absNorm 𝔭 ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨q, hq, hqN, hq𝔭⟩ := exists_prime_dvd_of_natCast_mem h𝔭 _ h0 (Ideal.absNorm_mem 𝔭)
  have hpq := prime_eq_of_natCast_mem h𝔭.ne_top hp hq hmem hq𝔭
  rw [← hpq] at hqN
  have hle : p ≤ Ideal.absNorm 𝔭 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hqN
  have hle' : (p : ℝ) ≤ Ideal.absNorm 𝔭 := by exact_mod_cast hle
  linarith

variable (K) in
/-- **The prescribed primes above `X`.** For a nonzero integer `ζ` of `E` there is one ideal
`𝔞 ∋ ζ`, all of whose prime ideals have norm above `X`, that is contained in the part above
`X` of the denominator ideal of every `u` whose denominator ideal contains `ζ`. It is
generated by `ζ` and by the part of the norm of `ζ` that has its prime factors above `X`. -/
theorem exists_rough_ideal (X : ℝ) {ζ : 𝓞 E} (hζ : ζ ≠ 0) :
    ∃ 𝔞 : Ideal (𝓞 E), ζ ∈ 𝔞 ∧
      (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime → 𝔞 ≤ 𝔭 → X < Ideal.absNorm 𝔭) ∧
      ∀ u : E, ζ ∈ denIdeal E u → 𝔞 ≤ largeDen E K X (algebraMap E K u) := by
  have hD0 : Ideal.absNorm (Ideal.span {ζ}) ≠ 0 := fun h =>
    hζ (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 h))
  obtain ⟨a, b, hab, ha, hb⟩ := exists_smooth_mul_rough X _ hD0
  have ha0 : a ≠ 0 := fun h => hD0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hD0 (by rw [hab, h, mul_zero])
  have hDmem : (a : 𝓞 E) * (b : 𝓞 E) ∈ Ideal.span {ζ} := by
    have h := Ideal.absNorm_mem (Ideal.span {ζ})
    rw [hab, Nat.cast_mul] at h
    exact h
  refine ⟨Ideal.span {ζ} ⊔ Ideal.span {(b : 𝓞 E)}, ?_, ?_, ?_⟩
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self ζ)
  · intro 𝔭 h𝔭 hle
    have hζ𝔭 : ζ ∈ 𝔭 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self ζ))
    have hb𝔭 : (b : 𝓞 E) ∈ 𝔭 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hbot : 𝔭 ≠ ⊥ := by
      intro h
      rw [h] at hζ𝔭
      exact hζ ((Submodule.mem_bot _).1 hζ𝔭)
    obtain ⟨p, hp, hpb, hp𝔭⟩ := exists_prime_dvd_of_natCast_mem h𝔭 b hb0 hb𝔭
    exact lt_absNorm_of_natCast_mem h𝔭 hbot hp (hb p hp hpb) hp𝔭
  · intro u hu
    have hspan : Ideal.span {ζ} ≤ denIdeal E u := (Ideal.span_singleton_le_iff_mem _).2 hu
    refine sup_le (hspan.trans (denIdeal_le_placeDen _ u)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact natCast_mem_largeDen ha0 ha (hspan hDmem)

/-- The weight `N(I)^{−θ}` of an ideal, a multiplicative function. -/
noncomputable def normWeight (θ : ℝ) : Ideal (𝓞 E) →* ℝ where
  toFun I := (Ideal.absNorm I : ℝ) ^ (-θ)
  map_one' := by simp
  map_mul' I J := by
    rw [map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem normWeight_apply (θ : ℝ) (I : Ideal (𝓞 E)) :
    normWeight θ I = (Ideal.absNorm I : ℝ) ^ (-θ) :=
  rfl

theorem normWeight_nonneg (θ : ℝ) (I : Ideal (𝓞 E)) : 0 ≤ normWeight θ I :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- **The two factors of the sum over the denominators.** Let `𝔞 ≠ 0` be an ideal with
`N(𝔭)^{−θ} < 1` at its prime ideals, and let `𝔅` be a finite set of denominator ideals
`den_E(u)` such that the part of `den_E(u)` above `X` contains `𝔞`, and `u` has the orders
of some `w ∈ T` at the primes up to `X`. Then

  `∑_{𝔟 ∈ 𝔅} N(𝔟)^{−θ} ≤ #T · ∏_{𝔭 ∣ 𝔞} (1 − N(𝔭)^{−θ})⁻¹`.

The denominator is determined by its part at the primes up to `X`, which is determined by
`w`, and by its part above `X`, which divides `𝔞` and has norm at most `N(𝔟)`. -/
theorem sum_normWeight_denIdeal_le {X θ : ℝ} (hθ : 0 ≤ θ) {𝔞 : Ideal (𝓞 E)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlt : ∀ 𝔭 ∈ normalizedFactors 𝔞, normWeight θ 𝔭 < 1) (T : Finset K)
    (𝔅 : Finset (Ideal (𝓞 E)))
    (h𝔅 : ∀ 𝔟 ∈ 𝔅, ∃ u : E, denIdeal E u = 𝔟 ∧ 𝔞 ≤ largeDen E K X (algebraMap E K u) ∧
      ∃ w ∈ T, SameOrdersUpTo K X (algebraMap E K u) w) :
    ∑ 𝔟 ∈ 𝔅, normWeight θ 𝔟 ≤
      #T * ∏ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, (1 - normWeight θ 𝔭)⁻¹ := by
  classical
  choose! uf hden hlarge wf hwT hsame using h𝔅
  let lf : Ideal (𝓞 E) → Ideal (𝓞 E) := fun 𝔟 => largeDen E K X (algebraMap E K (uf 𝔟))
  let φ : Ideal (𝓞 E) → K × Ideal (𝓞 E) := fun 𝔟 => (wf 𝔟, lf 𝔟)
  have hdecomp : ∀ 𝔟 ∈ 𝔅, smallDen E K X (wf 𝔟) ⊓ lf 𝔟 = 𝔟 := by
    intro 𝔟 h𝔟
    rw [← smallDen_eq_of_sameOrdersUpTo (hsame 𝔟 h𝔟)]
    exact (denIdeal_eq_inf X (uf 𝔟)).symm.trans (hden 𝔟 h𝔟)
  have hinj : Set.InjOn φ 𝔅 := by
    intro 𝔟 h𝔟 𝔟' h𝔟' heq
    have h1 : wf 𝔟 = wf 𝔟' := congrArg Prod.fst heq
    have h2 : lf 𝔟 = lf 𝔟' := congrArg Prod.snd heq
    calc 𝔟 = smallDen E K X (wf 𝔟) ⊓ lf 𝔟 := (hdecomp 𝔟 h𝔟).symm
      _ = smallDen E K X (wf 𝔟') ⊓ lf 𝔟' := by rw [h1, h2]
      _ = 𝔟' := hdecomp 𝔟' h𝔟'
  set L : Finset (Ideal (𝓞 E)) := 𝔅.image lf with hL
  have hLdvd : ∀ 𝔠 ∈ L, 𝔠 ∣ 𝔞 := by
    intro 𝔠 h𝔠
    obtain ⟨𝔟, h𝔟, rfl⟩ := Finset.mem_image.1 h𝔠
    exact Ideal.dvd_iff_le.2 (hlarge 𝔟 h𝔟)
  have hwle : ∀ 𝔟 ∈ 𝔅, normWeight θ 𝔟 ≤ normWeight θ (lf 𝔟) := by
    intro 𝔟 h𝔟
    have hle : 𝔟 ≤ lf 𝔟 := (hdecomp 𝔟 h𝔟).symm.le.trans inf_le_right
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    have h𝔟0 : Ideal.absNorm 𝔟 ≠ 0 := by
      intro h
      have hbot := Ideal.absNorm_eq_zero_iff.1 h
      exact denIdeal_ne_bot (uf 𝔟) ((hden 𝔟 h𝔟).trans hbot)
    have hpos : 0 < Ideal.absNorm (lf 𝔟) :=
      Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero h𝔟0)
    have hle' : Ideal.absNorm (lf 𝔟) ≤ Ideal.absNorm 𝔟 :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h𝔟0) hdvd
    rw [normWeight_apply, normWeight_apply]
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos) (by exact_mod_cast hle')
      (by linarith)
  have hsub : 𝔅.image φ ⊆ T ×ˢ L := by
    intro y hy
    obtain ⟨𝔟, h𝔟, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_product.2 ⟨hwT 𝔟 h𝔟, Finset.mem_image_of_mem lf h𝔟⟩
  calc ∑ 𝔟 ∈ 𝔅, normWeight θ 𝔟 ≤ ∑ 𝔟 ∈ 𝔅, normWeight θ (lf 𝔟) := Finset.sum_le_sum hwle
    _ = ∑ y ∈ 𝔅.image φ, normWeight θ y.2 :=
        (Finset.sum_image (f := fun y : K × Ideal (𝓞 E) => normWeight θ y.2) hinj).symm
    _ ≤ ∑ y ∈ T ×ˢ L, normWeight θ y.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => normWeight_nonneg θ y.2
    _ = ∑ _w ∈ T, ∑ 𝔠 ∈ L, normWeight θ 𝔠 :=
        Finset.sum_product T L fun y : K × Ideal (𝓞 E) => normWeight θ y.2
    _ = #T * ∑ 𝔠 ∈ L, normWeight θ 𝔠 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ #T * ∏ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, (1 - normWeight θ 𝔭)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (sum_divisors_le_prod (normWeight θ) (normWeight_nonneg θ) h𝔞 hlt L hLdvd)
          (Nat.cast_nonneg _)

/-- The product over the prime ideals of an ideal `𝔞` whose prime ideals have norm above
`X`: it is at most `exp(2 Ω X^{−θ})`, where `Ω` is the number of prime ideal factors of
`𝔞`. -/
theorem prod_inv_one_sub_normWeight_le {X θ : ℝ} (hX : 0 < X) (hθ : 0 ≤ θ) (hXθ : 2 ≤ X ^ θ)
    {𝔞 : Ideal (𝓞 E)} (hrough : ∀ 𝔭 ∈ normalizedFactors 𝔞, X < Ideal.absNorm 𝔭) :
    ∏ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, (1 - normWeight θ 𝔭)⁻¹ ≤
      Real.exp (2 * Multiset.card (normalizedFactors 𝔞) * X ^ (-θ)) := by
  classical
  set x := X ^ (-θ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hX.le _
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, Real.rpow_neg hX.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hXθ
  have hw : ∀ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, normWeight θ 𝔭 ≤ x := by
    intro 𝔭 h𝔭
    have hN := hrough 𝔭 (Multiset.mem_toFinset.1 h𝔭)
    rw [normWeight_apply]
    exact Real.rpow_le_rpow_of_nonpos hX hN.le (by linarith)
  have hfactor : ∀ 𝔭 ∈ (normalizedFactors 𝔞).toFinset,
      (1 - normWeight θ 𝔭)⁻¹ ≤ Real.exp (2 * x) := by
    intro 𝔭 h𝔭
    have hw1 := hw 𝔭 h𝔭
    have hw0 := normWeight_nonneg θ 𝔭
    have h1 : 0 < 1 - normWeight θ 𝔭 := by linarith
    have h2 : (1 - normWeight θ 𝔭)⁻¹ ≤ 1 + 2 * x := by
      rw [← one_div, div_le_iff₀ h1]
      nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * x)
          (by linarith : (0 : ℝ) ≤ x - normWeight θ 𝔭)]
    exact h2.trans (by linarith [Real.add_one_le_exp (2 * x)])
  have hpos : ∀ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, 0 ≤ (1 - normWeight θ 𝔭)⁻¹ := by
    intro 𝔭 h𝔭
    have hw1 := hw 𝔭 h𝔭
    exact inv_nonneg.2 (by linarith)
  calc ∏ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, (1 - normWeight θ 𝔭)⁻¹
      ≤ ∏ _𝔭 ∈ (normalizedFactors 𝔞).toFinset, Real.exp (2 * x) :=
        Finset.prod_le_prod₀ hpos hfactor
    _ = Real.exp (2 * x) ^ #(normalizedFactors 𝔞).toFinset := by rw [Finset.prod_const]
    _ ≤ Real.exp (2 * x) ^ Multiset.card (normalizedFactors 𝔞) :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Multiset.toFinset_card_le _)
    _ = Real.exp (2 * Multiset.card (normalizedFactors 𝔞) * x) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- **Section 22.5 of the manuscript: the sum over the denominators, with the product
(22.10).** Let `X = R^J` with `J = (d + 2)^{10} ⌈log R⌉`, `d = [K : ℚ]`, and let
`θ ≥ 1/(112 d)`. Let `ζ ≠ 0` be an integer of `E` with `N(ζ) ≤ e^{[E:ℚ] R^{11}}`, and let `𝔅`
be a finite set of denominator ideals `den_E(u)` that contain `ζ`, each `u` having the
orders of some `w ∈ T` at the primes up to `X`. Then

  `∑_{𝔟 ∈ 𝔅} N(𝔟)^{−θ} ≤ e · #T`. -/
theorem sum_normWeight_denIdeal_le_exp_one {R θ : ℝ} (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R)
    (hθ : 1 / (112 * (finrank ℚ K : ℝ)) ≤ θ) {ζ : 𝓞 E} (hζ : ζ ≠ 0)
    (hN : (Ideal.absNorm (Ideal.span {ζ}) : ℝ) ≤ Real.exp (finrank ℚ E * R ^ 11))
    (T : Finset K) (𝔅 : Finset (Ideal (𝓞 E)))
    (h𝔅 : ∀ 𝔟 ∈ 𝔅, ∃ u : E, denIdeal E u = 𝔟 ∧ ζ ∈ 𝔟 ∧ ∃ w ∈ T,
      SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w) :
    ∑ 𝔟 ∈ 𝔅, normWeight θ 𝔟 ≤ Real.exp 1 * #T := by
  set dE := finrank ℚ E with hdE
  set d := finrank ℚ K with hd
  set J := (d + 2) ^ 10 * ⌈Real.log R⌉₊ with hJ
  set X := R ^ J with hX
  have hdE1 : (1 : ℝ) ≤ dE := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hR7 : 7 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hceil : (1 : ℝ) ≤ ⌈Real.log R⌉₊ := by
    have h : 0 < ⌈Real.log R⌉₊ := Nat.ceil_pos.2 (Real.log_pos (by linarith))
    exact_mod_cast h
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hX1 : 1 ≤ X := one_le_pow₀ hR1
  have hX0 : 0 < X := by linarith
  -- the choice of `J`: `X^θ ≥ R^13`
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
  have hXθ : R ^ (13 : ℕ) ≤ X ^ θ := by
    calc R ^ (13 : ℕ) = R ^ ((13 : ℕ) : ℝ) := (Real.rpow_natCast R 13).symm
      _ ≤ R ^ ((J : ℝ) * θ) := Real.rpow_le_rpow_of_exponent_le hR1 (by simpa using hJθ)
      _ = (R ^ (J : ℝ)) ^ θ := Real.rpow_mul hR0 _ _
      _ = X ^ θ := by rw [Real.rpow_natCast]
  have hXθ2 : 2 ≤ X ^ θ :=
    le_trans (le_trans (by linarith) (le_self_pow₀ hR1 (by norm_num))) hXθ
  -- the ideal of the prescribed primes above `X`
  obtain ⟨𝔞, hζ𝔞, hrough, hlarge⟩ := exists_rough_ideal K X hζ
  have h𝔞 : 𝔞 ≠ ⊥ := by
    intro h
    rw [h] at hζ𝔞
    exact hζ ((Submodule.mem_bot _).1 hζ𝔞)
  have hrough' : ∀ 𝔭 ∈ normalizedFactors 𝔞, X < Ideal.absNorm 𝔭 := by
    intro 𝔭 h𝔭
    exact hrough 𝔭 (Ideal.isPrime_of_prime (prime_of_normalized_factor 𝔭 h𝔭))
      (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors h𝔭))
  have hlt : ∀ 𝔭 ∈ normalizedFactors 𝔞, normWeight θ 𝔭 < 1 := by
    intro 𝔭 h𝔭
    have h1 : (1 : ℝ) < Ideal.absNorm 𝔭 := lt_of_le_of_lt hX1 (hrough' 𝔭 h𝔭)
    rw [normWeight_apply]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  have hsum := sum_normWeight_denIdeal_le (X := X) hθ0.le h𝔞 hlt T 𝔅 (by
    intro 𝔟 h𝔟
    obtain ⟨u, hu, hζ𝔟, w, hw, hsame⟩ := h𝔅 𝔟 h𝔟
    exact ⟨u, hu, hlarge u (by rw [hu]; exact hζ𝔟), w, hw, hsame⟩)
  -- the number of prime ideal factors of `𝔞`
  set Ω := Multiset.card (normalizedFactors 𝔞) with hΩ
  have hΩle : (Ω : ℝ) ≤ 2 * dE * R ^ 11 := by
    have h1 := two_pow_card_normalizedFactors_le h𝔞
    have hD0 : Ideal.absNorm (Ideal.span {ζ}) ≠ 0 := fun h =>
      hζ (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 h))
    have h3 : Ideal.absNorm 𝔞 ≤ Ideal.absNorm (Ideal.span {ζ}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hD0)
        (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hζ𝔞))
    have h4 : (2 : ℝ) ^ Ω ≤ Real.exp (dE * R ^ 11) := by
      have h5 : ((2 ^ Ω : ℕ) : ℝ) ≤ (Ideal.absNorm (Ideal.span {ζ}) : ℝ) := by
        exact_mod_cast h1.trans h3
      push_cast at h5
      exact h5.trans hN
    have h6 : (Ω : ℝ) * Real.log 2 ≤ dE * R ^ 11 := by
      have h7 := Real.log_le_log (by positivity) h4
      rwa [Real.log_pow, Real.log_exp] at h7
    have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hΩ0 : (0 : ℝ) ≤ Ω := Nat.cast_nonneg _
    nlinarith
  have hprod := prod_inv_one_sub_normWeight_le (θ := θ) hX0 hθ0.le hXθ2 hrough'
  have hexp : 2 * (Ω : ℝ) * X ^ (-θ) ≤ 1 := by
    have hR13 : (0 : ℝ) < R ^ (13 : ℕ) := by positivity
    have hXinv : X ^ (-θ) ≤ (R ^ (13 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hX0.le]
      exact inv_anti₀ hR13 hXθ
    have h6 : 2 * (Ω : ℝ) ≤ R ^ (13 : ℕ) := by
      have h11 : (0 : ℝ) ≤ R ^ 11 := by positivity
      calc 2 * (Ω : ℝ) ≤ 4 * dE * R ^ 11 := by linarith
        _ ≤ R * R ^ 11 := by
            apply mul_le_mul_of_nonneg_right _ h11
            linarith
        _ = R ^ 12 := by ring
        _ ≤ R ^ (13 : ℕ) := pow_le_pow_right₀ hR1 (by norm_num)
    calc 2 * (Ω : ℝ) * X ^ (-θ) ≤ R ^ (13 : ℕ) * (R ^ (13 : ℕ))⁻¹ :=
          mul_le_mul h6 hXinv (Real.rpow_nonneg hX0.le _) hR13.le
      _ = 1 := mul_inv_cancel₀ hR13.ne'
  calc ∑ 𝔟 ∈ 𝔅, normWeight θ 𝔟
      ≤ #T * ∏ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, (1 - normWeight θ 𝔭)⁻¹ := hsum
    _ ≤ #T * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (hprod.trans (Real.exp_le_exp.2 hexp)) (Nat.cast_nonneg _)
    _ = Real.exp 1 * #T := mul_comm _ _

/-- **Section 22.5 of the manuscript: "Sum over `u` by (22.10)".** Let `𝒰` be a finite set
of rotations `u ∈ E` of height at most `R²` in `K`, whose denominator ideals contain `ζ` and
whose orders at the primes up to `R^J` are those of some `w ∈ T`. Then

  `∑_{u ∈ 𝒰} N(den_E u)^{−θ} ≤ (2R² + 2)^{[E:ℚ]} · e^{9[E:ℚ]²} · e · #T`:

the count at a fixed ideal of `FixedIdeal.lean` times the sum over the denominators. -/
theorem sum_rotations_normWeight_le (τ : E ≃+* E) {R θ : ℝ}
    (hR : 4 * (finrank ℚ E : ℝ) + 3 ≤ R) (hθ : 1 / (112 * (finrank ℚ K : ℝ)) ≤ θ) {ζ : 𝓞 E}
    (hζ : ζ ≠ 0) (hN : (Ideal.absNorm (Ideal.span {ζ}) : ℝ) ≤ Real.exp (finrank ℚ E * R ^ 11))
    (T : Finset K) (𝒰 : Finset E)
    (h𝒰 : ∀ u ∈ 𝒰, u * τ u = 1 ∧ rotHeight K (algebraMap E K u) ≤ R ^ 2 ∧
      ζ ∈ denIdeal E u ∧ ∃ w ∈ T,
        SameOrdersUpTo K (R ^ ((finrank ℚ K + 2) ^ 10 * ⌈Real.log R⌉₊)) (algebraMap E K u) w) :
    ∑ u ∈ 𝒰, normWeight θ (denIdeal E u) ≤
      (2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) *
        (Real.exp 1 * #T) := by
  classical
  set F : ℝ := (2 * R ^ 2 + 2) ^ finrank ℚ E * Real.exp (9 * (finrank ℚ E : ℝ) ^ 2) with hF
  have hfib : ∀ 𝔟 ∈ 𝒰.image (denIdeal E), (#{u ∈ 𝒰 | denIdeal E u = 𝔟} : ℝ) ≤ F := by
    intro 𝔟 _
    refine card_rotations_of_denIdeal_le_of_height (K := K) τ 𝔟 (sq_nonneg R) _ ?_
    intro u hu
    rw [Finset.mem_filter] at hu
    exact ⟨(h𝒰 u hu.1).1, hu.2, (h𝒰 u hu.1).2.1⟩
  have hsum := sum_normWeight_denIdeal_le_exp_one (K := K) hR hθ hζ hN T
    (𝒰.image (denIdeal E)) (by
      intro 𝔟 h𝔟
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h𝔟
      exact ⟨u, rfl, (h𝒰 u hu).2.2.1, (h𝒰 u hu).2.2.2⟩)
  calc ∑ u ∈ 𝒰, normWeight θ (denIdeal E u)
      = ∑ 𝔟 ∈ 𝒰.image (denIdeal E), #{u ∈ 𝒰 | denIdeal E u = 𝔟} • normWeight θ 𝔟 :=
        Finset.sum_comp (normWeight θ) (denIdeal E)
    _ ≤ ∑ 𝔟 ∈ 𝒰.image (denIdeal E), F * normWeight θ 𝔟 := by
        refine Finset.sum_le_sum fun 𝔟 h𝔟 => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfib 𝔟 h𝔟) (normWeight_nonneg θ 𝔟)
    _ = F * ∑ 𝔟 ∈ 𝒰.image (denIdeal E), normWeight θ 𝔟 := by rw [Finset.mul_sum]
    _ ≤ F * (Real.exp 1 * #T) := mul_le_mul_of_nonneg_left hsum (by positivity)

end Rough

end ArithmeticRigidity.AssertionB
