import ArithmeticRigidity.PartII.Eis.EisInt
import ArithmeticRigidity.PartII.NormKneser

/-!
# Part II for `ℤ[ω]`: splitting of primes and the set of norms

Paper, Section `ds:sec:eis`, first paragraph: `3` is ramified, the primes `p ≡ 2 (mod 3)` are inert,
the primes `p ≡ 1 (mod 3)` are split, and "an integer is a norm if and only if every inert prime
divides it to an even power" (`mem_normSet_tri_iff_even`). Mathlib has the analogue for `ℤ[i]`
(`Nat.eq_sq_add_sq_iff`) but nothing for `x² - xy + y²`; it is proved here from the Euclidean
algorithm in `EisInt`.

Also: the local factors `eisFactor p` of `ℤ[ω]` (`θ² = -θ - 1`, norm `a² - ab + b²`; ramified at
`p₀ = 3`) and their validity.

No `sorry`, no `axiom`.
-/

namespace ArithmeticRigidity.PartII.Eis

open ArithmeticRigidity.PartII.NormKneser

/-! ### Cube roots of unity modulo `p` -/

/-- For `p ≡ 1 (mod 3)` the polynomial `x² + x + 1` has a root modulo `p`. -/
theorem exists_root_mod (p : ℕ) [hp : Fact p.Prime] (h : p % 3 = 1) :
    ∃ x : ZMod p, x ^ 2 + x + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Nat.card (ZMod p)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
    have := hp.out.pos
    omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 hcard
  have h3 : (g : ZMod p) ^ 3 = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this
    have h' := congrArg Units.val this
    simpa using h'
  have h1 : (g : ZMod p) ≠ 1 := by
    intro h1
    have : g = 1 := Units.ext h1
    rw [this, orderOf_one] at hg
    omega
  refine ⟨g, ?_⟩
  have : ((g : ZMod p) - 1) * ((g : ZMod p) ^ 2 + g + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

/-- For `p ≡ 2 (mod 3)` the polynomial `x² + x + 1` has no root modulo `p`. -/
theorem no_root_mod (p : ℕ) [hp : Fact p.Prime] (h : p % 3 = 2) (x : ZMod p) :
    x ^ 2 + x + 1 ≠ 0 := by
  intro hx
  have h3 : x ^ 3 = 1 := by linear_combination (x - 1) * hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hF := ZMod.pow_card_sub_one_eq_one hx0
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = 3 * k + 1 := ⟨(p - 1) / 3, by have := hp.out.pos; omega⟩
  rw [hk, pow_succ, pow_mul, h3, one_pow, one_mul] at hF
  rw [hF] at hx
  have h30 : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hx
  have := (ZMod.natCast_eq_zero_iff 3 p).mp h30
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp this
  omega

/-- An inert prime that divides a norm divides both coordinates. -/
theorem inert_dvd (q : ℕ) [hq : Fact q.Prime] (h : q % 3 = 2) (a b : ℤ)
    (hd : (q : ℤ) ∣ a ^ 2 - a * b + b ^ 2) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have h0 : ((a : ZMod q)) ^ 2 - a * b + (b : ZMod q) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
    push_cast at this
    exact this
  have hb : (b : ZMod q) = 0 := by
    by_contra hb
    apply no_root_mod q h (-(a : ZMod q) * (b : ZMod q)⁻¹)
    field_simp
    linear_combination h0
  have ha : (a : ZMod q) = 0 := by
    rw [hb] at h0
    have : (a : ZMod q) ^ 2 = 0 := by linear_combination h0
    exact (pow_eq_zero_iff two_ne_zero).mp this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hb⟩

namespace EisInt

/-- An element of prime norm is prime. -/
theorem prime_of_norm_prime {ϖ : EisInt} {q : ℕ} (hN : ϖ.norm = q) (hq : q.Prime) : Prime ϖ := by
  rw [← irreducible_iff_prime, irreducible_iff]
  constructor
  · rw [← norm_eq_one_iff, hN]
    exact_mod_cast hq.one_lt.ne'
  · intro a b hab
    have hn : a.norm * b.norm = q := by rw [← norm_mul, ← hab, hN]
    have ha := norm_nonneg a
    have hb := norm_nonneg b
    have hn' : a.norm.natAbs * b.norm.natAbs = q := by
      zify
      rw [abs_of_nonneg ha, abs_of_nonneg hb, hn]
    have hdvd : a.norm.natAbs ∣ q := ⟨_, hn'.symm⟩
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | h1
    · left
      rw [← norm_eq_one_iff]
      omega
    · right
      rw [← norm_eq_one_iff]
      rw [h1] at hn'
      have : b.norm.natAbs = 1 := by
        have hq0 := hq.pos
        nlinarith [Nat.eq_of_mul_eq_mul_left hq0 (by rw [hn', mul_one] : q * b.norm.natAbs = q * 1)]
      omega

/-- A prime `p ≡ 1 (mod 3)` is a norm: `p = a² - ab + b²`. -/
theorem exists_norm_eq_prime (p : ℕ) [hp : Fact p.Prime] (h : p % 3 = 1) :
    ∃ z : EisInt, z.norm = p := by
  obtain ⟨x, hx⟩ := exists_root_mod p h
  set a : ℤ := (x.val : ℤ) with ha
  have hax : ((a : ℤ) : ZMod p) = x := by simp [ha]
  have hdvd : (p : ℤ) ∣ a ^ 2 + a + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hax]; exact hx
  set α : EisInt := ⟨a, -1⟩ with hα
  have hαn : α.norm = a ^ 2 + a + 1 := by rw [norm_def]; simp [hα]
  have hp0 : (p : EisInt) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hnu : ¬ IsUnit (p : EisInt) := by
    rw [← norm_eq_one_iff, norm_natCast]
    have := hp.out.one_lt
    intro h1
    have : (1 : ℤ) < p := by exact_mod_cast this
    nlinarith
  have hnp : ¬ Prime (p : EisInt) := by
    intro hpr
    have hd : (p : EisInt) ∣ α * star α := by
      rw [← norm_eq_mul_conj, hαn]
      obtain ⟨c, hc⟩ := hdvd
      exact ⟨(c : EisInt), by rw [hc]; push_cast; ring⟩
    have key : ∀ β : EisInt, (β.im = 1 ∨ β.im = -1) → ¬ (p : EisInt) ∣ β := by
      intro β hβ hd
      have := ((intCast_dvd (p : ℤ) β).mp (by exact_mod_cast hd)).2
      have h1 : (p : ℤ) ∣ 1 := by
        rcases hβ with h | h <;> rw [h] at this
        · exact this
        · exact (dvd_neg).mp this
      have := Int.le_of_dvd one_pos h1
      have := hp.out.one_lt
      omega
    rcases hpr.dvd_or_dvd hd with h1 | h1
    · exact key α (Or.inr (by simp [hα])) h1
    · exact key (star α) (Or.inl (by simp [hα])) h1
  have hni : ¬ Irreducible (p : EisInt) := fun hi => hnp (irreducible_iff_prime.mp hi)
  rw [irreducible_iff] at hni
  push Not at hni
  obtain ⟨u, v, huv, hu, hv⟩ := hni hnu
  have hn : u.norm * v.norm = p * p := by rw [← norm_mul, ← huv, norm_natCast]
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  have hu1 : u.norm ≠ 1 := fun h => hu (norm_eq_one_iff.mp h)
  have hv1 : v.norm ≠ 1 := fun h => hv (norm_eq_one_iff.mp h)
  refine ⟨u, ?_⟩
  have hn' : u.norm.natAbs * v.norm.natAbs = p * p := by
    zify
    rw [abs_of_nonneg hu0, abs_of_nonneg hv0, hn]
  have hd : u.norm.natAbs ∣ p ^ 2 := ⟨_, by rw [sq]; exact hn'.symm⟩
  obtain ⟨i, hi, hui⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  have hp1 := hp.out.one_lt
  interval_cases i
  · exfalso; apply hu1; simp at hui; omega
  · simp at hui; omega
  · exfalso
    apply hv1
    rw [hui] at hn'
    have : v.norm.natAbs = 1 := by
      have hpp : 0 < p ^ 2 := by positivity
      exact Nat.eq_of_mul_eq_mul_left hpp (by rw [hn']; ring)
    omega

end EisInt

/-! ### The set of norms -/

/-- A norm of `ℤ[ω]`, in terms of `EisInt`. -/
theorem mem_normSet_tri_iff_exists {n : ℕ} :
    n ∈ normSet triLattice ↔ 1 ≤ n ∧ ∃ z : EisInt, z.norm = n := by
  rw [mem_normSet_tri]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, b, h⟩
    exact ⟨⟨a, b⟩, by rw [EisInt.norm_def, h]⟩
  · rintro ⟨z, h⟩
    exact ⟨z.re, z.im, by rw [← h, EisInt.norm_def]⟩

theorem even_padicValNat_of_norm (q : ℕ) [hq : Fact q.Prime] (h : q % 3 = 2) :
    ∀ n : ℕ, 1 ≤ n → ∀ a b : ℤ, (n : ℤ) = a ^ 2 - a * b + b ^ 2 → Even (padicValNat q n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a b hab
    by_cases hd : q ∣ n
    · have hd' : (q : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by rw [← hab]; exact_mod_cast hd
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd q h a b hd'
      have hq0 : 0 < q := hq.out.pos
      have hqq : (q : ℤ) ^ 2 ∣ n := ⟨a' ^ 2 - a' * b' + b' ^ 2, by rw [hab]; ring⟩
      obtain ⟨n', hn'⟩ : q ^ 2 ∣ n := by exact_mod_cast hqq
      have hn'0 : 1 ≤ n' := by
        rcases Nat.eq_zero_or_pos n' with h0 | h0
        · rw [h0] at hn'; omega
        · exact h0
      have hlt : n' < n := by
        rw [hn']
        have : 1 < q ^ 2 := Nat.one_lt_pow (by norm_num) hq.out.one_lt
        nlinarith
      have hab' : (n' : ℤ) = a' ^ 2 - a' * b' + b' ^ 2 := by
        have hq2 : ((q : ℤ) ^ 2) ≠ 0 := by positivity
        apply mul_left_cancel₀ hq2
        have : (n : ℤ) = (q : ℤ) ^ 2 * n' := by exact_mod_cast hn'
        rw [← this, hab]; ring
      have := ih n' hlt hn'0 a' b' hab'
      rw [Nat.padicValNat_def] at this ⊢
      rw [hn', Nat.multiplicity_mul (pow_ne_zero _ hq0.ne') (by omega), Nat.multiplicity_prime_pow]
      exact Even.add (by norm_num) this
    · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hd]
      exact Even.zero

theorem exists_norm_of_even :
    ∀ n : ℕ, (∀ q : ℕ, q.Prime → q % 3 = 2 → Even (padicValNat q n)) → ∃ z : EisInt, z.norm = n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro h
    have : Fact p.Prime := ⟨hp⟩
    have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · have hp3 : p = 3 := by
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
      refine ⟨(⟨1, -1⟩ : EisInt) ^ k, ?_⟩
      rw [map_pow, EisInt.norm_def, hp3]
      norm_num
    · obtain ⟨w, hw⟩ := EisInt.exists_norm_eq_prime p h3
      exact ⟨w ^ k, by rw [map_pow, hw]; push_cast; rfl⟩
    · have := h p hp h3
      rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow] at this
      obtain ⟨j, hj⟩ := this
      refine ⟨(p : EisInt) ^ j, ?_⟩
      rw [map_pow, EisInt.norm_natCast, hj, ← two_mul, pow_mul]
      push_cast; ring
  | zero => intro _; exact ⟨0, by simp⟩
  | one => intro _; exact ⟨1, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro h
    have key : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (padicValNat q a) ∧ Even (padicValNat q b) := by
      intro q hq hq3
      have : Fact q.Prime := ⟨hq⟩
      have := h q hq hq3
      simp only [Nat.padicValNat_def] at this ⊢
      rw [Nat.multiplicity_mul (by omega) (by omega)] at this
      by_cases hqa : q ∣ a
      · have hqb : ¬ q ∣ b := fun hqb => by
          have := Nat.dvd_gcd hqa hqb
          rw [hab] at this
          exact hq.one_lt.ne' (Nat.dvd_one.mp this)
        rw [multiplicity_eq_zero_of_not_dvd hqb] at this ⊢
        exact ⟨by simpa using this, Even.zero⟩
      · rw [multiplicity_eq_zero_of_not_dvd hqa] at this ⊢
        exact ⟨Even.zero, by simpa using this⟩
    obtain ⟨z, hz⟩ := iha fun q hq h3 => (key q hq h3).1
    obtain ⟨w, hw⟩ := ihb fun q hq h3 => (key q hq h3).2
    exact ⟨z * w, by rw [EisInt.norm_mul, hz, hw]; push_cast; rfl⟩

/-- "An integer `n ≥ 1` is in `𝒩` if and only if every inert prime divides it to an even power",
for `𝒪 = ℤ[ω]` (paper, Section `ds:sec:eis`): the inert primes are the primes `≡ 2 (mod 3)`. -/
theorem mem_normSet_tri_iff_even {n : ℕ} :
    n ∈ normSet triLattice ↔
      1 ≤ n ∧ ∀ q ∈ n.primeFactors, q % 3 = 2 → Even (padicValNat q n) := by
  constructor
  · intro h
    obtain ⟨hn, a, b, hab⟩ := mem_normSet_tri.mp h
    refine ⟨hn, fun q hq h3 => ?_⟩
    have : Fact q.Prime := ⟨(Nat.mem_primeFactors.mp hq).1⟩
    exact even_padicValNat_of_norm q h3 n hn a b hab
  · rintro ⟨hn, h⟩
    refine mem_normSet_tri_iff_exists.mpr ⟨hn, exists_norm_of_even n fun q hq h3 => ?_⟩
    by_cases hd : q ∣ n
    · exact h q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩) h3
    · rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hd]; exact Even.zero

/-! ### The local factors of `ℤ[ω]` -/

/-- The kind of the rational prime `p` in `ℤ[ω]`: split for `p ≡ 1 (mod 3)`, ramified for
`p = p₀ = 3`, inert for `p ≡ 2 (mod 3)` (including `2`). -/
def eisKind (p : ℕ) : Kind :=
  if p % 3 = 1 then .split else if p = 3 then .ramified else .inert

/-- The local factor `𝒪_p = ℤ[ω] ⊗ ℤ_p`: `ℤ_p[θ]` with `θ² = -θ - 1` (`N(a + bθ) = a² - ab + b²`)
for `p = 3` and `p ≡ 2 (mod 3)`, and `ℤ_p × ℤ_p` for `p ≡ 1 (mod 3)`. -/
abbrev eisFactor (p : ℕ) [Fact p.Prime] : LocalFactor := ⟨p, eisKind p, -1, 1⟩

theorem eisFactor_valid (p : ℕ) [hp : Fact p.Prime] : (eisFactor p).Valid := by
  unfold LocalFactor.Valid
  by_cases h1 : p % 3 = 1
  · have : (eisFactor p).kind = .split := by simp [eisKind, h1]
    rw [this]; trivial
  by_cases h2 : p = 3
  · have : (eisFactor p).kind = .ramified := by simp [eisKind, h2]
    rw [this]
    subst h2
    exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · have : (eisFactor p).kind = .inert := by simp [eisKind, h1, h2]
    rw [this]
    intro x hx
    have h3 : p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h0 =>
        h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    exact no_root_mod p h3 x (by simpa using hx)

end ArithmeticRigidity.PartII.Eis
