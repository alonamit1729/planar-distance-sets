import ArithmeticRigidity.PartII.Eis.PracharSqrt

/-!
# Prachar's theorem for `ℤ[ω]` from Delange's theorem, 2: the Euler product of the norms

`loe n` is the indicator of the Loeschian numbers (the norms `a² - ab + b²`, `n ≥ 1`). It is
multiplicative, with `loe (p ^ e) = 1` for `p ≢ 2 (mod 3)` and `loe (p ^ e) = [e even]` for
`p ≡ 2 (mod 3)`. For a completely multiplicative `ψ` with `∑ ‖ψ n‖ < ∞` this gives the Euler
product of `∑ loe n · ψ n` (`tendsto_loe_euler`) and the identity
`(∑ loe · ψ)² = (∑ ψ) (∑ χ₃ ψ) (∑ c) (1 - ψ 3)⁻¹` (`loe_sq_identity`), where `c` is completely
multiplicative with `c p = ψ p ²` at the primes `p ≡ 2 (mod 3)` and `c p = 0` at the others.
-/

namespace ArithmeticRigidity.PartII.Eis.Prachar

open Complex Filter Topology Nat

/-- The norms of `ℤ[ω]`: `n ≠ 0` and every prime `q ≡ 2 (mod 3)` divides `n` to an even power. -/
theorem mem_normSet_tri_iff_forall {n : ℕ} :
    n ∈ normSet triLattice ↔ n ≠ 0 ∧ ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (multiplicity q n) := by
  rw [mem_normSet_tri_iff_even]
  simp only [Nat.padicValNat_def]
  constructor
  · rintro ⟨h1, h⟩
    refine ⟨by omega, fun q hq hq3 => ?_⟩
    by_cases hd : q ∣ n
    · exact h q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩) hq3
    · rw [multiplicity_eq_zero_of_not_dvd hd]; exact Even.zero
  · rintro ⟨h1, h⟩
    exact ⟨by omega, fun q hq hq3 => h q (Nat.prime_of_mem_primeFactors hq) hq3⟩

theorem mem_normSet_tri_mul {m n : ℕ} (h : Nat.Coprime m n) :
    m * n ∈ normSet triLattice ↔ m ∈ normSet triLattice ∧ n ∈ normSet triLattice := by
  simp only [mem_normSet_tri_iff_forall]
  constructor
  · rintro ⟨h0, hq⟩
    have hm : m ≠ 0 := left_ne_zero_of_mul h0
    have hn : n ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨⟨hm, fun q hq1 hq3 => ?_⟩, ⟨hn, fun q hq1 hq3 => ?_⟩⟩
    · have hF : Fact q.Prime := ⟨hq1⟩
      have := hq q hq1 hq3
      rw [Nat.multiplicity_mul hm hn] at this
      by_cases hd : q ∣ n
      · have : ¬ q ∣ m := fun hdm => hq1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hdm hd)
        rw [multiplicity_eq_zero_of_not_dvd this]; exact Even.zero
      · rwa [multiplicity_eq_zero_of_not_dvd hd, add_zero] at this
    · have hF : Fact q.Prime := ⟨hq1⟩
      have := hq q hq1 hq3
      rw [Nat.multiplicity_mul hm hn] at this
      by_cases hd : q ∣ m
      · have : ¬ q ∣ n := fun hdn => hq1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hd hdn)
        rw [multiplicity_eq_zero_of_not_dvd this]; exact Even.zero
      · rwa [multiplicity_eq_zero_of_not_dvd hd, zero_add] at this
  · rintro ⟨⟨hm, h1⟩, ⟨hn, h2⟩⟩
    refine ⟨mul_ne_zero hm hn, fun q hq1 hq3 => ?_⟩
    have : Fact q.Prime := ⟨hq1⟩
    rw [Nat.multiplicity_mul hm hn]
    exact (h1 q hq1 hq3).add (h2 q hq1 hq3)

theorem mem_normSet_tri_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p ^ e ∈ normSet triLattice ↔ (p % 3 = 2 → Even e) := by
  rw [mem_normSet_tri_iff_forall]
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨-, h⟩ hp3
    have := h p hp hp3
    rwa [Nat.multiplicity_prime_pow] at this
  · intro h
    refine ⟨pow_ne_zero _ hp.ne_zero, fun q hq hq3 => ?_⟩
    have : Fact q.Prime := ⟨hq⟩
    by_cases hqp : q = p
    · subst hqp
      rw [Nat.multiplicity_prime_pow]; exact h hq3
    · rw [multiplicity_prime_prime_pow _ hqp]; exact Even.zero

open _root_.Classical in
/-- The indicator of the norms of `ℤ[ω]` (the Loeschian numbers `≥ 1`). -/
noncomputable def loe (n : ℕ) : ℂ := if n ∈ normSet triLattice then 1 else 0

theorem loe_zero : loe 0 = 0 := by
  have : (0 : ℕ) ∉ normSet triLattice := fun h => (mem_normSet_tri_iff_forall.mp h).1 rfl
  simp [loe, this]

theorem loe_one : loe 1 = 1 := by
  have : (1 : ℕ) ∈ normSet triLattice := by
    simpa using (mem_normSet_tri_prime_pow Nat.prime_two 0).mpr (fun _ => Even.zero)
  simp [loe, this]

theorem loe_mul {m n : ℕ} (h : Nat.Coprime m n) : loe (m * n) = loe m * loe n := by
  unfold loe
  by_cases hm : m ∈ normSet triLattice <;> by_cases hn : n ∈ normSet triLattice <;>
    simp [mem_normSet_tri_mul h, hm, hn]

theorem loe_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    loe (p ^ e) = if p % 3 = 2 → Even e then 1 else 0 := by
  unfold loe
  simp only [mem_normSet_tri_prime_pow hp]

theorem norm_loe_le (n : ℕ) : ‖loe n‖ ≤ 1 := by
  unfold loe; split_ifs <;> simp

theorem loe_eq_zero_or_one (n : ℕ) : loe n = 0 ∨ loe n = 1 := by
  unfold loe; split_ifs <;> simp

/-- The sum of a geometric series over the even exponents. -/
theorem tsum_even_geometric {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' e : ℕ, (if Even e then x ^ e else 0) = (1 - x ^ 2)⁻¹ := by
  have hx2 : ‖x ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  have h1 : HasSum (fun k : ℕ => (x ^ 2) ^ k) (1 - x ^ 2)⁻¹ := hasSum_geometric_of_norm_lt_one hx2
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have h2 : HasSum (fun e : ℕ => if Even e then x ^ e else 0) (1 - x ^ 2)⁻¹ := by
    rw [← hinj.hasSum_iff]
    · convert h1 using 2 with k
      simp [pow_mul]
    · intro e he
      have : ¬ Even e := fun ⟨k, hk⟩ => he ⟨k, by simp; omega⟩
      simp [this]
  exact h2.tsum_eq

/-- The local Euler factor of `loe · ψ` at a prime. -/
theorem tsum_loe_prime_pow (ψ : ℕ →*₀ ℂ) {p : ℕ} (hp : p.Prime) (hψ : ‖ψ p‖ < 1) :
    ∑' e : ℕ, loe (p ^ e) * ψ (p ^ e) =
      if p % 3 = 2 then (1 - ψ p ^ 2)⁻¹ else (1 - ψ p)⁻¹ := by
  by_cases h3 : p % 3 = 2
  · rw [ite_eq_left h3, ← tsum_even_geometric hψ]
    refine tsum_congr fun e => ?_
    rw [loe_prime_pow hp, map_pow]
    by_cases he : Even e <;> simp [h3, he]
  · rw [ite_eq_right h3, ← tsum_geometric_of_norm_lt_one hψ]
    refine tsum_congr fun e => ?_
    rw [loe_prime_pow hp, map_pow]
    simp [h3]

theorem norm_lt_one_of_summable (ψ : ℕ →*₀ ℂ) (hsum : Summable (‖ψ ·‖)) {p : ℕ} (hp : p.Prime) :
    ‖ψ p‖ < 1 :=
  hsum.of_norm.norm_lt_one (f := ψ.toMonoidHom) hp.one_lt

theorem summable_loe_mul (ψ : ℕ →*₀ ℂ) (hsum : Summable (‖ψ ·‖)) :
    Summable (fun n => ‖loe n * ψ n‖) := by
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_loe_le n)

/-- **Euler product** of `∑ loe n · ψ n` for a completely multiplicative `ψ`. -/
theorem tendsto_loe_euler (ψ : ℕ →*₀ ℂ) (hsum : Summable (‖ψ ·‖)) :
    Tendsto (fun n : ℕ => ∏ p ∈ primesBelow n,
        (if p % 3 = 2 then (1 - ψ p ^ 2)⁻¹ else (1 - ψ p)⁻¹)) atTop
      (𝓝 (∑' n, loe n * ψ n)) := by
  have h := EulerProduct.eulerProduct (f := fun n => loe n * ψ n)
    (by simp [loe_one]) (fun {m n} hmn => by rw [loe_mul hmn, map_mul]; ring)
    (summable_loe_mul ψ hsum) (by simp)
  refine h.congr fun n => Finset.prod_congr rfl fun p hp => ?_
  have hp' := (Nat.mem_primesBelow.mp hp).2
  exact tsum_loe_prime_pow ψ hp' (norm_lt_one_of_summable ψ hsum hp')

set_option linter.unusedTactic false in
/-- **The square of the norm series.** `ψ₃` is the twist of `ψ` by the character mod `3`, and `c`
carries the squares at the inert primes. -/
theorem loe_sq_identity (ψ ψ₃ c : ℕ →*₀ ℂ) (hψ : Summable (‖ψ ·‖)) (hψ₃ : Summable (‖ψ₃ ·‖))
    (hc : Summable (‖c ·‖))
    (h₃ : ∀ p : ℕ, p.Prime → ψ₃ p = if p % 3 = 1 then ψ p else if p % 3 = 2 then -ψ p else 0)
    (hcp : ∀ p : ℕ, p.Prime → c p = if p % 3 = 2 then ψ p ^ 2 else 0) :
    (∑' n, loe n * ψ n) ^ 2 = (∑' n, ψ n) * (∑' n, ψ₃ n) * (∑' n, c n) * (1 - ψ 3)⁻¹ := by
  have hL := (tendsto_loe_euler ψ hψ).pow 2
  have h1 := EulerProduct.eulerProduct_completely_multiplicative hψ
  have h2 := EulerProduct.eulerProduct_completely_multiplicative hψ₃
  have h3 := EulerProduct.eulerProduct_completely_multiplicative hc
  have h4 : Tendsto (fun n : ℕ => ∏ p ∈ primesBelow n, (if p = 3 then (1 - ψ 3)⁻¹ else 1)) atTop
      (𝓝 (1 - ψ 3)⁻¹) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Finset.prod_ite_eq' _ 3 (fun _ => (1 - ψ 3)⁻¹),
      ite_eq_left (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_three⟩)]
  have hR := ((h1.mul h2).mul h3).mul h4
  refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := (Nat.mem_primesBelow.mp hp).2
  rw [h₃ p hp', hcp p hp']
  have hmod : p % 3 = 1 ∨ p % 3 = 2 ∨ p = 3 := by
    have := Nat.mod_lt p (show 0 < 3 by norm_num)
    by_cases h0 : p % 3 = 0
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp
        (Nat.dvd_of_mod_eq_zero h0)).symm)
    · omega
  rcases hmod with h | h | h
  · have h' : p ≠ 3 := by rintro rfl; omega
    split_ifs <;> try (first | omega | contradiction)
    rw [sub_zero, inv_one]; ring
  · have h' : p ≠ 3 := by rintro rfl; omega
    split_ifs <;> try (first | omega | contradiction)
    have e : (1 - ψ p)⁻¹ * (1 - -ψ p)⁻¹ = (1 - ψ p ^ 2)⁻¹ := by
      rw [← mul_inv]; congr 1; ring
    rw [e]; ring
  · subst h
    split_ifs <;> try (first | omega | contradiction)
    rw [sub_zero, inv_one]; ring

end ArithmeticRigidity.PartII.Eis.Prachar
