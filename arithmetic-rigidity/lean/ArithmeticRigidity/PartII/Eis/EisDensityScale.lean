import ArithmeticRigidity.PartII.Eis.EisDensity
import ArithmeticRigidity.PartII.LocalDensityScale

/-!
# Part II for `ℤ[ω]`: local densities at classes that are not prime to `p`

Port of `PartII/LocalDensityScale.lean`, for the reduction of Lemma `ds:lem:normsAP` to classes
prime to the modulus: `locDens_inert_odd` (at `p ≡ 2 (mod 3)` a class `p^e u` with `e` odd has
density `0`) and `locDens_scale` (multiplication by `π₀^e = (√-3)^e` at `p₀ = 3`, by `p^{e/2}` at
inert primes). At `p₀ = 3` the form `a² - ab + b²` becomes the Eisenstein form `a² - 3ab + 3b²`
after `a ↦ a + b` (`θ ↦ θ - 1`). The statements that do not depend on the ring (`sum_locDens`,
`inert_mul_ge`, `ram_step_ge`, …) are used from the `ℤ[i]` file. No `sorry`, no `axiom`.
-/

open Finset

namespace ArithmeticRigidity.PartII.Eis.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser
open ArithmeticRigidity.PartII.LocalGlobal (locDens locDens_zero inert_mul_ge ram_step_ge)

theorem eisLocal_congr (p k : ℕ) (u v : ℤ)
    (h : p = 3 → ((3 : ℤ) ∣ u - 1 ↔ (3 : ℤ) ∣ v - 1)) : eisLocal p k u = eisLocal p k v := by
  unfold eisLocal
  by_cases hp : p = 3
  · have := h hp
    simp only [this]
  · simp only [if_neg hp]

open NormKneserAux

theorem card_S_shift (m : ℕ) [NeZero m] (s : ℤ) :
    (S 1 (-1) 1 m s).card = (S 1 (-3) 3 m s).card := by
  rw [card_S_eq, card_S_eq]
  refine Finset.card_nbij' (fun z => (z.1 + z.2, z.2)) (fun z => (z.1 - z.2, z.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hz
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    push_cast at hz ⊢
    linear_combination hz
  · rintro ⟨a, b⟩ hz
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    push_cast at hz ⊢
    linear_combination hz
  · rintro ⟨a, b⟩ _; simp
  · rintro ⟨a, b⟩ _; simp

theorem card_fib_eq_S (m : ℕ) [NeZero m] (c : ℤ) :
    (univ.filter fun z : ZMod m × ZMod m => z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (c : ZMod m)).card
      = (S 1 (-1) 1 m c).card := by
  rw [card_S_eq]
  exact congrArg Finset.card (Finset.filter_congr fun z _ => by
    push_cast; constructor <;> intro h <;> linear_combination h)

theorem eis_inert_hv {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) :
    ∀ x : ZMod p, x ^ 2 - ((-1 : ℤ) : ZMod p) * x + ((1 : ℤ) : ZMod p) ≠ 0 := by
  intro x hx
  exact no_root_mod p hp3 x (by push_cast at hx; linear_combination hx)

/-- `p ≡ 2 (mod 3)`: `#S(p^{K+2f}, p^{2f} s') = p^{2f} #S(p^K, s')`. -/
theorem inert_scale (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (s' : ℤ) (K : ℕ) :
    ∀ f : ℕ, (S 1 (-1) 1 (p ^ (K + 2 * f)) ((p : ℤ) ^ (2 * f) * s')).card
      = p ^ (2 * f) * (S 1 (-1) 1 (p ^ K) s').card := by
  have an := aniso_int p (-1) 1 (eis_inert_hv hp3)
  intro f
  induction f with
  | zero => simp
  | succ f ih =>
    have e1 : K + 2 * (f + 1) = K + 2 * f + 2 := by ring
    have e2 : (p : ℤ) ^ (2 * (f + 1)) * s' = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * f) * s') := by ring
    rw [e1, e2, le_antisymm (inert_div p (-1) 1 an ((p : ℤ) ^ (2 * f) * s') (K + 2 * f))
      (inert_mul_ge p (-1) 1 ((p : ℤ) ^ (2 * f) * s') (K + 2 * f)), ih]
    ring

/-- `p ≡ 2 (mod 3)`: no solutions of `a² - ab + b² ≡ s (mod p^k)` if `v_p(s) < k` is odd. -/
theorem inert_odd_S (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) :
    ∀ (k e : ℕ) (s : ℤ), e < k → e % 2 = 1 → (p : ℤ) ^ e ∣ s → ¬ (p : ℤ) ^ (e + 1) ∣ s →
      (S 1 (-1) 1 (p ^ k) s).card = 0 := by
  have an := aniso_int p (-1) 1 (eis_inert_hv hp3)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro e s he; omega
  | one => intro e s he hodd; omega
  | more K ih0 ih1 =>
    intro e s he hodd hd hnd
    by_cases h1 : e = 1
    · subst h1
      exact inert_empty p (-1) 1 an s (by simpa using hd) (by simpa using hnd) K
    · have he3 : 3 ≤ e := by omega
      obtain ⟨s', rfl⟩ : (p : ℤ) ^ 2 ∣ s := dvd_trans (pow_dvd_pow _ (by omega)) hd
      have h := inert_div p (-1) 1 an s' K
      have hd' : (p : ℤ) ^ (e - 2) ∣ s' := by
        have : (p : ℤ) ^ 2 * (p : ℤ) ^ (e - 2) ∣ (p : ℤ) ^ 2 * s' := by
          rw [← pow_add, show 2 + (e - 2) = e by omega]; exact hd
        exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).mp this
      have hnd' : ¬ (p : ℤ) ^ (e - 2 + 1) ∣ s' := by
        intro hc
        apply hnd
        have := mul_dvd_mul_left ((p : ℤ) ^ 2) hc
        rwa [← pow_add, show 2 + (e - 2 + 1) = e + 1 by omega] at this
      rw [ih0 (e - 2) s' (by omega) (by omega) hd' hnd'] at h
      omega

/-- `p = 3`: `#S(3^{K+e}, 3^e s') = 3^e #S(3^K, s')`. -/
theorem three_scale (s' : ℤ) (K : ℕ) :
    ∀ e : ℕ, (S 1 (-1) 1 (3 ^ (K + e)) ((3 : ℤ) ^ e * s')).card
      = 3 ^ e * (S 1 (-1) 1 (3 ^ K) s').card := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    have e2 : (3 : ℤ) ^ (e + 1) * s' = ((3 : ℕ) : ℤ) * ((3 : ℤ) ^ e * s') := by push_cast; ring
    have h33 : (3 : ℤ) = ((3 : ℕ) : ℤ) * 1 := by norm_num
    have hU := ram_step 3 1 (-3) 1 ((3 : ℤ) ^ e * s') (by norm_num) (by norm_num) (K + e)
    have hL := ram_step_ge 3 1 (-3) 1 ((3 : ℤ) ^ e * s') (K + e)
    rw [← h33] at hU hL
    rw [show K + (e + 1) = K + e + 1 by ring, e2, card_S_shift, le_antisymm hU hL,
      ← card_S_shift, ih]
    ring

/-- The solutions of `a² - ab + b² ≡ p^e u (mod p^k)` for `p ≢ 1 (mod 3)` (`e` even if
`p ≡ 2 (mod 3)`). -/
theorem scale_S (p : ℕ) [hp : Fact p.Prime] (h1 : p % 3 ≠ 1) (k e : ℕ) (u : ℤ) (he : e ≤ k)
    (hev : p % 3 = 2 → Even e) :
    (S 1 (-1) 1 (p ^ k) ((p : ℤ) ^ e * u)).card = p ^ e * (S 1 (-1) 1 (p ^ (k - e)) u).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + e := ⟨k - e, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases h2 : p = 3
  · subst h2
    exact_mod_cast three_scale u m e
  · have h3 : p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h0 =>
        h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    obtain ⟨f, rfl⟩ := hev h3
    rw [← two_mul]
    exact inert_scale p h3 u m f

theorem locDens_nonsplit (p : ℕ) [hp : Fact p.Prime] (h1 : p % 3 ≠ 1) (k : ℕ) (c : ℤ) :
    locDens (eisFactor p) k ((c : ℤ) : ZMod (p ^ k))
      = ((S 1 (-1) 1 (p ^ k) c).card : ℝ) / ((p : ℝ) ^ k * (p : ℝ) ^ k) := by
  have hkind : (eisFactor p).kind ≠ .split := by
    by_cases h2 : p = 3 <;> simp [eisKind, h1, h2]
  have hfil : (univ.filter fun z => (eisFactor p).norm k z = ((c : ℤ) : ZMod (p ^ k)))
      = univ.filter fun z : ZMod (p ^ k) × ZMod (p ^ k) =>
        z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = ((c : ℤ) : ZMod (p ^ k)) :=
    Finset.filter_congr fun z _ => by rw [eis_norm_nonsplit p h1]
  unfold locDens
  rw [if_neg hkind, hfil, card_fib_eq_S]

/-- At `p ≡ 2 (mod 3)` a class `p^e u`, `e < k` odd, `p ∤ u`, contains no norm. -/
theorem locDens_inert_odd (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (k e : ℕ) (c : ℤ)
    (he : e < k) (hodd : ¬ Even e) (hd : (p : ℤ) ^ e ∣ c) (hnd : ¬ (p : ℤ) ^ (e + 1) ∣ c) :
    locDens (eisFactor p) k ((c : ℤ) : ZMod (p ^ k)) = 0 := by
  rw [locDens_nonsplit p (by omega),
    inert_odd_S p hp3 k e c he (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)) hd hnd]
  simp

/-- `ν_p(p^e(u + p^{k-e} ℤ_p)) = p^{-e} ν_p(u + p^{k-e} ℤ_p)` for `p ∤ u`, `e < k` (`e` even if
`p ≡ 2 (mod 3)`). -/
theorem locDens_scale (p : ℕ) [hp : Fact p.Prime] (k e : ℕ) (u : ℤ) (he : e ≤ k)
    (hek : k ≠ 0 → e < k) (hu : k ≠ 0 → ¬ (p : ℤ) ∣ u) (hev : p % 3 = 2 → Even e) :
    locDens (eisFactor p) k ((((p : ℤ) ^ e * u : ℤ)) : ZMod (p ^ k))
      = eisLocal p (k - e) u / (p : ℝ) ^ e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  by_cases h1 : p % 3 = 1
  · have hkind : (eisFactor p).kind = .split := by simp [eisKind, h1]
    rw [locDens, if_pos hkind, eisLocal]
    by_cases hk : k - e = 0
    · have hk0 : k = 0 := by
        by_contra hk0
        have := hek hk0
        omega
      have he0 : e = 0 := by omega
      subst hk0
      subst he0
      simp
    · rw [if_neg hk, if_pos h1]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + e := ⟨k - e, by omega⟩
      rw [Nat.add_sub_cancel, pow_add]
      field_simp
  · have hu' : k - e ≠ 0 → ¬ (p : ℤ) ∣ u := fun h => hu (by omega)
    rw [locDens_nonsplit p h1, scale_S p h1 k e u he hev, ← locDens_eis p (k - e) u hu',
      locDens_nonsplit p h1]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + e := ⟨k - e, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_add]
    field_simp

end ArithmeticRigidity.PartII.Eis.LocalGlobal
