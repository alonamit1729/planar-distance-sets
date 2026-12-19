import Mathlib

/-!
# Counting the solutions of a binary quadratic congruence modulo a prime power

Auxiliary file for `NormKneser.lean` (Lemma `ds:lem:local` of Part II): bounds for the number of
`(a, b)` modulo `p^K` with `α a² + β ab + γ b² ≡ s`, for an anisotropic form (inert case) and for
an Eisenstein form (ramified case). Everything is elementary counting with integers.
-/

open Finset

namespace ArithmeticRigidity.PartII.NormKneserAux

/-- The solutions `(a, b)`, `0 ≤ a, b < m`, of `α a² + β ab + γ b² ≡ s` modulo `m`. -/
def S (α β γ : ℤ) (m : ℕ) (s : ℤ) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter fun z =>
    α * (z.1 : ℤ) ^ 2 + β * z.1 * z.2 + γ * (z.2 : ℤ) ^ 2 ≡ s [ZMOD m]

theorem mem_S {α β γ : ℤ} {m : ℕ} {s : ℤ} {a b : ℕ} :
    (a, b) ∈ S α β γ m s ↔
      a < m ∧ b < m ∧ α * (a : ℤ) ^ 2 + β * a * b + γ * (b : ℤ) ^ 2 ≡ s [ZMOD m] := by
  simp [S, and_assoc]

theorem eq_of_modEq_lt {m a b : ℕ} (ha : a < m) (hb : b < m) (h : (a : ℤ) ≡ b [ZMOD m]) :
    a = b :=
  Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.mp h) ha hb

theorem cop (p : ℕ) [hp : Fact p.Prime] (M : ℕ) {x : ℤ} (h : ¬ (p : ℤ) ∣ x) :
    IsCoprime ((p ^ M : ℕ) : ℤ) x := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  push_cast
  exact ((Irreducible.coprime_iff_not_dvd hpp.irreducible).2 h).pow_left

theorem natCast_mod_modEq (b m : ℕ) : ((b % m : ℕ) : ℤ) ≡ b [ZMOD m] := by
  push_cast; exact Int.mod_modEq _ _

/-- Ramified step: if `p ∣ β`, `p ∤ α` and `p ∣ s`, a solution has `p ∣ a`, and dividing by `p`
gives a solution of the form with the roles of the variables exchanged, one level down. -/
theorem ram_step (p : ℕ) [hp : Fact p.Prime] (α β γ' s' : ℤ) (hα : ¬ (p : ℤ) ∣ α)
    (hβ : (p : ℤ) ∣ β) (K : ℕ) :
    (S α β (p * γ') (p ^ (K + 1)) (p * s')).card ≤ p * (S γ' β (p * α) (p ^ K) s').card := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp0 : 0 < p := hp.out.pos
  have key : ∀ a b : ℕ, (a, b) ∈ S α β (p * γ') (p ^ (K + 1)) (p * s') → p ∣ a := by
    intro a b hz
    obtain ⟨ha, hb, h⟩ := mem_S.mp hz
    have h1 : (p : ℤ) ∣ p * s' - (α * (a : ℤ) ^ 2 + β * a * b + p * γ' * (b : ℤ) ^ 2) :=
      dvd_trans (by push_cast; exact Dvd.intro _ (pow_succ' _ _).symm) (Int.modEq_iff_dvd.mp h)
    obtain ⟨β', rfl⟩ := hβ
    have h2 : (p : ℤ) ∣ α * (a : ℤ) ^ 2 := by
      have : α * (a : ℤ) ^ 2 = p * (s' - β' * a * b - γ' * (b : ℤ) ^ 2)
          - (p * s' - (α * (a : ℤ) ^ 2 + p * β' * a * b + p * γ' * (b : ℤ) ^ 2)) := by ring
      rw [this]; exact dvd_sub (dvd_mul_right _ _) h1
    exact Int.natCast_dvd_natCast.mp (hpp.dvd_of_dvd_pow ((hpp.dvd_or_dvd h2).resolve_left hα))
  suffices hle : (S α β (p * γ') (p ^ (K + 1)) (p * s')).card
      ≤ ((S γ' β (p * α) (p ^ K) s') ×ˢ range p).card by
    rw [card_product, card_range] at hle
    rw [Nat.mul_comm]; exact hle
  refine card_le_card_of_injOn (fun z => ((z.2 % p ^ K, z.1 / p), z.2 / p ^ K)) ?_ ?_
  · rintro ⟨a, b⟩ hz
    obtain ⟨a', rfl⟩ := key a b hz
    obtain ⟨ha, hb, h⟩ := mem_S.mp hz
    simp only [mem_coe, mem_product, mem_range]
    refine ⟨mem_S.mpr ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩, ?_⟩
    · rw [Nat.mul_div_cancel_left _ hp0]
      rw [pow_succ'] at ha; exact lt_of_mul_lt_mul_left ha (Nat.zero_le _)
    · rw [Nat.mul_div_cancel_left _ hp0]
      have h3 : γ' * (b : ℤ) ^ 2 + β * b * a' + p * α * (a' : ℤ) ^ 2 ≡ s' [ZMOD ((p ^ K : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd] at h ⊢
        have : (p : ℤ) * ((p ^ K : ℕ) : ℤ)
            ∣ p * (s' - (γ' * (b : ℤ) ^ 2 + β * b * a' + p * α * (a' : ℤ) ^ 2)) := by
          convert h using 1 <;> push_cast <;> ring
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hp0.ne')).mp this
      refine Int.ModEq.trans ?_ h3
      have hb' := natCast_mod_modEq b (p ^ K)
      gcongr
    · exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hb)
  · rintro ⟨a, b⟩ hz ⟨a2, b2⟩ hz2 heq
    obtain ⟨a', rfl⟩ := key a b hz
    obtain ⟨a2', rfl⟩ := key a2 b2 hz2
    simp only [Prod.mk.injEq, Nat.mul_div_cancel_left _ hp0] at heq
    obtain ⟨⟨h1, h2⟩, h3⟩ := heq
    have : b = b2 := by rw [← Nat.div_add_mod b (p ^ K), ← Nat.div_add_mod b2 (p ^ K), h1, h3]
    rw [h2, this]

/-- Ramified, unit `s`, `p` odd: for each `b` at most two `a`. -/
theorem ram_unit_odd (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) (α β γ s : ℤ)
    (hα : ¬ (p : ℤ) ∣ α) (hβ : (p : ℤ) ∣ β) (hγ : (p : ℤ) ∣ γ) (hs : ¬ (p : ℤ) ∣ s) (M : ℕ)
    (hM : 1 ≤ M) : (S α β γ (p ^ M) s).card ≤ 2 * p ^ M := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hpM : (p : ℤ) ∣ ((p ^ M : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ (by omega)
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.natCast_dvd_natCast.mp (show ((p : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) from h)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  -- two roots with the same b
  have two : ∀ a a' b : ℕ, (a, b) ∈ S α β γ (p ^ M) s → (a', b) ∈ S α β γ (p ^ M) s →
      a = a' ∨ α * ((a : ℤ) + a') + β * b ≡ 0 [ZMOD ((p ^ M : ℕ) : ℤ)] := by
    intro a a' b hz hz'
    obtain ⟨ha, hb, h⟩ := mem_S.mp hz
    obtain ⟨ha', -, h'⟩ := mem_S.mp hz'
    have hprod : ((p ^ M : ℕ) : ℤ) ∣ ((a : ℤ) - a') * (α * ((a : ℤ) + a') + β * b) := by
      have := Int.modEq_iff_dvd.mp (h'.trans h.symm)
      convert this using 1; ring
    by_cases hd : (p : ℤ) ∣ (a : ℤ) - a'
    · left
      have hnd : ¬ (p : ℤ) ∣ α * ((a : ℤ) + a') + β * b := by
        intro hc
        have h1 : (p : ℤ) ∣ α * ((a : ℤ) + a') := by
          have := dvd_sub hc (Dvd.dvd.mul_right hβ (b : ℤ)); simpa using this
        have h3 : (p : ℤ) ∣ (a : ℤ) + a' := (hpp.dvd_or_dvd h1).resolve_left hα
        have h4 : (p : ℤ) ∣ 2 * (a : ℤ) := by
          have := dvd_add h3 hd; convert this using 1; ring
        have h5 : (p : ℤ) ∣ (a : ℤ) := (hpp.dvd_or_dvd h4).resolve_left h2
        apply hs
        have h6 : (p : ℤ) ∣ s - (α * (a : ℤ) ^ 2 + β * a * b + γ * (b : ℤ) ^ 2) :=
          dvd_trans hpM (Int.modEq_iff_dvd.mp h)
        have h7 : (p : ℤ) ∣ α * (a : ℤ) ^ 2 + β * a * b + γ * (b : ℤ) ^ 2 :=
          dvd_add (dvd_add (Dvd.dvd.mul_left (Dvd.dvd.pow h5 two_ne_zero) _)
            (Dvd.dvd.mul_right (Dvd.dvd.mul_right hβ _) _)) (Dvd.dvd.mul_right hγ _)
        have := dvd_add h6 h7; simpa using this
      have := (cop p M hnd).dvd_of_dvd_mul_right hprod
      exact (eq_of_modEq_lt ha' ha (Int.modEq_iff_dvd.mpr this)).symm
    · right
      exact (Int.modEq_zero_iff_dvd).mpr ((cop p M hd).dvd_of_dvd_mul_left hprod)
  have hfib : ∀ b ∈ (S α β γ (p ^ M) s).image Prod.snd,
      ((S α β γ (p ^ M) s).filter fun z => z.2 = b).card ≤ 2 := by
    intro b _
    by_contra hc
    rw [not_le, Finset.two_lt_card] at hc
    obtain ⟨⟨a0, b0⟩, h0, ⟨a1, b1⟩, h1, ⟨a2, b2⟩, h2', n01, n02, n12⟩ := hc
    obtain ⟨g0, e0⟩ := mem_filter.mp h0
    obtain ⟨g1, e1⟩ := mem_filter.mp h1
    obtain ⟨g2, e2⟩ := mem_filter.mp h2'
    simp only at e0 e1 e2
    subst e0 e1 e2
    clear h0 h1 h2'
    have h0 := g0
    have h1 := g1
    have h2' := g2
    have n01' : a0 ≠ a1 := fun h => n01 (by rw [h])
    have n02' : a0 ≠ a2 := fun h => n02 (by rw [h])
    have n12' : a1 ≠ a2 := fun h => n12 (by rw [h])
    have e01 := (two a0 a1 _ h0 h1).resolve_left n01'
    have e02 := (two a0 a2 _ h0 h2').resolve_left n02'
    have hd : ((p ^ M : ℕ) : ℤ) ∣ ((a2 : ℤ) - a1) * α := by
      have := Int.modEq_iff_dvd.mp (e01.trans e02.symm)
      convert this using 1; ring
    have := (cop p M hα).dvd_of_dvd_mul_right hd
    exact n12' (eq_of_modEq_lt (mem_S.mp h1).1 (mem_S.mp h2').1 (Int.modEq_iff_dvd.mpr this))
  calc (S α β γ (p ^ M) s).card ≤ 2 * ((S α β γ (p ^ M) s).image Prod.snd).card :=
        Finset.card_le_mul_card_image _ 2 hfib
    _ ≤ 2 * (range (p ^ M)).card := by
        refine Nat.mul_le_mul_left 2 (card_le_card ?_)
        intro b hb
        obtain ⟨⟨a, b'⟩, hz, rfl⟩ := mem_image.mp hb
        exact mem_range.mpr (mem_S.mp hz).2.1
    _ = 2 * p ^ M := by rw [card_range]

/-! ### `p = 2`, unit `s` -/

theorem odd_fst {α β' γ' s : ℤ} (hs : Odd s) {M a b : ℕ}
    (hz : (a, b) ∈ S α (2 * β') (2 * γ') (2 ^ (M + 1)) s) : a % 2 = 1 := by
  obtain ⟨-, -, h⟩ := mem_S.mp hz
  by_contra hc
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  have h1 : (2 : ℤ) ∣ s - (α * ((2 * k : ℕ) : ℤ) ^ 2 + 2 * β' * (2 * k : ℕ) * b + 2 * γ' * (b : ℤ) ^ 2) :=
    dvd_trans (by push_cast; exact Dvd.intro _ (pow_succ' _ _).symm) (Int.modEq_iff_dvd.mp h)
  have h2 : (2 : ℤ) ∣ s := by
    have : s = (s - (α * ((2 * k : ℕ) : ℤ) ^ 2 + 2 * β' * (2 * k : ℕ) * b + 2 * γ' * (b : ℤ) ^ 2))
        + 2 * (2 * α * (k : ℤ) ^ 2 + 2 * β' * k * b + γ' * (b : ℤ) ^ 2) := by push_cast; ring
    rw [this]; exact dvd_add h1 (dvd_mul_right _ _)
  exact (Int.not_even_iff_odd.mpr hs) (even_iff_two_dvd.mpr h2)

theorem two_pow_dvd_of_two_mul_odd {M : ℕ} {x y : ℤ} (hy : Odd y)
    (h : ((2 ^ (M + 1) : ℕ) : ℤ) ∣ 2 * (x * y)) : ((2 ^ M : ℕ) : ℤ) ∣ x := by
  have h' : (2 : ℤ) * ((2 ^ M : ℕ) : ℤ) ∣ 2 * (x * y) := by
    convert h using 1; push_cast; ring
  have h1 := (mul_dvd_mul_iff_left (two_ne_zero)).mp h'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hy' : ¬ (((2 : ℕ) : ℤ)) ∣ y := fun hc =>
    (Int.not_even_iff_odd.mpr hy) (even_iff_two_dvd.mpr (by exact_mod_cast hc))
  exact (cop 2 M hy').dvd_of_dvd_mul_right h1

theorem eq_of_div_mod {m a b : ℕ} (h1 : a / m = b / m) (h2 : ((m : ℕ) : ℤ) ∣ (a : ℤ) - b) :
    a = b := by
  have h3 : a % m = b % m := by
    have : (b : ℤ) ≡ a [ZMOD m] := Int.modEq_iff_dvd.mpr h2
    exact (Int.natCast_modEq_iff.mp this).symm
  rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, h1, h3]

/-- `p = 2`, unit `s`, `β/2` odd: for each (odd) `a` at most four `b`. -/
theorem two_A (α β' γ' s : ℤ) (hβ' : Odd β') (hs : Odd s) (M : ℕ) :
    (S α (2 * β') (2 * γ') (2 ^ (M + 1)) s).card ≤ 2 * 2 ^ (M + 1) := by
  suffices hle : (S α (2 * β') (2 * γ') (2 ^ (M + 1)) s).card
      ≤ (range (2 ^ M) ×ˢ (range 2 ×ˢ range 2)).card by
    simp only [card_product, card_range] at hle
    have := pow_succ 2 M; omega
  refine card_le_card_of_injOn (fun z => (z.1 / 2, (z.2 % 2, z.2 / 2 ^ M))) ?_ ?_
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb, -⟩ := mem_S.mp hz
    simp only [mem_coe, mem_product, mem_range]
    rw [pow_succ] at ha hb
    exact ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ (by norm_num),
      Nat.div_lt_of_lt_mul (by omega)⟩
  · rintro ⟨a, b⟩ hz ⟨a1, b1⟩ hz1 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨e1, e2, e3⟩ := heq
    have oa := odd_fst hs hz
    have oa1 := odd_fst hs hz1
    have : a = a1 := by omega
    subst this
    obtain ⟨-, -, h⟩ := mem_S.mp hz
    obtain ⟨-, -, h1⟩ := mem_S.mp hz1
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (b : ℤ) = b1 + 2 * j := by
      refine ⟨((b : ℤ) - b1) / 2, ?_⟩
      omega
    have hprod : ((2 ^ (M + 1) : ℕ) : ℤ) ∣ 2 * (((b : ℤ) - b1) * (γ' * (2 * b1 + 2 * j) + β' * a)) := by
      have := Int.modEq_iff_dvd.mp (h1.trans h.symm)
      convert this using 1; rw [hj]; ring
    have hodd : Odd (γ' * (2 * b1 + 2 * j) + β' * a) := by
      have : Odd (a : ℤ) := by
        rw [Int.odd_iff]; omega
      have h3 : Odd (β' * a) := hβ'.mul this
      have h4 : Even (γ' * (2 * (b1 : ℤ) + 2 * j)) := ⟨γ' * (b1 + j), by ring⟩
      exact h4.add_odd h3
    have := two_pow_dvd_of_two_mul_odd hodd hprod
    rw [eq_of_div_mod e3 this]

/-- `p = 2`, unit `s`, `4 ∣ β`: the parity of `b` is determined, and for each `b` at most four
`a`. -/
theorem two_B (α β'' γ' s : ℤ) (hα : Odd α) (hγ' : Odd γ') (hs : Odd s) (M : ℕ) :
    (S α (2 * (2 * β'')) (2 * γ') (2 ^ (M + 2)) s).card ≤ 2 * 2 ^ (M + 2) := by
  suffices hle : (S α (2 * (2 * β'')) (2 * γ') (2 ^ (M + 2)) s).card
      ≤ (range (2 ^ (M + 1)) ×ˢ (range 2 ×ˢ range 2)).card by
    simp only [card_product, card_range] at hle
    have : 2 ^ (M + 2) = 4 * 2 ^ M := by ring
    omega
  refine card_le_card_of_injOn (fun z => (z.2 / 2, (z.1 % 4 / 2, z.1 / 2 ^ (M + 1)))) ?_ ?_
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb, -⟩ := mem_S.mp hz
    simp only [mem_coe, mem_product, mem_range]
    rw [pow_succ] at ha hb
    exact ⟨Nat.div_lt_of_lt_mul (by omega), by omega, Nat.div_lt_of_lt_mul (by omega)⟩
  · rintro ⟨a, b⟩ hz ⟨a1, b1⟩ hz1 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨e1, e2, e3⟩ := heq
    have oa := odd_fst hs hz
    have oa1 := odd_fst hs hz1
    obtain ⟨-, -, h⟩ := mem_S.mp hz
    obtain ⟨-, -, h1⟩ := mem_S.mp hz1
    have h4 : ∀ a b : ℕ, a % 2 = 1 →
        α * (a : ℤ) ^ 2 + 2 * (2 * β'') * a * b + 2 * γ' * (b : ℤ) ^ 2 ≡ s [ZMOD ((2 ^ (M + 2) : ℕ) : ℤ)] →
        (4 : ℤ) ∣ s - α - 2 * γ' * (b : ℤ) ^ 2 := by
      intro a b oa h
      have h' : (4 : ℤ) ∣ s - (α * (a : ℤ) ^ 2 + 2 * (2 * β'') * a * b + 2 * γ' * (b : ℤ) ^ 2) :=
        dvd_trans (by push_cast; exact ⟨2 ^ M, by ring⟩) (Int.modEq_iff_dvd.mp h)
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (a : ℤ) = 2 * k + 1 := ⟨(a : ℤ) / 2, by omega⟩
      have : s - α - 2 * γ' * (b : ℤ) ^ 2
          = (s - (α * (a : ℤ) ^ 2 + 2 * (2 * β'') * a * b + 2 * γ' * (b : ℤ) ^ 2))
            + 4 * (α * (k ^ 2 + k) + β'' * a * b) := by rw [hk]; ring
      rw [this]; exact dvd_add h' (dvd_mul_right _ _)
    have hb : b % 2 = b1 % 2 := by
      have d1 := h4 a b oa h
      have d2 := h4 a1 b1 oa1 h1
      have d3 : (4 : ℤ) ∣ 2 * (γ' * ((b : ℤ) ^ 2 - (b1 : ℤ) ^ 2)) := by
        have := dvd_sub d2 d1; convert this using 1; ring
      have d4 : (2 : ℤ) ∣ γ' * ((b : ℤ) ^ 2 - (b1 : ℤ) ^ 2) := by
        have : (2 : ℤ) * 2 ∣ 2 * (γ' * ((b : ℤ) ^ 2 - (b1 : ℤ) ^ 2)) := by simpa using d3
        exact (mul_dvd_mul_iff_left two_ne_zero).mp this
      have d5 : Even (((b : ℤ) ^ 2 - (b1 : ℤ) ^ 2)) := by
        have := even_iff_two_dvd.mpr d4
        rcases Int.even_mul.mp this with h | h
        · exact absurd h (Int.not_even_iff_odd.mpr hγ')
        · exact h
      have d6 : Even ((b : ℤ) - b1) := by
        rw [Int.even_sub, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at d5
        exact Int.even_sub.mpr d5
      have := Int.even_iff.mp d6
      omega
    have : b = b1 := by omega
    subst this
    have ha4 : a % 4 = a1 % 4 := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (a : ℤ) = a1 + 4 * k := ⟨((a : ℤ) - a1) / 4, by omega⟩
    have hprod : ((2 ^ (M + 1 + 1) : ℕ) : ℤ)
        ∣ 2 * (((a : ℤ) - a1) * (α * (a1 + 2 * k) + 2 * β'' * b)) := by
      have := Int.modEq_iff_dvd.mp (h1.trans h.symm)
      convert this using 1; rw [hk]; ring
    have hodd : Odd (α * ((a1 : ℤ) + 2 * k) + 2 * β'' * b) := by
      have o1 : Odd (a1 : ℤ) := by rw [Int.odd_iff]; omega
      have o2 : Odd ((a1 : ℤ) + 2 * k) := o1.add_even ⟨k, by ring⟩
      exact (hα.mul o2).add_even ⟨β'' * b, by ring⟩
    have h5 := two_pow_dvd_of_two_mul_odd hodd hprod
    rw [eq_of_div_mod e3 h5]

/-- Ramified (Eisenstein) form `α a² + β ab + pγ' b²`, `p ∤ αγ'`, `p ∣ β`: every fibre modulo
`p^K` has at most `2 p^K` elements. -/
theorem ram_bound (p : ℕ) [hp : Fact p.Prime] : ∀ (K : ℕ) (α β γ' s : ℤ), ¬ (p : ℤ) ∣ α →
    (p : ℤ) ∣ β → ¬ (p : ℤ) ∣ γ' → (S α β (p * γ') (p ^ K) s).card ≤ 2 * p ^ K := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  intro K
  induction K with
  | zero =>
    intro α β γ' s _ _ _
    calc (S α β (p * γ') (p ^ 0) s).card ≤ (range (p ^ 0) ×ˢ range (p ^ 0)).card :=
          card_le_card (filter_subset _ _)
      _ ≤ 2 * p ^ 0 := by simp
  | succ K ih =>
    intro α β γ' s hα hβ hγ'
    by_cases hs : (p : ℤ) ∣ s
    · obtain ⟨s', rfl⟩ := hs
      refine le_trans (ram_step p α β γ' s' hα hβ K) ?_
      have := ih γ' β α s' hγ' hβ hα
      rw [pow_succ]
      calc p * (S γ' β (p * α) (p ^ K) s').card ≤ p * (2 * p ^ K) := Nat.mul_le_mul_left _ this
        _ = 2 * (p ^ K * p) := by ring
    · by_cases h2 : p = 2
      · subst h2
        have oα : Odd α := Int.not_even_iff_odd.mp fun h => hα (by exact_mod_cast even_iff_two_dvd.mp h)
        have oγ : Odd γ' := Int.not_even_iff_odd.mp fun h => hγ' (by exact_mod_cast even_iff_two_dvd.mp h)
        have os : Odd s := Int.not_even_iff_odd.mp fun h => hs (by exact_mod_cast even_iff_two_dvd.mp h)
        obtain ⟨β', rfl⟩ := hβ
        rcases Int.even_or_odd β' with he | ho
        · obtain ⟨β'', rfl⟩ := even_iff_two_dvd.mp he
          rcases K with _ | K
          · calc (S α (((2 : ℕ) : ℤ) * (2 * β'')) (((2 : ℕ) : ℤ) * γ') (2 ^ (0 + 1)) s).card
                ≤ (range (2 ^ (0 + 1)) ×ˢ range (2 ^ (0 + 1))).card :=
                  card_le_card (filter_subset _ _)
              _ ≤ 2 * 2 ^ (0 + 1) := by simp
          · exact two_B α β'' γ' s oα oγ os K
        · exact two_A α β' γ' s ho os K
      · exact ram_unit_odd p h2 α β (p * γ') s hα hβ (dvd_mul_right _ _) hs (K + 1) (by omega)

/-! ### The inert case -/

theorem aniso_field (p : ℕ) [Fact p.Prime] (t n : ZMod p)
    (hv : ∀ x : ZMod p, x ^ 2 - t * x + n ≠ 0) (a b : ZMod p)
    (h : a ^ 2 + t * a * b + n * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply hv (-a / b)
    field_simp
    linear_combination h
  subst hb
  simp at h
  exact ⟨h, rfl⟩

theorem line_card (p : ℕ) [Fact p.Prime] (u v : ZMod p) :
    (univ.filter fun w : ZMod p × ZMod p => u * w.1 + v * w.2 = 1).card ≤ p := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · subst hu hv; simp
    · calc _ ≤ (univ : Finset (ZMod p)).card :=
            card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
        _ = p := by simp [ZMod.card]
      rintro ⟨x, y⟩ h ⟨x', y'⟩ h' (e : x = x')
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h'
      subst e hu
      have : v * y = v * y' := by linear_combination h - h'
      rw [mul_left_cancel₀ hv this]
  · calc _ ≤ (univ : Finset (ZMod p)).card :=
          card_le_card_of_injOn Prod.snd (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
      _ = p := by simp [ZMod.card]
    rintro ⟨x, y⟩ h ⟨x', y'⟩ h' (e : y = y')
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    subst e
    have : u * x = u * x' := by linear_combination h - h'
    rw [mul_left_cancel₀ hu this]

/-- An anisotropic conic over `𝔽_p` has at most `p + 1` points. -/
theorem conic_card (p : ℕ) [Fact p.Prime] (t n s : ZMod p)
    (hv : ∀ x : ZMod p, x ^ 2 - t * x + n ≠ 0) :
    (univ.filter fun z : ZMod p × ZMod p => z.1 ^ 2 + t * z.1 * z.2 + n * z.2 ^ 2 = s).card
      ≤ p + 1 := by
  set T := univ.filter fun z : ZMod p × ZMod p => z.1 ^ 2 + t * z.1 * z.2 + n * z.2 ^ 2 = s
    with hT
  by_cases hne : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  obtain ⟨⟨a0, b0⟩, hP⟩ := hne
  have hP' : a0 ^ 2 + t * a0 * b0 + n * b0 ^ 2 = s := by simpa [hT] using hP
  set u := 2 * a0 + t * b0 with hu
  set v := t * a0 + 2 * n * b0 with hv'
  have fact : ∀ a b : ZMod p, (a, b) ∈ T.erase (a0, b0) →
      u * (a - a0) + v * (b - b0)
        = -((a - a0) ^ 2 + t * (a - a0) * (b - b0) + n * (b - b0) ^ 2) ∧
      u * (a - a0) + v * (b - b0) ≠ 0 := by
    intro a b hz
    obtain ⟨hne, hz⟩ := mem_erase.mp hz
    have hz' : a ^ 2 + t * a * b + n * b ^ 2 = s := by simpa [hT] using hz
    have h1 : u * (a - a0) + v * (b - b0)
        = -((a - a0) ^ 2 + t * (a - a0) * (b - b0) + n * (b - b0) ^ 2) := by
      rw [hu, hv']; linear_combination hz' - hP'
    refine ⟨h1, ?_⟩
    rw [h1, neg_ne_zero]
    intro h0
    obtain ⟨e1, e2⟩ := aniso_field p t n hv _ _ h0
    exact hne (by rw [sub_eq_zero.mp e1, sub_eq_zero.mp e2])
  have key : (T.erase (a0, b0)).card
      ≤ (univ.filter fun w : ZMod p × ZMod p => u * w.1 + v * w.2 = 1).card := by
    refine card_le_card_of_injOn (fun z => ((z.1 - a0) / (u * (z.1 - a0) + v * (z.2 - b0)),
      (z.2 - b0) / (u * (z.1 - a0) + v * (z.2 - b0)))) ?_ ?_
    · rintro ⟨a, b⟩ hz
      obtain ⟨-, h0⟩ := fact a b hz
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      field_simp
    · rintro ⟨a, b⟩ hz ⟨a', b'⟩ hz' heq
      obtain ⟨h1, h0⟩ := fact a b hz
      obtain ⟨h1', h0'⟩ := fact a' b' hz'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2⟩ := heq
      generalize hl : u * (a - a0) + v * (b - b0) = l at *
      generalize hl' : u * (a' - a0) + v * (b' - b0) = l' at *
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (a' - a0) / l' := ⟨_, rfl⟩
      obtain ⟨φ, hφ⟩ : ∃ φ, φ = (b' - b0) / l' := ⟨_, rfl⟩
      rw [← hψ] at e1
      rw [← hφ] at e2
      have x1 : a - a0 = l * ψ := by rw [← e1]; field_simp
      have y1 : b - b0 = l * φ := by rw [← e2]; field_simp
      have x2 : a' - a0 = l' * ψ := by rw [hψ]; field_simp
      have y2 : b' - b0 = l' * φ := by rw [hφ]; field_simp
      have q1 : l * (ψ ^ 2 + t * ψ * φ + n * φ ^ 2) = -1 := by
        apply mul_left_cancel₀ h0
        rw [x1, y1] at h1
        linear_combination h1
      have q2 : l' * (ψ ^ 2 + t * ψ * φ + n * φ ^ 2) = -1 := by
        apply mul_left_cancel₀ h0'
        rw [x2, y2] at h1'
        linear_combination h1'
      have qne : ψ ^ 2 + t * ψ * φ + n * φ ^ 2 ≠ 0 := by
        intro h; rw [h, mul_zero] at q1; exact one_ne_zero (neg_eq_zero.mp q1.symm)
      have ll : l = l' := mul_right_cancel₀ qne (q1.trans q2.symm)
      have ea : a = a' := by
        have : a - a0 = a' - a0 := by rw [x1, x2, ll]
        exact sub_left_injective this
      have eb : b = b' := by
        have : b - b0 = b' - b0 := by rw [y1, y2, ll]
        exact sub_left_injective this
      rw [ea, eb]
  have h1 := card_erase_add_one hP
  have h2 := line_card p u v
  omega

theorem card_S_eq (α β γ : ℤ) (m : ℕ) [NeZero m] (s : ℤ) :
    (S α β γ m s).card = (univ.filter fun z : ZMod m × ZMod m =>
      (α : ZMod m) * z.1 ^ 2 + β * z.1 * z.2 + γ * z.2 ^ 2 = s).card := by
  refine Finset.card_nbij' (fun z => ((z.1 : ZMod m), (z.2 : ZMod m)))
    (fun z => (z.1.val, z.2.val)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hz
    obtain ⟨-, -, h⟩ := mem_S.mp hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have := (ZMod.intCast_eq_intCast_iff _ _ m).mpr h
    push_cast at this; exact this
  · rintro ⟨x, y⟩ hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    refine mem_S.mpr ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hz
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb, -⟩ := mem_S.mp hz
    simp [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
  · rintro ⟨x, y⟩ _
    simp

theorem aniso_int (p : ℕ) [Fact p.Prime] (t n : ℤ)
    (hv : ∀ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (n : ZMod p) ≠ 0) (a b : ℤ)
    (h : (p : ℤ) ∣ a ^ 2 + t * a * b + n * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at this
  obtain ⟨e1, e2⟩ := aniso_field p _ _ hv _ _ this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp e1, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp e2⟩

section Inert

set_option linter.unusedSectionVars false

variable (p : ℕ) [hp : Fact p.Prime] (t n : ℤ)
  (an : ∀ a b : ℤ, (p : ℤ) ∣ a ^ 2 + t * a * b + n * b ^ 2 → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)

include an

theorem disc_ndvd : ¬ (p : ℤ) ∣ t ^ 2 - 4 * n := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  intro h
  obtain ⟨h1, h2⟩ := an t (-2) (by convert (dvd_neg.mpr h) using 1; ring)
  have h2' : (p : ℤ) ∣ 2 := (dvd_neg).mp h2
  have h3 : (p : ℤ) ∣ n ^ 2 + t * n * 1 + n * 1 ^ 2 := by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Int.even_mul_succ_self n)
    have : n ^ 2 + t * n * 1 + n * 1 ^ 2 = 2 * k + t * n := by linear_combination hk
    rw [this]; exact dvd_add (h2'.mul_right _) (h1.mul_right _)
  exact hpp.not_dvd_one (an n 1 h3).2

/-- A solution modulo `p^(K+2)` of a value divisible by `p` has both coordinates divisible
by `p`. -/
theorem inert_dvd {K : ℕ} {s : ℤ} (hs : (p : ℤ) ∣ s) {a b : ℕ}
    (hz : (a, b) ∈ S 1 t n (p ^ (K + 1)) s) : p ∣ a ∧ p ∣ b := by
  obtain ⟨-, -, h⟩ := mem_S.mp hz
  have h1 : (p : ℤ) ∣ s - (1 * (a : ℤ) ^ 2 + t * a * b + n * (b : ℤ) ^ 2) :=
    dvd_trans (by push_cast; exact Dvd.intro _ (pow_succ' _ _).symm) (Int.modEq_iff_dvd.mp h)
  have h2 : (p : ℤ) ∣ (a : ℤ) ^ 2 + t * a * b + n * (b : ℤ) ^ 2 := by
    have := dvd_sub hs h1; convert this using 1; ring
  obtain ⟨e1, e2⟩ := an _ _ h2
  exact ⟨Int.natCast_dvd_natCast.mp e1, Int.natCast_dvd_natCast.mp e2⟩

theorem inert_div (s' : ℤ) (K : ℕ) :
    (S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * s')).card ≤ p ^ 2 * (S 1 t n (p ^ K) s').card := by
  have hp0 : 0 < p := hp.out.pos
  suffices hle : (S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * s')).card
      ≤ ((S 1 t n (p ^ K) s') ×ˢ (range p ×ˢ range p)).card by
    simp only [card_product, card_range] at hle
    have e : p ^ 2 = p * p := pow_two p
    rw [e, Nat.mul_comm]; exact hle
  have key : ∀ a b : ℕ, (a, b) ∈ S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * s') → p ∣ a ∧ p ∣ b :=
    fun a b hz => inert_dvd p t n an (K := K + 1) (Dvd.intro _ (by ring : (p : ℤ) * (p * s') = _)) hz
  refine card_le_card_of_injOn (fun z => ((z.1 / p % p ^ K, z.2 / p % p ^ K),
    (z.1 / p / p ^ K, z.2 / p / p ^ K))) ?_ ?_
  · rintro ⟨a, b⟩ hz
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := key a b hz
    obtain ⟨ha, hb, h⟩ := mem_S.mp hz
    have e : p ^ (K + 2) = p * (p ^ K * p) := by ring
    rw [e] at ha hb
    have ha' : a' < p ^ K * p := lt_of_mul_lt_mul_left ha (Nat.zero_le _)
    have hb' : b' < p ^ K * p := lt_of_mul_lt_mul_left hb (Nat.zero_le _)
    simp only [mem_coe, mem_product, mem_range, Nat.mul_div_cancel_left _ hp0]
    refine ⟨mem_S.mpr ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), ?_⟩,
      Nat.div_lt_of_lt_mul ha', Nat.div_lt_of_lt_mul hb'⟩
    have h3 : 1 * (a' : ℤ) ^ 2 + t * a' * b' + n * (b' : ℤ) ^ 2 ≡ s' [ZMOD ((p ^ K : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd] at h ⊢
      have : (p : ℤ) ^ 2 * ((p ^ K : ℕ) : ℤ)
          ∣ (p : ℤ) ^ 2 * (s' - (1 * (a' : ℤ) ^ 2 + t * a' * b' + n * (b' : ℤ) ^ 2)) := by
        convert h using 1 <;> push_cast <;> ring
      exact (mul_dvd_mul_iff_left (by positivity)).mp this
    refine Int.ModEq.trans ?_ h3
    have h1 := natCast_mod_modEq a' (p ^ K)
    have h2 := natCast_mod_modEq b' (p ^ K)
    gcongr
  · rintro ⟨a, b⟩ hz ⟨a2, b2⟩ hz2 heq
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := key a b hz
    obtain ⟨⟨a2', rfl⟩, ⟨b2', rfl⟩⟩ := key a2 b2 hz2
    simp only [Prod.mk.injEq, Nat.mul_div_cancel_left _ hp0] at heq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := heq
    have e1 : a' = a2' := by
      rw [← Nat.div_add_mod a' (p ^ K), ← Nat.div_add_mod a2' (p ^ K), h1, h3]
    have e2 : b' = b2' := by
      rw [← Nat.div_add_mod b' (p ^ K), ← Nat.div_add_mod b2' (p ^ K), h2, h4]
    rw [e1, e2]

theorem inert_empty (s : ℤ) (hs : (p : ℤ) ∣ s) (hs2 : ¬ (p : ℤ) ^ 2 ∣ s) (K : ℕ) :
    (S 1 t n (p ^ (K + 2)) s).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hz
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inert_dvd p t n an (K := K + 1) hs hz
  obtain ⟨-, -, h⟩ := mem_S.mp hz
  apply hs2
  have h1 : (p : ℤ) ^ 2 ∣ s - (1 * ((p * a' : ℕ) : ℤ) ^ 2 + t * (p * a' : ℕ) * (p * b' : ℕ)
      + n * ((p * b' : ℕ) : ℤ) ^ 2) :=
    dvd_trans (by push_cast; exact ⟨(p : ℤ) ^ K, by ring⟩) (Int.modEq_iff_dvd.mp h)
  have : s = (s - (1 * ((p * a' : ℕ) : ℤ) ^ 2 + t * (p * a' : ℕ) * (p * b' : ℕ)
      + n * ((p * b' : ℕ) : ℤ) ^ 2))
      + (p : ℤ) ^ 2 * ((a' : ℤ) ^ 2 + t * a' * b' + n * (b' : ℤ) ^ 2) := by push_cast; ring
  rw [this]; exact dvd_add h1 (dvd_mul_right _ _)

/-- Hensel lifting: over each solution modulo `p^(K+1)` of a unit value there are at most `p`
solutions modulo `p^(K+2)`. -/
theorem inert_lift (s : ℤ) (hs : ¬ (p : ℤ) ∣ s) (K : ℕ) :
    (S 1 t n (p ^ (K + 2)) s).card ≤ p * (S 1 t n (p ^ (K + 1)) s).card := by
  classical
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp0 : 0 < p := hp.out.pos
  have hD := disc_ndvd p t n an
  suffices hle : (S 1 t n (p ^ (K + 2)) s).card
      ≤ ((S 1 t n (p ^ (K + 1)) s) ×ˢ range p).card by
    rw [card_product, card_range] at hle
    rw [Nat.mul_comm]; exact hle
  have red : ∀ a b : ℕ, (a, b) ∈ S 1 t n (p ^ (K + 2)) s →
      (a % p ^ (K + 1), b % p ^ (K + 1)) ∈ S 1 t n (p ^ (K + 1)) s := by
    intro a b hz
    obtain ⟨ha, hb, h⟩ := mem_S.mp hz
    refine mem_S.mpr ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), ?_⟩
    have h3 : 1 * (a : ℤ) ^ 2 + t * a * b + n * (b : ℤ) ^ 2 ≡ s [ZMOD ((p ^ (K + 1) : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd] at h ⊢
      exact dvd_trans (by push_cast; exact ⟨p, by ring⟩) h
    refine Int.ModEq.trans ?_ h3
    have h1 := natCast_mod_modEq a (p ^ (K + 1))
    have h2 := natCast_mod_modEq b (p ^ (K + 1))
    gcongr
  refine card_le_card_of_injOn (fun z => ((z.1 % p ^ (K + 1), z.2 % p ^ (K + 1)),
    if (p : ℤ) ∣ 2 * ((z.1 % p ^ (K + 1) : ℕ) : ℤ) + t * ((z.2 % p ^ (K + 1) : ℕ) : ℤ)
    then z.1 / p ^ (K + 1) else z.2 / p ^ (K + 1))) ?_ ?_
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb, h⟩ := mem_S.mp hz
    have e : p ^ (K + 2) = p ^ (K + 1) * p := by ring
    rw [e] at ha hb
    simp only [mem_coe, mem_product, mem_range]
    refine ⟨red a b hz, ?_⟩
    split_ifs
    · exact Nat.div_lt_of_lt_mul ha
    · exact Nat.div_lt_of_lt_mul hb
  · rintro ⟨a, b⟩ hz ⟨a', b'⟩ hz' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨ea, eb⟩, e3⟩ := heq
    have hr := red a b hz
    obtain ⟨ha, hb, h⟩ := mem_S.mp hz
    obtain ⟨ha', hb', h'⟩ := mem_S.mp hz'
    obtain ⟨-, -, h0⟩ := mem_S.mp hr
    have e : p ^ (K + 2) = p ^ (K + 1) * p := by ring
    rw [e] at ha hb ha' hb'
    have xa := Nat.div_lt_of_lt_mul ha
    have xb := Nat.div_lt_of_lt_mul hb
    have xa' := Nat.div_lt_of_lt_mul ha'
    have xb' := Nat.div_lt_of_lt_mul hb'
    have da := Nat.mod_add_div a (p ^ (K + 1))
    have db := Nat.mod_add_div b (p ^ (K + 1))
    have da' := Nat.mod_add_div a' (p ^ (K + 1))
    have db' := Nat.mod_add_div b' (p ^ (K + 1))
    rw [← ea] at da' e3
    rw [← eb] at db' e3
    generalize a % p ^ (K + 1) = a0 at *
    generalize b % p ^ (K + 1) = b0 at *
    generalize a / p ^ (K + 1) = x at *
    generalize b / p ^ (K + 1) = y at *
    generalize a' / p ^ (K + 1) = x' at *
    generalize b' / p ^ (K + 1) = y' at *
    subst da db da' db'
    -- the linearised congruence
    have lin : (p : ℤ) ∣ (2 * (a0 : ℤ) + t * b0) * ((x : ℤ) - x')
        + (t * a0 + 2 * n * b0) * ((y : ℤ) - y') := by
      have hd := Int.modEq_iff_dvd.mp (h'.trans h.symm)
      have : (p : ℤ) * ((p : ℤ) ^ (K + 1)) ∣ (p : ℤ) ^ (K + 1) * ((2 * (a0 : ℤ) + t * b0) * ((x : ℤ) - x')
          + (t * a0 + 2 * n * b0) * ((y : ℤ) - y')) := by
        have e2 : (p : ℤ) ^ (K + 1) * ((2 * (a0 : ℤ) + t * b0) * ((x : ℤ) - x')
            + (t * a0 + 2 * n * b0) * ((y : ℤ) - y'))
            = (1 * ((a0 + p ^ (K + 1) * x : ℕ) : ℤ) ^ 2 + t * (a0 + p ^ (K + 1) * x : ℕ) * (b0 + p ^ (K + 1) * y : ℕ)
                + n * ((b0 + p ^ (K + 1) * y : ℕ) : ℤ) ^ 2
              - (1 * ((a0 + p ^ (K + 1) * x' : ℕ) : ℤ) ^ 2 + t * (a0 + p ^ (K + 1) * x' : ℕ) * (b0 + p ^ (K + 1) * y' : ℕ)
                + n * ((b0 + p ^ (K + 1) * y' : ℕ) : ℤ) ^ 2))
              - (p : ℤ) * (p : ℤ) ^ (K + 1) * ((p : ℤ) ^ K * (((x : ℤ) ^ 2 - (x' : ℤ) ^ 2)
                + t * ((x : ℤ) * y - (x' : ℤ) * y') + n * ((y : ℤ) ^ 2 - (y' : ℤ) ^ 2))) := by
          push_cast; ring
        rw [e2]
        refine dvd_sub ?_ (Dvd.intro _ rfl)
        convert hd using 1; push_cast; ring
      rw [mul_comm] at this
      exact (mul_dvd_mul_iff_left (by positivity)).mp this
    have nz : ¬ ((p : ℤ) ∣ 2 * (a0 : ℤ) + t * b0 ∧ (p : ℤ) ∣ t * a0 + 2 * n * b0) := by
      rintro ⟨hu, hv⟩
      have h1 : (p : ℤ) ∣ (t ^ 2 - 4 * n) * b0 := by
        have := dvd_sub (hu.mul_left t) (hv.mul_left 2); convert this using 1; ring
      have h2 : (p : ℤ) ∣ (t ^ 2 - 4 * n) * a0 := by
        have := dvd_sub (hv.mul_left t) (hu.mul_left (2 * n)); convert this using 1; ring
      have hb0 := (hpp.dvd_or_dvd h1).resolve_left hD
      have ha0 := (hpp.dvd_or_dvd h2).resolve_left hD
      apply hs
      have h6 : (p : ℤ) ∣ s - (1 * (a0 : ℤ) ^ 2 + t * a0 * b0 + n * (b0 : ℤ) ^ 2) :=
        dvd_trans (by push_cast; exact Dvd.intro _ (pow_succ' _ _).symm) (Int.modEq_iff_dvd.mp h0)
      have h7 : (p : ℤ) ∣ 1 * (a0 : ℤ) ^ 2 + t * a0 * b0 + n * (b0 : ℤ) ^ 2 :=
        dvd_add (dvd_add (Dvd.dvd.mul_left (Dvd.dvd.pow ha0 two_ne_zero) _)
          (Dvd.dvd.mul_left hb0 _)) (Dvd.dvd.mul_left (Dvd.dvd.pow hb0 two_ne_zero) _)
      have := dvd_add h6 h7; simpa using this
    have fin : ∀ {w w' : ℕ}, w < p → w' < p → (p : ℤ) ∣ (w : ℤ) - w' → w = w' := by
      intro w w' hw hw' hd
      exact (eq_of_modEq_lt hw' hw (Int.modEq_iff_dvd.mpr hd)).symm
    by_cases hu : (p : ℤ) ∣ 2 * (a0 : ℤ) + t * b0
    · simp only [hu, ↓reduceIte] at e3
      subst e3
      have hv : ¬ (p : ℤ) ∣ t * a0 + 2 * n * b0 := fun hv => nz ⟨hu, hv⟩
      simp only [sub_self, mul_zero, zero_add] at lin
      have := fin xb xb' ((hpp.dvd_or_dvd lin).resolve_left hv)
      rw [this]
    · simp only [hu, ↓reduceIte] at e3
      subst e3
      simp only [sub_self, mul_zero, add_zero] at lin
      have := fin xa xa' ((hpp.dvd_or_dvd lin).resolve_left hu)
      rw [this]

end Inert

theorem card_S_zero_le (α β γ s : ℤ) (p : ℕ) : (S α β γ (p ^ 0) s).card ≤ 1 :=
  calc (S α β γ (p ^ 0) s).card ≤ (range (p ^ 0) ×ˢ range (p ^ 0)).card :=
        card_le_card (filter_subset _ _)
    _ = 1 := by simp

/-- Inert (anisotropic) form: every fibre modulo `p^K` has at most `(p + 1) p^(K-1)` elements. -/
theorem inert_bound_S (p : ℕ) [hp : Fact p.Prime] (t n : ℤ)
    (hv : ∀ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (n : ZMod p) ≠ 0) :
    ∀ (K : ℕ) (s : ℤ), p * (S 1 t n (p ^ K) s).card ≤ (p + 1) * p ^ K := by
  have an := aniso_int p t n hv
  have hp0 : 0 < p := hp.out.pos
  intro K
  induction K using Nat.twoStepInduction with
  | zero =>
    intro s
    have := card_S_zero_le 1 t n s p
    calc p * (S 1 t n (p ^ 0) s).card ≤ p * 1 := Nat.mul_le_mul_left _ this
      _ ≤ (p + 1) * p ^ 0 := by simp
  | one =>
    intro s
    rw [pow_one]
    refine Nat.mul_le_mul_left _ ?_ |>.trans (le_of_eq (Nat.mul_comm _ _))
    rw [card_S_eq]
    have := conic_card p (t : ZMod p) (n : ZMod p) (s : ZMod p) hv
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext z
    simp
  | more K ih0 ih1 =>
    intro s
    by_cases hs : (p : ℤ) ∣ s
    · by_cases hs2 : (p : ℤ) ^ 2 ∣ s
      · obtain ⟨s', rfl⟩ := hs2
        have h1 := inert_div p t n an s' K
        have h2 := ih0 s'
        calc p * (S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * s')).card
            ≤ p * (p ^ 2 * (S 1 t n (p ^ K) s').card) := Nat.mul_le_mul_left _ h1
          _ = p ^ 2 * (p * (S 1 t n (p ^ K) s').card) := by ring
          _ ≤ p ^ 2 * ((p + 1) * p ^ K) := Nat.mul_le_mul_left _ h2
          _ = (p + 1) * p ^ (K + 2) := by ring
      · rw [inert_empty p t n an s hs hs2 K]; simp
    · have h1 := inert_lift p t n an s hs K
      have h2 := ih1 s
      calc p * (S 1 t n (p ^ (K + 2)) s).card
          ≤ p * (p * (S 1 t n (p ^ (K + 1)) s).card) := Nat.mul_le_mul_left _ h1
        _ ≤ p * ((p + 1) * p ^ (K + 1)) := Nat.mul_le_mul_left _ h2
        _ = (p + 1) * p ^ (K + 2) := by ring

/-- Inert case, as a statement about `(ℤ/p^K)²`. -/
theorem inert_fibre_bound (p : ℕ) [hp : Fact p.Prime] (t n : ℤ)
    (hv : ∀ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (n : ZMod p) ≠ 0) (K : ℕ) [NeZero (p ^ K)]
    (s : ZMod (p ^ K)) :
    p * (univ.filter fun z : ZMod (p ^ K) × ZMod (p ^ K) =>
      z.1 ^ 2 + (t : ZMod (p ^ K)) * z.1 * z.2 + (n : ZMod (p ^ K)) * z.2 ^ 2 = s).card
      ≤ (p + 1) * p ^ K := by
  have := inert_bound_S p t n hv K (s.cast : ℤ)
  rw [card_S_eq] at this
  refine le_trans (le_of_eq ?_) this
  congr 2
  ext z
  simp

/-- Ramified case, as a statement about `(ℤ/p^K)²`: if `x² - tx + n` shifted by `c` is an
Eisenstein polynomial, every fibre of `a² + t·ab + n·b²` has at most `2 p^K` elements. -/
theorem ramified_fibre_bound (p : ℕ) [hp : Fact p.Prime] (t n c : ℤ)
    (h1 : (p : ℤ) ∣ 2 * c - t) (h2 : (p : ℤ) ∣ c ^ 2 - t * c + n)
    (h3 : ¬ (p : ℤ) ^ 2 ∣ c ^ 2 - t * c + n) (K : ℕ) [NeZero (p ^ K)] (s : ZMod (p ^ K)) :
    (univ.filter fun z : ZMod (p ^ K) × ZMod (p ^ K) =>
      z.1 ^ 2 + (t : ZMod (p ^ K)) * z.1 * z.2 + (n : ZMod (p ^ K)) * z.2 ^ 2 = s).card
      ≤ 2 * p ^ K := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨γ', hγ'⟩ := h2
  have hγ : ¬ (p : ℤ) ∣ γ' := by
    rintro ⟨g, rfl⟩
    exact h3 ⟨g, by rw [hγ']; ring⟩
  have := ram_bound p K 1 (t - 2 * c) γ' (s.cast : ℤ) hpp.not_dvd_one
    (by rw [← dvd_neg]; convert h1 using 1; ring) hγ
  rw [card_S_eq] at this
  refine le_trans (le_of_eq ?_) this
  have hc : (((p : ℤ) * γ' : ℤ) : ZMod (p ^ K)) = (c : ZMod (p ^ K)) ^ 2 - t * c + n := by
    rw [← hγ']; push_cast; ring
  refine Finset.card_nbij' (fun z => (z.1 + c * z.2, z.2)) (fun z => (z.1 - c * z.2, z.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hz
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    rw [hc]; push_cast
    linear_combination hz
  · rintro ⟨a, b⟩ hz
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    rw [hc] at hz; push_cast at hz
    linear_combination hz
  · rintro ⟨a, b⟩ _; simp
  · rintro ⟨a, b⟩ _; simp

/-! ### The set of values (Lemma `ds:lem:local`(a)) -/

/-- The values `s`, `0 ≤ s < m`, taken by the form modulo `m`. -/
def Im (α β γ : ℤ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun s => (S α β γ m (s : ℤ)).Nonempty

theorem card_Im_eq (α β γ : ℤ) (m : ℕ) [NeZero m] :
    (Im α β γ m).card = (univ.image fun z : ZMod m × ZMod m =>
      (α : ZMod m) * z.1 ^ 2 + β * z.1 * z.2 + γ * z.2 ^ 2).card := by
  refine Finset.card_nbij' (fun s => (s : ZMod m)) (fun x => x.val) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨-, ⟨⟨a, b⟩, hz⟩⟩ := mem_filter.mp hs
    obtain ⟨-, -, h⟩ := mem_S.mp hz
    refine mem_coe.mpr (mem_image.mpr ⟨((a : ZMod m), (b : ZMod m)), mem_univ _, ?_⟩)
    have := (ZMod.intCast_eq_intCast_iff _ _ m).mpr h
    push_cast at this; exact this
  · intro x hx
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.mp hx
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ⟨(a.val, b.val), ?_⟩⟩)
    refine mem_S.mpr ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp
  · intro s hs
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hs).1)
  · intro x _
    simp

theorem card_multiples (p : ℕ) (hp0 : 0 < p) (M : ℕ) :
    ((range (p ^ (M + 1))).filter fun s => p ∣ s).card = p ^ M := by
  have : ((range (p ^ (M + 1))).filter fun s => p ∣ s) = (range (p ^ M)).image (p * ·) := by
    ext s
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hs, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      rw [pow_succ'] at hs
      exact lt_of_mul_lt_mul_left hs (Nat.zero_le _)
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hk hp0
  rw [this, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp0 h), card_range]

theorem card_nonmultiples (p : ℕ) (hp0 : 0 < p) (M : ℕ) :
    ((range (p ^ (M + 1))).filter fun s => ¬ p ∣ s).card + p ^ M = p ^ (M + 1) := by
  have := Finset.card_filter_add_card_filter_not (s := range (p ^ (M + 1))) (fun s => p ∣ s)
  rw [card_multiples p hp0 M, card_range] at this
  omega

section Inert

variable (p : ℕ) [hp : Fact p.Prime] (t n : ℤ)
  (an : ∀ a b : ℤ, (p : ℤ) ∣ a ^ 2 + t * a * b + n * b ^ 2 → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)

include an

theorem inert_div_mem {s' : ℤ} {K a b : ℕ}
    (hz : (a, b) ∈ S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * s')) :
    (a / p % p ^ K, b / p % p ^ K) ∈ S 1 t n (p ^ K) s' := by
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ :=
    inert_dvd p t n an (K := K + 1) (Dvd.intro _ (by ring : (p : ℤ) * (p * s') = _)) hz
  obtain ⟨ha, hb, h⟩ := mem_S.mp hz
  simp only [Nat.mul_div_cancel_left _ hp0]
  refine mem_S.mpr ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), ?_⟩
  have h3 : 1 * (a' : ℤ) ^ 2 + t * a' * b' + n * (b' : ℤ) ^ 2 ≡ s' [ZMOD ((p ^ K : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at h ⊢
    have : (p : ℤ) ^ 2 * ((p ^ K : ℕ) : ℤ)
        ∣ (p : ℤ) ^ 2 * (s' - (1 * (a' : ℤ) ^ 2 + t * a' * b' + n * (b' : ℤ) ^ 2)) := by
      convert h using 1 <;> push_cast <;> ring
    exact (mul_dvd_mul_iff_left (by positivity)).mp this
  refine Int.ModEq.trans ?_ h3
  have h1 := natCast_mod_modEq a' (p ^ K)
  have h2 := natCast_mod_modEq b' (p ^ K)
  gcongr

theorem inert_Im : ∀ K : ℕ, (p + 1) * (Im 1 t n (p ^ K)).card ≤ p ^ (K + 1) + (p + 1) := by
  have hp0 : 0 < p := hp.out.pos
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  intro K
  induction K using Nat.twoStepInduction with
  | zero =>
    have : (Im 1 t n (p ^ 0)).card ≤ 1 := by
      calc _ ≤ (range (p ^ 0)).card := card_le_card (filter_subset _ _)
        _ = 1 := by simp
    calc (p + 1) * (Im 1 t n (p ^ 0)).card ≤ (p + 1) * 1 := Nat.mul_le_mul_left _ this
      _ ≤ p ^ (0 + 1) + (p + 1) := by omega
  | one =>
    have : (Im 1 t n (p ^ 1)).card ≤ p := by
      calc _ ≤ (range (p ^ 1)).card := card_le_card (filter_subset _ _)
        _ = p := by simp
    have e : p ^ (1 + 1) = p * p := by ring
    calc (p + 1) * (Im 1 t n (p ^ 1)).card ≤ (p + 1) * p := Nat.mul_le_mul_left _ this
      _ ≤ p ^ (1 + 1) + (p + 1) := by rw [e]; nlinarith
  | more K ih0 _ =>
    have hsub : Im 1 t n (p ^ (K + 2)) ⊆ ((range (p ^ (K + 2))).filter fun s => ¬ p ∣ s)
        ∪ ((Im 1 t n (p ^ (K + 2))).filter fun s => p ∣ s) := by
      intro s hs
      by_cases h : p ∣ s
      · exact mem_union_right _ (mem_filter.mpr ⟨hs, h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hs).1, h⟩)
    have hB : ((Im 1 t n (p ^ (K + 2))).filter fun s => p ∣ s).card ≤ (Im 1 t n (p ^ K)).card := by
      have p2 : ∀ s ∈ (Im 1 t n (p ^ (K + 2))).filter fun s => p ∣ s, p ^ 2 ∣ s := by
        intro s hs
        obtain ⟨hs, hd⟩ := mem_filter.mp hs
        obtain ⟨-, hne⟩ := mem_filter.mp hs
        by_contra hc
        have := inert_empty p t n an (s : ℤ) (Int.natCast_dvd_natCast.mpr hd)
          (fun h => hc (by exact_mod_cast h)) K
        rw [card_eq_zero] at this
        rw [this] at hne
        exact Finset.not_nonempty_empty hne
      refine card_le_card_of_injOn (fun s => s / p ^ 2) ?_ ?_
      · intro s hs
        obtain ⟨s', rfl⟩ := p2 s hs
        obtain ⟨hs, -⟩ := mem_filter.mp hs
        obtain ⟨hr, ⟨⟨a, b⟩, hz⟩⟩ := mem_filter.mp hs
        have hlt : s' < p ^ K := by
          have := mem_range.mp hr
          have e : p ^ (K + 2) = p ^ 2 * p ^ K := by ring
          rw [e] at this
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        simp only [Nat.mul_div_cancel_left _ (pow_pos hp0 2)]
        have hz' : (a, b) ∈ S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * (s' : ℤ)) := by
          convert hz using 2; push_cast; ring
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hlt,
          ⟨(a / p % p ^ K, b / p % p ^ K), inert_div_mem p t n an hz'⟩⟩)
      · intro s hs s2 hs2 heq
        obtain ⟨s', rfl⟩ := p2 s hs
        obtain ⟨s2', rfl⟩ := p2 s2 hs2
        simp only [Nat.mul_div_cancel_left _ (pow_pos hp0 2)] at heq
        rw [heq]
    have hA := card_nonmultiples p hp0 (K + 1)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have e : p ^ (K + 2 + 1) = p * p ^ (K + 1 + 1) := by ring
    have e2 : p ^ (K + 1 + 1) = p * p ^ (K + 1) := by ring
    nlinarith

end Inert

/-- Inert case: the number of norms modulo `p^K`. -/
theorem inert_image_bound (p : ℕ) [hp : Fact p.Prime] (t n : ℤ)
    (hv : ∀ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (n : ZMod p) ≠ 0) (K : ℕ) [NeZero (p ^ K)] :
    (p + 1) * (univ.image fun z : ZMod (p ^ K) × ZMod (p ^ K) =>
      z.1 ^ 2 + (t : ZMod (p ^ K)) * z.1 * z.2 + (n : ZMod (p ^ K)) * z.2 ^ 2).card
      ≤ p ^ (K + 1) + (p + 1) := by
  have := inert_Im p t n (aniso_int p t n hv) K
  rw [card_Im_eq] at this
  refine le_trans (le_of_eq ?_) this
  congr 3
  ext z
  simp

/-! ### The split case: the number of factorisations (Lemma `ds:lem:local`(c)) -/

theorem mem_T {m : ℕ} {s : ℤ} {a b : ℕ} :
    (a, b) ∈ S 0 1 0 m s ↔ a < m ∧ b < m ∧ (a : ℤ) * b ≡ s [ZMOD m] := by
  rw [mem_S]; simp

theorem mul_unit_count (p : ℕ) [hp : Fact p.Prime] (K : ℕ) (s : ℤ) :
    ((S 0 1 0 (p ^ K) s).filter fun z => ¬ p ∣ z.2).card
      = ((range (p ^ K)).filter fun y => ¬ p ∣ y).card := by
  have hpos : 0 < p ^ K := pow_pos hp.out.pos K
  have nd : ∀ y : ℕ, ¬ p ∣ y → ¬ (p : ℤ) ∣ (y : ℤ) := fun y h hc => h (Int.natCast_dvd_natCast.mp hc)
  apply le_antisymm
  · refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨x, y⟩ hz
      obtain ⟨hz, hy⟩ := mem_filter.mp hz
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (mem_T.mp hz).2.1, hy⟩)
    · rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz' (e : y = y')
      subst e
      obtain ⟨hz, hy⟩ := mem_filter.mp (mem_coe.mp hz)
      obtain ⟨hz', -⟩ := mem_filter.mp (mem_coe.mp hz')
      obtain ⟨hx, -, h⟩ := mem_T.mp hz
      obtain ⟨hx', -, h'⟩ := mem_T.mp hz'
      have hd : ((p ^ K : ℕ) : ℤ) ∣ ((x : ℤ) - x') * y := by
        have := Int.modEq_iff_dvd.mp (h'.trans h.symm)
        convert this using 1; ring
      have := (cop p K (nd y hy)).dvd_of_dvd_mul_right hd
      rw [(eq_of_modEq_lt hx' hx (Int.modEq_iff_dvd.mpr this))]
  · have ex : ∀ y : ℕ, ¬ p ∣ y → ∃ x : ℕ, x < p ^ K ∧ (x : ℤ) * y ≡ s [ZMOD ((p ^ K : ℕ) : ℤ)] := by
      intro y hy
      have hc : Nat.Coprime y (p ^ K) :=
        Nat.Coprime.pow_right K ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hy).symm
      obtain ⟨w, hw⟩ := Int.mod_coprime hc
      have hne : ((p ^ K : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
      have h0 : 0 ≤ (w * s) % ((p ^ K : ℕ) : ℤ) := Int.emod_nonneg _ hne
      refine ⟨((w * s) % ((p ^ K : ℕ) : ℤ)).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos (w * s) (show (0 : ℤ) < ((p ^ K : ℕ) : ℤ) by exact_mod_cast hpos)
        omega
      · rw [Int.toNat_of_nonneg h0]
        have h1 : (w * s) % ((p ^ K : ℕ) : ℤ) ≡ w * s [ZMOD ((p ^ K : ℕ) : ℤ)] := Int.mod_modEq _ _
        calc (w * s) % ((p ^ K : ℕ) : ℤ) * y ≡ w * s * y [ZMOD ((p ^ K : ℕ) : ℤ)] := h1.mul_right _
          _ = (y * w) * s := by ring
          _ ≡ 1 * s [ZMOD ((p ^ K : ℕ) : ℤ)] := hw.mul_right _
          _ = s := one_mul s
    choose! g hg using ex
    refine card_le_card_of_injOn (fun y => (g y, y)) ?_ ?_
    · intro y hy
      obtain ⟨hr, hy⟩ := mem_filter.mp (mem_coe.mp hy)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_T.mpr ⟨(hg y hy).1, mem_range.mp hr, (hg y hy).2⟩, hy⟩)
    · intro y _ y' _ h
      exact (Prod.mk.inj h).2

theorem mul_nonunit_count (p : ℕ) [hp : Fact p.Prime] (K : ℕ) (s' : ℤ) :
    ((S 0 1 0 (p ^ (K + 1)) (p * s')).filter fun z => p ∣ z.2).card
      = p * (S 0 1 0 (p ^ K) s').card := by
  have hp0 : 0 < p := hp.out.pos
  have hpos : 0 < p ^ K := pow_pos hp0 K
  suffices h : ((S 0 1 0 (p ^ (K + 1)) (p * s')).filter fun z => p ∣ z.2).card
      = ((S 0 1 0 (p ^ K) s') ×ˢ range p).card by
    rw [h, card_product, card_range, Nat.mul_comm]
  refine Finset.card_nbij' (fun z => ((z.1 % p ^ K, z.2 / p), z.1 / p ^ K))
    (fun w => (w.1.1 + p ^ K * w.2, p * w.1.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hz
    obtain ⟨hz, ⟨y', rfl⟩⟩ := mem_filter.mp (mem_coe.mp hz)
    obtain ⟨hx, hy, h⟩ := mem_T.mp hz
    have e : p ^ (K + 1) = p * p ^ K := by ring
    simp only [mem_coe, mem_product, mem_range, Nat.mul_div_cancel_left _ hp0]
    refine ⟨mem_T.mpr ⟨Nat.mod_lt _ hpos, ?_, ?_⟩, ?_⟩
    · rw [e] at hy; exact lt_of_mul_lt_mul_left hy (Nat.zero_le _)
    · have h3 : (x : ℤ) * y' ≡ s' [ZMOD ((p ^ K : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd] at h ⊢
        have : (p : ℤ) * ((p ^ K : ℕ) : ℤ) ∣ p * (s' - (x : ℤ) * y') := by
          convert h using 1 <;> push_cast <;> ring
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hp0.ne')).mp this
      refine Int.ModEq.trans ?_ h3
      have h1 := natCast_mod_modEq x (p ^ K)
      gcongr
    · rw [e, Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
  · rintro ⟨⟨x0, y'⟩, j⟩ hw
    obtain ⟨hz, hj⟩ := mem_product.mp (mem_coe.mp hw)
    obtain ⟨hx, hy, h⟩ := mem_T.mp hz
    have hj := mem_range.mp hj
    have e : p ^ (K + 1) = p * p ^ K := by ring
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_T.mpr ⟨?_, ?_, ?_⟩, dvd_mul_right _ _⟩)
    · show x0 + p ^ K * j < p ^ (K + 1)
      have : p ^ K * (j + 1) ≤ p ^ K * p := Nat.mul_le_mul_left _ hj
      rw [e]; nlinarith
    · show p * y' < p ^ (K + 1)
      rw [e]; exact Nat.mul_lt_mul_of_pos_left hy hp0
    · show ((x0 + p ^ K * j : ℕ) : ℤ) * ((p * y' : ℕ) : ℤ) ≡ p * s' [ZMOD ((p ^ (K + 1) : ℕ) : ℤ)]
      rw [Int.modEq_iff_dvd] at h ⊢
      obtain ⟨q, hq⟩ := h
      refine ⟨q - j * y', ?_⟩
      push_cast at hq ⊢
      linear_combination (p : ℤ) * hq
  · rintro ⟨x, y⟩ hz
    obtain ⟨hz, hd⟩ := mem_filter.mp (mem_coe.mp hz)
    show (x % p ^ K + p ^ K * (x / p ^ K), p * (y / p)) = (x, y)
    rw [Nat.mod_add_div, Nat.mul_div_cancel' hd]
  · rintro ⟨⟨x0, y'⟩, j⟩ hw
    obtain ⟨hz, hj⟩ := mem_product.mp (mem_coe.mp hw)
    obtain ⟨hx, hy, h⟩ := mem_T.mp hz
    show (((x0 + p ^ K * j) % p ^ K, p * y' / p), (x0 + p ^ K * j) / p ^ K) = ((x0, y'), j)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mul_div_cancel_left _ hp0,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx, zero_add]

theorem split_count (p : ℕ) [hp : Fact p.Prime] : ∀ (e K : ℕ) (u : ℤ), e < K → ¬ (p : ℤ) ∣ u →
    (S 0 1 0 (p ^ K) ((p : ℤ) ^ e * u)).card = (e + 1) * (p - 1) * p ^ (K - 1) := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have nonmult : ∀ M : ℕ, ((range (p ^ (M + 1))).filter fun y => ¬ p ∣ y).card = (p - 1) * p ^ M := by
    intro M
    have := card_nonmultiples p hp0 M
    have e : p ^ (M + 1) = (p - 1) * p ^ M + p ^ M := by
      rw [hq, Nat.add_sub_cancel]; ring
    omega
  intro e
  induction e with
  | zero =>
    intro K u hK hu
    obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
    have hall : (S 0 1 0 (p ^ (M + 1)) ((p : ℤ) ^ 0 * u)).filter (fun z => ¬ p ∣ z.2)
        = S 0 1 0 (p ^ (M + 1)) ((p : ℤ) ^ 0 * u) := by
      refine filter_true_of_mem ?_
      rintro ⟨x, y⟩ hz hd
      obtain ⟨-, -, h⟩ := mem_T.mp hz
      apply hu
      have h1 : (p : ℤ) ∣ (p : ℤ) ^ 0 * u - (x : ℤ) * y :=
        dvd_trans (by push_cast; exact Dvd.intro _ (pow_succ' _ _).symm) (Int.modEq_iff_dvd.mp h)
      have h2 : (p : ℤ) ∣ (x : ℤ) * y := Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hd) _
      have := dvd_add h1 h2
      simpa using this
    rw [← hall, mul_unit_count, nonmult]
    simp
  | succ e ih =>
    intro K u hK hu
    obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have es : (p : ℤ) ^ (e + 1) * u = p * ((p : ℤ) ^ e * u) := by ring
    rw [es]
    have h1 := Finset.card_filter_add_card_filter_not
      (s := S 0 1 0 (p ^ (M' + 1 + 1)) (p * ((p : ℤ) ^ e * u))) (fun z => p ∣ z.2)
    rw [mul_nonunit_count, mul_unit_count, nonmult, ih (M' + 1) u (by omega) hu] at h1
    rw [← h1]
    simp only [Nat.add_sub_cancel]
    ring

/-- Split case, as a statement about `(ℤ/p^K)²`. -/
theorem split_fibre_card (p : ℕ) [hp : Fact p.Prime] (K e : ℕ) (he : e < K) [NeZero (p ^ K)]
    (u : (ZMod (p ^ K))ˣ) :
    (univ.filter fun z : ZMod (p ^ K) × ZMod (p ^ K) =>
      z.1 * z.2 = (p : ZMod (p ^ K)) ^ e * u).card = (e + 1) * (p - 1) * p ^ (K - 1) := by
  have hu : ¬ (p : ℤ) ∣ (((u : ZMod (p ^ K)).val : ℕ) : ℤ) := by
    intro hc
    have h1 := ZMod.val_coe_unit_coprime u
    have h2 : Nat.Coprime (u : ZMod (p ^ K)).val p :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) h1
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp h2.symm (Int.natCast_dvd_natCast.mp hc)
  have := split_count p e K _ he hu
  rw [card_S_eq] at this
  rw [← this]
  congr 1
  ext z
  simp

/-! ### The ramified case: the set of values -/

theorem ram_step_mem (p : ℕ) [hp : Fact p.Prime] (α β γ' s' : ℤ) (hα : ¬ (p : ℤ) ∣ α)
    (hβ : (p : ℤ) ∣ β) (K : ℕ) {a b : ℕ}
    (hz : (a, b) ∈ S α β (p * γ') (p ^ (K + 1)) (p * s')) :
    (b % p ^ K, a / p) ∈ S γ' β (p * α) (p ^ K) s' := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨ha, hb, h⟩ := mem_S.mp hz
  have hdvd : p ∣ a := by
    have h1 : (p : ℤ) ∣ p * s' - (α * (a : ℤ) ^ 2 + β * a * b + p * γ' * (b : ℤ) ^ 2) :=
      dvd_trans (by push_cast; exact Dvd.intro _ (pow_succ' _ _).symm) (Int.modEq_iff_dvd.mp h)
    obtain ⟨β', rfl⟩ := hβ
    have h2 : (p : ℤ) ∣ α * (a : ℤ) ^ 2 := by
      have : α * (a : ℤ) ^ 2 = p * (s' - β' * a * b - γ' * (b : ℤ) ^ 2)
          - (p * s' - (α * (a : ℤ) ^ 2 + p * β' * a * b + p * γ' * (b : ℤ) ^ 2)) := by ring
      rw [this]; exact dvd_sub (dvd_mul_right _ _) h1
    exact Int.natCast_dvd_natCast.mp (hpp.dvd_of_dvd_pow ((hpp.dvd_or_dvd h2).resolve_left hα))
  obtain ⟨a', rfl⟩ := hdvd
  refine mem_S.mpr ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left _ hp0]
    rw [pow_succ'] at ha; exact lt_of_mul_lt_mul_left ha (Nat.zero_le _)
  · rw [Nat.mul_div_cancel_left _ hp0]
    have h3 : γ' * (b : ℤ) ^ 2 + β * b * a' + p * α * (a' : ℤ) ^ 2 ≡ s' [ZMOD ((p ^ K : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd] at h ⊢
      have : (p : ℤ) * ((p ^ K : ℕ) : ℤ)
          ∣ p * (s' - (γ' * (b : ℤ) ^ 2 + β * b * a' + p * α * (a' : ℤ) ^ 2)) := by
        convert h using 1 <;> push_cast <;> ring
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hp0.ne')).mp this
    refine Int.ModEq.trans ?_ h3
    have hb' := natCast_mod_modEq b (p ^ K)
    gcongr

theorem ram_Im_step (p : ℕ) [hp : Fact p.Prime] (α β γ' : ℤ) (hα : ¬ (p : ℤ) ∣ α)
    (hβ : (p : ℤ) ∣ β) (K : ℕ) :
    (Im α β (p * γ') (p ^ (K + 1))).card
      ≤ ((Im α β (p * γ') (p ^ (K + 1))).filter fun s => ¬ p ∣ s).card
        + (Im γ' β (p * α) (p ^ K)).card := by
  have hp0 : 0 < p := hp.out.pos
  have h1 := Finset.card_filter_add_card_filter_not (s := Im α β (p * γ') (p ^ (K + 1)))
    (fun s => p ∣ s)
  have h2 : ((Im α β (p * γ') (p ^ (K + 1))).filter fun s => p ∣ s).card
      ≤ (Im γ' β (p * α) (p ^ K)).card := by
    refine card_le_card_of_injOn (fun s => s / p) ?_ ?_
    · intro s hs
      obtain ⟨hs, ⟨s', rfl⟩⟩ := mem_filter.mp (mem_coe.mp hs)
      obtain ⟨hr, ⟨⟨a, b⟩, hz⟩⟩ := mem_filter.mp hs
      have hlt : s' < p ^ K := by
        have := mem_range.mp hr
        rw [pow_succ'] at this
        exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
      have hz' : (a, b) ∈ S α β (p * γ') (p ^ (K + 1)) ((p : ℤ) * (s' : ℤ)) := by
        convert hz using 2; push_cast; ring
      simp only [Nat.mul_div_cancel_left _ hp0]
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hlt,
        ⟨(b % p ^ K, a / p), ram_step_mem p α β γ' s' hα hβ K hz'⟩⟩)
    · intro s hs s2 hs2 heq
      obtain ⟨-, ⟨s', rfl⟩⟩ := mem_filter.mp (mem_coe.mp hs)
      obtain ⟨-, ⟨s2', rfl⟩⟩ := mem_filter.mp (mem_coe.mp hs2)
      simp only [Nat.mul_div_cancel_left _ hp0] at heq
      rw [heq]
  omega

/-- `p` odd: the unit values are `α` times a square modulo `p`. -/
theorem ram_units_odd (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) (α β γ : ℤ)
    (hβ : (p : ℤ) ∣ β) (hγ : (p : ℤ) ∣ γ) (M : ℕ) :
    2 * ((Im α β γ (p ^ (M + 1))).filter fun s => ¬ p ∣ s).card ≤ (p - 1) * p ^ M := by
  have hp0 : 0 < p := hp.out.pos
  have hpodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp.out).resolve_left hodd
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp0.ne'
  set f : ℕ × ℕ → ℕ := fun x => ((α * ((x.1 + 1 : ℕ) : ℤ) ^ 2) % (p : ℤ)).toNat + p * x.2 with hf
  set D := range (p - 1) ×ˢ range (p ^ M) with hD
  have hsub : ((Im α β γ (p ^ (M + 1))).filter fun s => ¬ p ∣ s) ⊆ D.image f := by
    intro s hs
    obtain ⟨hs, hnd⟩ := mem_filter.mp hs
    obtain ⟨hr, ⟨⟨a, b⟩, hz⟩⟩ := mem_filter.mp hs
    obtain ⟨-, -, h⟩ := mem_S.mp hz
    have hmod : α * (a : ℤ) ^ 2 ≡ s [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd] at h ⊢
      have h1 : (p : ℤ) ∣ (s : ℤ) - (α * (a : ℤ) ^ 2 + β * a * b + γ * (b : ℤ) ^ 2) :=
        dvd_trans (by push_cast; exact Dvd.intro _ (pow_succ' _ _).symm) h
      have h2 : (p : ℤ) ∣ β * a * b + γ * (b : ℤ) ^ 2 :=
        dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_right hβ _) _) (Dvd.dvd.mul_right hγ _)
      have := dvd_add h1 h2
      convert this using 1; ring
    have ha0 : a % p ≠ 0 := by
      intro h0
      apply hnd
      have hpa : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 := Int.modEq_iff_dvd.mp hmod
      have h2 : (p : ℤ) ∣ α * (a : ℤ) ^ 2 := Dvd.dvd.mul_left (Dvd.dvd.pow hpa two_ne_zero) _
      have := dvd_add h1 h2
      exact Int.natCast_dvd_natCast.mp (by simpa using this)
    have halt : a % p < p := Nat.mod_lt _ hp0
    refine mem_image.mpr ⟨(a % p - 1, s / p), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr ?_⟩
      have := mem_range.mp hr
      rw [pow_succ'] at this
      exact Nat.div_lt_of_lt_mul this
    · show ((α * ((a % p - 1 + 1 : ℕ) : ℤ) ^ 2) % (p : ℤ)).toNat + p * (s / p) = s
      have e0 : a % p - 1 + 1 = a % p := by omega
      rw [e0]
      have hm2 : α * ((a % p : ℕ) : ℤ) ^ 2 ≡ s [ZMOD (p : ℤ)] := by
        refine Int.ModEq.trans ?_ hmod
        have := natCast_mod_modEq a p
        gcongr
      have e1 : (α * ((a % p : ℕ) : ℤ) ^ 2) % (p : ℤ) = ((s % p : ℕ) : ℤ) := by
        rw [hm2.eq]; push_cast; rfl
      rw [e1, Int.toNat_natCast, Nat.mod_add_div]
  have hfib : ∀ b ∈ D.image f, 2 ≤ (D.filter fun x => f x = b).card := by
    intro b hb
    obtain ⟨⟨i, j⟩, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨hi, hj⟩ := mem_product.mp hx
    have hi' := mem_range.mp hi
    have hne : (i, j) ≠ (p - 2 - i, j) := by
      intro h
      have := (Prod.mk.inj h).1
      omega
    have hpair : ({(i, j), (p - 2 - i, j)} : Finset (ℕ × ℕ)) ⊆ D.filter fun x => f x = f (i, j) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, rfl⟩
      · rw [mem_singleton.mp hx]
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), hj⟩, ?_⟩
        show ((α * ((p - 2 - i + 1 : ℕ) : ℤ) ^ 2) % (p : ℤ)).toNat + p * j
          = ((α * ((i + 1 : ℕ) : ℤ) ^ 2) % (p : ℤ)).toNat + p * j
        have e : ((p - 2 - i + 1 : ℕ) : ℤ) = (p : ℤ) - ((i + 1 : ℕ) : ℤ) := by
          have : p - 2 - i + 1 = p - (i + 1) := by omega
          rw [this, Nat.cast_sub (by omega)]
        have hm : α * ((p - 2 - i + 1 : ℕ) : ℤ) ^ 2 ≡ α * ((i + 1 : ℕ) : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
          rw [e, Int.modEq_iff_dvd]
          exact ⟨-(α * ((p : ℤ) - 2 * ((i + 1 : ℕ) : ℤ))), by ring⟩
        rw [hm.eq]
    calc 2 = ({(i, j), (p - 2 - i, j)} : Finset (ℕ × ℕ)).card := (card_pair hne).symm
      _ ≤ _ := card_le_card hpair
  calc 2 * ((Im α β γ (p ^ (M + 1))).filter fun s => ¬ p ∣ s).card
      ≤ 2 * (D.image f).card := Nat.mul_le_mul_left _ (card_le_card hsub)
    _ ≤ D.card := Finset.mul_card_image_le_card D 2 hfib
    _ = (p - 1) * p ^ M := by rw [hD, card_product, card_range, card_range]

theorem ram_Im_odd (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) : ∀ (K : ℕ) (α β γ' : ℤ),
    ¬ (p : ℤ) ∣ α → (p : ℤ) ∣ β → ¬ (p : ℤ) ∣ γ' →
    2 * (Im α β (p * γ') (p ^ K)).card ≤ p ^ K + 4 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  intro K
  induction K with
  | zero =>
    intro α β γ' _ _ _
    have : (Im α β (p * γ') (p ^ 0)).card ≤ 1 := by
      calc _ ≤ (range (p ^ 0)).card := card_le_card (filter_subset _ _)
        _ = 1 := by simp
    omega
  | succ K ih =>
    intro α β γ' hα hβ hγ'
    have h1 := ram_Im_step p α β γ' hα hβ K
    have h2 := ram_units_odd p hodd α β (p * γ') hβ (dvd_mul_right _ _) K
    have h3 := ih γ' β α hγ' hβ hα
    have e : p ^ (K + 1) = (p - 1) * p ^ K + p ^ K := by
      rw [hq, Nat.add_sub_cancel]; ring
    omega

set_option maxRecDepth 100000 in
/-- The unit values of an Eisenstein form at `2`, modulo `8` (a finite check). -/
theorem mod8 : ∀ α β' γ' a b : ZMod 8, a * 4 ≠ 0 → γ' * 4 ≠ 0 →
    (β' * 4 ≠ 0 → α * a ^ 2 + 2 * β' * a * b + 2 * γ' * b ^ 2 = α ∨
      α * a ^ 2 + 2 * β' * a * b + 2 * γ' * b ^ 2 = α + 4) ∧
    (β' * 4 = 0 → α * a ^ 2 + 2 * β' * a * b + 2 * γ' * b ^ 2 = α ∨
      α * a ^ 2 + 2 * β' * a * b + 2 * γ' * b ^ 2 = α + 2 * β' + 2 * γ') := by
  decide +kernel

/-- `p = 2`: the odd values modulo `2^(M+3)` lie in two classes modulo `8`. -/
theorem ram_units_two (α β' γ' : ℤ) (hγ' : Odd γ') (M : ℕ) :
    ((Im α (2 * β') (2 * γ') (2 ^ (M + 3))).filter fun s => ¬ 2 ∣ s).card ≤ 2 * 2 ^ M := by
  obtain ⟨r1, r2, hr⟩ : ∃ r1 r2 : ZMod 8,
      ∀ s ∈ (Im α (2 * β') (2 * γ') (2 ^ (M + 3))).filter (fun s => ¬ 2 ∣ s),
        (s : ZMod 8) = r1 ∨ (s : ZMod 8) = r2 := by
    refine ⟨(α : ZMod 8), if (β' : ZMod 8) * 4 ≠ 0 then (α : ZMod 8) + 4
      else (α : ZMod 8) + 2 * β' + 2 * γ', ?_⟩
    intro s hs
    obtain ⟨hs, hnd⟩ := mem_filter.mp hs
    obtain ⟨-, ⟨⟨a, b⟩, hz⟩⟩ := mem_filter.mp hs
    have os : Odd (s : ℤ) := by
      rw [Int.odd_iff]; omega
    have oa : a % 2 = 1 := odd_fst (M := M + 2) os hz
    obtain ⟨-, -, h⟩ := mem_S.mp hz
    have h8 : α * (a : ℤ) ^ 2 + 2 * β' * a * b + 2 * γ' * (b : ℤ) ^ 2 ≡ s [ZMOD ((8 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd] at h ⊢
      exact dvd_trans ⟨2 ^ M, by push_cast; ring⟩ h
    have hz8 := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr h8
    push_cast at hz8
    have ha4 : (a : ZMod 8) * 4 ≠ 0 := by
      have : ((a * 4 : ℕ) : ZMod 8) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; omega
      push_cast at this; exact this
    have hg4 : (γ' : ZMod 8) * 4 ≠ 0 := by
      have : ((γ' * 4 : ℤ) : ZMod 8) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        obtain ⟨k, rfl⟩ := hγ'
        omega
      push_cast at this; exact this
    obtain ⟨m1, m2⟩ := mod8 (α : ZMod 8) (β' : ZMod 8) (γ' : ZMod 8) (a : ZMod 8) (b : ZMod 8) ha4 hg4
    rw [hz8] at m1 m2
    split_ifs with hb
    · exact m1 hb
    · exact m2 (not_not.mp hb)
  suffices hle : ((Im α (2 * β') (2 * γ') (2 ^ (M + 3))).filter fun s => ¬ 2 ∣ s).card
      ≤ ((univ : Finset Bool) ×ˢ range (2 ^ M)).card by
    simpa [card_product] using hle
  refine card_le_card_of_injOn (fun s => (decide ((s : ZMod 8) = r1), s / 8)) ?_ ?_
  · intro s hs
    obtain ⟨hs, -⟩ := mem_filter.mp (mem_coe.mp hs)
    obtain ⟨hlt, -⟩ := mem_filter.mp hs
    have hlt := mem_range.mp hlt
    have e : 2 ^ (M + 3) = 8 * 2 ^ M := by ring
    rw [e] at hlt
    exact mem_coe.mpr (mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.div_lt_of_lt_mul hlt)⟩)
  · intro s hs s' hs' heq
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq
    have c1 := hr s (mem_coe.mp hs)
    have c2 := hr s' (mem_coe.mp hs')
    have hc : (s : ZMod 8) = (s' : ZMod 8) := by
      by_cases h1 : (s : ZMod 8) = r1
      · have : (s' : ZMod 8) = r1 := by
          have := e1; simp only [h1, decide_true] at this
          exact of_decide_eq_true this.symm
        rw [h1, this]
      · have h2 : ¬ (s' : ZMod 8) = r1 := by
          intro h2
          have := e1; simp only [h1, h2, decide_true, decide_false] at this
          exact Bool.false_ne_true this
        rw [c1.resolve_left h1, c2.resolve_left h2]
    have hm : s % 8 = s' % 8 := (ZMod.natCast_eq_natCast_iff' s s' 8).mp hc
    omega

/-- `p = 2`: the number of values of an Eisenstein form modulo `2^K`. -/
theorem ram_Im_two : ∀ (K : ℕ) (α β γ' : ℤ),
    ¬ ((2 : ℕ) : ℤ) ∣ α → ((2 : ℕ) : ℤ) ∣ β → ¬ ((2 : ℕ) : ℤ) ∣ γ' →
    2 * (Im α β ((2 : ℕ) * γ') (2 ^ K)).card ≤ 2 ^ K + 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have triv : ∀ (K : ℕ) (α β γ : ℤ), (Im α β γ (2 ^ K)).card ≤ 2 ^ K := fun K α β γ =>
    calc _ ≤ (range (2 ^ K)).card := card_le_card (filter_subset _ _)
      _ = 2 ^ K := card_range _
  intro K
  induction K with
  | zero =>
    intro α β γ' _ _ _
    have := triv 0 α β (((2 : ℕ) : ℤ) * γ')
    omega
  | succ K ih =>
    intro α β γ' hα hβ hγ'
    rcases K with _ | _ | M
    · have := triv (0 + 1) α β (((2 : ℕ) : ℤ) * γ')
      omega
    · have := triv (0 + 1 + 1) α β (((2 : ℕ) : ℤ) * γ')
      omega
    · have h1 := ram_Im_step 2 α β γ' hα hβ (M + 1 + 1)
      have h3 := ih γ' β α hγ' hβ hα
      have oγ : Odd γ' :=
        Int.not_even_iff_odd.mp fun h => hγ' (by exact_mod_cast even_iff_two_dvd.mp h)
      obtain ⟨β', rfl⟩ := hβ
      have h2 := ram_units_two α β' γ' oγ M
      simp only [Nat.cast_ofNat] at h1 h3 ⊢
      have e1 : 2 ^ (M + 1 + 1 + 1) = 8 * 2 ^ M := by ring
      have e2 : 2 ^ (M + 1 + 1) = 4 * 2 ^ M := by ring
      have e3 : M + 1 + 1 + 1 = M + 3 := rfl
      rw [e3] at h1 ⊢
      have e4 : 2 ^ (M + 3) = 8 * 2 ^ M := by ring
      omega

/-- Ramified case: the number of norms modulo `p^K`. -/
theorem ramified_image_bound (p : ℕ) [hp : Fact p.Prime] (t n c : ℤ)
    (h1 : (p : ℤ) ∣ 2 * c - t) (h2 : (p : ℤ) ∣ c ^ 2 - t * c + n)
    (h3 : ¬ (p : ℤ) ^ 2 ∣ c ^ 2 - t * c + n) (K : ℕ) [NeZero (p ^ K)] :
    2 * (univ.image fun z : ZMod (p ^ K) × ZMod (p ^ K) =>
      z.1 ^ 2 + (t : ZMod (p ^ K)) * z.1 * z.2 + (n : ZMod (p ^ K)) * z.2 ^ 2).card
      ≤ p ^ K + 4 := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨γ', hγ'⟩ := h2
  have hγ : ¬ (p : ℤ) ∣ γ' := by
    rintro ⟨g, rfl⟩
    exact h3 ⟨g, by rw [hγ']; ring⟩
  have hβ : (p : ℤ) ∣ t - 2 * c := by rw [← dvd_neg]; convert h1 using 1; ring
  have key : 2 * (Im 1 (t - 2 * c) (p * γ') (p ^ K)).card ≤ p ^ K + 4 := by
    by_cases h2 : p = 2
    · subst h2
      exact ram_Im_two K 1 (t - 2 * c) γ' hpp.not_dvd_one hβ hγ
    · exact ram_Im_odd p h2 K 1 (t - 2 * c) γ' hpp.not_dvd_one hβ hγ
  rw [card_Im_eq] at key
  refine le_trans (le_of_eq ?_) key
  have hc : (((p : ℤ) * γ' : ℤ) : ZMod (p ^ K)) = (c : ZMod (p ^ K)) ^ 2 - t * c + n := by
    rw [← hγ']; push_cast; ring
  congr 2
  ext s
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨(a + c * b, b), ?_⟩
    rw [hc]; push_cast; ring
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨(a - c * b, b), ?_⟩
    rw [hc]; push_cast; ring

end ArithmeticRigidity.PartII.NormKneserAux
