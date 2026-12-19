import ArithmeticRigidity.PartII.Eis.LocalGlobal
import ArithmeticRigidity.PartII.GaussDensity

/-!
# Part II for `ℤ[ω]`: the local densities at unit classes

Port of `PartII/GaussDensity.lean`. The number of solutions of `a² - ab + b² = c` modulo `p^k` for
a unit `c`: `(p+1)p^{k-1}` for `p ≡ 2 (mod 3)`; for `p₀ = 3`, `2·3^k` or `0` according to
`c ≡ 1` or `2 (mod 3)` (for every `k ≥ 1`: the conductor is `3`, so there is no exceptional level
as `k = 1` at `p = 2` for `ℤ[i]`). Hence the local densities `locDens (eisFactor p) k c` of a unit
class (`locDens_eis`), and their product is the constant of `Eis.Classical.PracharTheorem`
(`Modulus.prod_eisLocal`).

`locDens`, `normsAbove`, `card_fibre_eq_of_squeeze`, `card_castHom_fibre_mul`, `locDens_zero` do
not depend on the ring and are used from the `ℤ[i]` files. No `sorry`, no `axiom`.
-/

open Finset

namespace ArithmeticRigidity.PartII.Eis.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser
open ArithmeticRigidity.PartII.LocalGlobal (locDens locDens_zero card_fibre_eq_of_squeeze
  card_castHom_fibre_mul)

/-! ## `p ≡ 2 (mod 3)` -/

theorem norm_eq_zero_field {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (x y : ZMod p)
    (h : x ^ 2 - x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy
    apply no_root_mod p hp3 (-x * y⁻¹)
    field_simp
    linear_combination h
  subst hy
  have : x ^ 2 = 0 := by linear_combination h
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp this, rfl⟩

theorem card_fibre_inert (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 2) (k : ℕ)
    (c : ZMod (p ^ (k + 1)))
    (hc : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) c ≠ 0) :
    (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) => z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = c).card
      = (p + 1) * p ^ k := by
  classical
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set g := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) with hg
  set Ev := univ.filter fun x : ZMod (p ^ (k + 1)) => g x = 0 with hEv
  set U := univ.filter fun x : ZMod (p ^ (k + 1)) => ¬ g x = 0 with hU
  have hEvc : Ev.card = p ^ k := by
    have := card_castHom_fibre_mul (dvd_pow_self p (Nat.succ_ne_zero k)) (0 : ZMod p)
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (this.trans (pow_succ p k))
  have hUc : U.card + p ^ k = p ^ (k + 1) := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod (p ^ (k + 1))))) (fun x => g x = 0)
    rw [Finset.card_univ, ZMod.card] at this
    rw [← hEvc, add_comm]
    exact this
  have hcompl : (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
      ¬ (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 ∈ U)) = Ev ×ˢ Ev := by
    ext z
    simp only [hU, hEv, Finset.mem_filter, mem_univ, true_and, not_not, Finset.mem_product,
      map_add, map_sub, map_mul, map_pow]
    constructor
    · exact fun h => norm_eq_zero_field hp3 _ _ h
    · rintro ⟨h1, h2⟩
      rw [h1, h2]; ring
  have hT : (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
      z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 ∈ U).card + p ^ k * p ^ k = p ^ (k + 1) * p ^ (k + 1) := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)))))
      (fun z => z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 ∈ U)
    rw [hcompl, Finset.card_product, hEvc, Finset.card_univ, Fintype.card_prod, ZMod.card] at this
    exact this
  have hv : ∀ x : ZMod p, x ^ 2 - ((-1 : ℤ) : ZMod p) * x + ((1 : ℤ) : ZMod p) ≠ 0 := by
    intro x hx
    exact no_root_mod p hp3 x (by push_cast at hx; linear_combination hx)
  have hB : ∀ s ∈ U, (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
      z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = s).card ≤ (p + 1) * p ^ k := by
    intro s _
    have h := NormKneserAux.inert_fibre_bound p (-1) 1 hv (k + 1) s
    have e : (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
        z.1 ^ 2 + ((-1 : ℤ) : ZMod (p ^ (k + 1))) * z.1 * z.2
          + ((1 : ℤ) : ZMod (p ^ (k + 1))) * z.2 ^ 2 = s)
        = univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
          z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = s := Finset.filter_congr fun z _ => by
          push_cast; constructor <;> intro h <;> linear_combination h
    rw [e] at h
    exact Nat.le_of_mul_le_mul_left (h.trans (le_of_eq (by rw [pow_succ]; ring))) hp.out.pos
  refine card_fibre_eq_of_squeeze (fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
    z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) U ((p + 1) * p ^ k) hB ?_ (Finset.mem_filter.mpr ⟨mem_univ _, hc⟩)
  have e := pow_succ p k
  zify at hUc hT e ⊢
  rw [e] at hUc hT
  have e1 : (U.card : ℤ) = (p : ℤ) ^ k * p - (p : ℤ) ^ k := by linarith
  have e2 : ((univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
      z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 ∈ U).card : ℤ)
      = ((p : ℤ) ^ k * p) * ((p : ℤ) ^ k * p) - (p : ℤ) ^ k * (p : ℤ) ^ k := by linarith
  rw [e1, e2]
  apply le_of_eq; ring


/-! ## `p = 3` -/

theorem zmod3_norm_ne : ∀ u v : ZMod 3, u ^ 2 - u * v + v ^ 2 ≠ 2 := by decide

theorem card_zmod3_norm :
    (univ.filter fun w : ZMod 3 × ZMod 3 => w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2 = 1).card = 6 := by decide

theorem three_dvd (j : ℕ) : 3 ∣ 3 ^ (j + 1) := ⟨3 ^ j, by ring⟩

theorem card_fibre_three (j : ℕ) (c : ZMod (3 ^ (j + 1))) :
    (ZMod.castHom (three_dvd j) (ZMod 3) c = 1 →
      (univ.filter fun z : ZMod (3 ^ (j + 1)) × ZMod (3 ^ (j + 1)) =>
        z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = c).card = 2 * 3 ^ (j + 1)) ∧
    (ZMod.castHom (three_dvd j) (ZMod 3) c = 2 →
      (univ.filter fun z : ZMod (3 ^ (j + 1)) × ZMod (3 ^ (j + 1)) =>
        z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = c).card = 0) := by
  classical
  have : NeZero (3 ^ (j + 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set g := ZMod.castHom (three_dvd j) (ZMod 3) with hg
  have hF : ∀ a : ZMod 3, (univ.filter fun x : ZMod (3 ^ (j + 1)) => g x = a).card = 3 ^ j := by
    intro a
    have := card_castHom_fibre_mul (three_dvd j) a
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 3) (this.trans (by ring))
  constructor
  · intro hc
    set U := univ.filter fun x : ZMod (3 ^ (j + 1)) => g x = 1 with hU
    have hB : ∀ s ∈ U, (univ.filter fun z : ZMod (3 ^ (j + 1)) × ZMod (3 ^ (j + 1)) =>
        z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = s).card ≤ 2 * 3 ^ (j + 1) := by
      intro s _
      have h := NormKneserAux.ramified_fibre_bound 3 (-1) 1 1 (by norm_num) (by norm_num)
        (by norm_num) (j + 1) s
      have e : (univ.filter fun z : ZMod (3 ^ (j + 1)) × ZMod (3 ^ (j + 1)) =>
          z.1 ^ 2 + ((-1 : ℤ) : ZMod (3 ^ (j + 1))) * z.1 * z.2
            + ((1 : ℤ) : ZMod (3 ^ (j + 1))) * z.2 ^ 2 = s)
          = univ.filter fun z : ZMod (3 ^ (j + 1)) × ZMod (3 ^ (j + 1)) =>
            z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = s := Finset.filter_congr fun z _ => by
          push_cast; constructor <;> intro h <;> linear_combination h
      rw [e] at h
      exact h
    set TT := univ.filter fun z : ZMod (3 ^ (j + 1)) × ZMod (3 ^ (j + 1)) =>
      z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 ∈ U with hTT
    set W := univ.filter fun w : ZMod 3 × ZMod 3 => w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2 = 1 with hW
    have hmemTT : ∀ z, z ∈ TT ↔ (g z.1) ^ 2 - g z.1 * g z.2 + (g z.2) ^ 2 = 1 := by
      intro z
      simp only [hTT, hU, Finset.mem_filter, mem_univ, true_and, map_add, map_sub, map_mul, map_pow]
    have hsum : TT.card = ∑ w ∈ W, (TT.filter fun z => (g z.1, g z.2) = w).card :=
      Finset.card_eq_sum_card_fiberwise fun z hz =>
        Finset.mem_filter.mpr ⟨mem_univ _, (hmemTT z).mp hz⟩
    have hfib : ∀ w ∈ W, (TT.filter fun z => (g z.1, g z.2) = w).card = 3 ^ j * 3 ^ j := by
      intro w hw
      have hw' : w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2 = 1 := (Finset.mem_filter.mp hw).2
      have e : (TT.filter fun z => (g z.1, g z.2) = w)
          = (univ.filter fun x : ZMod (3 ^ (j + 1)) => g x = w.1)
            ×ˢ (univ.filter fun x : ZMod (3 ^ (j + 1)) => g x = w.2) := by
        ext z
        simp only [Finset.mem_filter, hmemTT, Finset.mem_product, mem_univ, true_and,
          Prod.ext_iff]
        constructor
        · exact fun h => h.2
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [h1, h2]; exact hw', h1, h2⟩
      rw [e, Finset.card_product, hF, hF]
    have hTc : TT.card = 6 * (3 ^ j * 3 ^ j) := by
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hW, card_zmod3_norm]
    refine card_fibre_eq_of_squeeze (fun z : ZMod (3 ^ (j + 1)) × ZMod (3 ^ (j + 1)) =>
      z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) U (2 * 3 ^ (j + 1)) hB ?_
      (Finset.mem_filter.mpr ⟨mem_univ _, hc⟩)
    rw [← hTT, hTc, hU, hF]
    apply le_of_eq; ring
  · intro hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    have h := congrArg g hz
    rw [map_add, map_sub, map_mul, map_pow, map_pow, hc] at h
    exact zmod3_norm_ne _ _ h

/-! ## The local densities of `ℤ[ω]` at unit classes -/

/-- The local density of a class `c` prime to `p` modulo `p^k` for `𝒪 = ℤ[ω]` (`1` if `k = 0`). -/
noncomputable def eisLocal (p k : ℕ) (c : ℤ) : ℝ :=
  if k = 0 then 1 else if p % 3 = 1 then 1 / (p : ℝ) ^ k
  else if p = 3 then (if (3 : ℤ) ∣ c - 1 then 2 / (3 : ℝ) ^ k else 0)
  else (1 + 1 / (p : ℝ)) / (p : ℝ) ^ k

theorem eis_norm_nonsplit (p : ℕ) [Fact p.Prime] (h : p % 3 ≠ 1) (K : ℕ)
    (z : ZMod (p ^ K) × ZMod (p ^ K)) :
    (eisFactor p).norm K z = z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 := by
  by_cases h2 : p = 3
  · simp [LocalFactor.norm, eisKind, h2]; ring
  · simp [LocalFactor.norm, eisKind, h, h2]; ring

theorem locDens_eis (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (c : ℤ)
    (hc : k ≠ 0 → ¬ (p : ℤ) ∣ c) :
    locDens (eisFactor p) k ((c : ℤ) : ZMod (p ^ k)) = eisLocal p k c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [locDens_zero]; simp [eisLocal]
  have hk0 : k ≠ 0 := hk.ne'
  have hc' := hc hk0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  by_cases h1 : p % 3 = 1
  · have hkind : (eisFactor p).kind = .split := by simp [eisKind, h1]
    rw [locDens, if_pos hkind, eisLocal, if_neg hk0, if_pos h1]
  have hkind : (eisFactor p).kind ≠ .split := by
    by_cases h2 : p = 3 <;> simp [eisKind, h1, h2]
  have hfil : (univ.filter fun z => (eisFactor p).norm k z = ((c : ℤ) : ZMod (p ^ k)))
      = univ.filter fun z : ZMod (p ^ k) × ZMod (p ^ k) =>
        z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = ((c : ℤ) : ZMod (p ^ k)) :=
    Finset.filter_congr fun z _ => by rw [eis_norm_nonsplit p h1]
  unfold locDens
  rw [if_neg hkind, hfil]
  by_cases h2 : p = 3
  · subst h2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hg : ZMod.castHom (three_dvd j) (ZMod 3) ((c : ℤ) : ZMod (3 ^ (j + 1)))
        = ((c : ℤ) : ZMod 3) := map_intCast _ c
    push_cast at hc'
    by_cases h3 : (3 : ℤ) ∣ c - 1
    · have h3c : ((c : ℤ) : ZMod 3) = 1 := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub c 1 3).mpr (by push_cast; omega)
        simpa using this
      rw [(card_fibre_three j _).1 (hg.trans h3c)]
      have e : eisLocal 3 (j + 1) c = 2 / (3 : ℝ) ^ (j + 1) := by
        rw [eisLocal, if_neg (by omega), if_neg (by norm_num), if_pos rfl, if_pos h3]
      rw [e]
      push_cast
      field_simp
    · have h3c : ((c : ℤ) : ZMod 3) = 2 := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub c 2 3).mpr (by push_cast; omega)
        simpa using this
      rw [(card_fibre_three j _).2 (hg.trans h3c)]
      have e : eisLocal 3 (j + 1) c = 0 := by
        rw [eisLocal, if_neg (by omega), if_neg (by norm_num), if_pos rfl, if_neg h3]
      rw [e]
      simp
  · have h3 : p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h0 =>
        h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hgc : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
        ((c : ℤ) : ZMod (p ^ (k + 1))) ≠ 0 := by
      rw [map_intCast]
      exact fun h => hc' ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h)
    rw [card_fibre_inert p h3 k _ hgc]
    have e : eisLocal p (k + 1) c = (1 + 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) := by
      rw [eisLocal, if_neg (by omega), if_neg h1, if_neg h2]
    rw [e]
    push_cast
    field_simp
    ring

/-! ## The product of the local densities is Prachar's constant -/

namespace Modulus

variable {r : ℕ} (Md : Modulus r)

theorem prime_dvd_m_iff (q : ℕ) (hq : q.Prime) :
    q ∣ Md.m ↔ ∃ i, Md.p i = q ∧ Md.k i ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := hq.prime.exists_mem_finset_dvd h
    have h1 := hq.dvd_of_dvd_pow hi
    have h2 := (Nat.prime_dvd_prime_iff_eq hq (Md.hp i).out).mp h1
    refine ⟨i, h2.symm, ?_⟩
    intro h0
    rw [h0, pow_zero] at hi
    exact hq.one_lt.ne' (Nat.dvd_one.mp hi)
  · rintro ⟨i, rfl, hi⟩
    exact dvd_trans (dvd_pow_self _ hi) (Finset.dvd_prod_of_mem _ (mem_univ i))

/-- The product of the local densities of a class prime to `m` is the constant of
`Eis.Classical.PracharTheorem`. -/
theorem prod_eisLocal (c : ℤ) :
    ∏ i, eisLocal (Md.p i) (Md.k i) c
      = if 3 ∣ Md.m ∧ ¬ (3 : ℤ) ∣ c - 1 then 0 else
        (if 3 ∣ Md.m then 2 else 1 : ℝ) / Md.m
          * ∏ q ∈ Md.m.primeFactors.filter (fun q => q % 3 = 2), (1 + 1 / (q : ℝ)) := by
  classical
  by_cases h0 : 3 ∣ Md.m ∧ ¬ (3 : ℤ) ∣ c - 1
  · rw [if_pos h0]
    obtain ⟨i, hi3, hik⟩ := (Md.prime_dvd_m_iff 3 Nat.prime_three).mp h0.1
    refine Finset.prod_eq_zero (mem_univ i) ?_
    rw [eisLocal, hi3, if_neg hik, if_neg (by norm_num), if_pos rfl, if_neg h0.2]
  · rw [if_neg h0]
    have key : ∀ i, eisLocal (Md.p i) (Md.k i) c
        = (if Md.p i = 3 ∧ Md.k i ≠ 0 then (2 : ℝ) else 1)
          * (if Md.k i ≠ 0 ∧ Md.p i % 3 = 2 then 1 + 1 / (Md.p i : ℝ) else 1)
          * (1 / ((Md.p i : ℝ) ^ Md.k i)) := by
      intro i
      have hp := (Md.hp i).out
      have hp0 : (0 : ℝ) < Md.p i := by exact_mod_cast hp.pos
      unfold eisLocal
      by_cases hk0 : Md.k i = 0
      · simp [hk0]
      by_cases h1 : Md.p i % 3 = 1
      · have h2 : ¬ Md.p i = 3 := by omega
        have h3 : ¬ Md.p i % 3 = 2 := by omega
        simp [hk0, h1, h2]
      by_cases h2 : Md.p i = 3
      · have h3 : ¬ Md.p i % 3 = 2 := by omega
        have h4 : (3 : ℤ) ∣ c - 1 := by
          by_contra h4
          exact h0 ⟨(Md.prime_dvd_m_iff 3 Nat.prime_three).mpr ⟨i, h2, hk0⟩, h4⟩
        rw [if_neg hk0, if_neg h1, if_pos h2, if_pos h4, if_pos ⟨h2, hk0⟩, if_neg (by tauto), h2]
        push_cast
        ring
      · have h3 : Md.p i % 3 = 2 := by
          have h0' : Md.p i % 3 ≠ 0 := fun h0' =>
            h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0')).symm
          omega
        rw [if_neg hk0, if_neg h1, if_neg h2, if_neg (by tauto), if_pos ⟨hk0, h3⟩]
        ring
    rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hA : ∏ i, (if Md.p i = 3 ∧ Md.k i ≠ 0 then (2 : ℝ) else 1)
        = (if 3 ∣ Md.m then 2 else 1 : ℝ) := by
      by_cases h3 : 3 ∣ Md.m
      · rw [if_pos h3]
        obtain ⟨i, hi3, hik⟩ := (Md.prime_dvd_m_iff 3 Nat.prime_three).mp h3
        rw [Finset.prod_eq_single i]
        · rw [if_pos ⟨hi3, hik⟩]
        · intro j _ hji
          rw [if_neg]
          rintro ⟨hj3, -⟩
          exact hji (Md.inj (hj3.trans hi3.symm))
        · intro h
          exact absurd (mem_univ i) h
      · rw [if_neg h3]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [if_neg]
        intro h
        exact h3 ((Md.prime_dvd_m_iff 3 Nat.prime_three).mpr ⟨i, h.1, h.2⟩)
    have hB : ∏ i, (if Md.k i ≠ 0 ∧ Md.p i % 3 = 2 then 1 + 1 / (Md.p i : ℝ) else 1)
        = ∏ q ∈ Md.m.primeFactors.filter (fun q => q % 3 = 2), (1 + 1 / (q : ℝ)) := by
      rw [← Finset.prod_filter]
      have himg : Md.m.primeFactors.filter (fun q => q % 3 = 2)
          = (univ.filter fun i => Md.k i ≠ 0 ∧ Md.p i % 3 = 2).image Md.p := by
        ext q
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hq, hqm, -⟩, hq3⟩
          obtain ⟨i, rfl, hi⟩ := (Md.prime_dvd_m_iff q hq).mp hqm
          exact ⟨i, ⟨hi, hq3⟩, rfl⟩
        · rintro ⟨i, ⟨hi, hq3⟩, rfl⟩
          exact ⟨⟨(Md.hp i).out, (Md.prime_dvd_m_iff _ (Md.hp i).out).mpr ⟨i, rfl, hi⟩,
            NeZero.ne _⟩, hq3⟩
      rw [himg, Finset.prod_image fun i _ j _ h => Md.inj h]
    have hC : ∏ i, (1 / ((Md.p i : ℝ) ^ Md.k i)) = 1 / (Md.m : ℝ) := by
      simp only [Finset.prod_div_distrib, Finset.prod_const_one, Modulus.m, Nat.cast_prod,
        Nat.cast_pow]
    rw [hA, hB, hC]
    ring

end Modulus

end ArithmeticRigidity.PartII.Eis.LocalGlobal
