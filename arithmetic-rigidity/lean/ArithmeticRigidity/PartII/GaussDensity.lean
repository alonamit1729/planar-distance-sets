import ArithmeticRigidity.PartII.LocalDensity

/-!
# Part II: the local densities of `ℤ[i]` at unit classes

The number of solutions of `a² + b² = c` modulo `p^k` for a unit `c` (`p ≡ 3 (mod 4)`: `(p+1)p^{k-1}`;
`p = 2`: `2` for `k = 1`, and `2^{k+1}` or `0` for `k ≥ 2` according to `c mod 4`), by a squeeze:
the upper bounds of `NormKneserAux.lean` and the total count. Hence the local densities
`locDens (gaussFactor p) k c` of a unit class (`locDens_gauss`).

No `sorry`, no `axiom`.
-/

open Finset

namespace ArithmeticRigidity.PartII.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser

/-- If every fibre of `N` over `U` has at most `B` elements and `N⁻¹(U)` has at least `|U| B`
elements, then every fibre over `U` has exactly `B` elements. -/
theorem card_fibre_eq_of_squeeze {α β : Type} [DecidableEq β] [Fintype α] (N : α → β)
    (U : Finset β) (B : ℕ) (hB : ∀ s ∈ U, (univ.filter fun z => N z = s).card ≤ B)
    (hT : U.card * B ≤ (univ.filter fun z => N z ∈ U).card) {c : β} (hc : c ∈ U) :
    (univ.filter fun z => N z = c).card = B := by
  classical
  refine le_antisymm (hB c hc) ?_
  by_contra hlt
  push Not at hlt
  have hsum : (univ.filter fun z => N z ∈ U).card
      = ∑ s ∈ U, ((univ.filter fun z => N z ∈ U).filter fun z => N z = s).card :=
    Finset.card_eq_sum_card_fiberwise (fun z hz => (Finset.mem_filter.mp hz).2)
  have hsub : ∀ s, ((univ.filter fun z => N z ∈ U).filter fun z => N z = s)
      ⊆ univ.filter fun z => N z = s := fun s z hz =>
    Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hz).2⟩
  have hlt' : ∑ s ∈ U, ((univ.filter fun z => N z ∈ U).filter fun z => N z = s).card
      < ∑ _s ∈ U, B :=
    Finset.sum_lt_sum (fun s hs => le_trans (Finset.card_le_card (hsub s)) (hB s hs))
      ⟨c, hc, lt_of_le_of_lt (Finset.card_le_card (hsub c)) hlt⟩
  rw [Finset.sum_const, smul_eq_mul] at hlt'
  omega

theorem card_castHom_fibre_mul {n d : ℕ} [NeZero n] [NeZero d] (h : d ∣ n) (s : ZMod d) :
    (univ.filter fun t : ZMod n => ZMod.castHom h (ZMod d) t = s).card * d = n := by
  have h' := card_preimage_mul (ZMod.castHom h (ZMod d)).toAddMonoidHom
    (ZMod.ringHom_surjective _) {s}
  simp only [Finset.mem_singleton, Finset.card_singleton, ZMod.card, one_mul] at h'
  exact h'

/-! ## `p ≡ 3 (mod 4)` -/

theorem sq_add_sq_eq_zero_field {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (x y : ZMod p)
    (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_contra hcon
  have hy : y ≠ 0 := by
    rintro rfl
    apply hcon
    have : x ^ 2 = 0 := by simpa using h
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp this, rfl⟩
  have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have : IsSquare (-1 : ZMod p) :=
    ⟨x * y⁻¹, by linear_combination (-(y⁻¹) ^ 2) * h + (y * y⁻¹ + 1) * hyy⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp this) hp3

theorem card_fibre_inert (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) (k : ℕ)
    (c : ZMod (p ^ (k + 1)))
    (hc : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) c ≠ 0) :
    (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) => z.1 ^ 2 + z.2 ^ 2 = c).card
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
      ¬ (z.1 ^ 2 + z.2 ^ 2 ∈ U)) = Ev ×ˢ Ev := by
    ext z
    simp only [hU, hEv, Finset.mem_filter, mem_univ, true_and, not_not, Finset.mem_product,
      map_add, map_pow]
    constructor
    · exact fun h => sq_add_sq_eq_zero_field hp3 _ _ h
    · rintro ⟨h1, h2⟩
      rw [h1, h2]; ring
  have hT : (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
      z.1 ^ 2 + z.2 ^ 2 ∈ U).card + p ^ k * p ^ k = p ^ (k + 1) * p ^ (k + 1) := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)))))
      (fun z => z.1 ^ 2 + z.2 ^ 2 ∈ U)
    rw [hcompl, Finset.card_product, hEvc, Finset.card_univ, Fintype.card_prod, ZMod.card] at this
    exact this
  have hv : ∀ x : ZMod p, x ^ 2 - ((0 : ℤ) : ZMod p) * x + ((1 : ℤ) : ZMod p) ≠ 0 := by
    intro x hx
    have h0 : x ^ 2 + 1 ^ 2 = 0 := by push_cast at hx; linear_combination hx
    exact one_ne_zero (sq_add_sq_eq_zero_field hp3 x 1 h0).2
  have hB : ∀ s ∈ U, (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
      z.1 ^ 2 + z.2 ^ 2 = s).card ≤ (p + 1) * p ^ k := by
    intro s _
    have h := NormKneserAux.inert_fibre_bound p 0 1 hv (k + 1) s
    have e : (univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
        z.1 ^ 2 + ((0 : ℤ) : ZMod (p ^ (k + 1))) * z.1 * z.2
          + ((1 : ℤ) : ZMod (p ^ (k + 1))) * z.2 ^ 2 = s)
        = univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
          z.1 ^ 2 + z.2 ^ 2 = s := Finset.filter_congr fun z _ => by simp
    rw [e] at h
    exact Nat.le_of_mul_le_mul_left (h.trans (le_of_eq (by rw [pow_succ]; ring))) hp.out.pos
  refine card_fibre_eq_of_squeeze (fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
    z.1 ^ 2 + z.2 ^ 2) U ((p + 1) * p ^ k) hB ?_ (Finset.mem_filter.mpr ⟨mem_univ _, hc⟩)
  have e := pow_succ p k
  zify at hUc hT e ⊢
  rw [e] at hUc hT
  have e1 : (U.card : ℤ) = (p : ℤ) ^ k * p - (p : ℤ) ^ k := by linarith
  have e2 : ((univ.filter fun z : ZMod (p ^ (k + 1)) × ZMod (p ^ (k + 1)) =>
      z.1 ^ 2 + z.2 ^ 2 ∈ U).card : ℤ)
      = ((p : ℤ) ^ k * p) * ((p : ℤ) ^ k * p) - (p : ℤ) ^ k * (p : ℤ) ^ k := by linarith
  rw [e1, e2]
  apply le_of_eq; ring

/-! ## `p = 2` -/

theorem zmod4_sq_ne : ∀ u v : ZMod 4, u ^ 2 + v ^ 2 ≠ 3 := by decide

theorem card_zmod4_sq :
    (univ.filter fun w : ZMod 4 × ZMod 4 => w.1 ^ 2 + w.2 ^ 2 = 1).card = 8 := by decide

theorem four_dvd (j : ℕ) : 4 ∣ 2 ^ (j + 2) := ⟨2 ^ j, by ring⟩

theorem card_fibre_two (j : ℕ) (c : ZMod (2 ^ (j + 2))) :
    (ZMod.castHom (four_dvd j) (ZMod 4) c = 1 →
      (univ.filter fun z : ZMod (2 ^ (j + 2)) × ZMod (2 ^ (j + 2)) =>
        z.1 ^ 2 + z.2 ^ 2 = c).card = 2 * 2 ^ (j + 2)) ∧
    (ZMod.castHom (four_dvd j) (ZMod 4) c = 3 →
      (univ.filter fun z : ZMod (2 ^ (j + 2)) × ZMod (2 ^ (j + 2)) =>
        z.1 ^ 2 + z.2 ^ 2 = c).card = 0) := by
  classical
  have : NeZero (2 ^ (j + 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  set g := ZMod.castHom (four_dvd j) (ZMod 4) with hg
  have hF : ∀ a : ZMod 4, (univ.filter fun x : ZMod (2 ^ (j + 2)) => g x = a).card = 2 ^ j := by
    intro a
    have := card_castHom_fibre_mul (four_dvd j) a
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) (this.trans (by ring))
  constructor
  · intro hc
    set U := univ.filter fun x : ZMod (2 ^ (j + 2)) => g x = 1 with hU
    have hB : ∀ s ∈ U, (univ.filter fun z : ZMod (2 ^ (j + 2)) × ZMod (2 ^ (j + 2)) =>
        z.1 ^ 2 + z.2 ^ 2 = s).card ≤ 2 * 2 ^ (j + 2) := by
      intro s _
      have h := NormKneserAux.ramified_fibre_bound 2 0 1 1 (by norm_num) (by norm_num)
        (by norm_num) (j + 2) s
      have e : (univ.filter fun z : ZMod (2 ^ (j + 2)) × ZMod (2 ^ (j + 2)) =>
          z.1 ^ 2 + ((0 : ℤ) : ZMod (2 ^ (j + 2))) * z.1 * z.2
            + ((1 : ℤ) : ZMod (2 ^ (j + 2))) * z.2 ^ 2 = s)
          = univ.filter fun z : ZMod (2 ^ (j + 2)) × ZMod (2 ^ (j + 2)) =>
            z.1 ^ 2 + z.2 ^ 2 = s := Finset.filter_congr fun z _ => by simp
      rw [e] at h
      exact h
    set TT := univ.filter fun z : ZMod (2 ^ (j + 2)) × ZMod (2 ^ (j + 2)) =>
      z.1 ^ 2 + z.2 ^ 2 ∈ U with hTT
    set W := univ.filter fun w : ZMod 4 × ZMod 4 => w.1 ^ 2 + w.2 ^ 2 = 1 with hW
    have hmemTT : ∀ z, z ∈ TT ↔ (g z.1) ^ 2 + (g z.2) ^ 2 = 1 := by
      intro z
      simp only [hTT, hU, Finset.mem_filter, mem_univ, true_and, map_add, map_pow]
    have hsum : TT.card = ∑ w ∈ W, (TT.filter fun z => (g z.1, g z.2) = w).card :=
      Finset.card_eq_sum_card_fiberwise fun z hz =>
        Finset.mem_filter.mpr ⟨mem_univ _, (hmemTT z).mp hz⟩
    have hfib : ∀ w ∈ W, (TT.filter fun z => (g z.1, g z.2) = w).card = 2 ^ j * 2 ^ j := by
      intro w hw
      have hw' : w.1 ^ 2 + w.2 ^ 2 = 1 := (Finset.mem_filter.mp hw).2
      have e : (TT.filter fun z => (g z.1, g z.2) = w)
          = (univ.filter fun x : ZMod (2 ^ (j + 2)) => g x = w.1)
            ×ˢ (univ.filter fun x : ZMod (2 ^ (j + 2)) => g x = w.2) := by
        ext z
        simp only [Finset.mem_filter, hmemTT, Finset.mem_product, mem_univ, true_and,
          Prod.ext_iff]
        constructor
        · exact fun h => h.2
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [h1, h2]; exact hw', h1, h2⟩
      rw [e, Finset.card_product, hF, hF]
    have hTc : TT.card = 8 * (2 ^ j * 2 ^ j) := by
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hW, card_zmod4_sq]
    refine card_fibre_eq_of_squeeze (fun z : ZMod (2 ^ (j + 2)) × ZMod (2 ^ (j + 2)) =>
      z.1 ^ 2 + z.2 ^ 2) U (2 * 2 ^ (j + 2)) hB ?_ (Finset.mem_filter.mpr ⟨mem_univ _, hc⟩)
    rw [← hTT, hTc, hU, hF]
    apply le_of_eq; ring
  · intro hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    have h := congrArg g hz
    rw [map_add, map_pow, map_pow, hc] at h
    exact zmod4_sq_ne _ _ h

theorem card_fibre_two_one' :
    (univ.filter fun z : ZMod 2 × ZMod 2 => z.1 ^ 2 + z.2 ^ 2 = 1).card = 2 := by decide

theorem card_fibre_two_one (n : ℕ) [NeZero n] (hn : n = 2) (c : ZMod n) (hc : c = 1) :
    (univ.filter fun z : ZMod n × ZMod n => z.1 ^ 2 + z.2 ^ 2 = c).card = 2 := by
  subst hn
  subst hc
  exact card_fibre_two_one'

/-! ## The local densities of `ℤ[i]` at unit classes -/

/-- The local density of a class `c` prime to `p` modulo `p^k` for `𝒪 = ℤ[i]` (`1` if `k = 0`). -/
noncomputable def gaussLocal (p k : ℕ) (c : ℤ) : ℝ :=
  if k = 0 then 1 else if p % 4 = 1 then 1 / (p : ℝ) ^ k
  else if p = 2 then (if k = 1 then 1 / 2 else if (4 : ℤ) ∣ c - 1 then 2 / (2 : ℝ) ^ k else 0)
  else (1 + 1 / (p : ℝ)) / (p : ℝ) ^ k

theorem locDens_zero (L : LocalFactor) (s : ZMod (L.p ^ 0)) : locDens L 0 s = 1 := by
  unfold locDens
  split_ifs with h
  · simp
  · have hsub : Subsingleton (ZMod (L.p ^ 0)) := by rw [pow_zero]; infer_instance
    have : (univ.filter fun z => L.norm 0 z = s) = univ :=
      Finset.filter_true_of_mem fun z _ => Subsingleton.elim _ _
    rw [this, Finset.card_univ, Fintype.card_prod, ZMod.card]
    simp

theorem gauss_norm_nonsplit (p : ℕ) [Fact p.Prime] (h : p % 4 ≠ 1) (K : ℕ)
    (z : ZMod (p ^ K) × ZMod (p ^ K)) : (gaussFactor p).norm K z = z.1 ^ 2 + z.2 ^ 2 := by
  by_cases h2 : p = 2
  · simp [LocalFactor.norm, gaussKind, h2]
  · simp [LocalFactor.norm, gaussKind, h, h2]

theorem locDens_gauss (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (c : ℤ)
    (hc : k ≠ 0 → ¬ (p : ℤ) ∣ c) :
    locDens (gaussFactor p) k ((c : ℤ) : ZMod (p ^ k)) = gaussLocal p k c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [locDens_zero]; simp [gaussLocal]
  have hk0 : k ≠ 0 := hk.ne'
  have hc' := hc hk0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  by_cases h1 : p % 4 = 1
  · have hkind : (gaussFactor p).kind = .split := by simp [gaussKind, h1]
    rw [locDens, if_pos hkind, gaussLocal, if_neg hk0, if_pos h1]
  have hkind : (gaussFactor p).kind ≠ .split := by
    by_cases h2 : p = 2 <;> simp [gaussKind, h1, h2]
  have hfil : (univ.filter fun z => (gaussFactor p).norm k z = ((c : ℤ) : ZMod (p ^ k)))
      = univ.filter fun z : ZMod (p ^ k) × ZMod (p ^ k) =>
        z.1 ^ 2 + z.2 ^ 2 = ((c : ℤ) : ZMod (p ^ k)) :=
    Finset.filter_congr fun z _ => by rw [gauss_norm_nonsplit p h1]
  unfold locDens
  rw [if_neg hkind, hfil]
  by_cases h2 : p = 2
  · subst h2
    by_cases hk1 : k = 1
    · subst hk1
      have h1c : ((c : ℤ) : ZMod (2 ^ 1)) = 1 := by
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub c 1 (2 ^ 1)).mpr (by
          push_cast at hc' ⊢
          omega)
        simpa using this
      rw [card_fibre_two_one (2 ^ 1) (by norm_num) _ h1c]
      simp [gaussLocal]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hg : ZMod.castHom (four_dvd j) (ZMod 4) ((c : ℤ) : ZMod (2 ^ (j + 2)))
          = ((c : ℤ) : ZMod 4) := map_intCast _ c
      push_cast at hc'
      by_cases h4 : (4 : ℤ) ∣ c - 1
      · have h4c : ((c : ℤ) : ZMod 4) = 1 := by
          have := (ZMod.intCast_eq_intCast_iff_dvd_sub c 1 4).mpr (by push_cast; omega)
          simpa using this
        rw [(card_fibre_two j _).1 (hg.trans h4c)]
        have e : gaussLocal 2 (j + 2) c = 2 / (2 : ℝ) ^ (j + 2) := by
          rw [gaussLocal, if_neg (by omega), if_neg (by norm_num), if_pos rfl, if_neg (by omega),
            if_pos h4]
        rw [e]
        push_cast
        field_simp
      · have h4c : ((c : ℤ) : ZMod 4) = 3 := by
          have := (ZMod.intCast_eq_intCast_iff_dvd_sub c 3 4).mpr (by push_cast; omega)
          simpa using this
        rw [(card_fibre_two j _).2 (hg.trans h4c)]
        have e : gaussLocal 2 (j + 2) c = 0 := by
          rw [gaussLocal, if_neg (by omega), if_neg (by norm_num), if_pos rfl, if_neg (by omega),
            if_neg h4]
        rw [e]
        simp
  · have h3 : p % 4 = 3 := by
      have := hp.out.eq_two_or_odd
      omega
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hgc : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
        ((c : ℤ) : ZMod (p ^ (k + 1))) ≠ 0 := by
      rw [map_intCast]
      exact fun h => hc' ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h)
    rw [card_fibre_inert p h3 k _ hgc]
    have e : gaussLocal p (k + 1) c = (1 + 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) := by
      rw [gaussLocal, if_neg (by omega), if_neg h1, if_neg h2]
    rw [e]
    push_cast
    field_simp
    ring

/-! ## The product of the local densities is Prachar's constant -/

theorem gcd_ratio (m : ℕ) : (Nat.gcd 4 m : ℝ) / (Nat.gcd 2 m) = if 4 ∣ m then 2 else 1 := by
  by_cases h4 : 4 ∣ m
  · have h2 : 2 ∣ m := dvd_trans (by norm_num) h4
    rw [if_pos h4, Nat.gcd_eq_left h4, Nat.gcd_eq_left h2]; norm_num
  · rw [if_neg h4]
    by_cases h2 : 2 ∣ m
    · have : Nat.gcd 4 m = 2 := by
        have hd := Nat.gcd_dvd_left 4 m
        have hle := Nat.le_of_dvd (by norm_num) hd
        have h2g : 2 ∣ Nat.gcd 4 m := Nat.dvd_gcd (by norm_num) h2
        have h4g : ¬ 4 ∣ Nat.gcd 4 m := fun h => h4 (dvd_trans h (Nat.gcd_dvd_right 4 m))
        generalize Nat.gcd 4 m = g at *
        interval_cases g <;> omega
      rw [this, Nat.gcd_eq_left h2]; norm_num
    · have hc2 : Nat.gcd 2 m = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
      have hc4 : Nat.gcd 4 m = 1 := by
        have : Nat.Coprime (2 ^ 2) m := Nat.Coprime.pow_left 2 hc2
        norm_num at this
        exact this
      rw [hc4, hc2]; norm_num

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

theorem four_dvd_m_iff : 4 ∣ Md.m ↔ ∃ i, Md.p i = 2 ∧ 2 ≤ Md.k i := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi2, hik⟩ := (Md.prime_dvd_m_iff 2 Nat.prime_two).mp (dvd_trans (by norm_num) h)
    refine ⟨i, hi2, ?_⟩
    have hm : Md.p i ^ Md.k i * ∏ j ∈ univ.erase i, Md.p j ^ Md.k j = Md.m :=
      Finset.mul_prod_erase univ (fun j => Md.p j ^ Md.k j) (mem_univ i)
    have hodd : Nat.Coprime (2 ^ 2) (∏ j ∈ univ.erase i, Md.p j ^ Md.k j) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hd
      obtain ⟨j, hj, hjd⟩ := Nat.prime_two.prime.exists_mem_finset_dvd hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Md.hp j).out).mp
        (Nat.prime_two.dvd_of_dvd_pow hjd)
      exact (Finset.mem_erase.mp hj).1 (Md.inj (this.symm.trans hi2.symm))
    have h' : 2 ^ 2 ∣ Md.p i ^ Md.k i * ∏ j ∈ univ.erase i, Md.p j ^ Md.k j := by
      rw [hm]; exact h
    rw [hi2] at h'
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hodd.dvd_of_dvd_mul_right h')
  · rintro ⟨i, hi2, hik⟩
    have h1 : 2 ^ 2 ∣ Md.p i ^ Md.k i := by rw [hi2]; exact pow_dvd_pow 2 hik
    exact dvd_trans h1 (Finset.dvd_prod_of_mem _ (mem_univ i))

/-- The product of the local densities of a class prime to `m` is Prachar's constant. -/
theorem prod_gaussLocal (c : ℤ) :
    ∏ i, gaussLocal (Md.p i) (Md.k i) c
      = if 4 ∣ Md.m ∧ ¬ (4 : ℤ) ∣ c - 1 then 0 else
        (Nat.gcd 4 Md.m : ℝ) / (Nat.gcd 2 Md.m * Md.m)
          * ∏ q ∈ Md.m.primeFactors.filter (fun q => q % 4 = 3), (1 + 1 / (q : ℝ)) := by
  classical
  by_cases h0 : 4 ∣ Md.m ∧ ¬ (4 : ℤ) ∣ c - 1
  · rw [if_pos h0]
    obtain ⟨i, hi2, hik⟩ := Md.four_dvd_m_iff.mp h0.1
    refine Finset.prod_eq_zero (mem_univ i) ?_
    rw [gaussLocal, hi2, if_neg (by omega), if_neg (by norm_num), if_pos rfl, if_neg (by omega),
      if_neg h0.2]
  · rw [if_neg h0]
    have key : ∀ i, gaussLocal (Md.p i) (Md.k i) c
        = (if Md.p i = 2 ∧ 2 ≤ Md.k i then (2 : ℝ) else 1)
          * (if Md.k i ≠ 0 ∧ Md.p i % 4 = 3 then 1 + 1 / (Md.p i : ℝ) else 1)
          * (1 / ((Md.p i : ℝ) ^ Md.k i)) := by
      intro i
      have hp := (Md.hp i).out
      have hp0 : (0 : ℝ) < Md.p i := by exact_mod_cast hp.pos
      unfold gaussLocal
      by_cases hk0 : Md.k i = 0
      · simp [hk0]
      by_cases h1 : Md.p i % 4 = 1
      · have h2 : ¬ Md.p i = 2 := by omega
        have h3 : ¬ Md.p i % 4 = 3 := by omega
        simp [hk0, h1, h2]
      by_cases h2 : Md.p i = 2
      · have h3 : ¬ Md.p i % 4 = 3 := by omega
        by_cases hk1 : Md.k i = 1
        · rw [if_neg hk0, if_neg h1, if_pos h2, if_pos hk1, if_neg (by omega), if_neg (by tauto),
            h2, hk1]
          norm_num
        · have hk2 : 2 ≤ Md.k i := by omega
          have h4 : (4 : ℤ) ∣ c - 1 := by
            by_contra h4
            exact h0 ⟨Md.four_dvd_m_iff.mpr ⟨i, h2, hk2⟩, h4⟩
          rw [if_neg hk0, if_neg h1, if_pos h2, if_neg hk1, if_pos h4, if_pos ⟨h2, hk2⟩,
            if_neg (by tauto), h2]
          push_cast
          ring
      · have h3 : Md.p i % 4 = 3 := by
          have := hp.eq_two_or_odd
          omega
        rw [if_neg hk0, if_neg h1, if_neg h2, if_neg (by tauto), if_pos ⟨hk0, h3⟩]
        ring
    rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hA : ∏ i, (if Md.p i = 2 ∧ 2 ≤ Md.k i then (2 : ℝ) else 1)
        = (Nat.gcd 4 Md.m : ℝ) / Nat.gcd 2 Md.m := by
      rw [gcd_ratio]
      by_cases h4 : 4 ∣ Md.m
      · rw [if_pos h4]
        obtain ⟨i, hi2, hik⟩ := Md.four_dvd_m_iff.mp h4
        rw [Finset.prod_eq_single i]
        · rw [if_pos ⟨hi2, hik⟩]
        · intro j _ hji
          rw [if_neg]
          rintro ⟨hj2, -⟩
          exact hji (Md.inj (hj2.trans hi2.symm))
        · intro h
          exact absurd (mem_univ i) h
      · rw [if_neg h4]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [if_neg]
        intro h
        exact h4 (Md.four_dvd_m_iff.mpr ⟨i, h.1, h.2⟩)
    have hB : ∏ i, (if Md.k i ≠ 0 ∧ Md.p i % 4 = 3 then 1 + 1 / (Md.p i : ℝ) else 1)
        = ∏ q ∈ Md.m.primeFactors.filter (fun q => q % 4 = 3), (1 + 1 / (q : ℝ)) := by
      rw [← Finset.prod_filter]
      have himg : Md.m.primeFactors.filter (fun q => q % 4 = 3)
          = (univ.filter fun i => Md.k i ≠ 0 ∧ Md.p i % 4 = 3).image Md.p := by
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

end ArithmeticRigidity.PartII.LocalGlobal
