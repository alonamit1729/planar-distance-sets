import ArithmeticRigidity.PartII.GaussDensity

/-!
# Part II: local densities of `ℤ[i]` at classes that are not prime to `p`

For the reduction of Lemma `ds:lem:normsAP` to classes prime to the modulus:

* `sum_locDens`: the local densities of the classes modulo `p^k` have sum `1`;
* `locDens_inert_odd`: at `p ≡ 3 (mod 4)` a class `p^e u`, `e < k` odd, `p ∤ u`, has density `0`;
* `locDens_scale`: `ν_p(p^e(u + p^{k-e} ℤ_p)) = p^{-e} ν_p(u + p^{k-e} ℤ_p)` for `p ∤ u`, `e < k`
  (`e` even if `p ≡ 3 (mod 4)`): the paper's "multiplication by `π₀^e`, `p^{e/2}`".
-/

open Finset

namespace ArithmeticRigidity.PartII.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser

theorem subsingleton_zmod_pow_zero (p : ℕ) : Subsingleton (ZMod (p ^ 0)) := by
  rw [pow_zero]; infer_instance

theorem locDens_congr_exp (L : LocalFactor) {a b : ℕ} (h : a = b) (c : ℤ) :
    locDens L a ((c : ℤ) : ZMod (L.p ^ a)) = locDens L b ((c : ℤ) : ZMod (L.p ^ b)) := by
  subst h; rfl

theorem intCast_eq_congr_exp (p : ℕ) {a b : ℕ} (h : a = b) (x y : ℤ) :
    ((x : ℤ) : ZMod (p ^ a)) = (y : ZMod (p ^ a)) ↔ ((x : ℤ) : ZMod (p ^ b)) = (y : ZMod (p ^ b)) := by
  subst h; rfl

theorem intCast_eq_zero_congr_exp (p : ℕ) {a b : ℕ} (h : a = b) (x : ℤ) :
    ((x : ℤ) : ZMod (p ^ a)) = 0 ↔ ((x : ℤ) : ZMod (p ^ b)) = 0 := by
  subst h; rfl

/-- The local densities of the classes modulo `p^k` have sum `1`. -/
theorem sum_locDens (L : LocalFactor) (k : ℕ) : ∑ a : ZMod (L.p ^ k), locDens L k a = 1 := by
  classical
  have hp0 : (0 : ℝ) < L.p := by exact_mod_cast L.hp.out.pos
  unfold locDens
  by_cases h : L.kind = .split
  · simp only [if_pos h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  · simp only [if_neg h]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have : ∑ a : ZMod (L.p ^ k), (univ.filter fun z => L.norm k z = a).card
        = L.p ^ k * L.p ^ k := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := L.norm k) (s := univ) (t := univ)
        (fun _ _ => mem_univ _), Finset.card_univ, Fintype.card_prod, ZMod.card]
    rw [this]
    push_cast
    field_simp

theorem gaussLocal_congr (p k : ℕ) (u v : ℤ)
    (h : p = 2 → ((4 : ℤ) ∣ u - 1 ↔ (4 : ℤ) ∣ v - 1)) : gaussLocal p k u = gaussLocal p k v := by
  unfold gaussLocal
  by_cases hp : p = 2
  · have := h hp
    simp only [this]
  · simp only [if_neg hp]

/-! ## Multiplication by `p` and by `1 + i` on the solutions of `a² + b² ≡ s` -/

open NormKneserAux

theorem add_mul_inj {P a a2 i i2 : ℕ} (ha : a < P) (ha2 : a2 < P)
    (h : a + P * i = a2 + P * i2) : a = a2 ∧ i = i2 := by
  have hP : 0 < P := by omega
  have h1 : a = a2 := by
    have := congrArg (· % P) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha2] at this
    exact this
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel h)⟩

theorem add_mul_lt {p K a i : ℕ} (ha : a < p ^ K) (hi : i < p) : a + p ^ K * i < p ^ K * p :=
  calc a + p ^ K * i < p ^ K + p ^ K * i := by omega
    _ = p ^ K * (i + 1) := by ring
    _ ≤ p ^ K * p := Nat.mul_le_mul_left _ hi

/-- Multiplication by `p`: `p² #S(p^K, s') ≤ #S(p^{K+2}, p² s')`. -/
theorem inert_mul_ge (p : ℕ) [hp : Fact p.Prime] (t n s' : ℤ) (K : ℕ) :
    p ^ 2 * (S 1 t n (p ^ K) s').card ≤ (S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * s')).card := by
  have hp0 : 0 < p := hp.out.pos
  suffices hle : ((S 1 t n (p ^ K) s') ×ˢ (range p ×ˢ range p)).card
      ≤ (S 1 t n (p ^ (K + 2)) ((p : ℤ) ^ 2 * s')).card by
    simp only [card_product, card_range] at hle
    rw [pow_two, Nat.mul_comm]; exact hle
  have hlt : ∀ a i : ℕ, a < p ^ K → i < p → p * (a + p ^ K * i) < p ^ (K + 2) := by
    intro a i ha hi
    calc p * (a + p ^ K * i) < p * (p ^ K * p) :=
          Nat.mul_lt_mul_of_pos_left (add_mul_lt ha hi) hp0
      _ = p ^ (K + 2) := by ring
  refine card_le_card_of_injOn
    (fun x => (p * (x.1.1 + p ^ K * x.2.1), p * (x.1.2 + p ^ K * x.2.2))) ?_ ?_
  · rintro ⟨⟨a, b⟩, i, j⟩ hx
    simp only [mem_coe, mem_product, mem_range] at hx
    obtain ⟨hab, hi, hj⟩ := hx
    obtain ⟨ha, hb, h⟩ := mem_S.mp hab
    refine mem_S.mpr ⟨hlt a i ha hi, hlt b j hb hj, ?_⟩
    rw [Int.modEq_iff_dvd] at h ⊢
    obtain ⟨w, hw⟩ := h
    refine ⟨w - (2 * a * i + (p : ℤ) ^ K * i ^ 2 + t * (a * j + b * i + (p : ℤ) ^ K * i * j)
      + n * (2 * b * j + (p : ℤ) ^ K * j ^ 2)), ?_⟩
    push_cast at hw ⊢
    linear_combination (p : ℤ) ^ 2 * hw
  · rintro ⟨⟨a, b⟩, i, j⟩ hx ⟨⟨a2, b2⟩, i2, j2⟩ hx2 heq
    simp only [mem_coe, mem_product, mem_range] at hx hx2
    obtain ⟨ha, hb, -⟩ := mem_S.mp hx.1
    obtain ⟨ha2, hb2, -⟩ := mem_S.mp hx2.1
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    obtain ⟨e1, e2⟩ := add_mul_inj ha ha2 (Nat.eq_of_mul_eq_mul_left hp0 h1)
    obtain ⟨e3, e4⟩ := add_mul_inj hb hb2 (Nat.eq_of_mul_eq_mul_left hp0 h2)
    rw [e1, e2, e3, e4]

/-- The converse of `NormKneserAux.ram_step` (multiplication by the uniformizer). -/
theorem ram_step_ge (p : ℕ) [hp : Fact p.Prime] (α β γ' s' : ℤ) (K : ℕ) :
    p * (S γ' β (p * α) (p ^ K) s').card ≤ (S α β (p * γ') (p ^ (K + 1)) (p * s')).card := by
  have hp0 : 0 < p := hp.out.pos
  suffices hle : ((S γ' β (p * α) (p ^ K) s') ×ˢ range p).card
      ≤ (S α β (p * γ') (p ^ (K + 1)) (p * s')).card by
    rw [card_product, card_range] at hle
    rw [Nat.mul_comm]; exact hle
  refine card_le_card_of_injOn (fun x => (p * x.1.2, x.1.1 + p ^ K * x.2)) ?_ ?_
  · rintro ⟨⟨a2, b2⟩, j⟩ hx
    simp only [mem_coe, mem_product, mem_range] at hx
    obtain ⟨hab, hj⟩ := hx
    obtain ⟨ha, hb, h⟩ := mem_S.mp hab
    refine mem_S.mpr ⟨?_, ?_, ?_⟩
    · calc p * b2 < p * p ^ K := Nat.mul_lt_mul_of_pos_left hb hp0
        _ = p ^ (K + 1) := by ring
    · calc a2 + p ^ K * j < p ^ K * p := add_mul_lt ha hj
        _ = p ^ (K + 1) := by ring
    · rw [Int.modEq_iff_dvd] at h ⊢
      obtain ⟨w, hw⟩ := h
      refine ⟨w - (β * b2 * j + 2 * γ' * a2 * j + γ' * (p : ℤ) ^ K * j ^ 2), ?_⟩
      push_cast at hw ⊢
      linear_combination (p : ℤ) * hw
  · rintro ⟨⟨a, b⟩, j⟩ hx ⟨⟨a2, b2⟩, j2⟩ hx2 heq
    simp only [mem_coe, mem_product, mem_range] at hx hx2
    obtain ⟨ha, hb, -⟩ := mem_S.mp hx.1
    obtain ⟨ha2, hb2, -⟩ := mem_S.mp hx2.1
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    obtain ⟨e1, e2⟩ := add_mul_inj ha ha2 h2
    rw [e1, e2, Nat.eq_of_mul_eq_mul_left hp0 h1]

/-- `a² + b² = x² + 2xy + 2y²` with `x = a - b`, `y = b`. -/
theorem card_S_shift (m : ℕ) [NeZero m] (s : ℤ) : (S 1 0 1 m s).card = (S 1 2 2 m s).card := by
  rw [card_S_eq, card_S_eq]
  refine Finset.card_nbij' (fun z => (z.1 - z.2, z.2)) (fun z => (z.1 + z.2, z.2)) ?_ ?_ ?_ ?_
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
    (univ.filter fun z : ZMod m × ZMod m => z.1 ^ 2 + z.2 ^ 2 = (c : ZMod m)).card
      = (S 1 0 1 m c).card := by
  rw [card_S_eq]
  exact congrArg Finset.card (Finset.filter_congr fun z _ => by simp)

theorem gauss_inert_hv {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    ∀ x : ZMod p, x ^ 2 - ((0 : ℤ) : ZMod p) * x + ((1 : ℤ) : ZMod p) ≠ 0 := by
  intro x hx
  have h0 : x ^ 2 + 1 ^ 2 = 0 := by push_cast at hx; linear_combination hx
  exact one_ne_zero (sq_add_sq_eq_zero_field hp3 x 1 h0).2

/-- `p ≡ 3 (mod 4)`: `#S(p^{K+2f}, p^{2f} s') = p^{2f} #S(p^K, s')`. -/
theorem inert_scale (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) (s' : ℤ) (K : ℕ) :
    ∀ f : ℕ, (S 1 0 1 (p ^ (K + 2 * f)) ((p : ℤ) ^ (2 * f) * s')).card
      = p ^ (2 * f) * (S 1 0 1 (p ^ K) s').card := by
  have an := aniso_int p 0 1 (gauss_inert_hv hp3)
  intro f
  induction f with
  | zero => simp
  | succ f ih =>
    have e1 : K + 2 * (f + 1) = K + 2 * f + 2 := by ring
    have e2 : (p : ℤ) ^ (2 * (f + 1)) * s' = (p : ℤ) ^ 2 * ((p : ℤ) ^ (2 * f) * s') := by ring
    rw [e1, e2, le_antisymm (inert_div p 0 1 an ((p : ℤ) ^ (2 * f) * s') (K + 2 * f))
      (inert_mul_ge p 0 1 ((p : ℤ) ^ (2 * f) * s') (K + 2 * f)), ih]
    ring

/-- `p ≡ 3 (mod 4)`: no solutions of `a² + b² ≡ s (mod p^k)` if `v_p(s) < k` is odd. -/
theorem inert_odd_S (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) :
    ∀ (k e : ℕ) (s : ℤ), e < k → e % 2 = 1 → (p : ℤ) ^ e ∣ s → ¬ (p : ℤ) ^ (e + 1) ∣ s →
      (S 1 0 1 (p ^ k) s).card = 0 := by
  have an := aniso_int p 0 1 (gauss_inert_hv hp3)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro e s he; omega
  | one => intro e s he hodd; omega
  | more K ih0 ih1 =>
    intro e s he hodd hd hnd
    by_cases h1 : e = 1
    · subst h1
      exact inert_empty p 0 1 an s (by simpa using hd) (by simpa using hnd) K
    · have he3 : 3 ≤ e := by omega
      obtain ⟨s', rfl⟩ : (p : ℤ) ^ 2 ∣ s := dvd_trans (pow_dvd_pow _ (by omega)) hd
      have h := inert_div p 0 1 an s' K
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

/-- `p = 2`: `#S(2^{K+e}, 2^e s') = 2^e #S(2^K, s')`. -/
theorem two_scale (s' : ℤ) (K : ℕ) :
    ∀ e : ℕ, (S 1 0 1 (2 ^ (K + e)) ((2 : ℤ) ^ e * s')).card = 2 ^ e * (S 1 0 1 (2 ^ K) s').card := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    have e2 : (2 : ℤ) ^ (e + 1) * s' = ((2 : ℕ) : ℤ) * ((2 : ℤ) ^ e * s') := by push_cast; ring
    have h22 : (2 : ℤ) = ((2 : ℕ) : ℤ) * 1 := by norm_num
    have hU := ram_step 2 1 2 1 ((2 : ℤ) ^ e * s') (by norm_num) (by norm_num) (K + e)
    have hL := ram_step_ge 2 1 2 1 ((2 : ℤ) ^ e * s') (K + e)
    rw [← h22] at hU hL
    rw [show K + (e + 1) = K + e + 1 by ring, e2, card_S_shift, le_antisymm hU hL,
      ← card_S_shift, ih]
    ring

/-- The solutions of `a² + b² ≡ p^e u (mod p^k)` for `p ≢ 1 (mod 4)` (`e` even if
`p ≡ 3 (mod 4)`). -/
theorem scale_S (p : ℕ) [hp : Fact p.Prime] (h1 : p % 4 ≠ 1) (k e : ℕ) (u : ℤ) (he : e ≤ k)
    (hev : p % 4 = 3 → Even e) :
    (S 1 0 1 (p ^ k) ((p : ℤ) ^ e * u)).card = p ^ e * (S 1 0 1 (p ^ (k - e)) u).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + e := ⟨k - e, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases h2 : p = 2
  · subst h2
    exact_mod_cast two_scale u m e
  · have h3 : p % 4 = 3 := by
      have := hp.out.eq_two_or_odd
      omega
    obtain ⟨f, rfl⟩ := hev h3
    rw [← two_mul]
    exact inert_scale p h3 u m f

theorem locDens_nonsplit (p : ℕ) [hp : Fact p.Prime] (h1 : p % 4 ≠ 1) (k : ℕ) (c : ℤ) :
    locDens (gaussFactor p) k ((c : ℤ) : ZMod (p ^ k))
      = ((S 1 0 1 (p ^ k) c).card : ℝ) / ((p : ℝ) ^ k * (p : ℝ) ^ k) := by
  have hkind : (gaussFactor p).kind ≠ .split := by
    by_cases h2 : p = 2 <;> simp [gaussKind, h1, h2]
  have hfil : (univ.filter fun z => (gaussFactor p).norm k z = ((c : ℤ) : ZMod (p ^ k)))
      = univ.filter fun z : ZMod (p ^ k) × ZMod (p ^ k) =>
        z.1 ^ 2 + z.2 ^ 2 = ((c : ℤ) : ZMod (p ^ k)) :=
    Finset.filter_congr fun z _ => by rw [gauss_norm_nonsplit p h1]
  unfold locDens
  rw [if_neg hkind, hfil, card_fib_eq_S]

/-- At `p ≡ 3 (mod 4)` a class `p^e u`, `e < k` odd, `p ∤ u`, contains no norm. -/
theorem locDens_inert_odd (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) (k e : ℕ) (c : ℤ)
    (he : e < k) (hodd : ¬ Even e) (hd : (p : ℤ) ^ e ∣ c) (hnd : ¬ (p : ℤ) ^ (e + 1) ∣ c) :
    locDens (gaussFactor p) k ((c : ℤ) : ZMod (p ^ k)) = 0 := by
  rw [locDens_nonsplit p (by omega),
    inert_odd_S p hp3 k e c he (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)) hd hnd]
  simp

/-- `ν_p(p^e(u + p^{k-e} ℤ_p)) = p^{-e} ν_p(u + p^{k-e} ℤ_p)` for `p ∤ u`, `e < k` (`e` even if
`p ≡ 3 (mod 4)`). -/
theorem locDens_scale (p : ℕ) [hp : Fact p.Prime] (k e : ℕ) (u : ℤ) (he : e ≤ k)
    (hek : k ≠ 0 → e < k) (hu : k ≠ 0 → ¬ (p : ℤ) ∣ u) (hev : p % 4 = 3 → Even e) :
    locDens (gaussFactor p) k ((((p : ℤ) ^ e * u : ℤ)) : ZMod (p ^ k))
      = gaussLocal p (k - e) u / (p : ℝ) ^ e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  by_cases h1 : p % 4 = 1
  · have hkind : (gaussFactor p).kind = .split := by simp [gaussKind, h1]
    rw [locDens, if_pos hkind, gaussLocal]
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
    rw [locDens_nonsplit p h1, scale_S p h1 k e u he hev, ← locDens_gauss p (k - e) u hu',
      locDens_nonsplit p h1]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + e := ⟨k - e, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_add]
    field_simp

end ArithmeticRigidity.PartII.LocalGlobal
