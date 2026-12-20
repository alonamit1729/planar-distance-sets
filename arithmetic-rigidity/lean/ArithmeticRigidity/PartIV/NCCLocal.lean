/-
# Part IV: the number of norm classes modulo a prime power (Lemma `cm:lem:local`(a), upper half)

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(a) = `nc:lem:localnorms` (measures): the norms
`N(𝒪_{K,v})` have measure `d_v = 1, q/(q+1), 1/2` (split, inert, ramified). This file proves the
upper bound at finite level, for every prime `𝔭` of `F`:

* **`localCount K 𝔭`**: for every `ε > 0` and all large `k`,
  `#N(𝒪_K/𝔭^k𝒪_K) ≤ (d_𝔭 + ε) q^k`.

Proof. `Rset k`: the norm classes modulo `𝔭^k`; `Hset k`: those of norms prime to `𝔭`;
`Uset k`: the unit classes (`q^k - q^{k-1}` of them, `ncard_Uset`).
* `ncard_Rset_step` (non-split `𝔭`, `𝔭𝒪_K = 𝔓^m`, `m c = 2`): a norm in `𝔭` is `N(ϖ) N(z')`
  modulo `𝔭^{k+c}` (`NonSplitData.exists_unif_decomp`), so
  `#R(k+c) ≤ #H(k+c) + #R(k)`.
* inert (`c = 2`): `#H ≤ #U`, hence `#R(k) (q+1) ≤ q^{k+1} + q + 1` (`inert_bound`).
* ramified (`c = 1`): if some `g0 ∉ 𝔭` is not a norm modulo `𝔭^{k0}`, then `H(k)` and `g0 H(k)`
  are disjoint in `U(k)` for `k ≥ k0` (`two_mul_ncard_Hset_le`), hence
  `2 #R(k) ≤ q^k + 2 #R(k0)` (`ram_bound`). Such a `g0` exists:
  - `𝔭 ∤ 2` (`exists_nonnorm_tame`): `N z ≡ r² (𝔭)` and `𝒪_F/𝔭` has a non-square;
  - `𝔭 ∣ 2` (`exists_nonnorm_wild`): every `z` is `≡ a + bϖ` modulo any power of `𝔓`
    (`exists_decomp`), `N(a + bϖ) = a² + a b Tr ϖ + b² N ϖ`, and `NCC.exists_nonnorm` of
    `NCCWild.lean` (the norms of units have index at least 2: this is the other half of (LC)
    of `part3.tex`, proved here without local class field theory).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.NCCWild
import ArithmeticRigidity.PartIV.WildMain

open NumberField IsDedekindDomain

namespace ArithmeticRigidity
namespace PartIV
namespace NCC

open PartIII PartII.NormKneser NKLevel NKLevel.Wild

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔭 : PrimeF K)

local instance finQ (k : ℕ) : Finite (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) :=
  finite_quotF K (pow_ne_zero k 𝔭.ne_bot)

/-- The norm classes modulo `𝔭^k`. -/
def Rset (k : ℕ) : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) :=
  {s | ∃ z : 𝓞 K.K, Ideal.Quotient.mk (𝔭.asIdeal ^ k) (relNormO K z) = s}

/-- The classes modulo `𝔭^k` of the norms prime to `𝔭`. -/
def Hset (k : ℕ) : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) :=
  {s | ∃ z : 𝓞 K.K, relNormO K z ∉ 𝔭.asIdeal ∧
    Ideal.Quotient.mk (𝔭.asIdeal ^ k) (relNormO K z) = s}

/-- The unit classes modulo `𝔭^k`. -/
def Uset (k : ℕ) : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) :=
  {s | ∃ u : 𝓞 K.F, u ∉ 𝔭.asIdeal ∧ Ideal.Quotient.mk (𝔭.asIdeal ^ k) u = s}

theorem range_eq_Rset (k : ℕ) : Set.range (normModI K (𝔭.asIdeal ^ k)) = Rset K 𝔭 k := by
  ext s
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨Ideal.Quotient.mk _ z, rfl⟩

theorem Hset_subset_Uset (k : ℕ) : Hset K 𝔭 k ⊆ Uset K 𝔭 k := by
  rintro s ⟨z, hz, rfl⟩
  exact ⟨_, hz, rfl⟩

/-- `q = #(𝒪_F/𝔭)`. -/
def q : ℕ := Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal)

theorem card_quot (k : ℕ) : Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) = q K 𝔭 ^ k := by
  rw [card_quot_pow]; rfl

theorem two_le_q : 2 ≤ q K 𝔭 := by
  have : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  have : Nontrivial (𝓞 K.F ⧸ 𝔭.asIdeal) := Ideal.Quotient.nontrivial_iff.2 𝔭.isPrime.ne_top
  exact Finite.one_lt_card

theorem ncard_Rset_le (k : ℕ) : (Rset K 𝔭 k).ncard ≤ q K 𝔭 ^ k := by
  rw [← card_quot]
  exact Set.ncard_le_card _

/-- There are `q^{k+1} - q^k` unit classes modulo `𝔭^{k+1}`. -/
theorem ncard_Uset (k : ℕ) : (Uset K 𝔭 (k + 1)).ncard + q K 𝔭 ^ k = q K 𝔭 ^ (k + 1) := by
  have hfin : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  have hle : 𝔭.asIdeal ^ (k + 1) ≤ 𝔭.asIdeal := Ideal.pow_le_self (by omega)
  set fB := Ideal.Quotient.factor hle with hfB
  have e : Uset K 𝔭 (k + 1) = (fB.toAddMonoidHom.ker : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1)))ᶜ := by
    ext s
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
    have h1 : Ideal.Quotient.mk (𝔭.asIdeal ^ (k + 1)) u ∈
        (fB.toAddMonoidHom.ker : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1)))ᶜ ↔ u ∉ 𝔭.asIdeal := by
      show ¬ (fB (Ideal.Quotient.mk (𝔭.asIdeal ^ (k + 1)) u) = 0) ↔ _
      rw [hfB, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    rw [h1]
    constructor
    · rintro ⟨u', hu', h⟩ hu
      apply hu'
      have h2 : u' - u ∈ 𝔭.asIdeal := hle (Ideal.Quotient.eq.1 h)
      have : u' = (u' - u) + u := by ring
      rw [this]; exact Ideal.add_mem _ h2 hu
    · intro hu
      exact ⟨u, hu, rfl⟩
  have h3 := card_eq_card_mul_card_ker fB.toAddMonoidHom (Ideal.Quotient.factor_surjective hle)
  rw [card_quot] at h3
  have hk : Nat.card fB.toAddMonoidHom.ker = q K 𝔭 ^ k := by
    have hq : 0 < q K 𝔭 := by have := two_le_q K 𝔭; omega
    have h4 : q K 𝔭 * q K 𝔭 ^ k = q K 𝔭 * Nat.card fB.toAddMonoidHom.ker := by
      rw [← pow_succ']; exact h3
    exact (Nat.eq_of_mul_eq_mul_left hq h4).symm
  have hc : Nat.card fB.toAddMonoidHom.ker
      = (fB.toAddMonoidHom.ker : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ (k + 1))).ncard :=
    Nat.card_coe_set_eq _
  rw [e, ← card_quot K 𝔭 (k + 1), ← hk, hc, add_comm]
  exact Set.ncard_add_ncard_compl _

variable {K 𝔭}

/-- **The recursion**: a norm class in `𝔭` is `N(ϖ)` times a norm class of level `k`. -/
theorem ncard_Rset_step {m c : ℕ} (D : NonSplitData K 𝔭 m c) (k' : ℕ) :
    (Rset K 𝔭 (k' + c)).ncard ≤ (Hset K 𝔭 (k' + c)).ncard + (Rset K 𝔭 k').ncard := by
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ D.𝔓.asIdeal D.𝔓.ne_bot
    D.𝔓.isPrime.ne_top 1
  rw [pow_one] at hϖ1
  have hπ : relNormO K ϖ ∈ 𝔭.asIdeal ^ c := by
    apply D.mem_pow_of_incl
    rw [D.mc, inclO_relNormO, pow_two]
    exact Ideal.mul_mem_mul hϖ1 (D.stable ϖ hϖ1)
  let out : (𝓞 K.F ⧸ 𝔭.asIdeal ^ k') → 𝓞 K.F :=
    Function.surjInv (Ideal.Quotient.mk_surjective (I := 𝔭.asIdeal ^ k'))
  have hout : ∀ s, Ideal.Quotient.mk (𝔭.asIdeal ^ k') (out s) = s :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  let φ : (𝓞 K.F ⧸ 𝔭.asIdeal ^ k') → (𝓞 K.F ⧸ 𝔭.asIdeal ^ (k' + c)) := fun s =>
    Ideal.Quotient.mk _ (relNormO K ϖ * out s)
  have hsub : Rset K 𝔭 (k' + c) ⊆ Hset K 𝔭 (k' + c) ∪ φ '' Rset K 𝔭 k' := by
    rintro s ⟨z, rfl⟩
    by_cases hz : relNormO K z ∈ 𝔭.asIdeal
    · right
      obtain ⟨z', -, h⟩ := D.exists_unif_decomp hϖ1 hϖ2 k' hz
        (show relNormO K z - relNormO K z ∈ 𝔭.asIdeal ^ (k' + c) by simp)
      refine ⟨Ideal.Quotient.mk _ (relNormO K z'), ⟨z', rfl⟩, ?_⟩
      apply Ideal.Quotient.eq.2
      have e : relNormO K ϖ * out (Ideal.Quotient.mk _ (relNormO K z')) - relNormO K z
          = relNormO K ϖ * (out (Ideal.Quotient.mk _ (relNormO K z')) - relNormO K z')
            + (relNormO K ϖ * relNormO K z' - relNormO K z) := by ring
      rw [e]
      refine Ideal.add_mem _ (mem_mul' 𝔭 hπ (Ideal.Quotient.eq.1 (hout _)) (by omega)) h
    · left
      exact ⟨z, hz, rfl⟩
  calc (Rset K 𝔭 (k' + c)).ncard ≤ (Hset K 𝔭 (k' + c) ∪ φ '' Rset K 𝔭 k').ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Hset K 𝔭 (k' + c)).ncard + (φ '' Rset K 𝔭 k').ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _

/-- If `g0 ∉ 𝔭` is not a norm modulo `𝔭^{k0}`, at most half of the unit classes modulo `𝔭^k`,
`k ≥ k0`, are norm classes. -/
theorem two_mul_ncard_Hset_le {g0 : 𝓞 K.F} {k0 k : ℕ} (hk : k0 ≤ k) (hg0 : g0 ∉ 𝔭.asIdeal)
    (hno : ∀ z : 𝓞 K.K, relNormO K z - g0 ∉ 𝔭.asIdeal ^ k0) :
    2 * (Hset K 𝔭 k).ncard ≤ (Uset K 𝔭 k).ncard := by
  set mk := Ideal.Quotient.mk (𝔭.asIdeal ^ k) with hmk
  obtain ⟨g1, hg1⟩ := exists_inv_mod_pow' 𝔭 k hg0
  have hinj : Function.Injective (fun s : 𝓞 K.F ⧸ 𝔭.asIdeal ^ k => s * mk g0) := by
    intro s s' h
    have h' : s * mk g0 = s' * mk g0 := h
    have h1 : mk g0 * mk g1 = 1 := by
      rw [← map_mul, ← map_one mk]; exact Ideal.Quotient.eq.2 hg1
    calc s = s * mk g0 * mk g1 := by rw [mul_assoc, h1, mul_one]
      _ = s' * mk g0 * mk g1 := by rw [h']
      _ = s' := by rw [mul_assoc, h1, mul_one]
  have hdisj : Disjoint (Hset K 𝔭 k) ((fun s => s * mk g0) '' Hset K 𝔭 k) := by
    rw [Set.disjoint_left]
    rintro s ⟨z1, -, rfl⟩ ⟨_, ⟨z2, hz2, rfl⟩, h⟩
    obtain ⟨t0, ht0⟩ := exists_inv_mod_pow' 𝔭 k hz2
    have h' : relNormO K z2 * g0 - relNormO K z1 ∈ 𝔭.asIdeal ^ k := by
      apply Ideal.Quotient.eq.1
      rw [map_mul]; exact h
    apply hno (inclO K t0 * (z1 * z2))
    apply pow_le_of_le 𝔭 hk
    rw [relNormO_incl_mul, relNormO_mul]
    have e : t0 ^ 2 * (relNormO K z1 * relNormO K z2) - g0
        = t0 * relNormO K z1 * (relNormO K z2 * t0 - 1)
          - t0 * (relNormO K z2 * g0 - relNormO K z1) + g0 * (relNormO K z2 * t0 - 1) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ht0)
      (Ideal.mul_mem_left _ _ h')) (Ideal.mul_mem_left _ _ ht0)
  have hsub : Hset K 𝔭 k ∪ (fun s => s * mk g0) '' Hset K 𝔭 k ⊆ Uset K 𝔭 k := by
    rintro s (hs | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · exact Hset_subset_Uset K 𝔭 k hs
    · refine ⟨relNormO K z * g0, fun h => ?_, map_mul _ _ _⟩
      exact (𝔭.isPrime.mem_or_mem h).elim hz hg0
  calc 2 * (Hset K 𝔭 k).ncard
      = (Hset K 𝔭 k).ncard + ((fun s => s * mk g0) '' Hset K 𝔭 k).ncard := by
        rw [Set.ncard_image_of_injective _ hinj]; ring
    _ = (Hset K 𝔭 k ∪ (fun s => s * mk g0) '' Hset K 𝔭 k).ncard :=
        (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- **Inert primes**: `#N(𝒪_K/𝔭^k𝒪_K) (q + 1) ≤ q^{k+1} + q + 1`. -/
theorem inert_bound (D : NonSplitData K 𝔭 1 2) (k : ℕ) :
    (Rset K 𝔭 k).ncard * (q K 𝔭 + 1) ≤ q K 𝔭 ^ (k + 1) + q K 𝔭 + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain _ | _ | j := k
    · have := (ncard_Rset_le K 𝔭 0).trans_eq (pow_zero _)
      have e : q K 𝔭 ^ (0 + 1) = q K 𝔭 := by simp
      rw [e]
      linarith [Nat.mul_le_mul_right (q K 𝔭 + 1) this]
    · have := (ncard_Rset_le K 𝔭 1).trans_eq (pow_one _)
      have e : q K 𝔭 ^ (0 + 1 + 1) = q K 𝔭 * q K 𝔭 := by ring
      rw [e]
      linarith [Nat.mul_le_mul_right (q K 𝔭 + 1) this]
    · have h1 := ncard_Rset_step D j
      have h2 := Set.ncard_le_ncard (Hset_subset_Uset K 𝔭 (j + 2)) (Set.toFinite _)
      have h3 := ncard_Uset K 𝔭 (j + 1)
      have h4 := ih j (by omega)
      have h5 : (Uset K 𝔭 (j + 2)).ncard * (q K 𝔭 + 1) + q K 𝔭 ^ (j + 1)
          = q K 𝔭 ^ (j + 2 + 1) := by
        have h3' : ((Uset K 𝔭 (j + 2)).ncard : ℤ) + (q K 𝔭 : ℤ) ^ (j + 1)
            = (q K 𝔭 : ℤ) ^ (j + 1 + 1) := by exact_mod_cast h3
        zify
        linear_combination ((q K 𝔭 : ℤ) + 1) * h3'
      calc (Rset K 𝔭 (j + 2)).ncard * (q K 𝔭 + 1)
          ≤ ((Uset K 𝔭 (j + 2)).ncard + (Rset K 𝔭 j).ncard) * (q K 𝔭 + 1) :=
            Nat.mul_le_mul_right _ (h1.trans (Nat.add_le_add_right h2 _))
        _ = (Uset K 𝔭 (j + 2)).ncard * (q K 𝔭 + 1) + (Rset K 𝔭 j).ncard * (q K 𝔭 + 1) := by ring
        _ ≤ (Uset K 𝔭 (j + 2)).ncard * (q K 𝔭 + 1) + (q K 𝔭 ^ (j + 1) + q K 𝔭 + 1) :=
            Nat.add_le_add_left h4 _
        _ = q K 𝔭 ^ (j + 2 + 1) + q K 𝔭 + 1 := by rw [← h5]; ring

/-- **Ramified primes**: `2 #N(𝒪_K/𝔭^k𝒪_K) ≤ q^k + C` if some unit is not a norm. -/
theorem ram_bound (D : NonSplitData K 𝔭 2 1) {g0 : 𝓞 K.F} {k0 : ℕ} (hg0 : g0 ∉ 𝔭.asIdeal)
    (hno : ∀ z : 𝓞 K.K, relNormO K z - g0 ∉ 𝔭.asIdeal ^ k0) (k : ℕ) (hk : k0 ≤ k) :
    2 * (Rset K 𝔭 k).ncard ≤ q K 𝔭 ^ k + 2 * (Rset K 𝔭 k0).ncard := by
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have h1 := ncard_Rset_step D k
    have h2 := two_mul_ncard_Hset_le (k := k + 1) (by omega) hg0 hno
    have h3 := ncard_Uset K 𝔭 k
    linarith

/-- Tame ramification: a non-square of the residue field is not a norm modulo `𝔭`. -/
theorem exists_nonnorm_tame (D : NonSplitData K 𝔭 2 1)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal) (h2 : (2 : 𝓞 K.F) ∉ 𝔭.asIdeal) :
    ∃ (k0 : ℕ) (g0 : 𝓞 K.F), g0 ∉ 𝔭.asIdeal ∧
      ∀ z : 𝓞 K.K, relNormO K z - g0 ∉ 𝔭.asIdeal ^ k0 := by
  have hfin : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  have := 𝔭.isMaximal
  let _ := Ideal.Quotient.field 𝔭.asIdeal
  have hchar : ringChar (𝓞 K.F ⧸ 𝔭.asIdeal) ≠ 2 := by
    intro h
    apply h2
    have h3 : ((ringChar (𝓞 K.F ⧸ 𝔭.asIdeal) : ℕ) : 𝓞 K.F ⧸ 𝔭.asIdeal) = 0 :=
      ringChar.Nat.cast_ringChar
    rw [h] at h3
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    exact_mod_cast h3
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨g0, rfl⟩ := Ideal.Quotient.mk_surjective d
  refine ⟨1, g0, fun h => hd ?_, fun z hz => hd ?_⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact ⟨0, by simp⟩
  · rw [pow_one] at hz
    obtain ⟨r, hr⟩ := exists_sub_mem_of_ram K D.lies hram z
    have h3 : relNormO K z - r ^ 2 ∈ 𝔭.asIdeal := by
      rw [← incl_mem_iff K D.lies, map_sub, inclO_relNormO, map_pow]
      have e : z * tauO K z - inclO K r ^ 2
          = z * (tauO K z - z) + (z - inclO K r) * (z + inclO K r) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hram z)) (Ideal.mul_mem_right _ _ hr)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [← map_mul, ← pow_two]
    apply Ideal.Quotient.eq.2
    have e : g0 - r ^ 2 = (relNormO K z - r ^ 2) - (relNormO K z - g0) := by ring
    rw [e]
    exact Ideal.sub_mem _ h3 hz

/-- At a ramified prime every `z` is `a + b ϖ` modulo any power of `𝔓`, `a, b ∈ 𝒪_F`. -/
theorem exists_decomp (D : NonSplitData K 𝔭 2 1)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal) {ϖ : 𝓞 K.K} (hϖ1 : ϖ ∈ D.𝔓.asIdeal)
    (hϖ2 : ϖ ∉ D.𝔓.asIdeal ^ 2) (j : ℕ) (z : 𝓞 K.K) :
    ∃ a b : 𝓞 K.F, z - (inclO K a + inclO K b * ϖ) ∈ D.𝔓.asIdeal ^ j := by
  induction j generalizing z with
  | zero => exact ⟨0, 0, by simp⟩
  | succ j ih =>
    obtain ⟨r0, hr0⟩ := exists_sub_mem_of_ram K D.lies hram z
    obtain ⟨z1, y, hy, h⟩ := Ideal.mem_span_singleton_sup.1
      (le_span_unif_sup_pow D.𝔓 hϖ2 (j + 1) hr0)
    obtain ⟨a1, b1, hab⟩ := ih z1
    refine ⟨r0 - b1 * relNormO K ϖ, a1 + b1 * relTraceO K ϖ, ?_⟩
    have e : z - (inclO K (r0 - b1 * relNormO K ϖ) + inclO K (a1 + b1 * relTraceO K ϖ) * ϖ)
        = y + (z1 - (inclO K a1 + inclO K b1 * ϖ)) * ϖ := by
      simp only [map_sub, map_add, map_mul, inclO_relNormO, inclO_relTraceO]
      linear_combination (-1 : 𝓞 K.K) * h
    rw [e]
    refine Ideal.add_mem _ hy ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul hab hϖ1

/-- Wild ramification: some unit is not a norm modulo a power of `𝔭` (index at least 2). -/
theorem exists_nonnorm_wild (D : NonSplitData K 𝔭 2 1)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal) (h2 : (2 : 𝓞 K.F) ∈ 𝔭.asIdeal) :
    ∃ (k0 : ℕ) (g0 : 𝓞 K.F), g0 ∉ 𝔭.asIdeal ∧
      ∀ z : 𝓞 K.K, relNormO K z - g0 ∉ 𝔭.asIdeal ^ k0 := by
  have hfin : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ D.𝔓.asIdeal D.𝔓.ne_bot
    D.𝔓.isPrime.ne_top 1
  rw [pow_one] at hϖ1
  have hτ : tauO K ϖ ∈ D.𝔓.asIdeal := D.stable ϖ hϖ1
  have hn : Exact 𝔭 (relNormO K ϖ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [pow_one, ← incl_mem_iff K D.lies, inclO_relNormO]
      exact Ideal.mul_mem_right _ _ hϖ1
    · intro hN
      have h3 : ϖ * tauO K ϖ ∈ D.𝔓.asIdeal ^ (2 + 1) := by
        rw [← inclO_relNormO]
        have := Ideal.mem_map_of_mem (inclO K) hN
        rw [D.map_pow_eq] at this
        exact Ideal.pow_le_pow_right (by norm_num) this
      have h4 := mem_pow_of_mul_unif D.𝔓 hϖ1 hϖ2 h3
      have h5 := D.tau_mem_pow 2 h4
      rw [tauO_tauO] at h5
      exact hϖ2 h5
  have ht : relTraceO K ϖ ∈ 𝔭.asIdeal := by
    rw [← incl_mem_iff K D.lies, inclO_relTraceO]
    exact Ideal.add_mem _ hϖ1 hτ
  obtain ⟨k0, g0, hg0, hno⟩ := exists_nonnorm 𝔭 h2 two_ne_zero hn ht
  refine ⟨k0, g0, hg0, fun z hz => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_decomp D hram hϖ1 hϖ2 (2 * k0) z
  apply hno a b
  have hN : relNormO K z - relNormO K (inclO K a + inclO K b * ϖ) ∈ 𝔭.asIdeal ^ k0 := by
    have h1 : (Ideal.Quotient.mk ((𝔭.asIdeal ^ k0).map (inclO K)) z)
        = Ideal.Quotient.mk _ (inclO K a + inclO K b * ϖ) :=
      Ideal.Quotient.eq.2 (by rw [D.map_pow_eq]; exact hab)
    have h3 := congrArg (normModI K (𝔭.asIdeal ^ k0)) h1
    rw [normModI_mk, normModI_mk] at h3
    exact Ideal.Quotient.eq.1 h3
  have hform : relNormO K (inclO K a + inclO K b * ϖ)
      = a ^ 2 + a * b * relTraceO K ϖ + b ^ 2 * relNormO K ϖ := by
    apply inclO_injective K
    simp only [map_add, map_mul, map_pow, inclO_relNormO, inclO_relTraceO, tauO_inclO]
    ring
  have e : a ^ 2 + a * b * relTraceO K ϖ + b ^ 2 * relNormO K ϖ - g0
      = (relNormO K z - g0) - (relNormO K z - relNormO K (inclO K a + inclO K b * ϖ)) := by
    rw [hform]; ring
  rw [e]
  exact Ideal.sub_mem _ hz hN

variable (K 𝔭)

/-- The count up to an additive constant: `#N(𝒪_K/𝔭^k𝒪_K) ≤ d_𝔭 q^k + C`. -/
theorem exists_const :
    ∃ (C : ℝ) (k0 : ℕ), ∀ k, k0 ≤ k →
      ((Rset K 𝔭 k).ncard : ℝ) ≤ localDensity K 𝔭 * (q K 𝔭 : ℝ) ^ k + C := by
  have hq2 := two_le_q K 𝔭
  cases h : kindOf K 𝔭 with
  | split =>
    refine ⟨0, 0, fun k _ => ?_⟩
    have hd : localDensity K 𝔭 = 1 := by simp only [localDensity, h]
    rw [hd, one_mul, add_zero]
    exact_mod_cast ncard_Rset_le K 𝔭 k
  | inert =>
    obtain ⟨D, -, -⟩ := nonSplitData_inert K 𝔭 h
    have hd : localDensity K 𝔭 = (q K 𝔭 : ℝ) / (q K 𝔭 + 1) := by
      simp only [localDensity, h, qv_eq_card]
      rfl
    refine ⟨1, 0, fun k _ => ?_⟩
    have hb : ((Rset K 𝔭 k).ncard : ℝ) * ((q K 𝔭 : ℝ) + 1)
        ≤ (q K 𝔭 : ℝ) ^ (k + 1) + q K 𝔭 + 1 := by exact_mod_cast inert_bound D k
    have hq0 : (0 : ℝ) < (q K 𝔭 : ℝ) + 1 := by positivity
    rw [hd, div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hq0]
    rw [pow_succ] at hb
    linarith
  | ramified =>
    obtain ⟨D, hram⟩ := nonSplitData_ramified K 𝔭 h
    have hd : localDensity K 𝔭 = 1 / 2 := by simp only [localDensity, h]
    have hex : ∃ (k0 : ℕ) (g0 : 𝓞 K.F), g0 ∉ 𝔭.asIdeal ∧
        ∀ z : 𝓞 K.K, relNormO K z - g0 ∉ 𝔭.asIdeal ^ k0 := by
      by_cases h2 : (2 : 𝓞 K.F) ∈ 𝔭.asIdeal
      · exact exists_nonnorm_wild D hram h2
      · exact exists_nonnorm_tame D hram h2
    obtain ⟨k0, g0, hg0, hno⟩ := hex
    refine ⟨(Rset K 𝔭 k0).ncard, k0, fun k hk => ?_⟩
    have hb : (2 : ℝ) * ((Rset K 𝔭 k).ncard : ℝ)
        ≤ (q K 𝔭 : ℝ) ^ k + 2 * ((Rset K 𝔭 k0).ncard : ℝ) := by
      exact_mod_cast ram_bound D hg0 hno k hk
    rw [hd]
    linarith

/-- **Lemma `cm:lem:local`(a), upper bound at finite level**: for every prime `𝔭` of `F` and
`ε > 0`, for all large `k`, at most `(d_𝔭 + ε) q^k` classes modulo `𝔭^k` are norms from
`𝒪_K/𝔭^k𝒪_K`. -/
theorem localCount (ε : ℝ) (hε : 0 < ε) :
    ∃ k0 : ℕ, ∀ k, k0 ≤ k →
      ((Set.range (normModI K (𝔭.asIdeal ^ k))).ncard : ℝ) ≤
        (localDensity K 𝔭 + ε) * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) := by
  obtain ⟨C, k0, hC⟩ := exists_const K 𝔭
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  refine ⟨max k0 n, fun k hk => ?_⟩
  rw [range_eq_Rset, card_quot]
  push_cast
  have h1 := hC k (le_trans (le_max_left _ _) hk)
  have h2 : (k : ℝ) ≤ (q K 𝔭 : ℝ) ^ k := by
    have h3 : k ≤ q K 𝔭 ^ k :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (two_le_q K 𝔭) k)
    exact_mod_cast h3
  have h4 : (n : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
  have h5 : C < ε * n := by
    rw [div_lt_iff₀ hε] at hn
    linarith
  have h6 : ε * n ≤ ε * (q K 𝔭 : ℝ) ^ k := mul_le_mul_of_nonneg_left (h4.trans h2) hε.le
  linarith

end

end NCC
end PartIV
end ArithmeticRigidity
