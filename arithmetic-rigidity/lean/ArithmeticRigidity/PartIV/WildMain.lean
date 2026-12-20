/-
# Part IV: norms of units at the ramified primes above 2; Theorem `cm:thm:NK` unconditionally

Paper: `hexagon/part3.tex`, Section `cm:sub:NK` (Lemma `cm:lem:local`, Theorem `cm:thm:NK`).

## Results (no hypotheses)

* `Wild.exists_norm_approx`: at a ramified prime `𝔭 ∣ 2` there is `g0 ∈ 𝒪_F` such that for every
  `k` every `u ∉ 𝔭` is `≡ N z` or `≡ N z · g0` modulo `𝔭^k` (from `WildApprox.lean`, with
  `Nm` the set of relative norms and `ϖ ∈ 𝔓 ∖ 𝔓²`): `[𝒪_v^× : N 𝒪_{K,v}^×] ≤ 2` at finite level.
* `Wild.unitFibreBound_wild`: so at most `2 q^k` classes of `𝒪_K/𝔭^k𝒪_K` have norm `≡ 1 (𝔭^k)`:
  the fibres over the unit norm classes are disjoint translates of the fibre over 1 inside
  the classes prime to `𝔓`, and `#(𝒪_K/𝔓) = q` (`Wild.card_residue_eq`).
* **`unitNormsWild (K : CField) : UnitNormsWild K`**, `unitNormsRamified K`;
* **`normKneserLevel (K : CField) : NormKneserLevel K`**: Theorem `cm:thm:NK` for every `K/F`.

So the fact (LC) of `part3.tex` is no longer a hypothesis of `NormKneserLevel`: its two uses
(inert: `NKLevelTame.lean`; ramified, tame and wild: `NKLevelTame.lean` and this file) are proved
at finite level.

## ISSUES

1. No error in the paper: the bound `2 q^k` of `cm:lem:local`(b) at the fibre over 1 holds at every
   level `k ≥ 1` for every wildly ramified `K_v/F_v` (it is an equality from the conductor on, e.g.
   `ℚ(i)` at `2`: 2, 8, 16 for `k = 1, 2, 3`, bounds 4, 8, 16).
2. `Asm.PartIVLiterature.unitNormsWild` (`AsmMain.lean`) can now be filled with `unitNormsWild K`
   (that file was not edited).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.WildApprox

open NumberField IsDedekindDomain

namespace ArithmeticRigidity
namespace PartIV
namespace NKLevel

open PartIII PartII.NormKneser

noncomputable section

attribute [local instance] numberField_K numberField_F

namespace Wild

variable (K : CField) (𝔭 : PrimeF K)

/-- A uniformiser `ϖ` of `𝔓`: `N ϖ` is a uniformiser of `𝔭` and `Tr ϖ ∈ 𝔭`. -/
theorem exists_unif (D : NonSplitData K 𝔭 2 1) :
    ∃ ϖ : 𝓞 K.K, Exact 𝔭 (relNormO K ϖ) 1 ∧ relTraceO K ϖ ∈ 𝔭.asIdeal := by
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ D.𝔓.asIdeal D.𝔓.ne_bot
    D.𝔓.isPrime.ne_top 1
  rw [pow_one] at hϖ1
  have hτ : tauO K ϖ ∈ D.𝔓.asIdeal := D.stable ϖ hϖ1
  refine ⟨ϖ, ⟨?_, ?_⟩, ?_⟩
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
  · rw [← incl_mem_iff K D.lies, inclO_relTraceO]
    exact Ideal.add_mem _ hϖ1 hτ

theorem norm_one_add (ϖ : 𝓞 K.K) (b : 𝓞 K.F) :
    relNormO K (1 + inclO K b * ϖ)
      = 1 + relTraceO K ϖ * b + relNormO K ϖ * b ^ 2 := by
  apply inclO_injective K
  simp only [map_add, map_mul, map_pow, map_one, inclO_relNormO, inclO_relTraceO, tauO_inclO]
  ring

/-- **The norms of units have index at most 2** modulo every power of a ramified prime above 2:
there is `g0` such that every `u ∉ 𝔭` is `≡ N z` or `≡ N z · g0` modulo `𝔭^k`. -/
theorem exists_norm_approx (D : NonSplitData K 𝔭 2 1) (h2 : (2 : 𝓞 K.F) ∈ 𝔭.asIdeal) :
    ∃ g0 : 𝓞 K.F, ∀ (k : ℕ) (u : 𝓞 K.F), u ∉ 𝔭.asIdeal →
      ∃ z : 𝓞 K.K, relNormO K z ∉ 𝔭.asIdeal ∧
        (relNormO K z - u ∈ 𝔭.asIdeal ^ k ∨ relNormO K z * g0 - u ∈ 𝔭.asIdeal ^ k) := by
  obtain ⟨ϖ, hn, ht⟩ := exists_unif K 𝔭 D
  have hfin : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  have hmul : ∀ x ∈ Set.range (relNormO K), ∀ y ∈ Set.range (relNormO K),
      x * y ∈ Set.range (relNormO K) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, relNormO_mul K a b⟩
  obtain ⟨i0, g0, hi0, hg0, hH, hG⟩ := levels 𝔭 (Nm := Set.range (relNormO K)) h2 two_ne_zero
    hn ht (fun a => ⟨inclO K a, relNormO_inclO K a⟩)
    (fun b => ⟨1 + inclO K b * ϖ, norm_one_add K ϖ b⟩)
  refine ⟨g0, fun k u hu => ?_⟩
  obtain ⟨h, ⟨z, rfl⟩, hP, hor⟩ := approx 𝔭 hmul ⟨1, relNormO_one K⟩ hi0 hg0 hH hG k hu
  exact ⟨z, hP, hor⟩

/-- `#(𝒪_K/𝔓) = #(𝒪_F/𝔭)` at a ramified prime. -/
theorem card_residue_eq (D : NonSplitData K 𝔭 2 1)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal) :
    Nat.card (𝓞 K.K ⧸ D.𝔓.asIdeal) = Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) := by
  have hfin : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  apply le_antisymm
  · have hle : 𝔭.asIdeal ≤ D.𝔓.asIdeal.comap (inclO K) := by
      intro r hr; exact (incl_mem_iff K D.lies r).2 hr
    refine Nat.card_le_card_of_surjective (Ideal.quotientMap D.𝔓.asIdeal (inclO K) hle) ?_
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := exists_sub_mem_of_ram K D.lies hram x
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Ideal.quotientMap_mk]
    exact (Ideal.Quotient.eq.2 hr).symm
  · exact card_le_card_of_liesOver K D.lies

/-- **The fibre over 1 at a ramified prime above 2**: at most `2 q^k` classes of
`𝒪_K/𝔭^k𝒪_K` have norm `≡ 1 (𝔭^k)`. -/
theorem unitFibreBound_wild (D : NonSplitData K 𝔭 2 1)
    (hram : ∀ x : 𝓞 K.K, tauO K x - x ∈ D.𝔓.asIdeal) (h2 : (2 : 𝓞 K.F) ∈ 𝔭.asIdeal)
    (k : ℕ) (hk : 0 < k) : UnitFibreBound K 𝔭 k (1 / 2) := by
  classical
  obtain ⟨g0, hg0⟩ := exists_norm_approx K 𝔭 D h2
  have hfinF : Finite (𝓞 K.F ⧸ 𝔭.asIdeal) := finite_quotF K 𝔭.ne_bot
  have hfinB : Finite (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) := finite_quotF K (pow_ne_zero k 𝔭.ne_bot)
  have hfinA := finite_quotK K (pow_ne_zero k 𝔭.ne_bot)
  have hle : 𝔭.asIdeal ^ k ≤ 𝔭.asIdeal := Ideal.pow_le_self (by omega)
  have hleK : (𝔭.asIdeal ^ k).map (inclO K) ≤ D.𝔓.asIdeal := by
    rw [D.map_pow_eq]; exact Ideal.pow_le_self (by omega)
  set fB := Ideal.Quotient.factor hle with hfB
  set fA := Ideal.Quotient.factor hleK with hfA
  set mkB := Ideal.Quotient.mk (𝔭.asIdeal ^ k) with hmkB
  set mkA := Ideal.Quotient.mk ((𝔭.asIdeal ^ k).map (inclO K)) with hmkA
  have hfBmk : ∀ u : 𝓞 K.F, fB (mkB u) ≠ 0 ↔ u ∉ 𝔭.asIdeal := by
    intro u
    rw [hfB, hmkB, Ideal.Quotient.factor_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hfAmk : ∀ x : 𝓞 K.K, fA (mkA x) ≠ 0 ↔ x ∉ D.𝔓.asIdeal := by
    intro x
    rw [hfA, hmkA, Ideal.Quotient.factor_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]
  set S := fibSet K (𝔭.asIdeal ^ k) 1 with hS
  set Ub : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) := {s | fB s ≠ 0} with hUb
  set UA : Set (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) := {z | fA z ≠ 0} with hUA
  set Hb : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) :=
    {s | fB s ≠ 0 ∧ ∃ z : 𝓞 K.K, mkB (relNormO K z) = s} with hHb
  -- (1) the unit classes are covered by two translates of the norm classes
  have h1 : Ub.ncard ≤ 2 * Hb.ncard := by
    have hsub : Ub ⊆ Hb ∪ (fun s => s * mkB g0) '' Hb := by
      intro s hs
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
      have hu : u ∉ 𝔭.asIdeal := (hfBmk u).1 hs
      obtain ⟨z, hzP, hor⟩ := hg0 k u hu
      have hzH : mkB (relNormO K z) ∈ Hb := ⟨(hfBmk _).2 hzP, z, rfl⟩
      rcases hor with h | h
      · left
        have : mkB (relNormO K z) = mkB u := Ideal.Quotient.eq.2 h
        rw [← this]; exact hzH
      · right
        refine ⟨_, hzH, ?_⟩
        show mkB (relNormO K z) * mkB g0 = mkB u
        rw [← map_mul]
        exact Ideal.Quotient.eq.2 h
    calc Ub.ncard ≤ (Hb ∪ (fun s => s * mkB g0) '' Hb).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ Hb.ncard + ((fun s => s * mkB g0) '' Hb).ncard := Set.ncard_union_le _ _
      _ ≤ Hb.ncard + Hb.ncard := Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _
      _ = 2 * Hb.ncard := by ring
  -- (2) counting the unit classes
  have h2B : Ub.ncard + Nat.card fB.toAddMonoidHom.ker = Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) := by
    have e : Ub = (fB.toAddMonoidHom.ker : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ k))ᶜ := by
      ext s; rfl
    have hc : Nat.card fB.toAddMonoidHom.ker
        = (fB.toAddMonoidHom.ker : Set (𝓞 K.F ⧸ 𝔭.asIdeal ^ k)).ncard := Nat.card_coe_set_eq _
    rw [e, hc, add_comm]
    exact Set.ncard_add_ncard_compl _
  have h3B := card_eq_card_mul_card_ker fB.toAddMonoidHom (Ideal.Quotient.factor_surjective hle)
  have h2A : UA.ncard + Nat.card fA.toAddMonoidHom.ker
      = Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) := by
    have e : UA = (fA.toAddMonoidHom.ker :
        Set (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)))ᶜ := by
      ext s; rfl
    have hc : Nat.card fA.toAddMonoidHom.ker = (fA.toAddMonoidHom.ker :
        Set (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K))).ncard := Nat.card_coe_set_eq _
    rw [e, hc, add_comm]
    exact Set.ncard_add_ncard_compl _
  have h3A := card_eq_card_mul_card_ker fA.toAddMonoidHom (Ideal.Quotient.factor_surjective hleK)
  rw [card_residue_eq K 𝔭 D hram] at h3A
  -- (3) the fibres over the norm classes are disjoint copies of the fibre over 1
  have hunit : ∀ z, fB (normModI K (𝔭.asIdeal ^ k) z) ≠ 0 → fA z ≠ 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [normModI_mk] at hz
    have hN : relNormO K x ∉ 𝔭.asIdeal := (hfBmk _).1 hz
    refine (hfAmk x).2 fun hx => hN ?_
    rw [← incl_mem_iff K D.lies, inclO_relNormO]
    exact Ideal.mul_mem_right _ _ hx
  have h3 : S.ncard * Hb.ncard ≤ UA.ncard := by
    let ζ : (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) → 𝓞 K.K := fun s =>
      if h : ∃ z : 𝓞 K.K, mkB (relNormO K z) = s then h.choose else 1
    have hζ : ∀ s ∈ Hb, mkB (relNormO K (ζ s)) = s := by
      intro s hs
      have : ζ s = hs.2.choose := by simp only [ζ, hs.2, ↓reduceDIte]
      rw [this]
      exact hs.2.choose_spec
    have hinv : ∀ s ∈ Hb, ∃ w', mkA (ζ s) * w' = 1 := by
      intro s hs
      have hN : relNormO K (ζ s) ∉ 𝔭.asIdeal := by
        rw [← hfBmk, hζ s hs]; exact hs.1
      obtain ⟨t0, ht0⟩ := exists_inv_mod_pow' 𝔭 k hN
      refine ⟨mkA (tauO K (ζ s) * inclO K t0), ?_⟩
      rw [← map_mul, ← map_one mkA]
      apply Ideal.Quotient.eq.2
      have e : ζ s * (tauO K (ζ s) * inclO K t0) - 1
          = inclO K (relNormO K (ζ s) * t0 - 1) := by
        rw [map_sub, map_mul, inclO_relNormO, map_one]; ring
      rw [e]
      exact Ideal.mem_map_of_mem _ ht0
    rw [← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn (fun p => p.1 * mkA (ζ p.2)) ?_ ?_ (Set.toFinite _)
    · rintro ⟨z, s⟩ ⟨hz, hs⟩
      apply hunit
      have hz' : normModI K (𝔭.asIdeal ^ k) z = 1 := hz
      show fB (normModI K (𝔭.asIdeal ^ k) (z * mkA (ζ s))) ≠ 0
      rw [normModI_mul, hz', one_mul, normModI_mk, hζ s hs]
      exact hs.1
    · rintro ⟨z, s⟩ ⟨hz, hs⟩ ⟨z', s'⟩ ⟨hz', hs'⟩ heq
      have hz1 : normModI K (𝔭.asIdeal ^ k) z = 1 := hz
      have hz1' : normModI K (𝔭.asIdeal ^ k) z' = 1 := hz'
      have heq' : z * mkA (ζ s) = z' * mkA (ζ s') := heq
      have hss : s = s' := by
        have := congrArg (normModI K (𝔭.asIdeal ^ k)) heq'
        rw [normModI_mul, normModI_mul, hz1, hz1', one_mul, one_mul, normModI_mk, normModI_mk,
          hζ s hs, hζ s' hs'] at this
        exact this
      subst hss
      obtain ⟨w', hw'⟩ := hinv s hs
      have : z = z' := by
        calc z = z * (mkA (ζ s) * w') := by rw [hw', mul_one]
          _ = (z * mkA (ζ s)) * w' := by ring
          _ = (z' * mkA (ζ s)) * w' := by rw [heq']
          _ = z' * (mkA (ζ s) * w') := by ring
          _ = z' := by rw [hw', mul_one]
      rw [this]
  -- (4) arithmetic
  have hq2 : 2 ≤ Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) := by
    have : Nontrivial (𝓞 K.F ⧸ 𝔭.asIdeal) := Ideal.Quotient.nontrivial_iff.2 𝔭.isPrime.ne_top
    exact Finite.one_lt_card
  have key : S.ncard * Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k)
      ≤ 2 * Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) := by
    obtain ⟨r, hr⟩ : ∃ r, Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal) = r + 1 := ⟨_, (Nat.sub_add_cancel
      (by omega : 1 ≤ Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal))).symm⟩
    rw [hr] at h3A h3B
    set kB := Nat.card fB.toAddMonoidHom.ker
    set kA := Nat.card fA.toAddMonoidHom.ker
    have hr0 : 0 < r := by omega
    have eB : Ub.ncard = r * kB := by
      have : Ub.ncard + kB = (r + 1) * kB := by rw [h2B, h3B]
      linarith
    have eA : UA.ncard = r * kA := by
      have : UA.ncard + kA = (r + 1) * kA := by rw [h2A, h3A]
      linarith
    have h5 : r * (S.ncard * kB) ≤ r * (2 * kA) := by
      calc r * (S.ncard * kB) = S.ncard * Ub.ncard := by rw [eB]; ring
        _ ≤ S.ncard * (2 * Hb.ncard) := Nat.mul_le_mul_left _ h1
        _ = 2 * (S.ncard * Hb.ncard) := by ring
        _ ≤ 2 * UA.ncard := Nat.mul_le_mul_left _ h3
        _ = r * (2 * kA) := by rw [eA]; ring
    have h6 : S.ncard * kB ≤ 2 * kA := Nat.le_of_mul_le_mul_left h5 hr0
    rw [h3A, h3B]
    calc S.ncard * ((r + 1) * kB) = (r + 1) * (S.ncard * kB) := by ring
      _ ≤ (r + 1) * (2 * kA) := Nat.mul_le_mul_left _ h6
      _ = 2 * ((r + 1) * kA) := by ring
  unfold UnitFibreBound
  have e : Nat.card {z : 𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K) //
      normModI K (𝔭.asIdeal ^ k) z = 1} = S.ncard :=
    Nat.card_coe_set_eq (fibSet K (𝔭.asIdeal ^ k) 1)
  rw [e]
  have keyR : (S.ncard : ℝ) * (Nat.card (𝓞 K.F ⧸ 𝔭.asIdeal ^ k) : ℝ)
      ≤ 2 * (Nat.card (𝓞 K.K ⧸ (𝔭.asIdeal ^ k).map (inclO K)) : ℝ) := by exact_mod_cast key
  linarith

end Wild

/-- **(LC), wildly ramified case, proved**: `UnitNormsWild K` holds for every `K`. -/
theorem unitNormsWild (K : CField) : UnitNormsWild K := by
  intro 𝔭 k hk hkind h2
  obtain ⟨D, hram⟩ := nonSplitData_ramified K 𝔭 hkind
  exact Wild.unitFibreBound_wild K 𝔭 D hram h2 k hk

/-- `UnitNormsRamified K` holds for every `K`. -/
theorem unitNormsRamified (K : CField) : UnitNormsRamified K :=
  unitNormsRamified_of_wild K (unitNormsWild K)

/-- **Theorem `cm:thm:NK`** (norm Kneser inequality at the finite places), unconditionally. -/
theorem normKneserLevel (K : CField) : NormKneserLevel K :=
  normKneserLevel_of_wild K (unitNormsWild K)

end

end NKLevel
end PartIV
end ArithmeticRigidity
