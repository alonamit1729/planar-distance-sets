/-
# Part IV, `nc:thm:NKinf`: the density of the local norms from a count at finite level

* `haar_range_le_count`: `Haar(N(𝔞_p)) ≤ #N(𝒪_K/p^j) / #(𝒪_F/p^j)` for every `j` (through the
  level maps of `AdlMaps.lean`: the classes modulo `p^j` that meet `N(𝔞_p)` are norm classes).
* `NormClassCount K`: for every rational prime `p` and `ε > 0` there is `j` with
  `#N(𝒪_K/p^j) ≤ (∏_{v ∣ p} d_v + ε) #(𝒪_F/p^j)`.
* **`normDensityLe_of_count : 𝔞 ≠ 0 → NormClassCount K → NormDensityLe K 𝔞`**.

## The remaining hypothesis `NormClassCount K`

It is the upper half of Lemma `cm:lem:local`(a) = `nc:lem:localnorms` (measures), stated for
the finite rings; it does not involve `𝔞` or the adelic model, and it is of the same kind as
the hypotheses of `NKLevelMain.lean` (which are the lower half). By the Chinese remainder
theorem (`NKLevelChain.lean`) it is a statement at each prime `𝔭 ∣ p` of `F`:
`#N(𝒪_K/𝔭^k𝒪_K) ≤ (d_𝔭 + ε) q^k` for large `k`.
* split `𝔭`: `d = 1`, nothing to prove;
* (P) inert `𝔭`: a nonzero norm class has even valuation (`N(z) ∈ 𝔭^{2a} ∖ 𝔭^{2a+1}` for
  `z ∈ 𝔓^a ∖ 𝔓^{a+1}`), so there are at most `1 + ∑_{a even} (q^{k-a} - q^{k-a-1})` of them;
* (P) ramified `𝔭 ∤ 2`: the norm of a unit is a square modulo `𝔭` (`τ` is trivial on
  `𝒪_K/𝔓 = 𝒪_F/𝔭`), so at most half of the unit classes are norms of units, and
  `N(𝔓^a ∖ 𝔓^{a+1}) ⊆ N(ϖ)^a N(units)`;
* (L) ramified `𝔭 ∣ 2`: the norms of the units of `𝒪_{K,v}` have index at least `2` in `𝒪_v^×`
  (local class field theory, (LC) of part3.tex; the companion of `UnitNormsWild` of
  `NKLevelTame.lean`, which is "index at most 2").

No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.AdlMain

open MeasureTheory Set NumberField
open scoped ENNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Adl

open PartIII PartII.NormKneser PartII.Fibres Arch

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P)/(L), Lemma `nc:lem:localnorms` (measures), upper bound, at finite level**: for every
rational prime `p` and `ε > 0` there is a level `p^j` at which the number of classes of
`𝒪_F/p^j` that are norms from `𝒪_K/p^j` is at most `(∏_{v ∣ p} d_v + ε) · #(𝒪_F/p^j)`,
`d_v = 1, q_v/(q_v+1), 1/2` for split, inert, ramified `v`. A statement about the finite
factors `levelFactor K (p^j)` only (no `𝔞`, no adelic model). -/
def NormClassCount : Prop :=
  ∀ (p : Nat.Primes) (ε : ℝ), 0 < ε → ∃ j : ℕ,
    ((Set.range (normModM K ((p : ℕ) ^ j))).ncard : ℝ) ≤
      (densityM K (p : ℕ) + ε) * Nat.card (𝓞 K.F ⧸ levelIdealF K ((p : ℕ) ^ j))

variable {K 𝔞}

theorem mem_primesDvd_prime (p q : Nat.Primes) : q ∈ primesDvd (p : ℕ) ↔ q = p := by
  rw [mem_primesDvd p.2.ne_zero]
  constructor
  · intro h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 h)
  · rintro rfl
    exact dvd_rfl

/-- The Haar measure of `N(𝔞_p)` is at most the proportion of norm classes at every level
`p^j`. -/
theorem haar_range_le_count (p : Nat.Primes) {j : ℕ}
    (φ : LevelMaps K 𝔞 (p : ℕ) p.2.ne_zero j) :
    haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≤
      ((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ≥0∞) *
        (Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T : ℝ≥0∞)⁻¹ := by
  have hsub : (fun δ : NHat K 𝔞 => δ p) ⁻¹' Set.range (normHatP K 𝔞 p) ⊆
      φ.r ⁻¹' Set.range (LF K (p : ℕ) p.2.ne_zero j).N := by
    rintro δ ⟨y, hy⟩
    let x : AHat K 𝔞 := Function.update 0 p y
    have hx : x p = y := Function.update_self _ _ _
    have h1 : φ.r δ = φ.r (normFin K 𝔞 x) := by
      rw [φ.r_eq]
      intro q hq
      obtain rfl := (mem_primesDvd_prime p q).1 hq
      have : δ q - normFin K 𝔞 x q = 0 := by
        show δ q - normHatP K 𝔞 q (x q) = 0
        rw [hx, hy, sub_self]
      rw [this]
      exact zero_mem_lvl _
    exact ⟨φ.q x, (φ.r_norm x).symm.trans h1.symm⟩
  have hmeas : muN K 𝔞 (φ.r ⁻¹' Set.range (LF K (p : ℕ) p.2.ne_zero j).N) =
      ((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ≥0∞) *
        (Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T : ℝ≥0∞)⁻¹ := by
    obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (LF K (p : ℕ) p.2.ne_zero j).T,
        (Fs : Set (LF K (p : ℕ) p.2.ne_zero j).T) = Set.range (LF K (p : ℕ) p.2.ne_zero j).N :=
      ⟨(Set.toFinite _).toFinset, Set.Finite.coe_toFinset _⟩
    rw [← hFs, Set.ncard_coe_finset, ← sum_measure_preimage_singleton _ fun c _ =>
      (isOpen_fibre p.2.ne_zero φ.r φ.r_eq φ.r_surj c).measurableSet]
    simp only [φ.muN_fibre', Finset.sum_const, nsmul_eq_mul]
  calc haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p))
      = muN K 𝔞 ((fun δ : NHat K 𝔞 => δ p) ⁻¹' Set.range (normHatP K 𝔞 p)) :=
        (muN_eval p (measurableSet_range K 𝔞 p)).symm
    _ ≤ muN K 𝔞 (φ.r ⁻¹' Set.range (LF K (p : ℕ) p.2.ne_zero j).N) := measure_mono hsub
    _ = _ := hmeas

/-- **`NormDensityLe` from the count of norm classes at finite level.** -/
theorem normDensityLe_of_count (h𝔞 : 𝔞 ≠ 0) (hC : NormClassCount K) : NormDensityLe K 𝔞 := by
  intro p
  have hfin : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≠ ⊤ := measure_ne_top _ _
  have hreal : (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p))).toReal ≤ densityM K (p : ℕ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := hC p ε hε
    obtain ⟨φ⟩ := nonempty_levelMaps (K := K) (𝔞 := 𝔞) h𝔞 p.2.ne_zero j
    have h1 := haar_range_le_count p φ
    have : Nonempty (LF K (p : ℕ) p.2.ne_zero j).T := ⟨(LF K (p : ℕ) p.2.ne_zero j).N 0⟩
    have hpos : (0 : ℝ) < Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T := by
      exact_mod_cast Fintype.card_pos
    have h2 : ((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ≥0∞) *
        (Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ) /
          Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
    rw [h2] at h1
    have h3 : ((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ) /
        Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T ≤ densityM K (p : ℕ) + ε := by
      rw [div_le_iff₀ hpos]
      have hj' : ((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ) ≤
          (densityM K (p : ℕ) + ε) * Nat.card (LF K (p : ℕ) p.2.ne_zero j).T := hj
      rwa [Nat.card_eq_fintype_card] at hj'
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (densityM_nonneg K _) hε.le)
      (h1.trans (ENNReal.ofReal_le_ofReal h3))
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

end

end Adl
end PartIV
end ArithmeticRigidity
