/-
# Part IV, Section `nc:sec:EQ`: the local norms have positive Haar measure

See the header of `EQSIdeal.lean` for the files of the package.

Proved (no hypotheses): `rangePos : RangePos K 𝔞`, that is `Haar(N(𝔞_p)) > 0` for every rational
prime `p`, in the model `𝔫_{0,p} = ℤ_p^g` of `SettingAdelic.lean` (the positivity in Lemma
`nc:lem:localnorms`; `EQSMeasure.lean` had it as a (P) hypothesis).

Proof. Let `y₀ ∈ 𝔞 ∖ {0}`, `ν₀ = N(y₀)`, `c ∈ ℕ` with `c 𝔫₀ ⊆ ν₀ 𝒪_F` (`exists_clear`), `p^a ∥ c`.
If `ν ≡ ν₀` modulo `p^{a+3} 𝔫₀`, then `ν ≡ ν₀ (1 + p³ t)` modulo `p^m 𝔫₀` with `t ∈ 𝒪_F`, for
every `m`; `1 + p³ t` is a square modulo `p^{3+m}` in `𝒪_F` (`exists_sqrt_mod`, Hensel's lemma by
hand, valid for `p = 2` also), `≡ s²`, so `ν ≡ N(s y₀)` modulo `p^m 𝔫₀` (`exists_norm_near`).
Since `N(𝔞_p)` is closed (`FibAd.isClosed_range_normHatP`) and `𝔫₀` is dense in `𝔫_{0,p}`, the
residue class of `ν₀` modulo `p^{a+3}` lies in `N(𝔞_p)` (`exists_ballP_subset_range`), and it has
Haar measure `p^{-(a+3)g}` (`haarNP_ballP`).
-/
import ArithmeticRigidity.PartIV.EQSMeasure

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQS

open PartIII EQ

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. Square roots modulo powers of `p` -/

/-- Hensel's lemma for `x² = 1 + p³ t`, by hand, in any commutative ring: for every `j` there is
`s ≡ 1 (mod p)` with `s² ≡ 1 + p³ t (mod p^{3+j})`. -/
theorem exists_sqrt_mod {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (t : R) (j : ℕ) :
    ∃ s s₁ q : R, s = 1 + (p : R) * s₁ ∧ s ^ 2 = 1 + (p : R) ^ 3 * t + (p : R) ^ (3 + j) * q := by
  induction j with
  | zero => exact ⟨1, 0, -t, by ring, by ring⟩
  | succ j ih =>
    obtain ⟨s, s₁, q, hs, hq⟩ := ih
    rcases hp.eq_two_or_odd' with h2 | hodd
    · subst h2
      refine ⟨s - 2 ^ (2 + j) * q, s₁ - 2 ^ (1 + j) * q, -q * s₁ + 2 ^ j * q ^ 2, ?_, ?_⟩
      · rw [hs]; push_cast; ring
      · push_cast at hq hs ⊢
        subst hs
        linear_combination hq
    · obtain ⟨k, hk⟩ := hodd
      have hk' : (p : R) = 2 * (k : R) + 1 := by rw [hk]; push_cast; ring
      refine ⟨s + (p : R) ^ (3 + j) * q * k, s₁ + (p : R) ^ (2 + j) * q * k,
        q * (1 + 2 * k * s₁) + (p : R) ^ (2 + j) * q ^ 2 * (k : R) ^ 2, ?_, ?_⟩
      · rw [hs]; ring
      · subst hs
        linear_combination hq - (p : R) ^ (3 + j) * q * hk'

/-! ## 2. `𝔫₀` and a principal ideal -/

/-- A positive integer `c` with `c 𝔫₀ ⊆ ν₀ 𝒪_F`. -/
theorem exists_clear {ν₀ : K.F} (hν₀ : ν₀ ≠ 0) :
    ∃ c : ℕ, 0 < c ∧ ∀ w ∈ n0 K 𝔞, ∃ r : 𝓞 K.F, (c : K.F) * w = ν₀ * (r : K.F) := by
  obtain ⟨α, β, hβ, hαβ⟩ := IsFractionRing.div_surjective (A := 𝓞 K.F) ν₀
  have hβ0 : ((β : 𝓞 K.F) : K.F) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hβ
    exact_mod_cast this
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply hν₀
    rw [← hαβ]; simp
  set d : 𝓞 K.F := ((n0 K 𝔞).den : 𝓞 K.F) with hd
  have hd0 : d ≠ 0 := nonZeroDivisors.coe_ne_zero (n0 K 𝔞).den
  have key : ∀ x : 𝓞 K.F, x ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ x' : 𝓞 K.F, (n : 𝓞 K.F) = x * x' := by
    intro x hx
    refine ⟨Ideal.absNorm (Ideal.span {x}), ?_, ?_⟩
    · refine Nat.pos_of_ne_zero fun h => hx ?_
      rw [Ideal.absNorm_eq_zero_iff] at h
      simpa using h
    · exact Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem _) |>.imp fun a ha => by
        rw [← ha]; ring
  obtain ⟨nα, hnα, α', hα'⟩ := key α hα0
  obtain ⟨nd, hnd, d', hd'⟩ := key d hd0
  refine ⟨nα * nd, Nat.mul_pos hnα hnd, fun w hw => ?_⟩
  have h1 : (n0 K 𝔞).den • w ∈ (n0 K 𝔞).den • (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) :=
    Submodule.smul_mem_pointwise_smul _ _ _ hw
  rw [FractionalIdeal.den_mul_self_eq_num] at h1
  obtain ⟨a, -, ha⟩ := h1
  have ha' : ((a : 𝓞 K.F) : K.F) = (d : K.F) * w := by
    simpa [Algebra.smul_def, Submonoid.smul_def] using ha
  refine ⟨β * α' * d' * a, ?_⟩
  have e1 : ((nα : ℕ) : K.F) = (α : K.F) * (α' : K.F) := by
    have := congrArg (fun x : 𝓞 K.F => (x : K.F)) hα'
    simpa using this
  have e2 : ((nd : ℕ) : K.F) = (d : K.F) * (d' : K.F) := by
    have := congrArg (fun x : 𝓞 K.F => (x : K.F)) hd'
    simpa using this
  have e3 : ν₀ * (β : K.F) = (α : K.F) := by
    rw [← hαβ]
    show algebraMap _ _ α / algebraMap _ _ β * _ = _
    field_simp
  push_cast
  rw [e1, e2]
  linear_combination (α : K.F) * (α' : K.F) * (d' : K.F) * (-ha') -
    (α' : K.F) * (d' : K.F) * (a : K.F) * e3

/-! ## 3. Norms near `ν₀` -/

theorem relNorm_incl_mul (s : K.F) (y : K.K) : relNorm K (incl K s * y) = s ^ 2 * relNorm K y := by
  apply (incl K).injective
  rw [map_mul, map_pow, incl_relNorm, incl_relNorm, map_mul, tau_incl]
  ring

/-- If `ν ≡ ν₀ = N(y₀)` modulo `p^{a+3} 𝔫₀`, where `c 𝔫₀ ⊆ ν₀ 𝒪_F` and `p^a ∥ c`, then `ν` is
congruent to norms of elements of `𝔞` (multiples `s y₀`, `s ∈ 𝒪_F`) modulo every `p^m 𝔫₀`. -/
theorem exists_norm_near {p : ℕ} (hp : p.Prime) {y₀ : K.K} (hy₀ : y₀ ∈ 𝔞) (ν₀ : N0 K 𝔞)
    (hν₀ : (ν₀ : K.F) = relNorm K y₀) {c c' a : ℕ} (hc : c = p ^ a * c') (hpc : ¬ p ∣ c')
    (hclear : ∀ w ∈ n0 K 𝔞, ∃ r : 𝓞 K.F, (c : K.F) * w = (ν₀ : K.F) * (r : K.F))
    (ν w : N0 K 𝔞) (hνw : (ν : K.F) - ν₀ = (p : K.F) ^ (a + 3) * w) (m : ℕ) :
    ∃ y : K.K, y ∈ 𝔞 ∧ ∃ w' : N0 K 𝔞, relNorm K y - (ν : K.F) = (p : K.F) ^ m * (w' : K.F) := by
  obtain ⟨r, hr⟩ := hclear w w.2
  have hcop : IsCoprime ((c' : ℕ) : ℤ) ((p ^ m : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hpc).symm.pow_right m)
  obtain ⟨e, b, heb⟩ := hcop
  obtain ⟨s, s₁, q, -, hq⟩ := exists_sqrt_mod (R := 𝓞 K.F) hp ((e : 𝓞 K.F) * r) m
  refine ⟨incl K (s : K.F) * y₀, ?_, (-b) • (ν - ν₀) + (((p : 𝓞 K.F) ^ 3 * q) • ν₀), ?_⟩
  · have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem (inclO K s) hy₀
    exact this
  · rw [relNorm_incl_mul, ← hν₀]
    have h1 : ((p : K.F) ^ a * (c' : K.F)) * (w : K.F) = (ν₀ : K.F) * (r : K.F) := by
      rw [← hr, hc]; push_cast; ring
    have h2 : (e : K.F) * (c' : K.F) + (b : K.F) * (p : K.F) ^ m = 1 := by
      have := congrArg (fun x : ℤ => (x : K.F)) heb
      simpa using this
    have h3 : (s : K.F) ^ 2 = 1 + (p : K.F) ^ 3 * ((e : K.F) * (r : K.F)) +
        (p : K.F) ^ (3 + m) * (q : K.F) := by
      have := congrArg (fun x : 𝓞 K.F => (x : K.F)) hq
      simpa using this
    have h5 : (((-b) • (ν - ν₀) + (((p : 𝓞 K.F) ^ 3 * q) • ν₀) : N0 K 𝔞) : K.F) =
        -(b : K.F) * ((ν : K.F) - ν₀) + ((p : K.F) ^ 3 * (q : K.F)) * (ν₀ : K.F) := by
      simp [Algebra.smul_def]
    rw [h5]
    linear_combination (ν₀ : K.F) * h3 - (p : K.F) ^ 3 * (e : K.F) * h1 -
      (e : K.F) * (c' : K.F) * hνw + ((ν : K.F) - ν₀) * h2

/-! ## 4. A residue class inside `N(𝔞_p)` -/

variable (p : ℕ) [Fact p.Prime]

theorem mem_ballP_iff (N : ℕ) (z z₀ : NHatP K 𝔞 p) :
    z ∈ ballP K 𝔞 p N z₀ ↔ ∀ i, z i - z₀ i ∈ Ideal.span {(p : ℤ_[p]) ^ N} := by
  refine forall_congr' fun i => ?_
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

theorem exists_of_mem_ballP (n : ℕ) (ν ν₀ : N0 K 𝔞)
    (h : diagNP K 𝔞 p ν ∈ ballP K 𝔞 p n (diagNP K 𝔞 p ν₀)) :
    ∃ w : N0 K 𝔞, (ν : K.F) - ν₀ = (p : K.F) ^ n * (w : K.F) := by
  have hdvd : ∀ k, ((p ^ n : ℕ) : ℤ) ∣ (basisN K 𝔞).repr (ν - ν₀) k := by
    intro k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3 : PadicInt.toZModPow n (diagNP K 𝔞 p (ν - ν₀) k) = 0 := by
      rw [diagNP_sub]
      simp only [Pi.sub_apply, map_sub]
      rw [h k, sub_self]
    have h4 : PadicInt.toZModPow n (diagNP K 𝔞 p (ν - ν₀) k) =
        (((basisN K 𝔞).repr (ν - ν₀) k : ℤ) : ZMod (p ^ n)) := by
      show PadicInt.toZModPow n ((((basisN K 𝔞).repr (ν - ν₀) k : ℤ) : ℤ_[p])) = _
      rw [map_intCast]
    rw [← h4, h3]
  obtain ⟨w, hw⟩ := exists_eq_nsmul_of_dvd K 𝔞 (p ^ n) (ν - ν₀) hdvd
  refine ⟨w, ?_⟩
  have := congrArg (fun x : N0 K 𝔞 => (x : K.F)) hw
  simp only [AddSubgroupClass.coe_sub, Submodule.coe_smul_of_tower, nsmul_eq_mul] at this
  rw [this]; push_cast; ring

theorem diagNP_sub_mem (m : ℕ) (ν' ν w : N0 K 𝔞)
    (h : (ν' : K.F) - ν = (p : K.F) ^ m * (w : K.F)) (i : IdxN K 𝔞) :
    diagNP K 𝔞 p ν' i - diagNP K 𝔞 p ν i ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
  have h1 : ν' - ν = (p ^ m) • w := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, Submodule.coe_smul_of_tower, nsmul_eq_mul]
    rw [h]; push_cast; ring
  have h2 : diagNP K 𝔞 p ν' i - diagNP K 𝔞 p ν i = diagNP K 𝔞 p (ν' - ν) i := by
    rw [diagNP_sub]; rfl
  rw [h2, h1, Ideal.mem_span_singleton]
  refine ⟨diagNP K 𝔞 p w i, ?_⟩
  show ((((basisN K 𝔞).repr ((p ^ m) • w) i : ℤ) : ℤ_[p])) =
    (p : ℤ_[p]) ^ m * ((((basisN K 𝔞).repr w i : ℤ) : ℤ_[p]))
  simp

/-- A residue class of `𝔫_{0,p}` that consists of norms from `𝔞_p` (the norm is open at `y₀ ≠ 0`;
Lemma `nc:lem:localnorms`). -/
theorem exists_ballP_subset_range (h𝔞 : 𝔞 ≠ 0) :
    ∃ (n : ℕ) (ν₀ : N0 K 𝔞),
      ballP K 𝔞 p n (diagNP K 𝔞 p ν₀) ⊆ Set.range (normHatP K 𝔞 p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨y₀, hy₀, hy0⟩ : ∃ y ∈ 𝔞, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h𝔞 (FractionalIdeal.eq_zero_iff.2 hcon)
  set ν₀ : N0 K 𝔞 := ⟨relNorm K y₀, FibAd.relNorm_mem_n0 K 𝔞 hy₀⟩ with hν₀
  have hν0 : (ν₀ : K.F) ≠ 0 := fun h => hy0 ((relNorm_eq_zero K).1 h)
  obtain ⟨c, hcpos, hclear⟩ := exists_clear K 𝔞 hν0
  obtain ⟨a, c', hpc, hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hcpos.ne' p hp.ne_one
  refine ⟨a + 3, ν₀, fun z hz => ?_⟩
  rw [← (FibAd.isClosed_range_normHatP K 𝔞 p).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hp1 : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hp1
  set M := max m (a + 3) with hM
  obtain ⟨ν, hν⟩ := (FibAd.denseRange_diagNP K 𝔞 p).exists_mem_open
    (isClopen_ballP K 𝔞 p M z).2 ⟨z, fun i => rfl⟩
  rw [mem_ballP_iff] at hν hz
  have hle : Ideal.span {(p : ℤ_[p]) ^ M} ≤ Ideal.span {(p : ℤ_[p]) ^ (a + 3)} :=
    (Ideal.span_singleton_le_span_singleton).2 (pow_dvd_pow _ (le_max_right _ _))
  have hν' : diagNP K 𝔞 p ν ∈ ballP K 𝔞 p (a + 3) (diagNP K 𝔞 p ν₀) := by
    rw [mem_ballP_iff]
    intro i
    have := Ideal.add_mem _ (hle (hν i)) (hz i)
    rwa [sub_add_sub_cancel] at this
  obtain ⟨w, hw⟩ := exists_of_mem_ballP K 𝔞 p (a + 3) ν ν₀ hν'
  obtain ⟨y, hy, w', hw'⟩ := exists_norm_near K 𝔞 hp hy₀ ν₀ rfl hc hpc hclear ν w hw M
  set ν' : N0 K 𝔞 := ⟨relNorm K y, FibAd.relNorm_mem_n0 K 𝔞 hy⟩ with hν'
  refine ⟨diagNP K 𝔞 p ν', ⟨diagAP K 𝔞 p ⟨y, hy⟩, (FibAd.normHatP_spec K 𝔞 p).2 ⟨y, hy⟩ ν' rfl⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  have h1 : z i - diagNP K 𝔞 p ν' i ∈ Ideal.span {(p : ℤ_[p]) ^ M} := by
    have h2 := diagNP_sub_mem K 𝔞 p M ν' ν w' hw' i
    have := Ideal.sub_mem _ (Ideal.neg_mem_iff _ |>.2 (hν i)) h2
    have e : -(diagNP K 𝔞 p ν i - z i) - (diagNP K 𝔞 p ν' i - diagNP K 𝔞 p ν i) =
        z i - diagNP K 𝔞 p ν' i := by ring
    rwa [e] at this
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at h1
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (h1.trans ?_) hm
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one hp0 hp1.le (le_max_left _ _)

/-- **`Haar(N(𝔞_p)) > 0`** (Lemma `nc:lem:localnorms`, positivity), in the model. -/
theorem rangePos : RangePos K 𝔞 := by
  intro q
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  by_cases h𝔞 : 𝔞 = 0
  · subst h𝔞
    have huniv : Set.range (normHatP K 0 q) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      have hz : z ∈ closure (Set.range (diagNP K 0 q)) :=
        (FibAd.denseRange_diagNP K 0 (q : ℕ)) z
      have hsub : Set.range (diagNP K 0 q) ⊆ Set.range (normHatP K 0 q) := by
        rintro _ ⟨ν, rfl⟩
        have h0 : (0 : K.K) ∈ (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :=
          (FractionalIdeal.mem_zero_iff _).2 rfl
        refine ⟨diagAP K 0 q ⟨0, h0⟩, (FibAd.normHatP_spec K 0 q).2 ⟨0, h0⟩ ν ?_⟩
        rw [n0_zero_eq K ν ν.2]
        apply (incl K).injective
        rw [incl_relNorm]; simp
      exact (closure_minimal hsub (FibAd.isClosed_range_normHatP K 0 q)) hz
    rw [huniv, haarNP_univ]
    exact one_ne_zero
  · obtain ⟨n, ν₀, hsub⟩ := exists_ballP_subset_range K 𝔞 q h𝔞
    intro h0
    have := measure_mono_null hsub h0
    rw [haarNP_ballP] at this
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _) this

end

end EQS
end PartIV
end ArithmeticRigidity
