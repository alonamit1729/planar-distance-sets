/-
# EQNMain: `EQL.NormIffEta K 𝔞` (Lemma `nc:lem:localnorms`, description of the local norms)

Paper: `hexagon/part4.tex`, Lemma `nc:lem:localnorms` and its use in Lemma `nc:lem:cellmeasure`:
a nonzero `ν₀ ∈ 𝔫₀` is a norm from `𝔞_p = ∏_{v ∣ p} 𝔞_v` if and only if `η_v(ν₀) = 1` at the
ramified `v ∣ p` and `v(𝔪_{ν₀})` is even at the inert `v ∣ p`.

Package `EQN*` (namespace `PartIV.EQN`):
* `EQNCount.lean`: exponents of fractional ideals at a prime (generic);
* `EQNFwd.lean`: the direction `⟹` (`normIffEta_mp`), the symbol at an inert prime (`inert_iff`);
* `EQNIntegral.lean`: norms from `𝒪_K` modulo `v^m` (`core_split`, `core_nonsplit`);
* this file: the direction `⟸` and the conclusions.

## Results

* `isLocalNorm_mul`, `isLocalNorm_of_mul`: at a non-split `v` the local norms are closed under
  products and quotients (from `LocalSymbols K`).
* `exists_norm_local`: for `ν ∈ 𝔫₀ ∖ {0}` and a prime `v` that is split or at which `ν` is a local
  norm, and every `m`: there is `y ∈ 𝔞` with `N(y) ≡ ν` modulo `v^m 𝔫₀`
  (`y = y₀ w`, `v(N y₀) = v(𝔫₀)`, `w ∈ 𝒪_K` from `EQNIntegral.lean`).
* `relNorm_add_mul_sub_mem`, `exists_norm_finset`: the same for finitely many primes at once
  (Chinese remainder theorem in `𝒪_F`; `N(a + c d) - N(a) ∈ c 𝔫₀` for `a, d ∈ 𝔞`, `c ∈ 𝒪_F`).
* `exists_norm_approx`: hence `y ∈ 𝔞` with `N(y) ≡ ν` modulo `p^n 𝔫₀`, if the condition holds at
  all `v ∣ p`.
* `mem_range_of_local`: hence `ν ∈ N(𝔞_p)` (the range of `normHatP` is closed).
* **`normIffEta_mpr`**, **`normIffEta : LocalSymbols K → 𝔞 ≠ 0 → EQL.NormIffEta K 𝔞`**.
* **`cellMeasureEq : LocalSymbols K → EQO.CellMeasureEq K 𝔞`** (Lemma `nc:lem:cellmeasure`), and
  `cellMeasureEq_of_literature : EQLiterature K → EQO.CellMeasureEq K 𝔞`.

## Hypotheses

(L) `EQ.LocalSymbols K` only (field `symbols` of `EQ.EQLiterature K`). No (P) hypothesis remains.
Of `LocalSymbols K` the proof uses:
* at a prime that is neither split nor ramified: `a` is a local norm iff `|a|_v` is a square in
  the value group (`inert_iff`, `isLocalNorm_mul`, `isLocalNorm_of_mul`, units);
* at a ramified prime: `η_v(ab) = 1 ↔ (η_v(a) = 1 ↔ η_v(b) = 1)` and `η_v = 1` on a neighbourhood
  of `1` (`isLocalNorm_mul`, `isLocalNorm_of_mul`, `exists_level`).
The clause for split primes and the clause "not all units are norms" are not used: at a split
prime `core_split` needs no local symbol.

## ISSUES

1. No error found in the paper's Lemma `nc:lem:localnorms`. `EQL.NormIffEta` as defined is correct
   and is proved as stated.
2. Dyadic primes (question of an earlier audit): `IsRamPrime K v` says that `τ` acts trivially on
   `𝒪_K/𝔓` for a prime `𝔓 ∣ v`. This holds exactly at the ramified primes, tame or wild
   (`NKLevel.nonSplitData_ramified` proves `v𝒪_K = 𝔓²` from it, also above 2), and fails at the
   inert primes (there `τ` is the Frobenius of `𝒪_K/𝔓` over `𝒪_F/v`). So the three cases of
   `LocalSymbols K` are the split, inert and ramified primes also above 2, and the clauses used
   here are true there: at an unramified inert `v` the norm group is `{a : v(a) even}`; at a
   ramified `v` the norm group has index 2 in `F_v^×` and contains `1 + 𝔭_v^f` for `f` at least
   the conductor exponent (which is `> 1` at wild primes; the statement only asks for some `f`).
3. The proof does not use weak approximation as a hypothesis: `F` is dense in each `F_v`
   (Mathlib), and the primes above `p` are combined by the Chinese remainder theorem.
-/
import ArithmeticRigidity.PartIV.EQNIntegral
import ArithmeticRigidity.PartIV.EQLatDens

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open HeightOneSpectrum FractionalIdeal
open scoped ENNReal Classical nonZeroDivisors Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace EQN

open PartIII EQ EQS EQO EQL

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## 1. Local norms at a non-split prime form a group (from `LocalSymbols`) -/

theorem isLocalNorm_mul (hLS : LocalSymbols K) {v : PrimeF K} (hns : ¬ IsSplitPrime K v)
    {a b : v.adicCompletion K.F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : IsLocalNorm K v a)
    (hb : IsLocalNorm K v b) : IsLocalNorm K v (a * b) := by
  by_cases hr : IsRamPrime K v
  · exact (((hLS v).2.2 hr).2.1 a b ha0 hb0).2 ⟨fun _ => hb, fun _ => ha⟩
  · obtain ⟨x, hx⟩ := ((hLS v).2.1 hns hr a ha0).1 ha
    obtain ⟨y, hy⟩ := ((hLS v).2.1 hns hr b hb0).1 hb
    refine ((hLS v).2.1 hns hr _ (mul_ne_zero ha0 hb0)).2 ⟨x * y, ?_⟩
    rw [map_mul, map_mul, hx, hy, mul_pow]

theorem isLocalNorm_of_mul (hLS : LocalSymbols K) {v : PrimeF K} (hns : ¬ IsSplitPrime K v)
    {a b : v.adicCompletion K.F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : IsLocalNorm K v (a * b))
    (hb : IsLocalNorm K v b) : IsLocalNorm K v a := by
  by_cases hr : IsRamPrime K v
  · exact ((((hLS v).2.2 hr).2.1 a b ha0 hb0).1 hab).2 hb
  · obtain ⟨x, hx⟩ := ((hLS v).2.1 hns hr _ (mul_ne_zero ha0 hb0)).1 hab
    obtain ⟨y, hy⟩ := ((hLS v).2.1 hns hr b hb0).1 hb
    have hy0 : Valued.v y ≠ 0 := by
      intro h0
      rw [h0] at hy
      have : Valued.v b ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
      exact this (by rw [hy]; simp)
    refine ((hLS v).2.1 hns hr a ha0).2 ⟨x / y, ?_⟩
    rw [map_div₀, div_pow, ← hx, ← hy, map_mul]
    rw [mul_div_assoc, div_self ((Valuation.ne_zero_iff _).2 hb0), mul_one]

/-- At a non-split prime the integers of `F` close to `1` are local norms. -/
theorem exists_level (hLS : LocalSymbols K) {v : PrimeF K} (hns : ¬ IsSplitPrime K v) :
    ∃ f : ℕ, 1 ≤ f ∧ ∀ t : 𝓞 K.F, t - 1 ∈ v.asIdeal ^ f →
      IsLocalNorm K v (((t : 𝓞 K.F) : K.F) : v.adicCompletion K.F) := by
  by_cases hr : IsRamPrime K v
  · obtain ⟨c, hc0, hc⟩ := ((hLS v).2.2 hr).2.2
    set f : ℕ := (-(WithZero.log c)).toNat + 1 with hf
    refine ⟨f, by omega, fun t ht => hc _ ?_⟩
    have h1 : v.valuation K.F (((t - 1 : 𝓞 K.F)) : K.F) ≤ WithZero.exp (-(f : ℤ)) :=
      (valuation_le_exp_iff v _ f).2 ht
    have h2 : ((((t : 𝓞 K.F) : K.F) : v.adicCompletion K.F) - 1) =
        ((((t - 1 : 𝓞 K.F)) : K.F) : v.adicCompletion K.F) := by
      have : (((t - 1 : 𝓞 K.F)) : K.F) = (t : K.F) - 1 := by push_cast; ring
      rw [this]
      show algebraMap K.F (v.adicCompletion K.F) (t : K.F) - 1 =
        algebraMap K.F (v.adicCompletion K.F) ((t : K.F) - 1)
      rw [map_sub, map_one]
    rw [h2, v.valuedAdicCompletion_eq_valuation']
    refine h1.trans ?_
    rw [← WithZero.exp_log hc0, WithZero.exp_le_exp]
    omega
  · refine ⟨1, le_rfl, fun t ht => ?_⟩
    have ht' : t ∉ v.asIdeal := by
      intro hmem
      rw [pow_one] at ht
      have h1 : (1 : 𝓞 K.F) ∈ v.asIdeal := by
        have := v.asIdeal.sub_mem hmem ht
        simpa using this
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hval : v.valuation K.F ((t : 𝓞 K.F) : K.F) = 1 := by
      rw [show ((t : 𝓞 K.F) : K.F) = algebraMap (𝓞 K.F) K.F t from rfl, valuation_of_algebraMap]
      exact intValuation_eq_one_iff.2 ht'
    have ht0 : (((t : 𝓞 K.F) : K.F) : v.adicCompletion K.F) ≠ 0 := by
      intro h0
      have := v.valuedAdicCompletion_eq_valuation' ((t : 𝓞 K.F) : K.F)
      rw [h0, hval] at this
      simp at this
    refine ((hLS v).2.1 hns hr _ ht0).2 ⟨1, ?_⟩
    rw [v.valuedAdicCompletion_eq_valuation', hval]
    simp

/-! ## 2. One prime -/

theorem smul_mem_n0 {x : K.F} (hx : x ∈ n0 K 𝔞) (c : 𝓞 K.F) : (c : K.F) * x ∈ n0 K 𝔞 := by
  have := Submodule.smul_mem (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) c hx
  rwa [Algebra.smul_def] at this

theorem add_mem_n0 {x y : K.F} (hx : x ∈ n0 K 𝔞) (hy : y ∈ n0 K 𝔞) : x + y ∈ n0 K 𝔞 :=
  Submodule.add_mem (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) hx hy

theorem sub_mem_n0 {x y : K.F} (hx : x ∈ n0 K 𝔞) (hy : y ∈ n0 K 𝔞) : x - y ∈ n0 K 𝔞 :=
  Submodule.sub_mem (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) hx hy

theorem add_mem_FIF {J : FIF K} {x y : K.F} (hx : x ∈ J) (hy : y ∈ J) : x + y ∈ J :=
  Submodule.add_mem (J : Submodule (𝓞 K.F) K.F) hx hy

theorem mul_mem_idealMul {I : Ideal (𝓞 K.F)} {c : 𝓞 K.F} (hc : c ∈ I) {x : K.F}
    (hx : x ∈ n0 K 𝔞) : (c : K.F) * x ∈ (I : FIF K) * n0 K 𝔞 :=
  FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K.F)⁰ hc) hx

/-- **One prime.** If `ν ∈ 𝔫₀ ∖ {0}` and `v` is split, or `ν` is a norm from `K ⊗_F F_v`, then for
every `m` there is `y ∈ 𝔞` with `N(y) ≡ ν` modulo `v^m 𝔫₀`. -/
theorem exists_norm_local (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν : ν ∈ n0 K 𝔞)
    (hν0 : ν ≠ 0) (v : PrimeF K)
    (h : IsSplitPrime K v ∨ IsLocalNorm K v (ν : v.adicCompletion K.F)) (m : ℕ) :
    ∃ y ∈ 𝔞, relNorm K y - ν ∈ ((v.asIdeal ^ m : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 := by
  obtain ⟨y₀, hy₀, hyn⟩ := exists_norm_notMem h𝔞 v
  have hN₀ : relNorm K y₀ ∈ n0 K 𝔞 := FibAd.relNorm_mem_n0 K 𝔞 hy₀
  have hN₀0 : relNorm K y₀ ≠ 0 := fun h0 => hyn (h0 ▸ zero_mem _)
  have hy₀0 : y₀ ≠ 0 := fun h0 => hN₀0 (by rw [h0]; exact (relNorm_eq_zero K).2 rfl)
  have hcount := count_eq_of_notMem v hN₀ hyn
  have hJ := EQS.n0_ne_zero K 𝔞 h𝔞
  set u : K.F := ν / relNorm K y₀ with hu
  have hu0 : u ≠ 0 := div_ne_zero hν0 hN₀0
  have huval : v.valuation K.F u ≤ 1 := by
    rw [valuation_eq_exp_count v hu0, hu, div_eq_mul_inv, count_span_mul v hν0 (inv_ne_zero hN₀0),
      count_span_inv, hcount, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have := (mem_iff_count hν0 hJ).1 hν v
    omega
  obtain ⟨a, ⟨r, hr⟩, har⟩ := exists_primeCompl_mul_eq_of_integer v u huval
  have har' : u * algebraMap (𝓞 K.F) K.F r = algebraMap (𝓞 K.F) K.F a := har
  -- the level
  obtain ⟨f, hf1, hf⟩ : ∃ f : ℕ, 1 ≤ f ∧ (¬ IsSplitPrime K v → ∀ t : 𝓞 K.F,
      t - 1 ∈ v.asIdeal ^ f → IsLocalNorm K v (((t : 𝓞 K.F) : K.F) : v.adicCompletion K.F)) := by
    by_cases hs : IsSplitPrime K v
    · exact ⟨1, le_rfl, fun h' => absurd hs h'⟩
    · obtain ⟨f, hf1, hf⟩ := exists_level hLS hs
      exact ⟨f, hf1, fun _ => hf⟩
  set m₁ : ℕ := max m f with hm₁
  obtain ⟨r', hr'⟩ := exists_mul_sub_one_mem v hr m₁
  have hr'f : r * r' - 1 ∈ v.asIdeal ^ f := Ideal.pow_le_pow_right (le_max_right m f) hr'
  have hr'm : r * r' - 1 ∈ v.asIdeal ^ m := Ideal.pow_le_pow_right (le_max_left m f) hr'
  have hrr0 : r * r' ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at hr'f
    have h1 : (1 : 𝓞 K.F) ∈ v.asIdeal := by
      have := Ideal.pow_le_self (by omega : f ≠ 0) hr'f
      simpa using this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  set T : 𝓞 K.F := a * r' with hT
  have hTu : (T : K.F) = u * ((r * r' : 𝓞 K.F) : K.F) := by
    show algebraMap (𝓞 K.F) K.F (a * r') = u * algebraMap (𝓞 K.F) K.F (r * r')
    rw [map_mul, map_mul, ← har']; ring
  have hTN : (T : K.F) * relNorm K y₀ = ν * ((r * r' : 𝓞 K.F) : K.F) := by
    rw [hTu, hu]; field_simp
  have hrr0' : ((r * r' : 𝓞 K.F) : K.F) ≠ 0 := by
    intro h0
    apply hrr0
    exact RingOfIntegers.ext (by rw [h0]; rfl)
  have hT0 : (T : K.F) ≠ 0 := by rw [hTu]; exact mul_ne_zero hu0 hrr0'
  -- `w ∈ 𝒪_K` with `N(w) ≡ T`
  obtain ⟨w, hw⟩ : ∃ w : 𝓞 K.K, relNormO K w - T ∈ v.asIdeal ^ m := by
    by_cases hs : IsSplitPrime K v
    · exact core_split hs T m
    · have hνloc : IsLocalNorm K v (ν : v.adicCompletion K.F) := h.resolve_left hs
      have h1 : IsLocalNorm K v ((((r * r' : 𝓞 K.F) : K.F)) : v.adicCompletion K.F) :=
        hf hs _ hr'f
      have h2 : IsLocalNorm K v ((((T : K.F) * relNorm K y₀ : K.F)) : v.adicCompletion K.F) := by
        rw [hTN, EQO.coe_mul']
        exact isLocalNorm_mul hLS hs (EQO.coe_ne_zero K v hν0) (EQO.coe_ne_zero K v hrr0') hνloc h1
      rw [EQO.coe_mul'] at h2
      have h3 : IsLocalNorm K v ((relNorm K y₀ : K.F) : v.adicCompletion K.F) :=
        isLocalNorm_of_normK K ⟨y₀, hy₀0, rfl⟩ v
      exact core_nonsplit hs T (isLocalNorm_of_mul hLS hs (EQO.coe_ne_zero K v hT0)
        (EQO.coe_ne_zero K v hN₀0) h2 h3) m
  refine ⟨(w : K.K) * y₀, ?_, ?_⟩
  · have := Submodule.smul_mem (𝔞 : Submodule (𝓞 K.K) K.K) w hy₀
    rwa [Algebra.smul_def] at this
  · have e : relNorm K ((w : K.K) * y₀) - ν =
        ((relNormO K w - T : 𝓞 K.F) : K.F) * relNorm K y₀ +
          ((r * r' - 1 : 𝓞 K.F) : K.F) * ν := by
      have e1 : ((relNormO K w - T : 𝓞 K.F) : K.F) = relNorm K (w : K.K) - (T : K.F) := by
        show algebraMap (𝓞 K.F) K.F (relNormO K w - T) = _
        rw [map_sub]; rfl
      have e2 : ((r * r' - 1 : 𝓞 K.F) : K.F) = ((r * r' : 𝓞 K.F) : K.F) - 1 := by push_cast; ring
      rw [relNorm_mul, e1, e2, sub_mul, hTN]
      ring
    rw [e]
    exact add_mem_FIF (mul_mem_idealMul hw hN₀) (mul_mem_idealMul hr'm hν)

/-! ## 3. Finitely many primes -/

theorem relNorm_add_mul_eq (a d : K.K) (c : K.F) :
    relNorm K (a + incl K c * d) =
      relNorm K a + c * ((relNorm K (a + d) - relNorm K a - relNorm K d) + c * relNorm K d) := by
  apply (incl K).injective
  simp only [incl_relNorm, map_add, map_sub, map_mul, tau_incl]
  ring

/-- `N(a + c d) ≡ N(a)` modulo `I 𝔫₀` for `a, d ∈ 𝔞` and `c ∈ I`. -/
theorem relNorm_add_mul_sub_mem {a d : K.K} (ha : a ∈ 𝔞) (hd : d ∈ 𝔞) {I : Ideal (𝓞 K.F)}
    {c : 𝓞 K.F} (hc : c ∈ I) :
    relNorm K (a + incl K (c : K.F) * d) - relNorm K a ∈ (I : FIF K) * n0 K 𝔞 := by
  have had : a + d ∈ 𝔞 := Submodule.add_mem (𝔞 : Submodule (𝓞 K.K) K.K) ha hd
  have h1 : (relNorm K (a + d) - relNorm K a - relNorm K d) + (c : K.F) * relNorm K d ∈
      n0 K 𝔞 :=
    add_mem_n0 (sub_mem_n0 (sub_mem_n0 (FibAd.relNorm_mem_n0 K 𝔞 had)
      (FibAd.relNorm_mem_n0 K 𝔞 ha)) (FibAd.relNorm_mem_n0 K 𝔞 hd))
      (smul_mem_n0 (FibAd.relNorm_mem_n0 K 𝔞 hd) c)
  rw [relNorm_add_mul_eq, add_sub_cancel_left]
  exact mul_mem_idealMul hc h1

/-- **Finitely many primes at once** (Chinese remainder theorem). -/
theorem exists_norm_finset (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν : ν ∈ n0 K 𝔞)
    (hν0 : ν ≠ 0) (m : ℕ) (S : Finset (PrimeF K))
    (h : ∀ v ∈ S, IsSplitPrime K v ∨ IsLocalNorm K v (ν : v.adicCompletion K.F)) :
    ∃ y ∈ 𝔞, ∀ v ∈ S,
      relNorm K y - ν ∈ ((v.asIdeal ^ m : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v₀ S hv₀ ih =>
    obtain ⟨y₁, hy₁, h₁⟩ := ih fun v hv => h v (Finset.mem_insert_of_mem hv)
    obtain ⟨y₂, hy₂, h₂⟩ := exists_norm_local hLS h𝔞 hν hν0 v₀ (h v₀ (Finset.mem_insert_self _ _)) m
    obtain ⟨c, hc⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
      (s := insert v₀ S) (fun v : PrimeF K => v.asIdeal) (fun _ => m) (fun v _ => v.prime)
      (fun v _ v' _ hvv' hid => hvv' (HeightOneSpectrum.ext hid))
      (fun i => if (i : PrimeF K) = v₀ then 1 else 0)
    have hc0 : c - 1 ∈ v₀.asIdeal ^ m := by
      have := hc v₀ (Finset.mem_insert_self _ _)
      simpa using this
    have hcS : ∀ v ∈ S, c ∈ v.asIdeal ^ m := by
      intro v hv
      have hne : v ≠ v₀ := fun e => hv₀ (e ▸ hv)
      have := hc v (Finset.mem_insert_of_mem hv)
      simpa [hne] using this
    have hd : y₂ - y₁ ∈ 𝔞 := Submodule.sub_mem (𝔞 : Submodule (𝓞 K.K) K.K) hy₂ hy₁
    have hcd : incl K (c : K.F) * (y₂ - y₁) ∈ 𝔞 := by
      have := Submodule.smul_mem (𝔞 : Submodule (𝓞 K.K) K.K) (inclO K c) hd
      rwa [Algebra.smul_def] at this
    refine ⟨y₁ + incl K (c : K.F) * (y₂ - y₁),
      Submodule.add_mem (𝔞 : Submodule (𝓞 K.K) K.K) hy₁ hcd, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hvS
    · have e : y₁ + incl K (c : K.F) * (y₂ - y₁) =
          y₂ + incl K (((c - 1 : 𝓞 K.F)) : K.F) * (y₂ - y₁) := by
        have : (((c - 1 : 𝓞 K.F)) : K.F) = (c : K.F) - 1 := by push_cast; ring
        rw [this, map_sub, map_one]
        ring
      have e2 : relNorm K (y₂ + incl K (((c - 1 : 𝓞 K.F)) : K.F) * (y₂ - y₁)) - ν =
          (relNorm K (y₂ + incl K (((c - 1 : 𝓞 K.F)) : K.F) * (y₂ - y₁)) - relNorm K y₂) +
            (relNorm K y₂ - ν) := by ring
      rw [e, e2]
      exact add_mem_FIF (relNorm_add_mul_sub_mem hy₂ hd hc0) h₂
    · have e2 : relNorm K (y₁ + incl K (c : K.F) * (y₂ - y₁)) - ν =
          (relNorm K (y₁ + incl K (c : K.F) * (y₂ - y₁)) - relNorm K y₁) +
            (relNorm K y₁ - ν) := by ring
      rw [e2]
      exact add_mem_FIF (relNorm_add_mul_sub_mem hy₁ hd (hcS v hvS)) (h₁ v hvS)

/-! ## 4. A rational prime -/

/-- **Approximation by norms**: if `ν ∈ 𝔫₀ ∖ {0}` is a local norm at every non-split `v ∣ p`, then
for every `n` there is `y ∈ 𝔞` with `N(y) ≡ ν` modulo `p^n 𝔫₀`. -/
theorem exists_norm_approx (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν : ν ∈ n0 K 𝔞)
    (hν0 : ν ≠ 0) (p : ℕ) (hp : 1 ≤ p)
    (h : ∀ v : PrimeF K, (p : 𝓞 K.F) ∈ v.asIdeal →
      IsSplitPrime K v ∨ IsLocalNorm K v (ν : v.adicCompletion K.F)) (n : ℕ) :
    ∃ y ∈ 𝔞, ∃ w ∈ n0 K 𝔞, relNorm K y - ν = ((p ^ n : ℕ) : K.F) * w := by
  have hJ := EQS.n0_ne_zero K 𝔞 h𝔞
  set S : Finset (PrimeF K) := (finite_divM K hp).toFinset with hS
  have hmemS : ∀ v : PrimeF K, v ∈ S ↔ (p : 𝓞 K.F) ∈ v.asIdeal := fun v => by
    rw [hS, Set.Finite.mem_toFinset]; rfl
  have hpn0 : ((p ^ n : ℕ) : K.F) ≠ 0 := by
    have : p ^ n ≠ 0 := pow_ne_zero n (by omega)
    exact_mod_cast this
  set cnt : PrimeF K → ℕ := fun v =>
    (count K.F v (spanSingleton (𝓞 K.F)⁰ ((p ^ n : ℕ) : K.F))).toNat with hcnt
  set m : ℕ := ∑ v ∈ S, cnt v with hm
  obtain ⟨y, hy, hyS⟩ := exists_norm_finset hLS h𝔞 hν hν0 m S fun v hv => h v ((hmemS v).1 hv)
  refine ⟨y, hy, ?_⟩
  have hx : relNorm K y - ν ∈ n0 K 𝔞 := sub_mem_n0 (FibAd.relNorm_mem_n0 K 𝔞 hy) hν
  by_cases hx0 : relNorm K y - ν = 0
  · exact ⟨0, zero_mem _, by rw [hx0, mul_zero]⟩
  rw [← FractionalIdeal.mem_singleton_mul (S := (𝓞 K.F)⁰),
    mem_iff_count hx0 (mul_ne_zero (spanSingleton_ne_zero_iff.2 hpn0) hJ)]
  intro v
  rw [count_mul K.F v (spanSingleton_ne_zero_iff.2 hpn0) hJ]
  by_cases hv : v ∈ S
  · have h1 := (mem_pow_mul_iff v hx0 hx m).1 (hyS v hv)
    have h2 : cnt v ≤ m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
    have h3 : count K.F v (spanSingleton (𝓞 K.F)⁰ ((p ^ n : ℕ) : K.F)) ≤ (cnt v : ℤ) :=
      Int.self_le_toNat _
    have h4 : (cnt v : ℤ) ≤ (m : ℤ) := by exact_mod_cast h2
    omega
  · have hpv : ((p ^ n : ℕ) : 𝓞 K.F) ∉ v.asIdeal := by
      intro hmem
      apply hv
      rw [hmemS]
      push_cast at hmem
      exact v.isPrime.mem_of_pow_mem n hmem
    have h1 := count_span_of_notMem (L := K.F) v hpv
    have e : algebraMap (𝓞 K.F) K.F ((p ^ n : ℕ) : 𝓞 K.F) = ((p ^ n : ℕ) : K.F) := by
      simp
    rw [e] at h1
    rw [h1, zero_add]
    exact (mem_iff_count hx0 hJ).1 hx v

/-- **The direction `⟸`, in the form used below**: a nonzero `ν₀ ∈ 𝔫₀` that is a local norm at
every non-split `v ∣ p` is a norm from `𝔞_p`. -/
theorem mem_range_of_local (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) (p : Nat.Primes) (ν₀ : n0 K 𝔞)
    (hν₀ : (ν₀ : K.F) ≠ 0)
    (h : ∀ v : PrimeF K, (((p : ℕ) : ℕ) : 𝓞 K.F) ∈ v.asIdeal →
      IsSplitPrime K v ∨ IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)) :
    diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hRc : IsClosed (Set.range (normHatP K 𝔞 p)) := FibAd.isClosed_range_normHatP K 𝔞 p
  have happ := exists_norm_approx hLS h𝔞 ν₀.2 hν₀ (p : ℕ) p.2.one_lt.le h
  choose y hy w hw hyw using happ
  set s : ℕ → NHatP K 𝔞 p := fun n =>
    diagNP K 𝔞 p ⟨relNorm K (y n), FibAd.relNorm_mem_n0 K 𝔞 (hy n)⟩ with hs
  have hsR : ∀ n, s n ∈ Set.range (normHatP K 𝔞 p) := fun n =>
    ⟨diagAP K 𝔞 p ⟨y n, hy n⟩, (FibAd.normHatP_spec K 𝔞 p).2 ⟨y n, hy n⟩ _ rfl⟩
  have hp1 : ((p : ℕ) : ℝ)⁻¹ < 1 := by
    have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    exact inv_lt_one_of_one_lt₀ this
  have ht : Tendsto s atTop (𝓝 (diagNP K 𝔞 p ν₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1)
    have hmem := EQS.diagNP_sub_mem K 𝔞 (p := (p : ℕ)) n
      ⟨relNorm K (y n), FibAd.relNorm_mem_n0 K 𝔞 (hy n)⟩ ν₀ ⟨w n, hw n⟩
      (by rw [hyw n]; push_cast; ring) i
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 hmem
    calc ‖s n i - diagNP K 𝔞 p ν₀ i‖ ≤ ((p : ℕ) : ℝ) ^ (-(n : ℤ)) := this
      _ = (((p : ℕ) : ℝ)⁻¹) ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
  exact hRc.mem_of_tendsto ht (Eventually.of_forall hsR)

/-! ## 5. `NormIffEta` and Lemma `nc:lem:cellmeasure` -/

variable (K 𝔞) in
/-- **`NormIffEta`, direction `⟸`**: if `η_v(ν₀) = 1` at the ramified `v ∣ p` and `v(𝔪_{ν₀})` is
even at the inert `v ∣ p`, then `ν₀` is a norm from `𝔞_p`. -/
theorem normIffEta_mpr (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) (p : Nat.Primes) (ν₀ : n0 K 𝔞)
    (hν₀ : (ν₀ : K.F) ≠ 0)
    (h : ∀ v : PrimeF K, (((p : ℕ) : ℕ) : 𝓞 K.F) ∈ v.asIdeal →
      (IsRamPrime K v → IsLocalNorm K v ((ν₀ : K.F) : v.adicCompletion K.F)) ∧
        (IsInertP K v → Even (valAt K 𝔞 v ν₀))) :
    diagNP K 𝔞 p ν₀ ∈ Set.range (normHatP K 𝔞 p) := by
  refine mem_range_of_local hLS h𝔞 p ν₀ hν₀ fun v hv => ?_
  by_cases hs : IsSplitPrime K v
  · exact Or.inl hs
  · by_cases hr : IsRamPrime K v
    · exact Or.inr ((h v hv).1 hr)
    · exact Or.inr ((inert_iff hLS ⟨hs, hr⟩ ν₀.2 hν₀).2 ((h v hv).2 ⟨hs, hr⟩))

variable (K 𝔞) in
/-- **Lemma `nc:lem:localnorms`, description of the local norms on `𝔫₀`** (`EQL.NormIffEta`),
from (N) (`LocalSymbols K`). -/
theorem normIffEta (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) : NormIffEta K 𝔞 := fun p ν₀ hν₀ =>
  ⟨fun h v hv => normIffEta_mp K 𝔞 hLS p ν₀ hν₀ h v hv, normIffEta_mpr K 𝔞 hLS h𝔞 p ν₀ hν₀⟩

variable (K 𝔞) in
theorem normIffEta_of_literature (hL : EQLiterature K) (h𝔞 : 𝔞 ≠ 0) : NormIffEta K 𝔞 :=
  normIffEta K 𝔞 hL.symbols h𝔞

variable (K 𝔞) in
/-- **Lemma `nc:lem:cellmeasure`** (`EQO.CellMeasureEq`), from (N) (`LocalSymbols K`). -/
theorem cellMeasureEq (hLS : LocalSymbols K) : EQO.CellMeasureEq K 𝔞 :=
  cellMeasureEq_of_normIffEta fun h𝔞 => normIffEta K 𝔞 hLS h𝔞

variable (K 𝔞) in
theorem cellMeasureEq_of_literature (hL : EQLiterature K) : EQO.CellMeasureEq K 𝔞 :=
  cellMeasureEq K 𝔞 hL.symbols

end

end EQN
end PartIV
end ArithmeticRigidity
