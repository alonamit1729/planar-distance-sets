/-
# Part IV, Proposition `nc:prop:F`, Steps 1 (second claim), 2, 5: every pattern of the box occurs

Paper: `hexagon/part4.tex`, lines 2572-2573 and 2583 (second claim of Step 1), 2599-2601 (the
class `g_π`), 2711 ("In particular every pattern occurs").

## Results

* `exists_count_eq`: for finitely many primes `𝔓` of `K` and exponents `c_𝔓 ≥ 0` there is
  `u ∈ 𝒪_K`, `u ≠ 0`, with `v_𝔓(u) = c_𝔓` (Chinese remainder theorem).
* `exists_K1_counts` (**the second claim of Step 1, without weak approximation**): for `M ≥ 1`
  and integers `δ_𝔓` at the primes `𝔓 ∣ M` with `δ_{τ𝔓} = -δ_𝔓` there is `s ∈ K¹` with
  `v_𝔓(s) = δ_𝔓` at all `𝔓 ∣ M`: `s = τu/u`, `v_𝔓(u) = max(-δ_𝔓, 0)`.
* `pat_mem_box`: the pattern of every `d ∈ Φ_ν` lies in the box `patBox 𝔞 M d₀`, for any
  `d₀ ∈ Φ_ν`.
* `pattern_occurs`: for typical `ν` (with `|𝒢^{(M)}|(√3/2)^{k₁} < 1`) every pattern of the box
  occurs.
* `patternsOccur_of_thickChar : ThickChar K → PatternsOccur K 𝔞`, where `PatternsOccur` says:
  for `M ≥ 1` there are finitely many thick sets and `k₁` such that for typical `ν` and
  `d₀ ∈ Φ_ν`, `pats K 𝔞 M ν = patBox 𝔞 M d₀`. (This is the statement "every pattern of the box
  occurs" that `PF.PatternAverage` needs; with it the number of patterns that occur, used in
  `PF.PatternCount`, is the paper's `n_π`.)

## The box of patterns

`patBox 𝔞 M d₀` is the set of `π : PrimeK K → ℤ` with `π_𝔓 = 0` for `𝔓 ∤ M`,
`π_{τ𝔓} - v_{τ𝔓}(d₀) = -(π_𝔓 - v_𝔓(d₀))` for `𝔓 ∣ M` (so `π_𝔓 = v_𝔓(d₀)` if `τ𝔓 = 𝔓`), and
`π_𝔓 ≥ v_𝔓(𝔞)` for `𝔓 ∣ M`. In the paper's coordinates (`i_𝔭 = π_{τ𝔓} - v_{τ𝔓}(𝔞)` at the split
`𝔭 ∣ M`) this is `∏_{𝔭 ∣ M split} [0, e_𝔭]`. That its cardinality is `∏ (e_𝔭 + 1)` is not
proved here.

No hypotheses other than `ThickChar` in the last theorem; axioms `propext`, `Classical.choice`,
`Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFCMain
import ArithmeticRigidity.PartIV.PFCBox

open NumberField
open scoped nonZeroDivisors Classical

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFC

open PartIII PF IsDedekindDomain HeightOneSpectrum FractionalIdeal

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-! ## Elements with prescribed valuations -/

theorem span_coe_eq (y : 𝓞 K.K) :
    spanSingleton (𝓞 K.K)⁰ ((y : 𝓞 K.K) : K.K) = ((Ideal.span {y} : Ideal (𝓞 K.K)) : FI K) :=
  (FractionalIdeal.coeIdeal_span_singleton y).symm

/-- `v_𝔓(y) = c` if `y ∈ 𝔓^c ∖ 𝔓^{c+1}`. -/
theorem count_eq_of_mem_pow (𝔓 : PrimeK K) {y : 𝓞 K.K} (hy0 : y ≠ 0) {c : ℕ}
    (h1 : y ∈ 𝔓.asIdeal ^ c) (h2 : y ∉ 𝔓.asIdeal ^ (c + 1)) :
    count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ ((y : 𝓞 K.K) : K.K)) = c := by
  have hsp0 : (spanSingleton (𝓞 K.K)⁰ ((y : 𝓞 K.K) : K.K) : FI K) ≠ 0 :=
    spanSingleton_ne_zero_iff.2 (by exact_mod_cast hy0)
  have hP : (𝔓.asIdeal : FI K) ≠ 0 := coeIdeal_ne_zero.2 𝔓.ne_bot
  apply le_antisymm
  · by_contra hcon
    rw [not_le] at hcon
    apply h2
    have hle : (spanSingleton (𝓞 K.K)⁰ ((y : 𝓞 K.K) : K.K) : FI K)
        ≤ ((𝔓.asIdeal ^ (c + 1) : Ideal (𝓞 K.K)) : FI K) := by
      rw [le_iff_count K hsp0 (by rw [coeIdeal_pow]; exact pow_ne_zero _ hP)]
      intro v
      rw [coeIdeal_pow, count_pow, count_maximal]
      split_ifs with hv
      · subst hv
        push_cast
        omega
      · rw [span_coe_eq]
        simpa using count_coeIdeal_nonneg K.K v (Ideal.span {y})
    rw [span_coe_eq, coeIdeal_le_coeIdeal] at hle
    exact hle (Ideal.mem_span_singleton_self y)
  · have hle : (spanSingleton (𝓞 K.K)⁰ ((y : 𝓞 K.K) : K.K) : FI K)
        ≤ ((𝔓.asIdeal ^ c : Ideal (𝓞 K.K)) : FI K) := by
      rw [span_coe_eq, coeIdeal_le_coeIdeal, Ideal.span_singleton_le_iff_mem]
      exact h1
    have := count_mono K.K 𝔓 hsp0 hle
    rwa [coeIdeal_pow, count_pow_self] at this

/-- For finitely many primes `𝔓` and exponents `c_𝔓 ≥ 0` there is `u ∈ 𝒪_K`, `u ≠ 0`, with
`v_𝔓(u) = c_𝔓`. -/
theorem exists_count_eq (S : Finset (PrimeK K)) (c : PrimeK K → ℕ) :
    ∃ u : 𝓞 K.K, u ≠ 0 ∧
      ∀ 𝔓 ∈ S, count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ ((u : 𝓞 K.K) : K.K)) = c 𝔓 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨𝔓₀, h𝔓₀⟩
  · exact ⟨1, one_ne_zero, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hx : ∀ 𝔓 : PrimeK K, ∃ x : 𝓞 K.K, x ∈ 𝔓.asIdeal ^ c 𝔓 ∧ x ∉ 𝔓.asIdeal ^ (c 𝔓 + 1) := by
    intro 𝔓
    have := 𝔓.isPrime
    exact SetLike.exists_of_lt (Ideal.pow_succ_lt_pow 𝔓.ne_bot (c 𝔓))
  choose x hx1 hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun 𝔓 : PrimeK K => 𝔓.asIdeal) (fun 𝔓 => c 𝔓 + 1) (fun 𝔓 _ => 𝔓.prime)
    (fun 𝔓 _ 𝔔 _ h e => h (HeightOneSpectrum.ext e)) (fun i => x i.1)
  have hy1 : ∀ 𝔓 ∈ S, y ∈ 𝔓.asIdeal ^ c 𝔓 := by
    intro 𝔓 h𝔓
    have h1 := Ideal.pow_le_pow_right (I := 𝔓.asIdeal) (Nat.le_succ (c 𝔓)) (hy 𝔓 h𝔓)
    have := Ideal.add_mem _ h1 (hx1 𝔓)
    rwa [sub_add_cancel] at this
  have hy2 : ∀ 𝔓 ∈ S, y ∉ 𝔓.asIdeal ^ (c 𝔓 + 1) := by
    intro 𝔓 h𝔓 hcon
    apply hx2 𝔓
    have := Ideal.sub_mem _ hcon (hy 𝔓 h𝔓)
    rwa [sub_sub_cancel] at this
  have hy0 : y ≠ 0 := fun h => hy2 𝔓₀ h𝔓₀ (h ▸ Ideal.zero_mem _)
  exact ⟨y, hy0, fun 𝔓 h𝔓 => count_eq_of_mem_pow 𝔓 hy0 (hy1 𝔓 h𝔓) (hy2 𝔓 h𝔓)⟩

theorem finite_aboveM {M : ℕ} (hM : 1 ≤ M) : {𝔓 : PrimeK K | aboveM K M 𝔓}.Finite := by
  have hM0 : ((M : ℕ) : 𝓞 K.K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 := finite_factors (K := K.K) (spanSingleton (𝓞 K.K)⁰ ((((M : ℕ) : 𝓞 K.K)) : K.K))
  rw [Filter.eventually_cofinite] at h1
  refine h1.subset fun 𝔓 h𝔓 => ?_
  have hsp0 : (spanSingleton (𝓞 K.K)⁰ ((((M : ℕ) : 𝓞 K.K)) : K.K) : FI K) ≠ 0 :=
    spanSingleton_ne_zero_iff.2 (by exact_mod_cast hM0)
  have hle : (spanSingleton (𝓞 K.K)⁰ ((((M : ℕ) : 𝓞 K.K)) : K.K) : FI K)
      ≤ ((𝔓.asIdeal : Ideal (𝓞 K.K)) : FI K) := by
    rw [span_coe_eq, coeIdeal_le_coeIdeal, Ideal.span_singleton_le_iff_mem]
    exact h𝔓
  have := count_mono K.K 𝔓 hsp0 hle
  rw [count_self] at this
  show count K.K 𝔓 _ ≠ 0
  omega

/-- **The second claim of Step 1** (lines 2572-2573), by the Chinese remainder theorem: for
integers `δ_𝔓` at the primes `𝔓 ∣ M` with `δ_{τ𝔓} = -δ_𝔓` there is `s ∈ K¹` with
`v_𝔓(s) = δ_𝔓` at all `𝔓 ∣ M`. -/
theorem exists_K1_counts {M : ℕ} (hM : 1 ≤ M) (δ : PrimeK K → ℤ)
    (hδ : ∀ 𝔓, aboveM K M 𝔓 → δ (tauPrime K 𝔓) = -δ 𝔓) :
    ∃ s : K.K, relNorm K s = 1 ∧
      ∀ 𝔓, aboveM K M 𝔓 → count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ s) = δ 𝔓 := by
  obtain ⟨u, hu0, hu⟩ := exists_count_eq (finite_aboveM (K := K) hM).toFinset
    (fun 𝔓 => (max (-δ 𝔓) 0).toNat)
  have hu0' : ((u : 𝓞 K.K) : K.K) ≠ 0 := by exact_mod_cast hu0
  have hτ0 : tau K ((u : 𝓞 K.K) : K.K) ≠ 0 := fun h => hu0' (by simpa using congrArg (tau K) h)
  set s : K.K := tau K ((u : 𝓞 K.K) : K.K) / ((u : 𝓞 K.K) : K.K) with hs
  have hsN : relNorm K s = 1 := (hilbert90 K s).2 ⟨_, hu0', rfl⟩
  have hs0 : s ≠ 0 := div_ne_zero hτ0 hu0'
  refine ⟨s, hsN, fun 𝔓 h𝔓 => ?_⟩
  have h1 : tau K ((u : 𝓞 K.K) : K.K) = ((u : 𝓞 K.K) : K.K) * s := by
    rw [hs, mul_div_cancel₀ _ hu0']
  have h2 := count_span_mul hu0' hs0 𝔓
  rw [← h1, ← count_tau_span 𝔓 hu0',
    hu (tauPrime K 𝔓) ((finite_aboveM hM).mem_toFinset.2 (aboveM_tau.2 h𝔓)),
    hu 𝔓 ((finite_aboveM hM).mem_toFinset.2 h𝔓), hδ 𝔓 h𝔓] at h2
  have e1 : (((max (- -δ 𝔓) 0).toNat : ℕ) : ℤ) = max (- -δ 𝔓) 0 :=
    Int.toNat_of_nonneg (le_max_right _ _)
  have e2 : (((max (-δ 𝔓) 0).toNat : ℕ) : ℤ) = max (-δ 𝔓) 0 :=
    Int.toNat_of_nonneg (le_max_right _ _)
  rw [e1, e2] at h2
  omega

/-! ## The box of patterns -/

variable (𝔞 : FI K) (M : ℕ)

/-- The box of patterns, relative to a base point `d₀ ∈ Φ_ν`. -/
def patBox (d₀ : K.K) : Set (PrimeK K → ℤ) :=
  {π | (∀ 𝔓, ¬ aboveM K M 𝔓 → π 𝔓 = 0) ∧
    (∀ 𝔓, aboveM K M 𝔓 →
      π (tauPrime K 𝔓) - pat K M d₀ (tauPrime K 𝔓) = -(π 𝔓 - pat K M d₀ 𝔓)) ∧
    ∀ 𝔓, aboveM K M 𝔓 → count K.K 𝔓 𝔞 ≤ π 𝔓}

variable {𝔞 M}

theorem pat_above {d : K.K} {𝔓 : PrimeK K} (h : aboveM K M 𝔓) :
    pat K M d 𝔓 = count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ d) := by
  have h' : ((M : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal := h
  unfold pat
  rw [if_pos h']

theorem pat_not_above {d : K.K} {𝔓 : PrimeK K} (h : ¬ aboveM K M 𝔓) : pat K M d 𝔓 = 0 := by
  have h' : ¬ ((M : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal := h
  unfold pat
  rw [if_neg h']

/-- The pattern of every element of `Φ_ν` lies in the box. -/
theorem pat_mem_box {ν : K.F} (hν : ν ≠ 0) {d₀ d : K.K} (hd₀ : d₀ ∈ fibre K 𝔞 ν)
    (hd : d ∈ fibre K 𝔞 ν) : pat K M d ∈ patBox 𝔞 M d₀ := by
  have h0 : d₀ ≠ 0 := fun h => hν (by rw [← hd₀.2, h, relNorm_zero])
  have hd0 : d ≠ 0 := fun h => hν (by rw [← hd.2, h, relNorm_zero])
  have h𝔞 : 𝔞 ≠ 0 := fun h => h0 (by
    have := hd₀.1; rwa [h, FractionalIdeal.mem_zero_iff] at this)
  obtain ⟨hN, hds⟩ := fibre_subset 𝔞 hν hd₀ hd
  have hs0 : d / d₀ ≠ 0 := div_ne_zero hd0 h0
  refine ⟨fun 𝔓 h => pat_not_above h, fun 𝔓 h => ?_, fun 𝔓 h => ?_⟩
  · rw [pat_above (aboveM_tau.2 h), pat_above (aboveM_tau.2 h), pat_above h, pat_above h]
    have h1 := count_span_mul h0 hs0 𝔓
    have h2 := count_span_mul h0 hs0 (tauPrime K 𝔓)
    rw [← hds] at h1 h2
    have h3 := count_tau_of_relNorm_one K hN 𝔓
    omega
  · rw [pat_above h]
    exact (mem_iff_count 𝔞 hd0 h𝔞).1 hd.1 𝔓

/-- **Every pattern of the box occurs** (line 2711), for typical `ν`. -/
theorem pattern_occurs (hM : 1 ≤ M) (h𝔞 : 𝔞 ≠ 0) {ν : K.F} (hν0 : ν ≠ 0)
    (hν : ν ∈ normSetA K 𝔞)
    {I : Finset (PrimeK K)} (hI1 : ∀ 𝔓 ∈ I, ¬ aboveM K M 𝔓) (hI2 : ∀ 𝔓 ∈ I, tauPrime K 𝔓 ∉ I)
    (hI3 : ∀ 𝔓 ∈ I, eExp 𝔞 ν 𝔓 ≠ 0)
    (hI4 : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → eExp 𝔞 ν 𝔓 ≠ 0 →
        𝔓 ∈ I ∨ tauPrime K 𝔓 ∈ I)
    {k₁ : ℕ} (hty : ∀ χ : GM K M →* ℂˣ, χ ≠ 1 → ν ∉ FibF.fewDiv K 𝔞 (Pchi K M χ) k₁)
    (hk : (Nat.card (GM K M) : ℝ) * (Real.sqrt 3 / 2) ^ k₁ < 1)
    {d₀ : K.K} (hd₀ : d₀ ∈ fibre K 𝔞 ν) {π : PrimeK K → ℤ} (hπ : π ∈ patBox 𝔞 M d₀) :
    π ∈ pats K 𝔞 M ν := by
  obtain ⟨hπ0, hπ1, hπ2⟩ := hπ
  have h0 : d₀ ≠ 0 := fun h => hν0 (by rw [← hd₀.2, h, relNorm_zero])
  have ha := aExp_nonneg 𝔞 hd₀.1 h0
  have hadd := aExp_add 𝔞 hν0 hd₀
  -- `s₀ ∈ K¹` with the valuations of the pattern at the primes above `M`
  obtain ⟨s₀, hs₀N, hs₀c⟩ := exists_K1_counts hM (fun 𝔓 => π 𝔓 - pat K M d₀ 𝔓) hπ1
  have hs₀0 : s₀ ≠ 0 := fun h => by rw [h, relNorm_zero] at hs₀N; exact zero_ne_one hs₀N
  have hs₀anti := count_tau_of_relNorm_one K hs₀N
  -- the part of `(s₀)` prime to `M`
  obtain ⟨J₀, hJ₀, hJ₀c⟩ := exists_J_of_exps K
    (fun 𝔓 => if aboveM K M 𝔓 then 0 else count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ s₀))
    (by
      have := finite_factors (K := K.K) (spanSingleton (𝓞 K.K)⁰ s₀)
      rw [Filter.eventually_cofinite] at this ⊢
      refine this.subset fun 𝔓 h𝔓 hc => h𝔓 ?_
      show (if aboveM K M 𝔓 then 0 else count K.K 𝔓 (spanSingleton (𝓞 K.K)⁰ s₀)) = 0
      rw [hc, ite_self])
    (by
      intro 𝔓
      by_cases h : aboveM K M 𝔓
      · simp only [if_pos h, if_pos (aboveM_tau.2 h), neg_zero]
      · simp only [if_neg h, if_neg (fun h' => h (aboveM_tau.1 h'))]
        exact hs₀anti 𝔓)
  have hJ₀0 : J₀ ≠ 0 := fun h => by rw [h, zero_mul] at hJ₀; exact zero_ne_one hJ₀
  have hJ₀M : Units.mk0 J₀ hJ₀0 ∈ JM K M := by
    refine ⟨(mem_JGrp K).2 (Units.ext ?_), fun 𝔓 h𝔓 => ?_⟩
    · rw [Units.val_mul, coe_tauU, Units.val_mk0, hJ₀, Units.val_one]
    · rw [Units.val_mk0, hJ₀c, if_pos h𝔓]
  set j₀ : JM K M := ⟨Units.mk0 J₀ hJ₀0, hJ₀M⟩ with hj₀
  -- a solution in the box with the class of `j₀`
  obtain ⟨k, hk'⟩ := boxSolG_nonempty (fun i : I => gOf K M i.1)
    (lo := fun i : I => -aExp 𝔞 d₀ (tauPrime K i.1)) (hi := fun i : I => aExp 𝔞 d₀ i.1)
    (fun i => by
      have := ha i.1
      have := ha (tauPrime K i.1)
      omega) (QuotientGroup.mk j₀ : GM K M) k₁
    (fun χ hχ => by
      obtain ⟨T, hTc, hT⟩ := exists_many 𝔞 h𝔞 hν0 hν hI4 χ (hty χ hχ)
      refine ⟨T, hTc, fun i hi => ⟨?_, hT i hi⟩⟩
      have h1 := hI3 i.1 i.2
      rw [← hadd i.1] at h1
      have := ha i.1
      have := ha (tauPrime K i.1)
      omega) hk
  obtain ⟨hbox, hcls⟩ := mem_boxSolG.1 hk'
  replace hcls := hcls.symm
  rw [← mk_JkM I hI1 k, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hcls
  obtain ⟨t, htN, htsp⟩ := exists_gen_of_mem_P1 hcls
  have ht0 : t ≠ 0 := fun h => by rw [h, relNorm_zero] at htN; exact zero_ne_one htN
  -- the valuations of `s₀ t`
  have hcnt : ∀ 𝔔 : PrimeK K, count K.K 𝔔 (spanSingleton (𝓞 K.K)⁰ (s₀ * t))
      = if aboveM K M 𝔔 then π 𝔔 - pat K M d₀ 𝔔
        else count K.K 𝔔 (((JkM K M I hI1 k : JM K M) : (FI K)ˣ) : FI K) := by
    intro 𝔔
    have e1 : count K.K 𝔔 (spanSingleton (𝓞 K.K)⁰ t)
        = count K.K 𝔔 (((JkM K M I hI1 k : JM K M) : (FI K)ˣ) : FI K) - count K.K 𝔔 J₀ := by
      rw [htsp]
      show count K.K 𝔔 (((Units.mk0 J₀ hJ₀0)⁻¹ * ((JkM K M I hI1 k : JM K M) : (FI K)ˣ) :
        (FI K)ˣ) : FI K) = _
      rw [count_unit_mul, count_unit_inv, Units.val_mk0]
      ring
    rw [count_span_mul hs₀0 ht0, e1, hJ₀c]
    split_ifs with h
    · rw [hs₀c 𝔔 h, (JkM K M I hI1 k).2.2 𝔔 h]
      ring
    · ring
  have hsN : relNorm K (s₀ * t) = 1 := by rw [relNorm_mul, hs₀N, htN, one_mul]
  have hst0 : s₀ * t ≠ 0 := mul_ne_zero hs₀0 ht0
  refine ⟨d₀ * (s₀ * t), (fibre_box 𝔞 hν0 hd₀ hsN).2 fun 𝔓 h𝔓 => ?_, ?_⟩
  · rw [hcnt]
    show _ ≤ aExp 𝔞 d₀ 𝔓
    split_ifs with h
    · have h' := aboveM_tau.1 h
      have h1 := hπ1 𝔓 h'
      have h2 := hπ2 𝔓 h'
      rw [pat_above h'] at h1
      unfold aExp
      omega
    · by_cases h1 : 𝔓 ∈ I
      · rw [count_Jk_tau I hI1 hI2 k ⟨𝔓, h1⟩]
        exact (hbox ⟨𝔓, h1⟩).2
      · by_cases h2 : tauPrime K 𝔓 ∈ I
        · rw [count_Jk_self I hI1 hI2 k ⟨tauPrime K 𝔓, h2⟩]
          have := (hbox ⟨tauPrime K 𝔓, h2⟩).1
          simp only [tauPrime_tauPrime] at this
          omega
        · rw [count_Jk_other I hI1 k h2 (by rwa [tauPrime_tauPrime])]
          exact ha 𝔓
  · funext 𝔓
    by_cases h : aboveM K M 𝔓
    · rw [pat_above h, count_span_mul h0 hst0, hcnt, if_pos h, pat_above h]
      ring
    · rw [pat_not_above h, hπ0 𝔓 h]

variable (K 𝔞)

/-- **"Every pattern occurs"** (line 2711): for `M ≥ 1` there are finitely many thick sets and
`k₁` such that for every typical `ν ∈ 𝒩_𝔞` and `d₀ ∈ Φ_ν` the patterns that occur in `Φ_ν` are
exactly the patterns of the box. -/
def PatternsOccur : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    ∃ (Ps : Finset (Set (PrimeF K))) (k₁ : ℕ), (∀ P ∈ Ps, FibF.IsThick K P) ∧
      ∀ ν : K.F, ν ∈ normSetA K 𝔞 → Typical K 𝔞 Ps k₁ ν →
        ∀ d₀ ∈ fibre K 𝔞 ν, pats K 𝔞 M ν = patBox 𝔞 M d₀

theorem patternsOccur_of_thickChar (hT : ThickChar K) : PatternsOccur K 𝔞 := by
  intro M hM
  set c : ℝ := (Nat.card (GM K M) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Nat.card_pos
  have hr1 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hc0) hr1
  have hk₁' : c * (Real.sqrt 3 / 2) ^ k₁ < 1 := by
    have := (lt_div_iff₀ hc0).1 hk₁
    linarith
  refine ⟨((Finset.univ : Finset (GM K M →* ℂˣ)).erase 1).image (Pchi K M), k₁, ?_, ?_⟩
  · intro P hP
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hP
    exact hT M hM χ (Finset.ne_of_mem_erase hχ)
  intro ν hν htyp d₀ hd₀
  have hty : ∀ χ : GM K M →* ℂˣ, χ ≠ 1 → ν ∉ FibF.fewDiv K 𝔞 (Pchi K M χ) k₁ := fun χ hχ =>
    htyp _ (Finset.mem_image.2 ⟨χ, Finset.mem_erase.2 ⟨hχ, Finset.mem_univ _⟩, rfl⟩)
  obtain ⟨y, hy, hy0, hyν⟩ := id hν
  have hν0 : ν ≠ 0 := by
    rw [← hyν]
    exact fun h => hy0 ((relNorm_eq_zero K).1 h)
  have h𝔞 : 𝔞 ≠ 0 := fun h => hy0 (by rwa [h, FractionalIdeal.mem_zero_iff] at hy)
  obtain ⟨I, hI1, hI2, hI3, hI4⟩ := exists_index 𝔞 M hν0
  ext π
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact pat_mem_box hν0 hd₀ hd
  · exact pattern_occurs hM h𝔞 hν0 hν hI1 hI2 hI3 hI4 hty hk₁' hd₀

end
end PFC
end PartIV
end ArithmeticRigidity
