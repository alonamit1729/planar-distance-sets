/-
# Part IV, Section `nc:sec:EQ`: the local norm sets are locally constant

See the header of `EQIFinal.lean`. Proved (no hypotheses): `normLocallyConstant :
EQS.NormLocallyConstant K 𝔞` (`EQSMeasure.lean`), with `N₀ = L + 3`.

Proof. Let `ν₀ ∈ 𝔫₀` with `v(ν₀) < v(𝔫₀) + L` at all `v ∣ p`, `N ≥ L + 3`, and let the class of
`ν₀` modulo `p^N 𝔫_{0,p}` contain a local norm `N(x)`. Approximating `x` by `y ∈ 𝔞` gives
`ν₁ = N(y) ≡ ν₀` modulo `p^N 𝔫₀`, with the same bound on the valuations. Then `p^L c' 𝔫₀ ⊆ ν₁ 𝒪_F`
for some `c'` prime to `p` (`exists_clear_p`: the ideal `(𝔪_{ν₁} : p^L)` is prime to `p`, so its
norm is), and the class of `ν₁` modulo `p^{L+3}` consists of local norms (`ball_subset_range`, the
argument of `EQS.exists_ballP_subset_range` with the level explicit).
-/
import ArithmeticRigidity.PartIV.EQSRange
import ArithmeticRigidity.PartIV.EQSExc

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQI

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. A rational prime is not a unit of `𝒪_F`; primes above it -/

theorem span_natCast_ne_top {p : ℕ} (hp : p.Prime) :
    Ideal.span {(p : 𝓞 K.F)} ≠ ⊤ := by
  intro h
  have h1 := (Ideal.absNorm_eq_one_iff (I := Ideal.span {(p : 𝓞 K.F)})).2 h
  rw [Ideal.absNorm_span_singleton] at h1
  have h2 : Algebra.norm ℤ (p : 𝓞 K.F) = (p : ℤ) ^ Module.finrank ℤ (𝓞 K.F) := by
    have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K.F) (p : ℤ)
    simpa using this
  rw [h2, Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h3 : 0 < Module.finrank ℤ (𝓞 K.F) := Module.finrank_pos
  have := Nat.one_lt_pow h3.ne' hp.one_lt
  omega

/-- A prime of `F` above the rational prime `p`. -/
theorem exists_prime_over {p : ℕ} (hp : p.Prime) {J : Ideal (𝓞 K.F)}
    (hJ : J ⊔ Ideal.span {(p : 𝓞 K.F)} ≠ ⊤) :
    ∃ 𝔭 : PrimeF K, (p : 𝓞 K.F) ∈ 𝔭.asIdeal ∧ J ≤ 𝔭.asIdeal := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hJ
  have hpM : (p : 𝓞 K.F) ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hM0 : M ≠ ⊥ := by
    rintro rfl
    have : (p : 𝓞 K.F) = 0 := by simpa using hpM
    exact hp.ne_zero (by exact_mod_cast this)
  exact ⟨⟨M, hM.isPrime, hM0⟩, hpM, le_sup_left.trans hle⟩

/-! ## 2. Clearing denominators with a bounded power of `p` -/

/-- If `v_𝔭(ν) < v_𝔭(𝔫₀) + L` for all `𝔭 ∣ p`, there is `c'` prime to `p` with
`p^L c' 𝔫₀ ⊆ ν 𝒪_F`. -/
theorem exists_clear_p (h𝔞 : 𝔞 ≠ 0) {p : ℕ} (hp : p.Prime) (L : ℕ) (ν : N0 K 𝔞)
    (hnt : ∀ 𝔭 : PrimeF K, (p : 𝓞 K.F) ∈ 𝔭.asIdeal → ¬ MemPow K 𝔞 𝔭 L (ν : K.F)) :
    ∃ c' : ℕ, ¬ p ∣ c' ∧ ∀ w ∈ n0 K 𝔞, ∃ r : 𝓞 K.F,
      ((p ^ L * c' : ℕ) : K.F) * w = (ν : K.F) * (r : K.F) := by
  obtain ⟨𝔪, h𝔪⟩ := exists_mIdeal K 𝔞 h𝔞 ν.2
  set J : Ideal (𝓞 K.F) :=
    Submodule.comap (LinearMap.mulRight (𝓞 K.F) ((p : 𝓞 K.F) ^ L)) 𝔪 with hJdef
  have hmemJ : ∀ x : 𝓞 K.F, x ∈ J ↔ x * (p : 𝓞 K.F) ^ L ∈ 𝔪 := fun x => Iff.rfl
  have hsup : J ⊔ Ideal.span {(p : 𝓞 K.F)} = ⊤ := by
    by_contra hcon
    obtain ⟨𝔭, hp𝔭, hJ𝔭⟩ := exists_prime_over K hp hcon
    have hnot : ¬ 𝔪 ≤ 𝔭.asIdeal ^ L := by
      intro hle
      apply hnt 𝔭 hp𝔭
      have h1 : (𝔪 : FIF K) * n0 K 𝔞 ≤ ((𝔭.asIdeal ^ L : Ideal (𝓞 K.F)) : FIF K) * n0 K 𝔞 :=
        mul_le_mul_left ((FractionalIdeal.coeIdeal_le_coeIdeal _).2 hle) _
      rw [h𝔪] at h1
      exact h1 (FractionalIdeal.mem_spanSingleton_self _ _)
    have hex : ∃ n, ¬ 𝔪 ≤ 𝔭.asIdeal ^ n := ⟨L, hnot⟩
    set n := Nat.find hex with hn
    have hn1 : ¬ 𝔪 ≤ 𝔭.asIdeal ^ n := Nat.find_spec hex
    have hnL : n ≤ L := Nat.find_min' hex hnot
    have hn0 : n ≠ 0 := by
      intro h0; rw [h0, pow_zero, Ideal.one_eq_top] at hn1; exact hn1 le_top
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hk1 : 𝔪 ≤ 𝔭.asIdeal ^ k := by
      by_contra h
      have := Nat.find_min' hex h
      omega
    obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 hk1
    have hQ𝔭 : ¬ Q ≤ 𝔭.asIdeal := by
      intro hle
      apply hn1
      rw [hk, pow_succ, hQ]
      exact Ideal.mul_mono_right hle
    obtain ⟨x, hxQ, hx𝔭⟩ := Set.not_subset.1 hQ𝔭
    apply hx𝔭
    apply hJ𝔭
    rw [hmemJ, hQ, mul_comm x]
    refine Ideal.mul_mem_mul ?_ hxQ
    exact Ideal.pow_le_pow_right (by omega : k ≤ L) (Ideal.pow_mem_pow hp𝔭 L)
  have hJ0 : J ≠ ⊥ := by
    rintro h
    rw [h, bot_sup_eq] at hsup
    exact span_natCast_ne_top K hp hsup
  refine ⟨Ideal.absNorm J, ?_, ?_⟩
  · intro hdvd
    have hfin : Finite (𝓞 K.F ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ0
    have hcard : Ideal.absNorm J = Nat.card (𝓞 K.F ⧸ J) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [hcard] at hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 K.F ⧸ J) p hdvd
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [addOrderOf_zero] at hx
      exact hp.one_lt.ne hx
    have hpx : (p : ℕ) • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have h1 : (1 : 𝓞 K.F) ∈ J ⊔ Ideal.span {(p : 𝓞 K.F)} := by rw [hsup]; trivial
    obtain ⟨j, hj, q, hq, hjq⟩ := Submodule.mem_sup.1 h1
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hq
    apply hx0
    have h2 : (Ideal.Quotient.mk J (1 : 𝓞 K.F)) * x = 0 := by
      rw [← hjq, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, map_mul, map_natCast,
        mul_assoc]
      have : ((p : ℕ) : 𝓞 K.F ⧸ J) * x = 0 := by rw [← nsmul_eq_mul]; exact hpx
      rw [this, mul_zero]
    simpa using h2
  · intro w hw
    have hc : ((Ideal.absNorm J : ℕ) : 𝓞 K.F) * (p : 𝓞 K.F) ^ L ∈ 𝔪 :=
      (hmemJ _).1 (Ideal.absNorm_mem J)
    have h2 : algebraMap (𝓞 K.F) K.F (((Ideal.absNorm J : ℕ) : 𝓞 K.F) * (p : 𝓞 K.F) ^ L) * w ∈
        (𝔪 : FIF K) * n0 K 𝔞 :=
      FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨_, hc, rfl⟩) hw
    rw [h𝔪, FractionalIdeal.mem_spanSingleton] at h2
    obtain ⟨r, hr⟩ := h2
    refine ⟨r, ?_⟩
    rw [Algebra.smul_def] at hr
    have e : algebraMap (𝓞 K.F) K.F (((Ideal.absNorm J : ℕ) : 𝓞 K.F) * (p : 𝓞 K.F) ^ L) =
        ((p ^ L * Ideal.absNorm J : ℕ) : K.F) := by
      push_cast; simp [mul_comm]
    rw [← e, ← hr]
    exact mul_comm _ _

/-! ## 3. Residue classes of norms -/

variable (p : ℕ) [Fact p.Prime]

/-- The residue class of `N(y₀)` modulo `p^{a+3}` consists of local norms, if `c 𝔫₀ ⊆ N(y₀) 𝒪_F`
with `p^a ∥ c` (the proof of `EQS.exists_ballP_subset_range`, with the level explicit). -/
theorem ball_subset_range {y₀ : K.K} (hy₀ : y₀ ∈ 𝔞) (ν₀ : N0 K 𝔞)
    (hν₀ : (ν₀ : K.F) = relNorm K y₀) {c c' a : ℕ} (hc : c = p ^ a * c') (hpc : ¬ p ∣ c')
    (hclear : ∀ w ∈ n0 K 𝔞, ∃ r : 𝓞 K.F, (c : K.F) * w = (ν₀ : K.F) * (r : K.F)) :
    ballP K 𝔞 p (a + 3) (diagNP K 𝔞 p ν₀) ⊆ Set.range (normHatP K 𝔞 p) := by
  have hp : p.Prime := Fact.out
  intro z hz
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
  obtain ⟨y, hy, w', hw'⟩ := exists_norm_near K 𝔞 hp hy₀ ν₀ hν₀ hc hpc hclear ν w hw M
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

/-- **Local constancy of the norm set** (Lemma `nc:lem:localnorms`): if `ν₀ ∈ 𝔫₀` has
`v(ν₀) < v(𝔫₀) + L` at all `v ∣ p` and `N ≥ L + 3`, then a residue class modulo `p^N 𝔫_{0,p}`
of `ν₀` that meets `N(𝔞_p)` is contained in it. -/
theorem ball_subset_range_of_mem (h𝔞 : 𝔞 ≠ 0) (L N : ℕ) (hN : L + 3 ≤ N) (ν₀ : N0 K 𝔞)
    (hnt : ∀ 𝔭 : PrimeF K, (p : 𝓞 K.F) ∈ 𝔭.asIdeal → ¬ MemPow K 𝔞 𝔭 L (ν₀ : K.F))
    {w : NHatP K 𝔞 p} (hw : w ∈ ballP K 𝔞 p N (diagNP K 𝔞 p ν₀))
    (hwr : w ∈ Set.range (normHatP K 𝔞 p)) :
    ballP K 𝔞 p N (diagNP K 𝔞 p ν₀) ⊆ Set.range (normHatP K 𝔞 p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := hwr
  have hopen : IsOpen (normHatP K 𝔞 p ⁻¹' ballP K 𝔞 p N (normHatP K 𝔞 p x)) :=
    (isClopen_ballP K 𝔞 p N _).2.preimage (FibAd.normHatP_spec K 𝔞 p).1
  obtain ⟨y, hy⟩ := (FibAd.denseRange_diagAP K 𝔞 p).exists_mem_open hopen ⟨x, fun i => rfl⟩
  set ν₁ : N0 K 𝔞 := ⟨relNorm K (y : K.K), FibAd.relNorm_mem_n0 K 𝔞 y.2⟩ with hν₁
  have hy' : diagNP K 𝔞 p ν₁ ∈ ballP K 𝔞 p N (normHatP K 𝔞 p x) := by
    rw [← (FibAd.normHatP_spec K 𝔞 p).2 y ν₁ rfl]; exact hy
  have h10 : diagNP K 𝔞 p ν₁ ∈ ballP K 𝔞 p N (diagNP K 𝔞 p ν₀) := fun i => (hy' i).trans (hw i)
  obtain ⟨w', hw'⟩ := exists_of_mem_ballP K 𝔞 p N ν₁ ν₀ h10
  have hnt₁ : ∀ 𝔭 : PrimeF K, (p : 𝓞 K.F) ∈ 𝔭.asIdeal → ¬ MemPow K 𝔞 𝔭 L (ν₁ : K.F) := by
    intro 𝔭 hp𝔭 hmem
    apply hnt 𝔭 hp𝔭
    have h1 : MemPow K 𝔞 𝔭 L (((p ^ N • w' : N0 K 𝔞) : K.F)) :=
      memPow_anti K 𝔞 (by omega) (memPow_nsmul K 𝔞 hp𝔭 N w')
    have h2 : (ν₀ : K.F) = (ν₁ : K.F) - (((p ^ N • w' : N0 K 𝔞) : K.F)) := by
      rw [Submodule.coe_smul_of_tower, nsmul_eq_mul]
      push_cast
      linear_combination -hw'
    rw [h2]
    exact memPow_sub K 𝔞 hmem h1
  obtain ⟨c', hpc, hclear⟩ := exists_clear_p K 𝔞 h𝔞 hp L ν₁ hnt₁
  have hsub := ball_subset_range K 𝔞 p y.2 ν₁ rfl (c := p ^ L * c') rfl hpc hclear
  intro z hz
  apply hsub
  have hz1 : z ∈ ballP K 𝔞 p N (diagNP K 𝔞 p ν₁) := fun i => (hz i).trans (h10 i).symm
  rw [mem_ballP_iff] at hz1 ⊢
  intro i
  exact (Ideal.span_singleton_le_span_singleton).2 (pow_dvd_pow _ hN) (hz1 i)

/-- **`NormLocallyConstant K 𝔞`** (`EQSMeasure.lean`; Lemma `nc:lem:localnorms`, description of
the sets; Lemma `nc:lem:cellmeasure`, first sentence), with `N₀ = L + 3`. -/
theorem normLocallyConstant : NormLocallyConstant K 𝔞 := by
  intro M L _
  refine ⟨L + 3, fun N hN ν₀ hnt q hqM z hz => ?_⟩
  have hq : (q : ℕ).Prime := q.2
  have hdiv : ∀ 𝔭 : PrimeF K, ((q : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal → DivM K M 𝔭 := by
    intro 𝔭 h
    obtain ⟨t, ht⟩ := hqM
    show (M : 𝓞 K.F) ∈ 𝔭.asIdeal
    rw [ht]; push_cast
    exact Ideal.mul_mem_right _ _ h
  by_cases h𝔞 : 𝔞 = 0
  · exfalso
    subst h𝔞
    obtain ⟨𝔭, hp𝔭, -⟩ := exists_prime_over K hq (J := ⊥)
      (by rw [bot_sup_eq]; exact span_natCast_ne_top K hq)
    apply hnt 𝔭 (hdiv 𝔭 hp𝔭)
    rw [n0_zero_eq K (ν₀ : K.F) ν₀.2]
    exact Submodule.zero_mem _
  have hnt' : ∀ 𝔭 : PrimeF K, ((q : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal → ¬ MemPow K 𝔞 𝔭 L (ν₀ : K.F) :=
    fun 𝔭 h => hnt 𝔭 (hdiv 𝔭 h)
  constructor
  · intro hzr
    exact ball_subset_range_of_mem K 𝔞 q h𝔞 L N hN ν₀ hnt' hz hzr (fun i => rfl)
  · intro h0
    exact ball_subset_range_of_mem K 𝔞 q h𝔞 L N hN ν₀ hnt' (fun i => rfl) h0 hz

end

end EQI
end PartIV
end ArithmeticRigidity
