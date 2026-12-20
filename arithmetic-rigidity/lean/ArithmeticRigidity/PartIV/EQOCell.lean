/-
# Part IV, Proposition `nc:prop:onecell`: the cell of `ν₀` is the local cell `C(a, c)`

Paper: `hexagon/part4.tex`, the local cells before Lemma `nc:lem:cellmeasure` and Step 1 of the
proof of Proposition `nc:prop:onecell`. See the header of `EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`), for `ν₀ ∈ 𝔫₀` outside the tail
`𝒵_L` and `N ≥ L`:

* `unitRep_of_memPow`: if `ν ∈ 𝔫₀` has the valuations of `ν₀` at all `v ∈ V`, then `ν ≡ u ν₀`
  modulo `Λ = m^N 𝔫₀` for some `u ∈ 𝒪_F` that is a unit modulo `𝔮'` (so `ν/ν₀ ∈ ∏_v 𝒪_v^×` has a
  class `c ∈ G' = (𝒪_F/𝔮')^×`: the cell of `ν₀` is `C(a, c)` with `c = 1`);
* `unitRep_iff_memPow`: with `unitRep_memPow_iff`, the equivalence;
* `unitRep_iff_Sa`: in terms of `𝔪_ν`: `𝔪_ν ∈ S_a` exactly (`a_v = v(𝔪_{ν₀})`);
* `Ycount_eq`: `Y_a = #{ν ∈ 𝔫₀ ∩ λ𝒟 : 𝔪_ν ∈ S_a}`, with `S_a = Sa K V a` the set of ideals of
  Lemma `nc:lem:dirichlet`.
-/
import ArithmeticRigidity.PartIV.EQOLemmas
import ArithmeticRigidity.PartIV.EQOEta

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

theorem memPow_zero {v : PrimeF K} {ν : K.F} : MemPow K 𝔞 v 0 ν ↔ ν ∈ n0 K 𝔞 := by
  unfold MemPow
  rw [pow_zero, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top, one_mul]

/-- `u ν ∈ 𝔭_v^{j+1} 𝔫₀` for `u ∈ 𝔭_v`, `ν ∈ 𝔭_v^j 𝔫₀`. -/
theorem memPow_succ_smul {v : PrimeF K} {j : ℕ} {u : 𝓞 K.F} (hu : u ∈ v.asIdeal) {ν : K.F}
    (h : MemPow K 𝔞 v j ν) : MemPow K 𝔞 v (j + 1) (u • ν) := by
  unfold MemPow at h ⊢
  rw [pow_succ', FractionalIdeal.coeIdeal_mul, mul_assoc, Algebra.smul_def]
  exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨u, hu, rfl⟩) h

/-- The exact valuation `a_v < L` of `ν₀ ∈ 𝔫₀ ∖ 𝔭_v^L 𝔫₀`. -/
theorem exists_exact {v : PrimeF K} {L : ℕ} {ν₀ : K.F} (hν₀ : ν₀ ∈ n0 K 𝔞)
    (hL : ¬ MemPow K 𝔞 v L ν₀) :
    ∃ a : ℕ, a < L ∧ MemPow K 𝔞 v a ν₀ ∧ ¬ MemPow K 𝔞 v (a + 1) ν₀ := by
  have hex : ∃ j, ¬ MemPow K 𝔞 v j ν₀ := ⟨L, hL⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this (memPow_zero.2 hν₀)
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨a, ?_, ?_, ?_⟩
  · have := Nat.find_min' hex hL
    omega
  · by_contra h
    have := Nat.find_min' hex h
    omega
  · have := Nat.find_spec hex
    rwa [ha] at this

/-- `|ν|_v ≤ |ν₀|_v` if `ν ∈ 𝔭_v^j 𝔫₀` whenever `ν₀ ∈ 𝔭_v^j 𝔫₀`. -/
theorem val_le_of_memPow (h𝔞 : 𝔞 ≠ 0) {v : PrimeF K} {L : ℕ} {ν ν₀ : K.F} (hν : ν ∈ n0 K 𝔞)
    (hν₀ : ν₀ ∈ n0 K 𝔞) (hL : ¬ MemPow K 𝔞 v L ν₀)
    (h : ∀ j, MemPow K 𝔞 v j ν₀ → MemPow K 𝔞 v j ν) :
    v.valuation K.F ν ≤ v.valuation K.F ν₀ := by
  obtain ⟨a, -, ha, ha'⟩ := exists_exact hν₀ hL
  have hlt := val_lt h𝔞 hν hν₀ (h a ha) ha'
  by_cases hν0 : v.valuation K.F ν = 0
  · rw [hν0]; exact zero_le
  have hν₀0 : v.valuation K.F ν₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlt
    exact not_lt.2 zero_le hlt
  rw [← WithZero.exp_log hν0, ← WithZero.exp_log hν₀0, ← WithZero.exp_add, ← WithZero.exp_add,
    WithZero.exp_lt_exp] at hlt
  rw [← WithZero.exp_log hν0, ← WithZero.exp_log hν₀0, WithZero.exp_le_exp]
  push_cast at hlt
  omega

/-- **The cell of `ν₀` contains every `ν ∈ 𝔫₀` with the valuations of `ν₀` up to a unit class**:
if `v(ν) = v(ν₀)` for all `v ∈ V`, then `ν ≡ u ν₀` modulo `Λ` with `u` a unit modulo `𝔮'`. -/
theorem unitRep_of_memPow {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) {ν₀ ν : K.F}
    (hν₀ : ν₀ ∈ n0 K 𝔞) (hν : ν ∈ n0 K 𝔞) (hNT : NonTail K 𝔞 M L ν₀)
    (h : ∀ v : PrimeF K, DivM K M v → ∀ j, MemPow K 𝔞 v j ν ↔ MemPow K 𝔞 v j ν₀) :
    UnitRep K 𝔞 M N ν₀ ν := by
  set I : Ideal (𝓞 K.F) := (Submodule.span (𝓞 K.F) {ν₀} ⊔ lamSet K 𝔞 M N).comap
    (LinearMap.toSpanSingleton (𝓞 K.F) K.F ν) with hI
  have hmemI : ∀ x : 𝓞 K.F, x ∈ I ↔ x • ν ∈ Submodule.span (𝓞 K.F) {ν₀} ⊔ lamSet K 𝔞 M N :=
    fun x => Iff.rfl
  have hMN : ((M ^ N : ℕ) : 𝓞 K.F) ∈ I := by
    rw [hmemI]
    exact Submodule.mem_sup_right (pow_mem_qIdeal K 𝔞 M N hν)
  have hMN0 : ((M ^ N : ℕ) : 𝓞 K.F) ≠ 0 := by
    have : M ^ N ≠ 0 := pow_ne_zero _ (by omega)
    exact_mod_cast this
  have hdiv : ∀ w : PrimeF K, ((M ^ N : ℕ) : 𝓞 K.F) ∈ w.asIdeal → DivM K M w := by
    intro w hw
    rw [Nat.cast_pow] at hw
    exact w.isPrime.mem_of_pow_mem _ hw
  have htop : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hm0 : m ≠ ⊥ := fun h0 => hMN0 (by simpa [h0] using hle hMN)
    set w : PrimeF K := ⟨m, hm.isPrime, hm0⟩ with hw
    have hwM : DivM K M w := hdiv w (hle hMN)
    have hL := hNT w hwM
    have hν₀0 : ν₀ ≠ 0 := by
      rintro rfl
      exact hL (FractionalIdeal.zero_mem _)
    have hval := val_le_of_memPow h𝔞 hν hν₀ hL fun j hj => (h w hwM j).2 hj
    have hv1 : w.valuation K.F (ν / ν₀) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hν₀0))).2 hval
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer (ν / ν₀) hv1
    have hdI : (d : 𝓞 K.F) ∈ I := by
      rw [hmemI]
      refine Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨n, ?_⟩)
      rw [Algebra.smul_def, Algebra.smul_def, ← hnd]
      field_simp
    exact d.2 (hle hdI)
  have h1 : (1 : 𝓞 K.F) ∈ I := by rw [htop]; trivial
  rw [hmemI, one_smul] at h1
  obtain ⟨y, hy, l, hl, hyl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hsub : ν - u • ν₀ ∈ lamSet K 𝔞 M N := by
    have : ν - u • ν₀ = l := by rw [← hyl]; ring
    rw [this]; exact hl
  refine ⟨u, isUnit_mk_of_notMem K (qIdeal_ne_bot K 𝔞 hM N hν₀) fun v hv huv => ?_, hsub⟩
  have hvM : DivM K M v := hdiv v (hv (pow_mem_qIdeal K 𝔞 M N hν₀))
  obtain ⟨p, hp, hpv⟩ := exists_prime_of_divM K hM hvM
  obtain ⟨a, haL, ha, ha'⟩ := exists_exact hν₀ (hNT v hvM)
  have h2 : MemPow K 𝔞 v (a + 1) (u • ν₀) := memPow_succ_smul huv ha
  have h3 : MemPow K 𝔞 v (a + 1) (ν - u • ν₀) :=
    memPow_anti K 𝔞 (by omega) (lam_memPow hp hpv hsub)
  have h4 : MemPow K 𝔞 v (a + 1) ν := by
    have := memPow_add K 𝔞 h3 h2
    rwa [sub_add_cancel] at this
  exact ha' ((h v hvM (a + 1)).1 h4)

/-- **The cell of `ν₀` and the valuations**: for `ν ∈ 𝔫₀`, `ν ≡ u ν₀` modulo `Λ` with `u` a unit
modulo `𝔮'` if and only if `v(ν) = v(ν₀)` for all `v ∈ V`. -/
theorem unitRep_iff_memPow {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) {ν₀ ν : K.F}
    (hν₀ : ν₀ ∈ n0 K 𝔞) (hν : ν ∈ n0 K 𝔞) (hNT : NonTail K 𝔞 M L ν₀) :
    UnitRep K 𝔞 M N ν₀ ν ↔
      ∀ v : PrimeF K, DivM K M v → ∀ j, MemPow K 𝔞 v j ν ↔ MemPow K 𝔞 v j ν₀ := by
  constructor
  · rintro ⟨u, hu, hsub⟩ v hv j
    obtain ⟨p, hp, hpv⟩ := exists_prime_of_divM K hM hv
    exact unitRep_memPow_iff hLN hp hpv hν₀ (hNT v hv) hu hsub j
  · exact unitRep_of_memPow hM hLN h𝔞 hν₀ hν hNT

/-- In terms of the ideal `𝔪_ν`: `ν` is in the cell of `ν₀` up to a unit class if and only if
`v(𝔪_ν) = a_v` for all `v ∈ V`, where `a_v = v(𝔪_{ν₀})`. -/
theorem unitRep_iff_Sa {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) {ν₀ ν : K.F}
    (hν₀ : ν₀ ∈ n0 K 𝔞) (hNT : NonTail K 𝔞 M L ν₀) {a : PrimeF K → ℕ}
    (ha : ∀ v : PrimeF K, DivM K M v → MemPow K 𝔞 v (a v) ν₀ ∧ ¬ MemPow K 𝔞 v (a v + 1) ν₀)
    {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν) :
    UnitRep K 𝔞 M N ν₀ ν ↔
      ∀ v : PrimeF K, DivM K M v → 𝔪 ≤ v.asIdeal ^ a v ∧ ¬ 𝔪 ≤ v.asIdeal ^ (a v + 1) := by
  have hν : ν ∈ n0 K 𝔞 := by
    have h1 : ν ∈ FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ν :=
      FractionalIdeal.mem_spanSingleton_self _ ν
    rw [← h𝔪] at h1
    have h2 : (𝔪 : FIF K) * n0 K 𝔞 ≤ 1 * n0 K 𝔞 :=
      mul_le_mul_left FractionalIdeal.coeIdeal_le_one (n0 K 𝔞)
    rw [one_mul] at h2
    exact h2 h1
  have hmp : ∀ (v : PrimeF K) (j : ℕ), MemPow K 𝔞 v j ν ↔ 𝔪 ≤ v.asIdeal ^ j := fun v j =>
    mem_prime_mul_iff K 𝔞 h𝔞 h𝔪 (v.asIdeal ^ j)
  rw [unitRep_iff_memPow hM hLN h𝔞 hν₀ hν hNT]
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  obtain ⟨h1, h2⟩ := ha v hv
  constructor
  · intro h
    exact ⟨(hmp v _).1 ((h _).2 h1), fun h3 => h2 ((h _).1 ((hmp v _).2 h3))⟩
  · rintro ⟨h3, h4⟩ j
    by_cases hj : j ≤ a v
    · exact ⟨fun _ => memPow_anti K 𝔞 hj h1, fun _ => memPow_anti K 𝔞 hj ((hmp v _).2 h3)⟩
    · have hj' : a v + 1 ≤ j := by omega
      exact ⟨fun h5 => absurd ((hmp v _).1 (memPow_anti K 𝔞 hj' h5)) h4,
        fun h5 => absurd (memPow_anti K 𝔞 hj' h5) h2⟩

/-- **`Y_a` counts the `ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ S_a`** (`S_a = Sa K V a` as in Lemma
`nc:lem:dirichlet`; `V` the primes dividing `M`, `a_v = v(𝔪_{ν₀})`). -/
theorem Ycount_eq {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) (ν₀ : n0 K 𝔞)
    (hNT : NonTail K 𝔞 M L (ν₀ : K.F)) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, v ∈ V ↔ DivM K M v) {a : PrimeF K → ℕ}
    (ha : ∀ v : PrimeF K, DivM K M v →
      MemPow K 𝔞 v (a v) (ν₀ : K.F) ∧ ¬ MemPow K 𝔞 v (a v + 1) (ν₀ : K.F))
    (x : ℝ) (𝒟 : Set (mixedSpace K.F)) :
    Ycount K 𝔞 M N ν₀ x 𝒟 = (dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ).ncard := by
  unfold Ycount
  congr 1
  ext ν
  constructor
  · rintro ⟨hb, hU⟩
    obtain ⟨⟨𝔪, h𝔪S, h𝔪⟩, hν, hd⟩ := (mem_baseSet K 𝔞).1 hb
    refine ⟨⟨𝔪, ⟨h𝔪S, fun v hv => ?_⟩, h𝔪⟩, ⟨ν, hν⟩, rfl, hd, trivial⟩
    exact (unitRep_iff_Sa hM hLN h𝔞 ν₀.2 hNT ha h𝔪).1 hU v ((hV v).1 hv)
  · rintro ⟨⟨𝔪, ⟨h𝔪S, h𝔪a⟩, h𝔪⟩, ν', rfl, hd, -⟩
    refine ⟨(mem_baseSet K 𝔞).2 ⟨⟨𝔪, h𝔪S, h𝔪⟩, ν'.2, hd⟩, ?_⟩
    exact (unitRep_iff_Sa hM hLN h𝔞 ν₀.2 hNT ha h𝔪).2 fun v hv => h𝔪a v ((hV v).2 hv)

end
end EQO
end PartIV
end ArithmeticRigidity
