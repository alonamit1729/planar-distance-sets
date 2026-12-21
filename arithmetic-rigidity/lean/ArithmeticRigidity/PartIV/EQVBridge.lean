/-
# Part IV, Step 2 of Proposition `nc:prop:onecell`: from `Σ(φ η_J)` to `∑ ξ(𝔪_ν) α_∞(ν)`

Paper: `hexagon/part4.tex`, Step 2 of the proof of Proposition `nc:prop:onecell` ("`α = φ η_J` is a
local character on `V ∪ J`; by Lemma `nc:lem:char`(i), `α(ν) = ξ(𝔪) ξ(𝔫₀) α_∞(ν¹)`"). See
`EQVFinal.lean`.

* `alphaJ`: the local character `φ_V η_J` on a finite set `S ⊇ V ∪ J` (`alphaJ_eval`);
* `PhiLocal K` (statement; proved in `EQVLocal.lean`): a character of `(𝒪_F/𝔮)^×` is a local
  character on the primes dividing `𝔮`;
* `exists_c`, `phi_gOf`: for `ν ≡ u ν₀` modulo `Λ`, `u` a unit modulo `𝔮'`:
  `φ(g(ν)) = φ(u) = φ_V(ν)/φ_V(ν₀)` (there are `c ≡ 1`, `a ≡ u` modulo `𝔮'` with `c ν = a ν₀`,
  because `ν/ν₀` is a unit at every `v ∈ V`);
* `dil_eq`, `twist_eq`: `Σ(φ η_J)` is the sum of `φ(g(ν)) η_J(ν)` over the `ν ∈ 𝔫₀ ∩ λ𝒟` with
  `𝔪_ν ∈ S_a` (`φ(g(ν)) = 0` for the other `ν` with `ν ∈ 𝒪_F ν₀ + Λ`);
* `eval_eq_xi`: Lemma `nc:lem:char`(i) on `𝔫₀`: `α(ν) = C ξ(𝔪_ν) α_∞(ν)` for `ν ∈ 𝔫₀ ∖ {0}`.

No hypotheses (statements take those of the lemmas they quote). Axioms: `propext`,
`Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.EQVSqueeze
import ArithmeticRigidity.PartIV.EQXDich

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW EQT

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## 1. Local characters: products, `φ η_J` -/

theorem eval_mul {V' : Finset (PrimeF K)} (α : LocalChar K V') (x y : K.Fˣ) :
    α.eval K (x * y) = α.eval K x * α.eval K y := by
  unfold LocalChar.eval
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [map_mul, map_mul, Units.val_mul]

theorem eval_ne_zero {V' : Finset (PrimeF K)} (α : LocalChar K V') (x : K.Fˣ) :
    α.eval K x ≠ 0 := by
  unfold LocalChar.eval
  exact Finset.prod_ne_zero_iff.2 fun v _ => Units.ne_zero _

/-- The local character `φ η_J` on a finite set `S` of primes: `φ_v` at `v ∈ V`, times `η_v` at
the ramified `v ∈ J`. -/
def alphaJ (hLS : LocalSymbols K) {V : Finset (PrimeF K)} (φl : LocalChar K V)
    (J S : Finset (PrimeF K)) : LocalChar K S where
  comp v := (if v ∈ V then φl.comp v else 1) *
    (if h : v ∈ J ∧ IsRamPrime K v then EQX.etaHom hLS v h.2 else 1)
  cont v _ := by
    have h1 : Continuous ((if v ∈ V then φl.comp v else 1 : (v.adicCompletion K.F)ˣ →* ℂˣ)) := by
      split_ifs with h
      · exact φl.cont v h
      · exact continuous_const
    have h2 : Continuous ((if h : v ∈ J ∧ IsRamPrime K v then EQX.etaHom hLS v h.2 else 1 :
        (v.adicCompletion K.F)ˣ →* ℂˣ)) := by
      split_ifs with h
      · exact EQX.etaHom_continuous hLS v h.2
      · exact continuous_const
    exact h1.mul h2
  finOrder v _ := by
    have h1 : ∃ n : ℕ, 0 < n ∧
        (if v ∈ V then φl.comp v else 1 : (v.adicCompletion K.F)ˣ →* ℂˣ) ^ n = 1 := by
      split_ifs with h
      · exact φl.finOrder v h
      · exact ⟨1, one_pos, by ext u; simp⟩
    have h2 : (if h : v ∈ J ∧ IsRamPrime K v then EQX.etaHom hLS v h.2 else 1 :
        (v.adicCompletion K.F)ˣ →* ℂˣ) ^ 2 = 1 := by
      split_ifs with h
      · exact EQX.etaHom_sq hLS v h.2
      · ext u; simp
    obtain ⟨n, hn, hn1⟩ := h1
    refine ⟨n * 2, by omega, ?_⟩
    ext u
    have e1 := DFunLike.congr_fun hn1 u
    have e2 := DFunLike.congr_fun h2 u
    simp only [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.one_apply] at e1 e2 ⊢
    rw [mul_pow, pow_mul, e1, one_pow, one_mul, pow_mul', e2, one_pow]

theorem alphaJ_eval (hLS : LocalSymbols K) {V : Finset (PrimeF K)} (φl : LocalChar K V)
    {J S : Finset (PrimeF K)} (hV : V ⊆ S) (hJ : J ⊆ S) (hJR : ∀ v ∈ J, IsRamPrime K v)
    (ν : K.Fˣ) : (alphaJ hLS φl J S).eval K ν = φl.eval K ν * etaJ K J (ν : K.F) := by
  unfold LocalChar.eval etaJ
  simp only [alphaJ, MonoidHom.mul_apply, Units.val_mul]
  rw [Finset.prod_mul_distrib, ← Finset.prod_subset hV, ← Finset.prod_subset hJ]
  · congr 1
    · exact Finset.prod_congr rfl fun v hv => by rw [if_pos hv]
    · refine Finset.prod_congr rfl fun v hv => ?_
      rw [dif_pos ⟨hv, hJR v hv⟩, EQX.etaHom_apply]
      have e : ((Units.map (FinitePlace.embedding v).toMonoidHom ν : (v.adicCompletion K.F)ˣ) :
          v.adicCompletion K.F) = ((ν : K.F) : v.adicCompletion K.F) := rfl
      rw [e]
      unfold eta
      split_ifs <;> simp
  · intro v _ hv
    rw [dif_neg (fun h => hv h.1)]; simp
  · intro v _ hv
    rw [if_neg hv]; simp

/-- **(P) A character of `(𝒪_F/𝔮)^×` is a local character on the primes dividing `𝔮`** (the
Chinese remainder theorem `(𝒪_F/𝔮)^× = ∏_v (𝒪_v/𝔭_v^{k_v})^×`, and `F_v^× = ϖ_v^ℤ × 𝒪_v^×`): for a
nonzero ideal `𝔮` with set `V` of prime divisors and a character `φ` of `(𝒪_F/𝔮)^×` there is a
local character `φ_V = (φ_v)_{v ∈ V}` with `φ_V(a) = φ(a mod 𝔮)` for all `a ∈ 𝒪_F` prime to `𝔮`.
(Used in the paper without comment: "the character `φ` of `G'` is a local character on `V`".)
Proved in `EQVLocal.lean` (`phiLocal`). -/
def PhiLocal (K : CField) : Prop :=
  ∀ 𝔮 : Ideal (𝓞 K.F), 𝔮 ≠ ⊥ → ∀ V : Finset (PrimeF K), (∀ v : PrimeF K, 𝔮 ≤ v.asIdeal ↔ v ∈ V) →
    ∀ φ : MulChar (𝓞 K.F ⧸ 𝔮) ℂ, ∃ φl : LocalChar K V, ∀ (ν : K.Fˣ) (a : 𝓞 K.F),
      ((a : 𝓞 K.F) : K.F) = (ν : K.F) → IsUnit (Ideal.Quotient.mk 𝔮 a) →
        φl.eval K ν = φ (Ideal.Quotient.mk 𝔮 a)

/-! ## 2. `φ(g(ν)) = φ_V(ν)/φ_V(ν₀)` on the cell of `ν₀` -/

/-- For `ν ≡ u ν₀` modulo `Λ`, `u` a unit modulo `𝔮'`: there are `c ≡ 1` and `a ≡ u` modulo `𝔮'`
with `c ν = a ν₀` (`ν/ν₀` is a unit at every `v ∈ V`). -/
theorem exists_c {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) {ν₀ ν : K.F}
    (hν₀ : ν₀ ∈ n0 K 𝔞) (hν : ν ∈ n0 K 𝔞) (hNT : NonTail K 𝔞 M L ν₀) (hν₀0 : ν₀ ≠ 0) {u : 𝓞 K.F}
    (hu : IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N ν₀) u)) (hsub : ν - u • ν₀ ∈ lamSet K 𝔞 M N) :
    ∃ c a : 𝓞 K.F, c - 1 ∈ qIdeal K 𝔞 M N ν₀ ∧ a - u ∈ qIdeal K 𝔞 M N ν₀ ∧ c • ν = a • ν₀ := by
  set I : Ideal (𝓞 K.F) := (Submodule.span (𝓞 K.F) {ν₀}).comap
    (LinearMap.toSpanSingleton (𝓞 K.F) K.F ν) with hI
  have hmemI : ∀ x : 𝓞 K.F, x ∈ I ↔ x • ν ∈ Submodule.span (𝓞 K.F) {ν₀} := fun x => Iff.rfl
  have hMN0 : ((M ^ N : ℕ) : 𝓞 K.F) ≠ 0 := by
    have : M ^ N ≠ 0 := pow_ne_zero _ (by omega)
    exact_mod_cast this
  have htop : I ⊔ qIdeal K 𝔞 M N ν₀ = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hMN : ((M ^ N : ℕ) : 𝓞 K.F) ∈ m := hle (Ideal.mem_sup_right (pow_mem_qIdeal K 𝔞 M N hν₀))
    have hm0 : m ≠ ⊥ := fun h0 => hMN0 (by simpa [h0] using hMN)
    set w : PrimeF K := ⟨m, hm.isPrime, hm0⟩ with hw
    have hwM : DivM K M w := by
      have h1 : ((M ^ N : ℕ) : 𝓞 K.F) ∈ w.asIdeal := hMN
      rw [Nat.cast_pow] at h1
      exact w.isPrime.mem_of_pow_mem _ h1
    obtain ⟨p, hp, hpv⟩ := exists_prime_of_divM K hM hwM
    have hL := hNT w hwM
    have hval := val_le_of_memPow h𝔞 hν hν₀ hL fun j hj =>
      (unitRep_memPow_iff hLN hp hpv hν₀ hL hu hsub j).2 hj
    have hv1 : w.valuation K.F (ν / ν₀) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hν₀0))).2 hval
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer (ν / ν₀) hv1
    have hdI : (d : 𝓞 K.F) ∈ I := by
      rw [hmemI]
      refine Submodule.mem_span_singleton.2 ⟨n, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, ← hnd]
      field_simp
    exact d.2 (hle (Ideal.mem_sup_left hdI))
  have h1 : (1 : 𝓞 K.F) ∈ I ⊔ qIdeal K 𝔞 M N ν₀ := by rw [htop]; trivial
  obtain ⟨c, hc, q, hq, hcq⟩ := Submodule.mem_sup.1 h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hmemI c).1 hc)
  have hc1 : c - 1 ∈ qIdeal K 𝔞 M N ν₀ := by
    have : c - 1 = -q := by rw [← hcq]; ring
    rw [this]; exact neg_mem hq
  refine ⟨c, a, hc1, ?_, ha.symm⟩
  rw [mem_qIdeal]
  have e : (a - u) • ν₀ = c • (ν - u • ν₀) + u • ((c - 1) • ν₀) := by
    rw [sub_smul, ha, smul_sub, sub_smul, one_smul, smul_sub, smul_comm u c ν₀]
    abel
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ hsub) (Submodule.smul_mem _ _ ((mem_qIdeal K 𝔞).1 hc1))

/-- A local character that is `1` on the nonzero integers is `1` on `F^×`. -/
theorem eval_eq_one_of_int {V' : Finset (PrimeF K)} (α : LocalChar K V')
    (h : ∀ (ν : K.Fˣ) (a : 𝓞 K.F), ((a : 𝓞 K.F) : K.F) = (ν : K.F) → α.eval K ν = 1) (ν : K.Fˣ) :
    α.eval K ν = 1 := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K.F) (ν : K.F)
  have hb0 : algebraMap (𝓞 K.F) K.F b ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  have ha0 : algebraMap (𝓞 K.F) K.F a ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab
    exact ν.ne_zero hab.symm
  have e : ν * Units.mk0 _ hb0 = Units.mk0 _ ha0 := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, ← hab]
    field_simp
  have h1 := eval_mul α ν (Units.mk0 _ hb0)
  rw [e, h (Units.mk0 _ ha0) a rfl, h (Units.mk0 _ hb0) b rfl, mul_one] at h1
  exact h1.symm

/-- **`φ(g(ν)) = φ_V(ν)/φ_V(ν₀)`** for `ν ≡ u ν₀` modulo `Λ`, `u` a unit modulo `𝔮'`. -/
theorem phi_gOf {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) (ν₀ : n0 K 𝔞)
    (hNT : NonTail K 𝔞 M L (ν₀ : K.F)) (φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ)
    {V : Finset (PrimeF K)} (φl : LocalChar K V)
    (hφl : ∀ (ν : K.Fˣ) (a : 𝓞 K.F), ((a : 𝓞 K.F) : K.F) = (ν : K.F) →
      IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) a) →
        φl.eval K ν = φ (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) a)) :
    ∃ C : ℂ, ∀ ν : K.Fˣ, (ν : K.F) ∈ n0 K 𝔞 → ∀ u : 𝓞 K.F,
      IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) u) →
      (ν : K.F) - u • (ν₀ : K.F) ∈ lamSet K 𝔞 M N →
      φ (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) u) = C * φl.eval K ν := by
  by_cases hq : qIdeal K 𝔞 M N (ν₀ : K.F) = ⊤
  · have hone : ∀ b : 𝓞 K.F, Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) b = 1 := fun b => by
      rw [← map_one (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F))), Ideal.Quotient.eq, hq]
      trivial
    refine ⟨1, fun ν _ u _ _ => ?_⟩
    rw [hone u, map_one, one_mul]
    refine (eval_eq_one_of_int φl (fun μ b hb => ?_) ν).symm
    rw [hφl μ b hb (by rw [hone b]; exact isUnit_one), hone b, map_one]
  · have hν₀0 : (ν₀ : K.F) ≠ 0 := by
      intro h0
      apply hq
      rw [Ideal.eq_top_iff_one, mem_qIdeal, h0, smul_zero]
      exact zero_mem _
    refine ⟨(φl.eval K (Units.mk0 _ hν₀0))⁻¹, fun ν hν u hu hsub => ?_⟩
    obtain ⟨c, a, hc, ha, hca⟩ := exists_c hM hLN h𝔞 ν₀.2 hν hNT hν₀0 hu hsub
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hq
      rw [Ideal.eq_top_iff_one]
      have := neg_mem hc
      rwa [zero_sub, neg_neg] at this
    have hc0' : ((c : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hc0
    have ha0' : ((a : 𝓞 K.F) : K.F) ≠ 0 := by
      intro h0
      rw [Algebra.smul_def, Algebra.smul_def] at hca
      have h1 : algebraMap (𝓞 K.F) K.F a = 0 := h0
      rw [h1, zero_mul] at hca
      exact mul_ne_zero hc0' ν.ne_zero hca
    have e : Units.mk0 _ hc0' * ν = Units.mk0 _ ha0' * Units.mk0 _ hν₀0 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
      rw [Algebra.smul_def, Algebra.smul_def] at hca
      exact hca
    have hmc : Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) c = 1 := by
      rw [← map_one (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F))), Ideal.Quotient.eq]
      exact hc
    have hma : Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) a =
        Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) u := Ideal.Quotient.eq.2 ha
    have h1 := congrArg (φl.eval K) e
    rw [eval_mul, eval_mul, hφl (Units.mk0 _ hc0') c rfl (by rw [hmc]; exact isUnit_one), hmc,
      map_one, one_mul, hφl (Units.mk0 _ ha0') a rfl (by rw [hma]; exact hu), hma] at h1
    rw [h1]
    field_simp [eval_ne_zero φl (Units.mk0 _ hν₀0)]

/-! ## 3. The sum `Σ(φ η_J)` over the `ν` with `𝔪_ν ∈ S_a` -/

/-- The `ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ S` in the cell of `ν₀` up to a unit class are those with
`𝔪_ν ∈ S_a` (as in `EQO.Ycount_eq`). -/
theorem dil_eq {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) (ν₀ : n0 K 𝔞)
    (hNT : NonTail K 𝔞 M L (ν₀ : K.F)) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, v ∈ V ↔ DivM K M v) {a : PrimeF K → ℕ}
    (ha : ∀ v : PrimeF K, DivM K M v →
      MemPow K 𝔞 v (a v) (ν₀ : K.F) ∧ ¬ MemPow K 𝔞 v (a v + 1) (ν₀ : K.F))
    (x : ℝ) (𝒟 : Set (mixedSpace K.F)) :
    {ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ UnitRep K 𝔞 M N ν₀ ν} =
      dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ := by
  ext ν
  constructor
  · rintro ⟨hb, hU⟩
    obtain ⟨⟨𝔪, h𝔪S, h𝔪⟩, hν, hd⟩ := (mem_baseSet K 𝔞).1 hb
    refine ⟨⟨𝔪, ⟨h𝔪S, fun v hv => ?_⟩, h𝔪⟩, ⟨ν, hν⟩, rfl, hd, trivial⟩
    exact (unitRep_iff_Sa hM hLN h𝔞 ν₀.2 hNT ha h𝔪).1 hU v ((hV v).1 hv)
  · rintro ⟨⟨𝔪, ⟨h𝔪S, h𝔪a⟩, h𝔪⟩, ν', rfl, hd, -⟩
    refine ⟨(mem_baseSet K 𝔞).2 ⟨⟨𝔪, h𝔪S, h𝔪⟩, ν'.2, hd⟩, ?_⟩
    exact (unitRep_iff_Sa hM hLN h𝔞 ν₀.2 hNT ha h𝔪).2 fun v hv => h𝔪a v ((hV v).2 hv)

/-- `Σ(φ η_J)` is a sum over the `ν` with `𝔪_ν ∈ S_a`: `φ(g(ν)) = 0` for the other `ν`. -/
theorem twist_eq {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N) (h𝔞 : 𝔞 ≠ 0) (ν₀ : n0 K 𝔞)
    (hNT : NonTail K 𝔞 M L (ν₀ : K.F)) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, v ∈ V ↔ DivM K M v) {a : PrimeF K → ℕ}
    (ha : ∀ v : PrimeF K, DivM K M v →
      MemPow K 𝔞 v (a v) (ν₀ : K.F) ∧ ¬ MemPow K 𝔞 v (a v + 1) (ν₀ : K.F))
    (x : ℝ) (𝒟 : Set (mixedSpace K.F)) (φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ)
    (J : Finset (PrimeF K)) :
    twist K 𝔞 M N ν₀ x 𝒟 φ J =
      ∑ᶠ ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ,
        φ (gOf K 𝔞 M N ν₀ ν) * etaJ K J ν := by
  rw [← dil_eq hM hLN h𝔞 ν₀ hNT hV ha x 𝒟]
  unfold twist
  apply finsum_mem_inter_support_eq
  ext ν
  constructor
  · rintro ⟨⟨hb, hR⟩, hs⟩
    refine ⟨⟨hb, hR.choose, ?_, hR.choose_spec⟩, hs⟩
    by_contra hnu
    apply hs
    show φ (gOf K 𝔞 M N ν₀ ν) * etaJ K J ν = 0
    rw [gOf_eq K 𝔞 hR.choose_spec, φ.map_nonunit hnu, zero_mul]
  · rintro ⟨⟨hb, u, -, hu⟩, hs⟩
    exact ⟨⟨hb, u, hu⟩, hs⟩

/-! ## 4. Lemma `nc:lem:char`(i) on `𝔫₀` -/

/-- **`α(ν) = C ξ(𝔪_ν) α_∞(ν)` for `ν ∈ 𝔫₀ ∖ {0}`** (`C = ξ(𝔫₀)`, in the form `ξ(𝔟)/ξ((d))`,
`𝔫₀ = 𝔟/(d)`), from Lemma `nc:lem:char`(i). -/
theorem eval_eq_xi (h𝔞 : 𝔞 ≠ 0) {V' : Finset (PrimeF K)} (α : LocalChar K V')
    {αinf : mixedSpace K.F → ℂ} {ξ : Ideal (𝓞 K.F) → ℂ} (hαinf : IsInfChar0 K αinf)
    (hξ : IsIdealChar K.F ξ)
    (hα : ∀ ν : K.Fˣ, ∀ a : 𝓞 K.F, ((a : 𝓞 K.F) : K.F) = (ν : K.F) →
      α.eval K ν = αinf (mixedEmbedding K.F (ν : K.F)) * ξ (Ideal.span {a})) :
    ∃ C : ℂ, ∀ ν : K.Fˣ, (ν : K.F) ∈ n0 K 𝔞 →
      α.eval K ν = C * (ξ (mId K 𝔞 (ν : K.F)) * αinf (mixedEmbedding K.F (ν : K.F))) := by
  obtain ⟨d, hd, 𝔟, h𝔟⟩ := exists_d𝔟 K 𝔞
  have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hd
  have h𝔟0 : 𝔟 ≠ ⊥ := b_ne_bot h𝔞 hd h𝔟
  have hsd0 : Ideal.span {d} ≠ ⊥ := by simpa using hd
  refine ⟨ξ 𝔟 / ξ (Ideal.span {d}), fun ν hν => ?_⟩
  have hmem : ((d : 𝓞 K.F) : K.F) * (ν : K.F) ∈ (𝔟 : FIF K) := by
    rw [h𝔟]
    exact FractionalIdeal.mem_singleton_mul.2 ⟨(ν : K.F), hν, rfl⟩
  obtain ⟨b, -, hb⟩ := (FractionalIdeal.mem_coeIdeal _).1 hmem
  have hspec := mId_spec h𝔞 hν
  have hm0 : mId K 𝔞 (ν : K.F) ≠ ⊥ := by
    intro h0
    rw [h0] at hspec
    have h1 : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ (ν : K.F) = 0 := by
      rw [← hspec]; simp
    exact ν.ne_zero (FractionalIdeal.spanSingleton_eq_zero_iff.1 h1)
  have hspan : Ideal.span {b} = mId K 𝔞 (ν : K.F) * 𝔟 := by
    apply FractionalIdeal.coeIdeal_injective (K := K.F)
    show ((Ideal.span {b} : Ideal (𝓞 K.F)) : FIF K) = ((mId K 𝔞 (ν : K.F) * 𝔟 : Ideal (𝓞 K.F)) : FIF K)
    rw [FractionalIdeal.coeIdeal_span_singleton, hb, FractionalIdeal.coeIdeal_mul, h𝔟,
      ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← hspec]
    ring
  have hb0 : ((b : 𝓞 K.F) : K.F) ≠ 0 := by
    have : algebraMap (𝓞 K.F) K.F b ≠ 0 := by rw [hb]; exact mul_ne_zero hd' ν.ne_zero
    exact this
  have e : Units.mk0 _ hb0 = Units.mk0 _ hd' * ν := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0]
    exact hb
  have h1 := hα (Units.mk0 _ hb0) b rfl
  have h2 := hα (Units.mk0 _ hd') d rfl
  rw [e, eval_mul, h2, hspan, hξ.1 _ _ hm0 h𝔟0, Units.val_mul, Units.val_mk0, map_mul,
    hαinf.1.2.1 _ _ (norm_emb_ne_zero hd') (norm_emb_ne_zero ν.ne_zero)] at h1
  have n1 : αinf (mixedEmbedding K.F ((d : 𝓞 K.F) : K.F)) ≠ 0 :=
    infChar_ne_zero hαinf.1 (norm_emb_ne_zero hd')
  have n2 : ξ (Ideal.span {d}) ≠ 0 := by
    intro h0
    have := hξ.2 _ hsd0
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have h3 : α.eval K ν * ξ (Ideal.span {d}) =
      αinf (mixedEmbedding K.F (ν : K.F)) * (ξ (mId K 𝔞 (ν : K.F)) * ξ 𝔟) := by
    apply mul_left_cancel₀ n1
    linear_combination h1
  rw [div_mul_eq_mul_div, eq_div_iff n2]
  linear_combination h3

end
end EQV
end PartIV
end ArithmeticRigidity
