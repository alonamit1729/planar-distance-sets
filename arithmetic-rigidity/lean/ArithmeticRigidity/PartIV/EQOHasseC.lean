/-
# Part IV, Lemma `nc:lem:hasse`(c): `χ = 1` on `S` and `χ(𝔫₀) = 1`

Paper: `hexagon/part4.tex`, Lemma `nc:lem:hasse`(c). See the header of `EQOChain.lean`.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound`), from (N) (`LocalSymbols`,
`SymbolProductFormula`):

* `norm_notMem`: for a prime `𝔓 = τ𝔓` of `K`, a fractional ideal `ℭ` and `c ∈ ℭ ∖ 𝔓ℭ`:
  `N(c) ∉ 𝔓 ℭ τℭ`;
* `mem_of_inclO_mem_map`: `𝔪𝒪_K ∩ 𝒪_F = 𝔪`;
* `even_vcount_SNorm`: `v(𝔪)` is even for `𝔪 ∈ S` at a prime `v` that is neither split nor
  ramified (for `S` in the form `SNorm`: `𝔪𝒪_K = 𝔅 τ𝔅`);
* `vcount_parity_n0`: `v(𝔫₀)` is even at such `v`, in the form `v(𝔟) ≡ v(d)` modulo `2` if
  `𝔟 = d 𝔫₀` is integral;
* `chiF_SNorm`: `χ = 1` on `S`; `chiF_n0`: `χ(𝔫₀) = 1` (both without the hypothesis `r = 0`,
  since `chiF` is `1` at ramified primes);
* `hasseC : LemHasseC K 𝔞`: **Lemma `nc:lem:hasse`(c)**;
* `sgnE_eq_one_of_S`: the remark after the lemma: if `r = 0` and `𝔪 ∈ S ∩ 𝒞`, every generator of
  `𝔪 𝔫₀` has `sgn_E = 1`.

The proofs do not use that a prime that is neither split nor ramified is unramified: the parity
comes from (N) (`η_v(a) = (-1)^{v(a)}`) applied to the norm of an element `c ∈ ℭ ∖ 𝔓ℭ`.
-/
import ArithmeticRigidity.PartIV.EQOHasseBC
import ArithmeticRigidity.PartIV.EQOGroup

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQO

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. Ideals of `K` -/

theorem exists_notMem_prime_mul (𝔓 : PrimeK K) {ℭ : FI K} (hℭ0 : ℭ ≠ 0) :
    ∃ c ∈ ℭ, c ∉ (𝔓.asIdeal : FI K) * ℭ := by
  have hlt : ¬ ℭ ≤ (𝔓.asIdeal : FI K) * ℭ := by
    intro hle
    have h2 : ℭ * ℭ⁻¹ ≤ (𝔓.asIdeal : FI K) * ℭ * ℭ⁻¹ := mul_le_mul_left hle _
    rw [mul_inv_cancel₀ hℭ0, mul_assoc, mul_inv_cancel₀ hℭ0, mul_one] at h2
    have h3 : (1 : K.K) ∈ (𝔓.asIdeal : FI K) := h2 (FractionalIdeal.one_mem_one _)
    obtain ⟨a, ha, ha1⟩ := (FractionalIdeal.mem_coeIdeal _).1 h3
    have : a = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K.K) K.K
      rw [ha1, map_one]
    rw [this] at ha
    exact 𝔓.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ha)
  by_contra hcon
  push Not at hcon
  exact hlt hcon

/-- For a prime `𝔓 = τ𝔓` of `K` and `c ∈ ℭ ∖ 𝔓ℭ`: `c τc ∉ 𝔓 ℭ τℭ`. -/
theorem norm_notMem {𝔓 : PrimeK K} (hst : IsConjStablePrime K 𝔓) {ℭ : FI K} (hℭ0 : ℭ ≠ 0)
    {c : K.K} (hc : c ∈ ℭ) (hc' : c ∉ (𝔓.asIdeal : FI K) * ℭ) :
    c * tau K c ∉ (𝔓.asIdeal : FI K) * (ℭ * tauFI K ℭ) := by
  have hd1 : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c * ℭ⁻¹ ≤ 1 := by
    calc FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c * ℭ⁻¹ ≤ ℭ * ℭ⁻¹ :=
          mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.2 hc) _
      _ = 1 := mul_inv_cancel₀ hℭ0
  obtain ⟨D, hD⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hd1
  have hcD : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c = (D : FI K) * ℭ := by
    rw [hD, mul_assoc, inv_mul_cancel₀ hℭ0, mul_one]
  have hDP : ¬ D ≤ 𝔓.asIdeal := by
    intro hle
    apply hc'
    have h2 : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ c ≤ (𝔓.asIdeal : FI K) * ℭ := by
      rw [hcD]
      exact mul_le_mul_left (FractionalIdeal.coeIdeal_le_coeIdeal _ |>.2 hle) _
    exact h2 (FractionalIdeal.mem_spanSingleton_self _ c)
  intro hmem
  have hT : ℭ * tauFI K ℭ ≠ 0 := mul_ne_zero hℭ0 ((map_ne_zero _).2 hℭ0)
  have e1 : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ (c * tau K c) =
      ((D * conjI K D : Ideal (𝓞 K.K)) : FI K) * (ℭ * tauFI K ℭ) := by
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, ← tauFI_spanSingleton, hcD, map_mul,
      tauFI_coeIdeal, FractionalIdeal.coeIdeal_mul]
    ring
  have h2 : ((D * conjI K D : Ideal (𝓞 K.K)) : FI K) * (ℭ * tauFI K ℭ) ≤
      (𝔓.asIdeal : FI K) * (ℭ * tauFI K ℭ) := by
    rw [← e1]; exact FractionalIdeal.spanSingleton_le_iff_mem.2 hmem
  have h3 := le_of_mem_mul_inv K hT h2
  rw [mul_assoc, mul_inv_cancel₀ hT, mul_one] at h3
  have hle : D * conjI K D ≤ 𝔓.asIdeal := (FractionalIdeal.coeIdeal_le_coeIdeal _).1 h3
  rcases 𝔓.isPrime.mul_le.1 hle with h | h
  · exact hDP h
  · refine hDP fun d hd => ?_
    have h4 : tauOE K d ∈ conjI K D := (mem_conjI K).2 (by rwa [tauOE_tauOE])
    have h5 := NKLevel.stable_of_conjStable K hst _ (h h4)
    have h6 : tauO K (tauOE K d) = d := tauOE_tauOE K d
    rwa [h6] at h5

/-- `𝔪𝒪_K ∩ 𝒪_F = 𝔪`. -/
theorem mem_of_inclO_mem_map {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) {a : 𝓞 K.F}
    (h : inclO K a ∈ I.map (inclO K)) : a ∈ I := by
  have hI0 : (I : FIF K) ≠ 0 := by
    intro h0
    exact hI (FractionalIdeal.coeIdeal_eq_zero.1 h0)
  -- for `z ∈ I⁻¹` and `w ∈ I𝒪_K`, `w z ∈ 𝒪_K`
  have key : ∀ z ∈ (I : FIF K)⁻¹, ∀ w ∈ I.map (inclO K),
      ∃ k : 𝓞 K.K, ((k : 𝓞 K.K) : K.K) = ((w : 𝓞 K.K) : K.K) * incl K z := by
    intro z hz w hw
    unfold Ideal.map at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨m, hm, rfl⟩ := hw
      have h1 : ((m : 𝓞 K.F) : K.F) * z ∈ (I : FIF K) * (I : FIF K)⁻¹ :=
        FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨m, hm, rfl⟩) hz
      rw [mul_inv_cancel₀ hI0] at h1
      obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).1 h1
      refine ⟨inclO K t, ?_⟩
      rw [coe_inclO, coe_inclO, ← map_mul]
      congr 1
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨k', hk'⟩ := hy
      refine ⟨k + k', ?_⟩
      have e1 : ((k + k' : 𝓞 K.K) : K.K) = (k : K.K) + (k' : K.K) := rfl
      have e2 : ((x + y : 𝓞 K.K) : K.K) = (x : K.K) + (y : K.K) := rfl
      rw [e1, e2, hk, hk']; ring
    | smul r x _ hx =>
      obtain ⟨k, hk⟩ := hx
      refine ⟨r * k, ?_⟩
      have e1 : ((r * k : 𝓞 K.K) : K.K) = (r : K.K) * (k : K.K) := rfl
      have e2 : ((r • x : 𝓞 K.K) : K.K) = (r : K.K) * (x : K.K) := rfl
      rw [e1, e2, hk]; ring
  have hle : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ((a : 𝓞 K.F) : K.F) * (I : FIF K)⁻¹ ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro x hx z hz
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hx
    obtain ⟨k, hk⟩ := key z hz _ h
    have hint : IsIntegral ℤ (((a : 𝓞 K.F) : K.F) * z) := by
      rw [← isIntegral_coe_iff K.F]
      have h2 : ((((a : 𝓞 K.F) : K.F) * z : K.F) : ℂ) = ((k : K.K) : ℂ) := by
        rw [hk, coe_inclO, ← map_mul]; rfl
      rw [h2]
      exact (isIntegral_coe_iff K.K _).2 k.2
    rw [Algebra.smul_def, mul_assoc]
    set t₀ : 𝓞 K.F := ⟨_, hint⟩ with ht₀
    exact (FractionalIdeal.mem_one_iff _).2 ⟨r * t₀, map_mul (algebraMap (𝓞 K.F) K.F) r t₀⟩
  have h2 : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ ((a : 𝓞 K.F) : K.F) ≤ (I : FIF K) := by
    have := mul_le_mul_left hle (I : FIF K)
    rwa [mul_assoc, inv_mul_cancel₀ hI0, mul_one, one_mul] at this
  have h3 := FractionalIdeal.spanSingleton_le_iff_mem.1 h2
  obtain ⟨a', ha', haa⟩ := (FractionalIdeal.mem_coeIdeal _).1 h3
  have : a' = a := FaithfulSMul.algebraMap_injective (𝓞 K.F) K.F haa
  rwa [← this]

/-! ## 2. Valuations of ideals of `F` -/

theorem vcount_mul (v : PrimeF K) {I J : Ideal (𝓞 K.F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    vcount K v (I * J) = vcount K v I + vcount K v J := by
  unfold vcount
  rw [← Associates.mk_mul_mk]
  exact Associates.count_mul (Associates.mk_ne_zero.2 hI) (Associates.mk_ne_zero.2 hJ)
    v.associates_irreducible

theorem vcount_eq_zero_of_not_le (v : PrimeF K) {I : Ideal (𝓞 K.F)} (hI : I ≠ ⊥)
    (h : ¬ I ≤ v.asIdeal) : vcount K v I = 0 := by
  by_contra hne
  exact h (Ideal.dvd_iff_le.1 ((Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hne))

/-- `v(𝔪)` is even for `𝔪 ∈ S` at a prime that is neither split nor ramified. -/
theorem even_vcount_SNorm (hLS : LocalSymbols K) {v : PrimeF K} (hv : IsInertP K v)
    {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ∈ SNorm K) : Even (vcount K v 𝔪) := by
  obtain ⟨h𝔪0, B, hB⟩ := h𝔪
  obtain ⟨𝔓, h𝔓⟩ := NKLevel.exists_prime_over K v
  have hst : IsConjStablePrime K 𝔓 := by
    by_contra h; exact hv.1 ⟨𝔓, h𝔓, h⟩
  have hB0 : (B : FI K) ≠ 0 := by
    intro h0
    have hBb : B = ⊥ := FractionalIdeal.coeIdeal_eq_zero.1 h0
    rw [hBb, Ideal.bot_mul] at hB
    apply h𝔪0
    rw [eq_bot_iff]
    intro m hm
    have h1 : inclO K m ∈ (⊥ : Ideal (𝓞 K.K)) := by rw [hB]; exact Ideal.mem_map_of_mem _ hm
    rw [Ideal.mem_bot] at h1
    rw [Ideal.mem_bot]
    exact NKLevel.inclO_injective K (by rw [h1, map_zero])
  obtain ⟨c', hc', hcn⟩ := exists_notMem_prime_mul K 𝔓 hB0
  obtain ⟨c, hcB, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hc'
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hcn (by rw [map_zero]; exact FractionalIdeal.zero_mem _)
  set a : 𝓞 K.F := relNormO K c with ha
  have hincl : inclO K a = c * tauOE K c := inclO_relNormO K c
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : relNorm K (c : K.K) = 0 := by
      have := congrArg (fun x : 𝓞 K.F => (x : K.F)) h0
      simpa [ha] using this
    exact hc0 (RingOfIntegers.ext ((relNorm_eq_zero K).1 h1))
  have hτ : tauOE K c ∈ conjI K B := (mem_conjI K).2 (by rwa [tauOE_tauOE])
  have ha𝔪 : a ∈ 𝔪 := by
    refine mem_of_inclO_mem_map K h𝔪0 ?_
    rw [hincl, ← hB]
    exact Ideal.mul_mem_mul hcB hτ
  have heven : Even (vcount K v (Ideal.span {a})) := by
    refine (inert_norm_iff_even K hLS hv ha0).1 ?_
    exact isLocalNorm_of_normK K ⟨(c : K.K), by exact_mod_cast hc0, rfl⟩ v
  obtain ⟨E, hE⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ha𝔪)
  have hE0 : E ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hE
    exact ha0 hE
  have hEv : ¬ E ≤ v.asIdeal := by
    intro hle
    have h1 : a ∈ 𝔪 * v.asIdeal := by
      have : Ideal.span {a} ≤ 𝔪 * v.asIdeal := by rw [hE]; exact Ideal.mul_mono_right hle
      exact this (Ideal.mem_span_singleton_self a)
    have h2 : inclO K a ∈ (𝔪 * v.asIdeal).map (inclO K) := Ideal.mem_map_of_mem _ h1
    rw [Ideal.map_mul, ← hB] at h2
    have h3 : v.asIdeal.map (inclO K) ≤ 𝔓.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      have h𝔓' : 𝔓.asIdeal.comap (inclO K) = v.asIdeal := h𝔓
      rw [h𝔓']
    have h4 : inclO K a ∈ B * conjI K B * 𝔓.asIdeal := Ideal.mul_mono_right h3 h2
    apply norm_notMem K hst hB0 hc' hcn
    have h5 : ((inclO K a : 𝓞 K.K) : K.K) ∈
        ((B * conjI K B * 𝔓.asIdeal : Ideal (𝓞 K.K)) : FI K) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨_, h4, rfl⟩
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← tauFI_coeIdeal,
      mul_comm] at h5
    have h6 : ((inclO K a : 𝓞 K.K) : K.K) = (c : K.K) * tau K (c : K.K) := by
      rw [hincl]; rfl
    rwa [h6] at h5
  rw [hE, vcount_mul K v h𝔪0 hE0, vcount_eq_zero_of_not_le K v hE0 hEv, add_zero] at heven
  exact heven

/-- `v(𝔫₀)` is even at a prime that is neither split nor ramified: if `𝔟 = d 𝔫₀` is integral,
then `v(𝔟) ≡ v(d)` modulo `2`. -/
theorem vcount_parity_n0 (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) {v : PrimeF K} (hv : IsInertP K v)
    {d : 𝓞 K.F} (hd : d ≠ 0) {𝔟 : Ideal (𝓞 K.F)}
    (h𝔟 : (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞) :
    (-1 : ℂ) ^ vcount K v 𝔟 = (-1 : ℂ) ^ vcount K v (Ideal.span {d}) := by
  obtain ⟨𝔓, h𝔓⟩ := NKLevel.exists_prime_over K v
  have hst : IsConjStablePrime K 𝔓 := by
    by_contra h; exact hv.1 ⟨𝔓, h𝔓, h⟩
  obtain ⟨c, hc, hcn⟩ := exists_notMem_prime_mul K 𝔓 h𝔞
  have hc0 : c ≠ 0 := fun h => hcn (h ▸ FractionalIdeal.zero_mem _)
  set ν : K.F := relNorm K c with hν
  have hν0 : ν ≠ 0 := fun h => hc0 ((relNorm_eq_zero K).1 h)
  have hνn : ν ∈ n0 K 𝔞 := FibAd.relNorm_mem_n0 K 𝔞 hc
  obtain ⟨E, hE⟩ := exists_mIdeal K 𝔞 h𝔞 hνn
  have hn := n0_ne_zero K 𝔞 h𝔞
  have hE0 : E ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, zero_mul] at hE
    exact hν0 (FractionalIdeal.spanSingleton_eq_zero_iff.1 hE.symm)
  have hEv : ¬ E ≤ v.asIdeal := by
    intro hle
    have h1 := (mem_prime_mul_iff K 𝔞 h𝔞 hE v.asIdeal).2 hle
    have h𝔓' : 𝔓.asIdeal.comap (inclO K) = v.asIdeal := h𝔓
    have h2 := incl_mem_prime K 𝔞 (Q := 𝔓.asIdeal) (by rw [h𝔓']) h1
    rw [hν, incl_relNorm] at h2
    exact norm_notMem K hst h𝔞 hc hcn h2
  have h𝔟0 : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot] at h𝔟
    have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by exact_mod_cast hd
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hd') hn h𝔟.symm
  -- `𝔢 𝔟 = (d ν)`
  have hprod : ((E * 𝔟 : Ideal (𝓞 K.F)) : FIF K) =
      FractionalIdeal.spanSingleton _ (((d : 𝓞 K.F) : K.F) * ν) := by
    rw [FractionalIdeal.coeIdeal_mul, h𝔟, ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← hE]
    ring
  have hmem : ((d : 𝓞 K.F) : K.F) * ν ∈ ((E * 𝔟 : Ideal (𝓞 K.F)) : FIF K) := by
    rw [hprod]; exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨x, -, hx⟩ := (FractionalIdeal.mem_coeIdeal _).1 hmem
  have hx' : ((x : 𝓞 K.F) : K.F) = ((d : 𝓞 K.F) : K.F) * ν := hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by exact_mod_cast hd
    exact mul_ne_zero hd' hν0 (by rw [← hx']; simp)
  have hspan : Ideal.span {x} = E * 𝔟 := by
    apply FractionalIdeal.coeIdeal_injective (K := K.F)
    show ((Ideal.span {x} : Ideal (𝓞 K.F)) : FIF K) = ((E * 𝔟 : Ideal (𝓞 K.F)) : FIF K)
    rw [FractionalIdeal.coeIdeal_span_singleton, hprod]
    congr 1
  have hcount : vcount K v (Ideal.span {x}) = vcount K v 𝔟 := by
    rw [hspan, vcount_mul K v hE0 h𝔟0, vcount_eq_zero_of_not_le K v hE0 hEv, zero_add]
  have hN : IsLocalNorm K v (ν : v.adicCompletion K.F) :=
    isLocalNorm_of_normK K ⟨c, hc0, rfl⟩ v
  obtain ⟨b, hb⟩ := (((hLS v).2.1 hv.1 hv.2) _ (coe_ne_zero K v hν0)).1 hN
  have hb0 : Valued.v b ≠ 0 := by
    intro h0
    rw [h0] at hb
    have : Valued.v (ν : v.adicCompletion K.F) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (coe_ne_zero K v hν0)
    exact this (by rw [hb]; simp)
  have hval : Valued.v (((x : 𝓞 K.F) : K.F) : v.adicCompletion K.F) =
      Valued.v (((d : 𝓞 K.F) : K.F) : v.adicCompletion K.F) * Valued.v b ^ 2 := by
    rw [hx', coe_mul', map_mul, hb]
  rw [valued_coe_int K v hx0, valued_coe_int K v hd, hcount, ← WithZero.exp_log hb0,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at hval
  have hpar : ((vcount K v (Ideal.span {d}) : ℕ) : ℤ) =
      (vcount K v 𝔟 : ℤ) + 2 * WithZero.log (Valued.v b) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hval; omega
  have h1 : ((-1 : ℂ) ^ (vcount K v (Ideal.span {d}) : ℤ)) = (-1 : ℂ) ^ (vcount K v 𝔟 : ℤ) := by
    rw [hpar, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  exact_mod_cast h1.symm

/-! ## 3. Lemma `nc:lem:hasse`(c) -/

/-- `χ = 1` on `S`. -/
theorem chiF_SNorm (hLS : LocalSymbols K) {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ∈ SNorm K) :
    chiF K 𝔪 = 1 := by
  rw [chiF_eq]
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  split_ifs with hv
  · exact (even_vcount_SNorm K hLS hv h𝔪).neg_one_pow
  · rfl

/-- `χ(𝔫₀) = 1`: `χ(𝔟) = χ((d))` if `𝔟 = d 𝔫₀` is integral. -/
theorem chiF_n0 (hLS : LocalSymbols K) (h𝔞 : 𝔞 ≠ 0) {d : 𝓞 K.F} (hd : d ≠ 0)
    {𝔟 : Ideal (𝓞 K.F)}
    (h𝔟 : (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞) :
    chiF K 𝔟 = chiF K (Ideal.span {d}) := by
  rw [chiF_eq, chiF_eq]
  refine finprod_congr fun v => ?_
  split_ifs with hv
  · exact vcount_parity_n0 K 𝔞 hLS h𝔞 hv hd h𝔟
  · rfl

/-- **Lemma `nc:lem:hasse`(c).** -/
theorem hasseC (hLS : LocalSymbols K) (hP : SymbolProductFormula K) : LemHasseC K 𝔞 := by
  intro h0
  obtain ⟨c1, c2, c3⟩ := hasseC1 K hLS hP h0
  exact ⟨c1, c2, c3, fun 𝔪 h𝔪 => chiF_SNorm K hLS h𝔪,
    fun h𝔞 d 𝔟 hd h𝔟 => chiF_n0 K 𝔞 hLS h𝔞 hd h𝔟⟩

/-- **The remark after Lemma `nc:lem:hasse`**: if `r = 0` and `𝔪 ∈ S ∩ 𝒞`, then every generator
`ν` of `𝔪 𝔫₀` has `sgn_E(ν) = 1` (the number of Euclidean places at which `ν` is negative is
even). -/
theorem sgnE_eq_one_of_S (hLS : LocalSymbols K) (hP : SymbolProductFormula K) (h0 : Ram K = ∅)
    {ν : K.F} (hν0 : ν ≠ 0) (hν : ν ∈ withIdeal K 𝔞 (SNorm K)) : sgnE K ν = 1 := by
  have hT : {v : PrimeF K | ¬ IsLocalNorm K v (ν : v.adicCompletion K.F)} = ∅ := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    by_cases hs : IsSplitPrime K v
    · exact (hLS v).1 hs _ (coe_ne_zero K v hν0)
    · have hr : ¬ IsRamPrime K v := fun h => by
        have : v ∈ Ram K := h
        rw [h0] at this
        exact this
      exact inert_isLocalNorm K 𝔞 hLS hν hν0 v hs hr
  have h2 := (hP ν hν0).2
  rw [hT, Set.ncard_empty, zero_add] at h2
  unfold sgnE
  exact h2.neg_one_pow

end
end EQO
end PartIV
end ArithmeticRigidity
