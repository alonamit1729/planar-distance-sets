/-
# Part IV, Step 2 of Proposition `nc:prop:onecell`, truncated: `EQW.TwistTrunc`

Paper: `hexagon/part4.tex`, Step 2 of the proof of Proposition `nc:prop:onecell` (lines 1100 to
1112), with Lemma `nc:lem:char`, Lemma `nc:lem:dirichlet`(b), Lemma `nc:lem:weak`(ii) in general
form (last paragraph of its proof), Lemma `nc:lem:G0`(b), `nc:eq:group`.

## Result

`twistTrunc_of : EQLiterature K → LemChar K → LemDirichlet K → LemWeak K 𝔞 → TruncRiemann K 𝔞 →
PhiLocal K → EQW.TwistTrunc K 𝔞` (axioms `propext`, `Classical.choice`, `Quot.sound`).

The two extra premises are proved in `EQVRiemann.lean` (`truncRiemann_of_core`, from the
comparison `EQT.Core` of the parallel package `EQT*`) and `EQVLocal.lean` (`phiLocal`, no
hypothesis); `EQVMain.lean` combines everything:
`twistTrunc : EQLiterature K → LemChar K → LemDirichlet K → LemWeak K 𝔞 → EQW.TwistTrunc K 𝔞`.

## The proof

1. (`EQVBridge.lean`) `φ` is a local character `φ_V` on `V` (`PhiLocal`); `α = φ_V η_J` on
   `S = V ∪ Ram`; on the `ν ∈ 𝔫₀` with `𝔪_ν ∈ S_a`, `φ(g(ν)) η_J(ν) = C₁ α(ν)`, and by Lemma
   `nc:lem:char`(i) `α(ν) = C₂ ξ(𝔪_ν) α_∞(ν)`; so `Σ(φ η_J)` restricted to `|N(ν/λ)| ≥ ζ` is
   `C₁ C₂ ∑_{ν ∈ 𝔫₀ ∩ λ𝒟_ζ, 𝔪_ν ∈ S_a} ξ(𝔪_ν) α_∞(ν/λ)`.
2. (here, `Hυ`) The hypothesis of Lemma `nc:lem:weak`(ii): for `υ = ψ ω̃'`, `ξ υ` and `ξ υ χ` are
   Grössencharacters on `I^S` by Lemma `nc:lem:char`(ii), applied to `α = φ_V η_J` with
   `ω_∞ = α_∞⁻¹ ω'` and to `α η_Ram = φ_V η_{J'}` with `ω_∞ = α_∞⁻¹ ω' sgn_E` (Lemma
   `nc:lem:hasse`(b)); if one of them were of the form `N^{it}`, then `φ_V η_J` or `φ_V η_{J'}`
   would be unramified, i.e. `(φ, J)` or `(φ, J')` aligned (`aligned_of_unram`). So Lemma
   `nc:lem:dirichlet`(b) with `Σ₁ = Σ₂ = S` applies.
3. (`EQVSym`, `EQVIdeal`, `EQVAvg`, `EQVSqueeze`) Lemma `nc:lem:weak`(ii) for `f = h 1_{𝒟_ζ}`,
   `h` continuous and bounded on `F_ℝ^×`, in element form (`trunc_negl`): symmetrization over the
   units (`nc:eq:group`), step functions in `ζ = N𝔪/y`, (SW) on the compact group `𝕋_F`, and the
   sandwich `β₁ ≤ 1_{𝒟_ζ} ≤ β₂` with `TruncRiemann` for the error.

`N₀ = L` suffices (the level of `η_v` is not needed here).

## Hypotheses

(L) `EQLiterature K` (used: `symbols`, `product`, `charDense`); (P) `LemChar K`, `LemDirichlet K`
(parts (a), (b)), `LemWeak K 𝔞` (part (ii)). In `twistTrunc_of` also `TruncRiemann K 𝔞` and
`PhiLocal K`, both proved in the package.

## ISSUES

1. `EQW.TwistTrunc` is correct as defined; nothing had to be changed. It holds with `N₀ = L`.
2. Paper, Step 2: "the character `φ` of `G'` is a local character on `V`" is used without
   comment; it needs the Chinese remainder theorem for `𝔮' = ∏_{v ∈ V} 𝔭_v^{k_v}` and a choice of
   uniformizers (`EQVLocal.lean`). The identification `φ(g(ν)) = φ_V(ν)/φ_V(ν₀)` (the paper's
   `φ̄(c) φ(ν)`) needs that `ν/ν₀` is a unit at every `v ∈ V` (`exists_c`).
3. Paper, Step 2: Lemma `nc:lem:char`(ii) is applied to `ξ ψ ω̃' χ` although `χ` is a character of
   `I^{Ram}` only (as in `EQXDich.lean`, issue 1): harmless, since the hypothesis is needed only
   for `ν` prime to `S ⊇ Ram`.
4. Degenerate cases covered: `𝔞 = 0`; `M = 1` (then `V = ∅`, `𝔮' = (1)`, `ν₀` may be `0`).
-/
import ArithmeticRigidity.PartIV.EQVBridge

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

theorem isInfChar0_inv_mul {ω₁ ω₂ : mixedSpace K.F → ℂ} (h1 : IsInfChar0 K ω₁)
    (h2 : IsInfChar0 K ω₂) : IsInfChar0 K (fun x => (ω₁ x)⁻¹ * ω₂ x) := by
  refine ⟨⟨(h1.1.1.inv₀ fun x hx => infChar_ne_zero h1.1 hx).mul h2.1.1, fun x y hx hy => ?_,
    fun x hx => ?_⟩, fun c x hc hx => ?_⟩
  · simp only [h1.1.2.1 x y hx hy, h2.1.2.1 x y hx hy, mul_inv]; ring
  · rw [norm_mul, norm_inv, h1.1.2.2 x hx, h2.1.2.2 x hx]; simp
  · simp only [h1.2 c x hc hx, h2.2 c x hc hx]

/-- **An unramified `φ η_J` is aligned**: `J ⊆ Ram ∩ V` and `φ = η_J` on the units modulo `𝔮'`. -/
theorem aligned_of_unram (hLS : LocalSymbols K) {M N L : ℕ} (hM : 1 ≤ M) (hLN : L ≤ N)
    (ν₀ : n0 K 𝔞) (hNT : NonTail K 𝔞 M L (ν₀ : K.F)) {V : Finset (PrimeF K)}
    (hV : ∀ v : PrimeF K, v ∈ V ↔ DivM K M v) (φ : MulChar (RQ K 𝔞 M N (ν₀ : K.F)) ℂ)
    (φl : LocalChar K V)
    (hφl : ∀ (ν : K.Fˣ) (a : 𝓞 K.F), ((a : 𝓞 K.F) : K.F) = (ν : K.F) →
      IsUnit (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) a) →
        φl.eval K ν = φ (Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) a))
    {J S : Finset (PrimeF K)} (hVS : V ⊆ S) (hJS : J ⊆ S) (hJR : ∀ v ∈ J, IsRamPrime K v)
    (hU : (alphaJ hLS φl J S).Unramified K) : Aligned K 𝔞 M N ν₀ φ J := by
  have hJV : ∀ v ∈ J, v ∈ V := by
    intro v hv
    by_contra hvV
    have hr := hJR v hv
    obtain ⟨u, hu1, hun⟩ := ((hLS v).2.2 hr).1
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have := hU v (hJS hv) (Units.mk0 u hu0) hu1
    simp only [alphaJ, hvV, hv, hr, if_false, MonoidHom.mul_apply, one_mul, MonoidHom.one_apply,
      and_self, dite_true, EQX.etaHom_apply, Units.val_mk0, hun] at this
    have h2 := congrArg (fun z : ℂˣ => (z : ℂ)) this
    norm_num at h2
  refine ⟨fun v hv => ⟨hJR v hv, (hV v).1 (hJV v hv)⟩, fun u hu => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    have hJe : J = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      have hd := (hV v).1 (hJV v hv)
      obtain ⟨p, hp, hpv⟩ := exists_prime_of_divM K hM hd
      exact unit_notMem hLN hp hpv ν₀.2 (hNT v hd) hu (zero_mem _)
    rw [hJe]
    have h1 : Ideal.Quotient.mk (qIdeal K 𝔞 M N (ν₀ : K.F)) (0 : 𝓞 K.F) = 1 := by
      rw [map_zero] at hu ⊢
      exact isUnit_zero_iff.1 hu
    rw [h1, map_one]
    simp [etaJ]
  · have hu0' : ((u : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hu0
    have h1 := hφl (Units.mk0 _ hu0') u rfl hu
    have h2 := alphaJ_eval hLS φl hVS hJS hJR (Units.mk0 _ hu0')
    have h3 : (alphaJ hLS φl J S).eval K (Units.mk0 _ hu0') = 1 := by
      unfold LocalChar.eval
      refine Finset.prod_eq_one fun v hv => ?_
      by_cases hvV : v ∈ V
      · have hd := (hV v).1 hvV
        obtain ⟨p, hp, hpv⟩ := exists_prime_of_divM K hM hd
        have hnot := unit_notMem hLN hp hpv ν₀.2 (hNT v hd) hu
        have hval : Valued.v ((Units.map (FinitePlace.embedding v).toMonoidHom
            (Units.mk0 _ hu0') : (v.adicCompletion K.F)ˣ) : v.adicCompletion K.F) = 1 := by
          show Valued.v (FinitePlace.embedding v ((u : 𝓞 K.F) : K.F)) = 1
          rw [EQC.val_emb]
          show v.valuation K.F (algebraMap (𝓞 K.F) K.F u) = 1
          rw [v.valuation_of_algebraMap]
          exact le_antisymm (v.intValuation_le_one u)
            (not_lt.1 fun h => hnot ((v.intValuation_lt_one_iff_mem u).1 h))
        rw [hU v hv _ hval]; rfl
      · have hvJ : v ∉ J := fun h => hvV (hJV v h)
        simp [alphaJ, hvV, hvJ]
    rw [h3, h1, Units.val_mk0] at h2
    calc φ (Ideal.Quotient.mk _ u)
        = φ (Ideal.Quotient.mk _ u) * (etaJ K J (u : K.F) * etaJ K J (u : K.F)) := by
          rw [etaJ_mul_self, mul_one]
      _ = etaJ K J (u : K.F) := by rw [← mul_assoc, ← h2, one_mul]

/-- **Step 2 of the proof of Proposition `nc:prop:onecell`, truncated** (`EQW.TwistTrunc`), from
the cited theorems, Lemmas `nc:lem:char`, `nc:lem:dirichlet`, `nc:lem:weak` (on characters), and
the two (P) hypotheses `TruncRiemann` and `PhiLocal`. -/
theorem twistTrunc_of (hL : EQLiterature K) (hCh : LemChar K) (hD : LemDirichlet K)
    (hW : LemWeak K 𝔞) (hTR : TruncRiemann K 𝔞) (hP : PhiLocal K) : TwistTrunc K 𝔞 := by
  intro M L hM
  refine ⟨L, fun N hN ν₀ hNT 𝒟 h𝒟 φ J J' hJ hJJ hA hA' ζ hζ ε hε => ?_⟩
  have hpb := isCell_placeBounded K h𝒟
  have hpbT : PlaceBounded K (truncSet K 𝒟 ζ) := placeBounded_mono (fun t ht => ht.1) hpb
  have hfin : Finite (RQ K 𝔞 M N (ν₀ : K.F)) := finite_RQ K 𝔞 hM N ν₀.2
  by_cases h𝔞 : 𝔞 = 0
  · refine ⟨2, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hsa : 0 ≤ sa x := div_nonneg hx0.le (Real.sqrt_nonneg _)
    have h0 : baseSet K 𝔞 x (truncSet K 𝒟 ζ) = ∅ := by
      refine Set.eq_empty_of_subset_empty ?_
      have h1 : baseSet K 𝔞 x 𝒟 = ∅ := by
        subst h𝔞
        exact dilSet_zero_empty hx0 h𝒟
      rw [← h1]
      rintro ν ⟨h1, ν', h2, h3, h4⟩
      exact ⟨h1, ν', h2, h3.1, h4⟩
    have := norm_twist_le (𝔞 := 𝔞) M N (ν₀ : K.F) hx0 hpbT φ J
    rw [h0, Set.ncard_empty, Nat.cast_zero] at this
    exact this.trans (mul_nonneg hε.le hsa)
  have hLS := hL.symbols
  have hB : LemHasseB K := hasseB K hL.symbols hL.product
  -- the primes dividing `M`, the valuations of `ν₀`
  set V : Finset (PrimeF K) := (finite_divM K hM).toFinset with hVdef
  have hV : ∀ v : PrimeF K, v ∈ V ↔ DivM K M v := fun v => (finite_divM K hM).mem_toFinset
  set a : PrimeF K → ℕ := fun v => valAt K 𝔞 v (ν₀ : K.F) with hadef
  have ha : ∀ v : PrimeF K, DivM K M v →
      MemPow K 𝔞 v (a v) (ν₀ : K.F) ∧ ¬ MemPow K 𝔞 v (a v + 1) (ν₀ : K.F) :=
    fun v hv => valAt_spec ν₀.2 (hNT v hv)
  -- `φ` as a local character on `V`
  obtain ⟨φl, hφl⟩ := hP (qIdeal K 𝔞 M N (ν₀ : K.F)) (qIdeal_ne_bot K 𝔞 hM N ν₀.2) V
    (fun v => ⟨fun hv => (hV v).2 (by
      have h1 : ((M ^ N : ℕ) : 𝓞 K.F) ∈ v.asIdeal := hv (pow_mem_qIdeal K 𝔞 M N ν₀.2)
      rw [Nat.cast_pow] at h1
      exact v.isPrime.mem_of_pow_mem _ h1), fun hv => by
      have hd := (hV v).1 hv
      obtain ⟨p, hp, hpv⟩ := exists_prime_of_divM K hM hd
      exact qIdeal_le hN hp hpv ν₀.2 (hNT v hd)⟩) φ
  set S : Finset (PrimeF K) := V ∪ (J ∪ J') with hSdef
  have hVS : V ⊆ S := Finset.subset_union_left
  have hJS : J ⊆ S := fun v hv => Finset.mem_union_right _ (Finset.mem_union_left _ hv)
  have hJ'S : J' ⊆ S := fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ hv)
  have hmemR : ∀ v ∈ J ∪ J', IsRamPrime K v := fun v hv => by
    have : v ∈ ((J ∪ J' : Finset (PrimeF K)) : Set (PrimeF K)) := hv
    rw [hJJ] at this
    exact this
  have hJR : ∀ v ∈ J, IsRamPrime K v := fun v hv => hmemR v (Finset.mem_union_left _ hv)
  have hJ'R : ∀ v ∈ J', IsRamPrime K v := fun v hv => hmemR v (Finset.mem_union_right _ hv)
  have hRamS : Ram K ⊆ (S : Set (PrimeF K)) := by
    rw [← hJJ]
    exact Finset.coe_subset.2 Finset.subset_union_right
  -- Lemma `nc:lem:char`(i) for `α = φ η_J`
  obtain ⟨αinf, ξ, hαinf, hξ, hαξ⟩ := (hCh S (alphaJ hLS φl J S)).1
  have hne0 : ∀ (ν : K.Fˣ) (b : 𝓞 K.F), ((b : 𝓞 K.F) : K.F) = (ν : K.F) → b ≠ 0 := by
    rintro ν b hb rfl
    exact ν.ne_zero (by rw [← hb]; rfl)
  -- the hypothesis of Lemma `nc:lem:weak`(ii): Lemmas `nc:lem:char`(ii), `nc:lem:dirichlet`(b)
  have Hυ : ∀ υ : Ideal (𝓞 K.F) → ℂ, IsUnramGrossen K υ →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * υ 𝔪) := by
    rintro υ ⟨hυ, ω', hω', hυω⟩
    have hυ₁ : IsIdealChar K.F (fun 𝔪 => ξ 𝔪 * υ 𝔪) :=
      ⟨fun 𝔪 𝔫 h𝔪 h𝔫 => by
        show ξ (𝔪 * 𝔫) * υ (𝔪 * 𝔫) = ξ 𝔪 * υ 𝔪 * (ξ 𝔫 * υ 𝔫)
        rw [hξ.1 𝔪 𝔫 h𝔪 h𝔫, hυ.1 𝔪 𝔫 h𝔪 h𝔫]; ring,
       fun 𝔪 h𝔪 => by rw [norm_mul, hξ.2 𝔪 h𝔪, hυ.2 𝔪 h𝔪, mul_one]⟩
    have hωinf := isInfChar0_inv_mul hαinf hω'.1
    have key1 : ∀ (ν : K.Fˣ) (b : 𝓞 K.F), ((b : 𝓞 K.F) : K.F) = (ν : K.F) →
        ξ (Ideal.span {b}) * υ (Ideal.span {b}) = (alphaJ hLS φl J S).eval K ν *
          ((αinf (mixedEmbedding K.F (ν : K.F)))⁻¹ * ω' (mixedEmbedding K.F (ν : K.F))) := by
      intro ν b hb
      rw [hαξ ν b hb, hυω b (hne0 ν b hb), hb]
      have := infChar_ne_zero hαinf.1 (norm_emb_ne_zero ν.ne_zero)
      field_simp
    have h1 := (hCh S (alphaJ hLS φl J S)).2 (fun 𝔪 => ξ 𝔪 * υ 𝔪) _ hυ₁ hωinf
      (fun ν b hb _ => key1 ν b hb)
    have hχ : IsIdealChar K.F (fun 𝔪 => ξ 𝔪 * υ 𝔪 * chiF K 𝔪) :=
      ⟨fun 𝔪 𝔫 h𝔪 h𝔫 => by
        show ξ (𝔪 * 𝔫) * υ (𝔪 * 𝔫) * chiF K (𝔪 * 𝔫) =
          ξ 𝔪 * υ 𝔪 * chiF K 𝔪 * (ξ 𝔫 * υ 𝔫 * chiF K 𝔫)
        rw [hξ.1 𝔪 𝔫 h𝔪 h𝔫, hυ.1 𝔪 𝔫 h𝔪 h𝔫, EQX.chiF_mul h𝔪 h𝔫]; ring,
       fun 𝔪 h𝔪 => by rw [norm_mul, norm_mul, hξ.2 𝔪 h𝔪, hυ.2 𝔪 h𝔪, EQX.norm_chiF, mul_one, mul_one]⟩
    have h2 := (hCh S (alphaJ hLS φl J' S)).2 (fun 𝔪 => ξ 𝔪 * υ 𝔪 * chiF K 𝔪)
      (fun x => (αinf x)⁻¹ * ω' x * sgnEinf K x) hχ (EQX.isInfChar0_mul_sgn hωinf)
      (fun ν b hb hnot => by
        show ξ (Ideal.span {b}) * υ (Ideal.span {b}) * chiF K (Ideal.span {b}) = _
        rw [key1 ν b hb, hB (J ∪ J') hJJ b (hne0 ν b hb)
          (fun v hv => hnot v (Finset.mem_union_right _ hv)), hb, EQX.sgnE_eq_sgnEinf ν.ne_zero,
          alphaJ_eval hLS φl hVS hJS hJR, alphaJ_eval hLS φl hVS hJ'S hJ'R, etaJ_union K hJ]
        linear_combination (φl.eval K ν * etaJ K J' (ν : K.F) *
          ((αinf (mixedEmbedding K.F (ν : K.F)))⁻¹ * ω' (mixedEmbedding K.F (ν : K.F))) *
          sgnEinf K (mixedEmbedding K.F (ν : K.F))) * etaJ_mul_self K J (ν : K.F))
    exact hD.2.1 V S S a (fun 𝔪 => ξ 𝔪 * υ 𝔪) hVS hVS hRamS h1.1 h2.1
      (fun hNP => hA (aligned_of_unram hLS hM hN ν₀ hNT hV φ φl hφl hVS hJS hJR (h1.2 hNP).2.2))
      (fun hNP => hA' (aligned_of_unram hLS hM hN ν₀ hNT hV φ φl hφl hVS hJ'S hJ'R (h2.2 hNP).2.2))
  have Hξ := (hW h𝔞).2.1 V a ξ hξ Hυ
  -- `ξ` with the value `0` at the zero ideal, `α_∞` with the value `0` off `F_ℝ^×`
  set ξ' : Ideal (𝓞 K.F) → ℂ := fun 𝔪 => if 𝔪 = ⊥ then 0 else ξ 𝔪 with hξ'def
  have hξ'1 : ∀ 𝔪, ‖ξ' 𝔪‖ ≤ 1 := fun 𝔪 => by
    by_cases h : 𝔪 = ⊥
    · simp [hξ'def, h]
    · simp only [hξ'def, h, if_false]; exact (hξ.2 𝔪 h).le
  have Hξ' : ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ' 𝔪 * thetaChar K 𝔞 ω 𝔪) := by
    intro ω hω
    have e : (idealSum K (Sa K V a) fun 𝔪 => ξ' 𝔪 * thetaChar K 𝔞 ω 𝔪) =
        idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪 := by
      funext y
      unfold idealSum
      refine finsum_mem_congr rfl fun 𝔪 h𝔪 => ?_
      have : 𝔪 ≠ ⊥ := h𝔪.1.1.1
      simp only [hξ'def, this, if_false]
    rw [e]
    exact Hξ ω hω
  set h : mixedSpace K.F → ℂ := fun t => if mixedEmbedding.norm t ≠ 0 then αinf t else 0
    with hhdef
  have hc : ContinuousOn h (Om K) := by
    refine (hαinf.1.1.mono fun t ht => (norm_pos_of_mem_Om ht).ne').congr fun t ht => ?_
    simp only [hhdef, (norm_pos_of_mem_Om ht).ne', ne_eq, not_false_eq_true, if_true]
  have hb : ∀ t, ‖h t‖ ≤ 1 := fun t => by
    show ‖(if mixedEmbedding.norm t ≠ 0 then αinf t else 0 : ℂ)‖ ≤ 1
    by_cases ht : mixedEmbedding.norm t ≠ 0
    · rw [if_pos ht]; exact (hαinf.1.2.2 t ht).le
    · rw [if_neg ht, norm_zero]; exact zero_le_one
  obtain ⟨C1, hC1⟩ := phi_gOf hM hN h𝔞 ν₀ hNT φ φl hφl
  obtain ⟨C2, hC2⟩ := eval_eq_xi h𝔞 (alphaJ hLS φl J S) hαinf hξ hαξ
  have key := trunc_negl hL.charDense hD h𝔞 hTR V a ξ' hξ'1 Hξ' h𝒟 hζ hc hb
    (ε / (‖C1 * C2‖ + 1)) (div_pos hε (by positivity))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (key.and (eventually_gt_atTop (1 : ℝ)))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hkey, hx1⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hsa : 0 < sa x := div_pos hx0 (Real.sqrt_pos.2 (Real.log_pos hx1))
  have hDfin : (dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ).Finite :=
    dilSet_finite K 𝔞 _ hx0 _ hpbT
  have hterm : twist K 𝔞 M N ν₀ x (truncSet K 𝒟 ζ) φ J =
      C1 * C2 * ∑ᶠ ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ,
        ξ' (mId K 𝔞 ν) * h (pt K x ν) := by
    rw [twist_eq hM hN h𝔞 ν₀ hNT hV ha x _ φ J, mul_finsum_mem]
    refine finsum_mem_congr rfl fun ν hνD => ?_
    have hmem' : ν ∈ {ν | ν ∈ baseSet K 𝔞 x (truncSet K 𝒟 ζ) ∧ UnitRep K 𝔞 M N ν₀ ν} := by
      rw [dil_eq hM hN h𝔞 ν₀ hNT hV ha x _]; exact hνD
    obtain ⟨-, u, hu, hsub⟩ := hmem'
    obtain ⟨⟨𝔪, h𝔪Sa, h𝔪⟩, ν', rfl, hd, -⟩ := hνD
    have hζν : ζ ≤ mixedEmbedding.norm (pt K x (ν' : K.F)) := hd.2
    have hν0 : (ν' : K.F) ≠ 0 := by
      intro h0
      rw [h0, pt_eq, map_zero, smul_zero, map_zero] at hζν
      linarith
    have hnorm : mixedEmbedding.norm (pt K x (ν' : K.F)) ≠ 0 := by
      have : 0 < mixedEmbedding.norm (pt K x (ν' : K.F)) := lt_of_lt_of_le hζ hζν
      exact this.ne'
    have e1 : h (pt K x (ν' : K.F)) = αinf (mixedEmbedding K.F (ν' : K.F)) := by
      simp only [hhdef, hnorm, ne_eq, not_false_eq_true, if_true]
      rw [pt_eq]
      exact hαinf.2 _ _ (inv_pos.2 (EQ.lam_pos K hx0)) (norm_emb_ne_zero hν0)
    have e2 : ξ' (mId K 𝔞 (ν' : K.F)) = ξ (mId K 𝔞 (ν' : K.F)) := by
      have : mId K 𝔞 (ν' : K.F) ≠ ⊥ := by rw [mId_eq h𝔞 h𝔪]; exact h𝔪Sa.1.1
      simp only [hξ'def, this, if_false]
    have e3 := hC1 (Units.mk0 _ hν0) ν'.2 u hu hsub
    have e4 := alphaJ_eval hLS φl hVS hJS hJR (Units.mk0 _ hν0)
    have e5 := hC2 (Units.mk0 _ hν0) ν'.2
    rw [Units.val_mk0] at e4 e5
    rw [gOf_eq K 𝔞 hsub, e3, e1, e2]
    linear_combination C1 * e5 - C1 * e4
  rw [hterm, norm_mul]
  have h5 : 0 ≤ ‖C1 * C2‖ := norm_nonneg _
  calc ‖C1 * C2‖ * _ ≤ ‖C1 * C2‖ * (ε / (‖C1 * C2‖ + 1) * sa x) :=
        mul_le_mul_of_nonneg_left hkey h5
    _ = ε * sa x * (‖C1 * C2‖ / (‖C1 * C2‖ + 1)) := by ring
    _ ≤ ε * sa x * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos hε hsa).le
        rw [div_le_one (by positivity)]; linarith
    _ = ε * sa x := mul_one _

end
end EQV
end PartIV
end ArithmeticRigidity
