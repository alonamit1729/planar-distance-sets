/-
# Part IV: the truncated form of Lemma `nc:lem:weak` (`EQW.WeakTrunc`), proved

Package `EQT*`. Paper: `hexagon/part4.tex`, Lemma `nc:lem:weak` (general form, last paragraph of
the proof), `nc:eq:group`, and Step 3 of the proof of Proposition `nc:prop:EQ`.

## Main result (axioms `propext`, `Classical.choice`, `Quot.sound`)

`weakTrunc : EQLiterature K → LemDirichlet K → LemWeak K 𝔞 → EQW.WeakTrunc K 𝔞`

i.e. field `weakTrunc` of `Asm4.PartIVPaperSteps4` from its three premises. No hypothesis is left
in this package. `EQW.WeakTrunc` holds as defined, with `c = 1` and
`I(ζ) = h Leb(𝒟_{≥ζ})/(ρ_F covol 𝔫₀)`.

## Files

* `EQTGroup.lean` (earlier round): `F_ℝ^× → 𝕋_F`, descent of `U`-invariant functions.
* `EQTJordan.lean`: squeeze lemma, continuous bumps and dips, thickenings with null frontier.
* `EQTRiemann.lean`: `pt`, `nuSum`, `sigR`, `Core`; lattice count on Jordan sets
  (`count_jordan`); `weakTrunc_of_core : Core K 𝔞 → WeakTrunc K 𝔞`.
* `EQTBridge.lean`: the unit sum `Usum`, its continuity and invariance; `nu_bridge`
  (`nc:eq:group`).
* `EQTApprox.lean`: density of the test functions `χ(ϑ) 1_{(c, d]}(ζ)` (`approx`).
* `EQTCore.lean`: the functional `Dfun`, its linearity, bound, and limit on test functions.
* `EQTFinal.lean` (this file): `core : … → Core K 𝔞` and `weakTrunc`.

## Hypotheses used

* (L) `EQLiterature K`: `charDense` (characters of `𝕋_F` separate; used in `approx`), and
  `symbols`, `product` (through `EQO.hasseC`: `sgn_E` is trivial on units when `r = 0`).
* (P) `LemDirichlet K`: parts (a), (c), only to bound the total masses.
* (P) `LemWeak K 𝔞`: parts (i), (iii), on characters `ω` of `𝕋_F`.

## ISSUES

* None in the definition of `EQW.WeakTrunc`.
* The second limit of `WeakTrunc` (all `ν ∈ 𝔫₀`) is a plain lattice point count
  (`EQL.idealLattice_count` on the Jordan set `𝒟_{≥ζ}`); it needs neither `LemWeak`(iii) nor
  characters. `LemWeak`(iii) is needed only inside the comparison `Core`.
* For `r = 0` the paper's passage from characters to continuous functions uses that `sgn_E` is a
  character of `𝕋_F` (trivial on `U`); this is Lemma `nc:lem:hasseC`, taken here from the
  literature fields `symbols`, `product`.
-/
import ArithmeticRigidity.PartIV.EQTCore

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding Metric Bornology
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQT

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

theorem sgnEinf_real (t : mixedSpace K.F) : (((sgnEinf K t).re : ℝ) : ℂ) = sgnEinf K t := by
  have h : sgnEinf K t = ((∏ ρ : {ρ : InfinitePlace K.F // IsReal ρ},
      if IsEuclidean K ρ.1 then (SignType.sign (t.1 ρ) : ℤ) else 1 : ℤ) : ℂ) := by
    rw [EQX.sgnEinf_eq]
    push_cast
    refine Finset.prod_congr rfl fun ρ _ => ?_
    split_ifs <;> simp
  rw [h, Complex.intCast_re, Complex.ofReal_intCast]

theorem sigR_cast (t : mixedSpace K.F) : ((sigR K t : ℝ) : ℂ) = sigC K t := by
  unfold sigR sigC
  split_ifs
  · rw [Complex.ofReal_add, sgnEinf_real, Complex.ofReal_one]
  · simp

/-- The `ν`-sum of a real function, as a complex number. -/
theorem nuSum_cast (𝒜 : Set (Ideal (𝓞 K.F))) {x : ℝ} (hx : 0 < x) {f : mixedSpace K.F → ℝ}
    {R : ℝ} (hR : ∀ t, f t ≠ 0 → ‖t‖ ≤ R) :
    ((nuSum K 𝔞 𝒜 x f : ℝ) : ℂ) = ∑ᶠ ν ∈ withIdeal K 𝔞 𝒜, ((f (pt K x ν) : ℝ) : ℂ) := by
  unfold nuSum
  have hT : PlaceBounded K (closedBall (0 : mixedSpace K.F) R) :=
    placeBounded_of_bounded isBounded_closedBall
  have hfin : (withIdeal K 𝔞 𝒜 ∩ Function.support fun ν => f (pt K x ν)).Finite := by
    refine (dilSet_finite K 𝔞 (withIdeal K 𝔞 𝒜) hx Set.univ hT).subset ?_
    rintro ν ⟨h1, h2⟩
    rw [dilSet_withIdeal]
    exact ⟨h1, mem_closedBall_zero_iff.2 (hR _ h2)⟩
  exact (Complex.ofRealHom.toAddMonoidHom).map_finsum_mem' hfin

/-- The sum over the ideals of `𝒜` is a sum over `N𝔪 ≤ b x/N𝔫₀` if `Ψ` vanishes for `|N| > b`. -/
theorem cut (h𝔞 : 𝔞 ≠ 0) {𝒜 : Set (Ideal (𝓞 K.F))} {x : ℝ} (hx : 0 < x)
    {Ψ : mixedSpace K.F → ℂ} {b : ℝ} (hΨ : ∀ t, Ψ t ≠ 0 → mixedEmbedding.norm t ≤ b) :
    ∑ᶠ 𝔪 ∈ 𝒜, thetaFn K 𝔞 Ψ x 𝔪 = idealSum K 𝒜 (thetaFn K 𝔞 Ψ x) (b / nN K 𝔞 * x) := by
  unfold idealSum
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext 𝔪
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    have h3 : thetaFn K 𝔞 Ψ x 𝔪 ≠ 0 := h2
    unfold thetaFn at h3
    by_cases hp : IsPr K 𝔞 𝔪
    · rw [if_pos hp] at h3
      have h4 := hΨ _ h3
      rw [norm_pt_gen hx hp] at h4
      have hn := nN_pos h𝔞
      rw [div_le_iff₀ hx] at h4
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      exact h4
    · rw [if_neg hp] at h3
      exact absurd rfl h3
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩

/-- **Lemma `nc:lem:weak`(i), (iii) for continuous functions of compact support in `F_ℝ^×`.** -/
theorem core (hL : EQLiterature K) (hD : LemDirichlet K) (hW : LemWeak K 𝔞) : Core K 𝔞 := by
  intro h𝔞 V a φ hφ ⟨R, a₀, ha₀, hsupp⟩
  have hn := nN_pos h𝔞
  -- a bound for `|N|` on the support
  obtain ⟨b₀, hb₀⟩ := (isCompact_closedBall (0 : mixedSpace K.F) R).exists_bound_of_continuousOn
    (mixedEmbedding.continuous_norm K.F).continuousOn
  set b : ℝ := max b₀ a₀ with hb
  have hbpos : 0 < b := lt_of_lt_of_le ha₀ (le_max_right _ _)
  set φc : mixedSpace K.F → ℂ := fun t => ((φ t : ℝ) : ℂ) with hφc
  have hφcc : Continuous φc := Complex.continuous_ofReal.comp hφ
  have hφne : ∀ t, φc t ≠ 0 → φ t ≠ 0 := fun t h h0 => h (by rw [hφc]; simp [h0])
  have hRc : ∀ t, φc t ≠ 0 → ‖t‖ ≤ R := fun t h => (hsupp t (hφne t h)).1
  have hNc : ∀ t, φc t ≠ 0 → a₀ ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ b := by
    intro t h
    obtain ⟨h1, h2⟩ := hsupp t (hφne t h)
    refine ⟨h2, le_trans ?_ (le_max_left _ _)⟩
    have := hb₀ t (mem_closedBall_zero_iff.2 h1)
    exact (le_abs_self _).trans this
  set Φ : mixedSpace K.F → ℂ := Usum K φc with hΦ
  have hΦc : ContinuousOn Φ (Om K) := usum_continuousOn hφcc hRc
  have hΦu : ∀ u t, t ∈ Om K → Φ (eu K u * t) = Φ t := fun u t _ => usum_unit φc u t
  have hΦs : ∀ t, Φ t ≠ 0 → a₀ ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ b :=
    fun t ht => usum_support hNc ht
  -- the expression of `Core` is `Dfun Φ`
  have hkey : ∀ x : ℝ, 0 < x →
      ((nuSum K 𝔞 (Sa K V a) x φ * (Real.sqrt (Real.log x) / x) -
        dProd K V a * bK K / residueF K *
          (nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ t * sigR K t) / x) : ℝ) : ℂ) =
        Dfun K 𝔞 V a b x Φ := by
    intro x hx
    have h1 : ((nuSum K 𝔞 (Sa K V a) x φ : ℝ) : ℂ) =
        idealSum K (Sa K V a) (thetaFn K 𝔞 Φ x) (b / nN K 𝔞 * x) := by
      rw [nuSum_cast (Sa K V a) hx (fun t h => (hsupp t h).1),
        nu_bridge h𝔞 Sa_ne_bot hx (f := φc) hRc, cut h𝔞 hx (fun t h => (hΦs t h).2)]
    have hR2 : ∀ t, φ t * sigR K t ≠ 0 → ‖t‖ ≤ R :=
      fun t h => (hsupp t (left_ne_zero_of_mul h)).1
    have hR2c : ∀ t, φc t * sigC K t ≠ 0 → ‖t‖ ≤ R := fun t h => hRc t (left_ne_zero_of_mul h)
    have hN2c : ∀ t, φc t * sigC K t ≠ 0 →
        a₀ ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ b :=
      fun t h => hNc t (left_ne_zero_of_mul h)
    have h2 : ((nuSum K 𝔞 {𝔪 | 𝔪 ≠ ⊥} x (fun t => φ t * sigR K t) : ℝ) : ℂ) =
        idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaFn K 𝔞 (fun t => Φ t * sigC K t) x) (b / nN K 𝔞 * x) := by
      rw [nuSum_cast {𝔪 | 𝔪 ≠ ⊥} hx hR2]
      have e : (fun ν : K.F => (((φ (pt K x ν) * sigR K (pt K x ν) : ℝ)) : ℂ)) =
          fun ν => (fun t => φc t * sigC K t) (pt K x ν) := by
        funext ν
        show _ = φc (pt K x ν) * sigC K (pt K x ν)
        rw [Complex.ofReal_mul, sigR_cast]
      have e' : (∑ᶠ ν ∈ withIdeal K 𝔞 {𝔪 | 𝔪 ≠ ⊥}, (((φ (pt K x ν) * sigR K (pt K x ν) : ℝ)) : ℂ))
          = ∑ᶠ ν ∈ withIdeal K 𝔞 {𝔪 | 𝔪 ≠ ⊥}, (fun t => φc t * sigC K t) (pt K x ν) :=
        finsum_mem_congr rfl fun ν _ => congrFun e ν
      rw [e', nu_bridge h𝔞 (fun _ h => h) hx (f := fun t => φc t * sigC K t) hR2c,
        cut h𝔞 hx (fun t h => (usum_support hN2c h).2)]
      refine idealSum_congr K (fun 𝔪 h𝔪 => ?_) _
      unfold thetaFn
      by_cases hp : IsPr K 𝔞 𝔪
      · rw [if_pos hp, if_pos hp]
        exact usum_mul_inv φc (sigC K)
          (fun u => sigC_unit hL u (pt_mem_Om hx (gen_ne_zero h𝔞 h𝔪 hp)))
      · rw [if_neg hp, if_neg hp]
    unfold Dfun wS
    rw [← h1, ← h2]
    push_cast
    ring
  -- `Dfun Φ → 0`
  have hmain : Tendsto (fun x => Dfun K 𝔞 V a b x Φ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM, hMev⟩ := mass_bound (𝔞 := 𝔞) hD h𝔞 V a hbpos
    have hη : 0 < ε / (2 * M) := by positivity
    obtain ⟨n, s, T, cf, hs0, hslt, hsn, hT, happ⟩ := approx hL.charDense hΦc hΦu ha₀
      (fun t _ h => hΦs t h) hη
    have hsb : s n = b := by rw [hsn]; exact max_eq_left (le_max_right _ _)
    have hmono : StrictMono s := strictMono_nat_of_lt_succ hslt
    set A : mixedSpace K.F → ℂ := fun t => ∑ k ∈ Finset.range n, ∑ χ ∈ T k,
      cf k χ * el K (s k) (s (k + 1)) (fun t => ((χ (proj K t) : Circle) : ℂ)) t with hA
    have hsplit : Φ = fun t => A t + (Φ t - A t) := funext fun t => by ring
    have hA0 : Tendsto (fun x => Dfun K 𝔞 V a b x A) atTop (𝓝 0) := by
      have h1 : ∀ x, Dfun K 𝔞 V a b x A = ∑ k ∈ Finset.range n, ∑ χ ∈ T k,
          cf k χ * Dfun K 𝔞 V a b x
            (el K (s k) (s (k + 1)) (fun t => ((χ (proj K t) : Circle) : ℂ))) := by
        intro x
        rw [hA, Dfun_sum']
        exact Finset.sum_congr rfl fun k _ => Dfun_sum V a b x (T k) (cf k) _
      have h2 : Tendsto (fun x => ∑ k ∈ Finset.range n, ∑ χ ∈ T k,
          cf k χ * Dfun K 𝔞 V a b x
            (el K (s k) (s (k + 1)) (fun t => ((χ (proj K t) : Circle) : ℂ)))) atTop
          (𝓝 (∑ k ∈ Finset.range n, ∑ χ ∈ T k, cf k χ * 0)) := by
        refine tendsto_finsetSum _ fun k hk => tendsto_finsetSum _ fun χ hχ => ?_
        refine Tendsto.const_mul _ ?_
        have hk' : k + 1 ≤ n := Finset.mem_range.1 hk
        exact Dfun_el hL hW h𝔞 V a (hs0 k) (hslt k).le
          (hsb ▸ hmono.monotone hk') (isTorusChar_of_char χ (hT k χ hχ))
      simp only [mul_zero, Finset.sum_const_zero] at h2
      exact h2.congr fun x => (h1 x).symm
    rw [Metric.tendsto_nhds] at hA0
    filter_upwards [hA0 (ε / 2) (half_pos hε), hMev, eventually_gt_atTop (1 : ℝ)] with x hxA hxM hx1
    rw [dist_zero_right] at hxA ⊢
    have hB := Dfun_bound (𝔞 := 𝔞) h𝔞 V a b hx1 (Ψ := fun t => Φ t - A t) hη.le happ
    have hB' : ‖Dfun K 𝔞 V a b x (fun t => Φ t - A t)‖ ≤ ε / 2 := by
      refine hB.trans ?_
      calc ε / (2 * M) * mass (𝔞 := 𝔞) V a b x ≤ ε / (2 * M) * M :=
            mul_le_mul_of_nonneg_left hxM hη.le
        _ = ε / 2 := by field_simp
    have hsum : Dfun K 𝔞 V a b x Φ =
        Dfun K 𝔞 V a b x A + Dfun K 𝔞 V a b x (fun t => Φ t - A t) := by
      conv_lhs => rw [hsplit]
      exact Dfun_add V a b x A _
    rw [hsum]
    calc ‖Dfun K 𝔞 V a b x A + Dfun K 𝔞 V a b x (fun t => Φ t - A t)‖
        ≤ ‖Dfun K 𝔞 V a b x A‖ + ‖Dfun K 𝔞 V a b x (fun t => Φ t - A t)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hxA hB'
      _ = ε := by ring
  have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp hmain
  rw [Complex.zero_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Function.comp_apply, ← hkey x hx, Complex.ofReal_re]

/-- **The truncated form of Lemma `nc:lem:weak`** (field `weakTrunc` of
`Asm4.PartIVPaperSteps4`). -/
theorem weakTrunc (hL : EQLiterature K) (hD : LemDirichlet K) (hW : LemWeak K 𝔞) :
    EQW.WeakTrunc K 𝔞 :=
  weakTrunc_of_core (core hL hD hW)

end
end EQT
end PartIV
end ArithmeticRigidity
