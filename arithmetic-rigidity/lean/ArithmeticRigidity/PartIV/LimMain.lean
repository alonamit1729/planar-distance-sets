/-
# Part IV, Proposition `nc:prop:limit` (the limit theorem): Steps 2 and 3

Paper: `hexagon/part4.tex`, Section `nc:sec:proof`, subsection "The limit theorem"
(lines 2819-2984).

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `Step1 K 𝔞 c` (a `Prop`): the output of Step 1 of the proof and of the verification of
  hypothesis (i) of Lemma `nc:lem:red` in Step 2, for one sequence with a limit object `F`:
  for every `ε > 0` and all `Q, 𝒦 ≥ 1` there are a level `M`, a continuous function `H'` of
  level `M` that vanishes outside `𝔅_3 × 𝔞̂` with `‖H' - F ⋆ F̃‖_∞ ≤ ε` (the paper's `H_k`,
  `nc:eq:Hk`), and probability measures `μ_i` on `𝔞 ∩ 𝔅(R^{(i)}/2)` (the paper's `μ_{i,k}`)
  with `1 - |μ̂_i|² ≤ ε` on the major arcs `𝔐_𝔞(Q, 𝒦; R^{(i)})` and
  `sup_{d ∈ 𝔞} |W_i⁻¹ (F_{i,k} * F̃_{i,k})(d) - H'(d/R^{(i)}, d)| → 0` (`nc:eq:transfer`,
  Lemma `cm:lem:transfer`).
* **`propLimit_of_step1`**: `Step1 K 𝔞 c → TheoremE → PropositionF → LemmaT → ReductionLemma →
  OrbitCount → FibrePropsB → FibrePropsC → BoxCount → PropLimit K 𝔞 c`. This is Step 0 (the
  part after the limit object: the total masses, `H = F ⋆ F̃`, `Ψ_H = 0` outside `𝔗_4`),
  Step 2 (the parameters, in the paper's order `F → c₀, η₀ → ε → (Q, 𝒦) → k → i`) and Step 3
  (most norms of the right type are distances), complete.
* `LimitStep'`, `limitStep'`, `limitStep_of_step1`: `LimitStep` of `SettingMain.lean` with
  `Step1` as an extra hypothesis.

`Step1` is proved in `LimSteps.lean` (`Lim.step1`), from `LimKernel.lean` (smoothing),
`LimRiemann.lean` (Riemann sums over `𝔞` in `G`), `LimTransfer.lean` (the transfer) and
`LimMuhat.lean` (the hypothesis on `μ̂`). The final results, with no hypothesis left, are in
`LimMuhat.lean`: `Lim.limitStep : LimitStep K 𝔞 c`, `Lim.propLimit`, and
`Lim.ncMainAt_of_sections''` (`ncMainAt_of_sections` without `hstep`).

## ISSUES

1. **`LimitStep` as stated** (`SettingMain.lean`) has all the hypotheses that Steps 2 and 3
   use; nothing is missing there. Three points where the Lean statements are weaker than the
   paper's and the proof needs a fact that is proved elsewhere in the project:
   (a) `PropositionF`(ii) and `ReductionLemma` are stated with `Set.ncard` and `finsum`, which
   say nothing for infinite sets; the sets are finite (`Sieve.finite_normsOfType_typeBox`).
   (b) `r_*(ν) ≥ 1` needs `FibreFinite` (`FibAlg.rStar_pos`).
   (c) `Ψ_H(t, δ) = 0` unless `t ∈ 𝔗_4` (Step 0, line 2859) needs that `σ_{t,δ}` is carried by
   the fibre; at the infinite places this is `FibM.sigmaInf_compl` (no hypothesis).
   `𝔞 ≠ 0` is not a hypothesis of `LimitStep`; it follows from `BoxCount` and the existence of
   the sequence (`ne_zero_of_boxSeq`).
2. **Paper, Step 3, line 2933** ("`Recall |S| ≤ (vol(𝔅_1) + o(1)) W`") and the choice of `ε`
   in Step 2 (line 2893): as in Part II, only `|S| ≤ |M(𝔞,R)| ≤ C(1 + W) ≤ 2CW` (the first part
   of `BoxCount`) is used here, with
   `ε = min(c₀ / (4C(L_3+1)), c₀ c'' / (2C))` in place of the paper's
   `min(1/2, c₀ / (4 vol(𝔅_1) L_3), c₀ c'' / (2 vol(𝔅_1)))`. No error in the paper.
3. **Paper, Step 3, third item, line 2941**: the loss `o(W) L_3(η₀) r_*(ν)` from
   `nc:eq:transfer`. Here `nc:eq:transfer` is used with accuracy `c₀ / (8 (L_3 + 1))`, which
   gives a loss `≤ (c₀/8) W r_*(ν)`, and Proposition F with accuracy `c₀/8`.
4. **Paper, Step 2** takes `c'' > 0` first and gets `(c₀, η₀)` with
   `(Leb × 𝗇)(V) ≥ 𝔪 - c''`. `𝔪` is finite, but this is not needed: here, for `a` below
   `(β_K / covol 𝔫₀) 𝔪`, one takes `c₀ = η₀ = 1/(n+2)` with
   `a < (β_K / covol 𝔫₀)(Leb × 𝗇)(V)` (continuity from below, no measurability of `Ψ_H`
   needed), then `a < a'' < (β_K / covol 𝔫₀)(Leb × 𝗇)(V)` and `c'' = (a'' - a)/2` for each of
   the two exceptional sets.
5. **Paper, Step 3, line 2957**: "`V_k^∘` is open in `F_ℝ^∘ × 𝔫̂_{0,M}`: the set
   `N(𝔞_v) ∖ {0}` is open and `Ψ_{H_k}` is continuous on `Ω_M`". In the Lean statement this is
   `FibrePropsC` (`Ω_M = U ∩ {t ∈ F_ℝ^•}` with `U` open, and `ContinuousOn`). `V` is defined
   here with `t ∈ F_ℝ^∘` (the paper excludes this null set of `V` in line 2960).
6. In `V_k^∘` the paper has `|t_ρ| < 5` for all `ρ`; it is used only for boundedness (Lemma T)
   and `t_R(ν) ∈ 𝔗_9`. Same here (`Aset`).
-/
import ArithmeticRigidity.PartIV.LimBasic

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Lim

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(P; proved, `Lim.step1` in `LimSteps.lean` with `Lim.muHatStep`) Step 1 of the proof of Proposition `nc:prop:limit`, with the verification of
hypothesis (i) of Lemma `nc:lem:red` from Step 2** (part4.tex, lines 2864-2918): for a
sequence with limit object `F`, every accuracy `ε > 0` and every pair `Q, 𝒦 ≥ 1` there are

* a level `M ≥ 1` and a continuous function `H'` on `G` of level `M` that vanishes outside
  `𝔅_3 × 𝔞̂`, with `‖H' - F ⋆ F̃‖_∞ ≤ ε` (the paper: `M = M_k`, `H' = H_k`, `nc:eq:Hk`, for a
  large `k`);
* probability measures `μ_i` on `𝔞` with support in `𝔅(R^{(i)}/2)` (the paper: `μ_{i,k}`), with
  `1 - |μ̂_i(θ)|² ≤ ε` for `θ ∈ 𝔐_𝔞(Q, 𝒦; R^{(i)})` (Step 2: `k ≥ Q` and
  `4πg 𝒦 η_k ≤ ε/2`), and with
  `sup_{d ∈ 𝔞} |W_i⁻¹ (F_{i,k} * F̃_{i,k})(d) - H'(d/R^{(i)}, d)| → 0` as `i → ∞`
  (`nc:eq:transfer`, Lemma `cm:lem:transfer`), where `F_{i,k} = 1_{S_i} * μ_i`. -/
def Step1 (c : ℝ) : Prop :=
  ∀ (R : ℕ → (K.K →+* ℂ) → ℝ) (S : ℕ → Finset 𝔞) (F : G K 𝔞 → ℝ), IsBoxSeq K 𝔞 c R S →
    Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) → SuppInBox K 𝔞 1 F → IsLimit K 𝔞 R S F →
    ∀ ε Q 𝒦 : ℝ, 0 < ε → 1 ≤ Q → 1 ≤ 𝒦 →
      ∃ (M : ℕ) (H' : G K 𝔞 → ℝ) (μ : ℕ → K.K →₀ ℝ), 1 ≤ M ∧ Continuous H' ∧
        LevelFn K 𝔞 M H' ∧ SuppInBox K 𝔞 3 H' ∧ (∀ x, |H' x - starConv K 𝔞 F x| ≤ ε) ∧
        (∀ i, (∀ u, 0 ≤ μ i u) ∧ ((μ i).sum fun _ m => m) = 1 ∧
          ∀ u ∈ (μ i).support, u ∈ modelSetK K 𝔞 fun σ => R i σ / 2) ∧
        (∀ i, ∀ θ ∈ majorArcs K 𝔞 Q 𝒦 (R i), 1 - ‖muHat K (μ i) θ‖ ^ 2 ≤ ε) ∧
        ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i in atTop, ∀ d : 𝔞,
          |(WR K 𝔞 (R i))⁻¹ *
              smoothConv K ((S i).image fun z : 𝔞 => (z : K.K)) (μ i) (d : K.K)
            - H' (emb K 𝔞 (R i) d)| ≤ ε'

variable {K 𝔞}

/-- `𝔞 ≠ 0` if there is a sequence of balanced radii with `x → ∞` and the lattice point count
holds (for `𝔞 = 0` the count is false: `Geo.boxCount`, ISSUES 1). -/
theorem ne_zero_of_boxSeq {c : ℝ} (hbox : BoxCount K 𝔞 c) {R : ℕ → (K.K →+* ℂ) → ℝ}
    {S : ℕ → Finset 𝔞} (hseq : IsBoxSeq K 𝔞 c R S) : 𝔞 ≠ 0 := by
  intro h0
  obtain ⟨x₀, hx₀⟩ := hbox.2 1 one_pos
  obtain ⟨i, hi⟩ := (hseq.2.1.eventually_ge_atTop x₀).exists
  have h := hx₀ (R i) (hseq.1 i).1 (hseq.1 i).2 hi
  have hW : WR K 𝔞 (R i) = 0 := by
    unfold WR covolA
    rw [h0]
    simp
  have hset : modelSetK K 𝔞 (R i) = {0} := by
    ext z
    simp only [modelSetK, Set.mem_ofPred_eq, Set.mem_singleton_iff, h0]
    constructor
    · rintro ⟨hz, -⟩
      simpa using hz
    · rintro rfl
      refine ⟨by simp, fun w => ?_⟩
      rw [map_zero, map_zero]
      exact ((hseq.1 i).1.1 _).le
  rw [hW, hset, Set.ncard_singleton] at h
  norm_num at h

set_option maxHeartbeats 1600000 in
/-- **Proposition `nc:prop:limit`** (the limit theorem), from Step 1 (`Step1`) and the
section-level results: Steps 0 (second half), 2 and 3 of the paper's proof. -/
theorem propLimit_of_step1 {c : ℝ} (h1 : Step1 K 𝔞 c) (hE : TheoremE K 𝔞)
    (hF : PropositionF K 𝔞) (hT : LemmaT K 𝔞 c) (hred : ReductionLemma K 𝔞)
    (horb : OrbitCount K 𝔞) (hB : FibrePropsB K 𝔞) (hC : FibrePropsC K 𝔞)
    (hbox : BoxCount K 𝔞 c) : PropLimit K 𝔞 c := by
  intro R S F hseq hFm hF01 hFs hlim
  have h𝔞 : 𝔞 ≠ 0 := ne_zero_of_boxSeq hbox hseq
  have hRad : ∀ i, IsRadii K.K (R i) := fun i => (hseq.1 i).1
  have hBal : ∀ i, IsBalanced K c (R i) := fun i => (hseq.1 i).2
  have hxpos : ∀ i, 0 < xR K (R i) := fun i => xR_pos K (hRad i)
  have hcov := covolA_pos K 𝔞 h𝔞
  have hWpos : ∀ i, 0 < WR K 𝔞 (R i) := fun i => div_pos (hxpos i) hcov
  -- Step 0: the total masses
  have hmass : Tendsto (fun i => ((S i).card : ℝ) / WR K 𝔞 (R i)) atTop
      (𝓝 (∫ x, F x ∂(mG K 𝔞))) := by
    have h := hlim (fun _ => 1) continuous_const
    simp only [lam, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    refine h.congr fun i => ?_
    rw [div_eq_inv_mul]
  refine ⟨hmass, fun a ha => ?_⟩
  rcases le_or_gt a 0 with ha0 | ha0
  · exact Eventually.of_forall fun i =>
      le_trans (mul_nonpos_of_nonpos_of_nonneg ha0 (EQ.sa_nonneg (hxpos i).le))
        (Nat.cast_nonneg _)
  set b : ℝ := betaK K / covolN K 𝔞 with hb
  set H : G K 𝔞 → ℝ := starConv K 𝔞 F with hH
  have hHs2 : SuppInBox K 𝔞 2 H := by
    have := FibN.suppInBox_starConv hFs
    rwa [mul_one] at this
  have hHs3 : SuppInBox K 𝔞 3 H := fun x hx =>
    hHs2 x fun h => hx (FibC.boxC_mono (by norm_num) h)
  have hHc : Continuous H := FibN.starConv_continuous hFm hF01 (FibN.mG_pos_lt_top hFs)
  -- Step 2: `c₀ = η₀`
  have h2 : ENNReal.ofReal a < ⨆ n : ℕ, ENNReal.ofReal b *
      typeMeasure K 𝔞 (Vset K 𝔞 H (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))) := by
    rw [← ENNReal.mul_iSup]
    exact lt_of_lt_of_le ha (mul_le_mul_right (typeMeasure_PsiPos_le K 𝔞 H) _)
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 h2
  set c₀ : ℝ := 1 / ((n : ℝ) + 2) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : c₀ < 1 := by
    rw [hc₀def, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨r, hr1, hr2⟩ := exists_between hn
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr2
  set a'' : ℝ := r.toReal with ha''def
  have ha'' : a < a'' := (ENNReal.ofReal_lt_iff_lt_toReal ha0.le hrtop).1 hr1
  have hr' : ENNReal.ofReal a'' = r := ENNReal.ofReal_toReal hrtop
  set c1 : ℝ := (a'' - a) / 2 with hc1def
  have hc1 : 0 < c1 := by rw [hc1def]; linarith
  -- the constants `L_3(η₀)`, `Λ_3(η₀)`, `C`, then `ε`, then `(Q, 𝒦)`
  obtain ⟨L, hL0, hL⟩ := horb c₀ hc₀ hc₀1
  obtain ⟨Λ₃, hΛ0, hΛ⟩ := hB c₀ hc₀ hc₀1
  obtain ⟨C, hCb⟩ := hbox.1
  set Cb : ℝ := max C 1 with hCbdef
  have hCb1 : 1 ≤ Cb := le_max_right _ _
  set ε : ℝ := min (c₀ / (4 * Cb * (L + 1))) (c₀ * c1 / (2 * Cb)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε * (4 * Cb * (L + 1)) ≤ c₀ := by
    have := min_le_left (c₀ / (4 * Cb * (L + 1))) (c₀ * c1 / (2 * Cb))
    rwa [le_div_iff₀ (by positivity)] at this
  have hε2 : ε * (2 * Cb) ≤ c₀ * c1 := by
    have := min_le_right (c₀ / (4 * Cb * (L + 1))) (c₀ * c1 / (2 * Cb))
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨Q, 𝒦, x₀, hQ, h𝒦, hEE⟩ := hE ε hε c₀ hc₀ hc₀1
  -- Step 1: the level and the smoothing
  set ε₁ : ℝ := min ε (c₀ / (Λ₃ + 1)) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
  obtain ⟨M, H', μ, hM, hH'c, hH'lev, hH's, hH'H, hμ, hμhat, htrans⟩ :=
    h1 R S F hseq hFm hF01 hFs hlim ε₁ Q 𝒦 hε₁ hQ h𝒦
  have hΛε : Λ₃ * ε₁ ≤ c₀ := by
    have h3 : ε₁ ≤ c₀ / (Λ₃ + 1) := min_le_right _ _
    have h4 : ε₁ * (Λ₃ + 1) ≤ c₀ := by rwa [le_div_iff₀ (by positivity)] at h3
    nlinarith
  have hH'cs : HasCompactSupport H' :=
    HasCompactSupport.intro ((FibM.isCompact_boxC 3).prod isCompact_univ)
      (fun x hx => hH's x fun h => hx ⟨h, trivial⟩)
  -- Proposition F for `H'`, and the set `V_k^∘`
  obtain ⟨E, hEsub, -, hEcount, hEF⟩ :=
    hF M H' (c₀ / 8) c₀ hM hH'c hH'lev hH's (by positivity) hc₀ hc₀1
  obtain ⟨⟨U, hUo, hU⟩, hCH⟩ := hC M hM
  obtain ⟨hdep, hcontOn⟩ := hCH H' hH'c hH'cs hH'lev
  obtain ⟨U', hU'o, hU'⟩ := (continuousOn_iff'.1 hcontOn) (Set.Ioi (2 * c₀)) isOpen_Ioi
  set Vk : Set (mixedSpace K.F × NHat K 𝔞) := (U ∩ U') ∩ {x | x.1 ∈ Aset K c₀} with hVkdef
  have hVk : ∀ x, x ∈ Vk ↔ x ∈ OmegaM K 𝔞 M ∧ 2 * c₀ < Psi K 𝔞 H' x ∧ x.1 ∈ Aset K c₀ := by
    intro x
    have h1' : x.1 ∈ Aset K c₀ → (x ∈ OmegaM K 𝔞 M ↔ x ∈ U) := by
      intro hA
      rw [hU]
      exact ⟨fun h => h.1, fun h => ⟨h, FRopen_subset_bullet hA.1⟩⟩
    have h2' : x ∈ OmegaM K 𝔞 M → (x ∈ U' ↔ 2 * c₀ < Psi K 𝔞 H' x) := by
      intro hx
      have h3 := Set.ext_iff.1 hU' x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, hx, and_true] at h3
      exact h3.symm
    constructor
    · rintro ⟨⟨hxU, hxU'⟩, hA⟩
      have hxO := (h1' hA).2 hxU
      exact ⟨hxO, (h2' hxO).1 hxU', hA⟩
    · rintro ⟨hxO, hps, hA⟩
      exact ⟨⟨(h1' hA).1 hxO, (h2' hxO).2 hps⟩, hA⟩
  have hlevel : LevelSet K 𝔞 M Vk := by
    intro t δ δ' h
    have hO : (t, δ) ∈ OmegaM K 𝔞 M ↔ (t, δ') ∈ OmegaM K 𝔞 M := by
      constructor
      · rintro ⟨h0, hp⟩
        exact ⟨h0, fun p hpM => by
          have h7 : δ p ∈ normSetP K 𝔞 p := hp p hpM
          rw [h p hpM] at h7; exact h7⟩
      · rintro ⟨h0, hp⟩
        exact ⟨h0, fun p hpM => by
          have h7 : δ' p ∈ normSetP K 𝔞 p := hp p hpM
          rw [← h p hpM] at h7; exact h7⟩
    rw [hVk, hVk, hO, hdep t δ δ' h]
  have hVsub : Vset K 𝔞 H c₀ c₀ ⊆ Vk := by
    rintro x ⟨hxd, hxo, hx3, hxη⟩
    have hxO : x ∈ OmegaM K 𝔞 M := ⟨hxd.1, fun p _ => hxd.2 p⟩
    have hb' := hΛ H' H ε₁ hH'c hHc hH's hHs3 hH'H x hxd.1
      (fun ρ hρ => by linarith [hxη ρ hρ])
    rw [abs_le] at hb'
    refine (hVk x).2 ⟨hxO, by linarith [hb'.1], hxo, fun ρ => ?_,
      fun ρ hρ => by linarith [hxη ρ hρ]⟩
    by_contra h4
    have h5 : (2 : ℝ) ^ 2 < normAtPlace ρ x.1 := by
      have := not_lt.1 h4
      norm_num
      linarith
    have h6 := Psi_eq_zero (by norm_num) hHs2 hxd.1 h5
    linarith
  have hmeasVk : ENNReal.ofReal a'' < ENNReal.ofReal b * typeMeasure K 𝔞 Vk := by
    rw [hr']
    exact lt_of_lt_of_le hr2 (mul_le_mul_right (measure_mono hVsub) _)
  have hVkopen : IsOpen Vk :=
    (hUo.inter hU'o).inter ((isOpen_Aset K c₀).preimage continuous_fst)
  obtain ⟨x₁, hx₁⟩ := hT M Vk hM hVkopen hlevel (fun x hx => hx.2.1)
    ⟨5, fun x hx ρ => (hx.2.2.1 ρ).le⟩ a'' hmeasVk
  obtain ⟨x₂, hx₂⟩ := hEcount c1 hc1
  -- Step 3: the index `i`
  have htr := htrans (c₀ / (8 * (L + 1))) (by positivity)
  have hxev := hseq.2.1
  filter_upwards [htr, hxev.eventually_ge_atTop x₀, hxev.eventually_ge_atTop x₁,
    hxev.eventually_ge_atTop x₂, hxev.eventually_ge_atTop (covolA K 𝔞)]
    with i htr hx0 hx1 hx2 hx3
  have hW := hWpos i
  have hW1 : 1 ≤ WR K 𝔞 (R i) := by
    unfold WR
    rw [le_div_iff₀ hcov]
    linarith
  set W : ℝ := WR K 𝔞 (R i) with hWdef
  set Sk : Finset K.K := (S i).image fun z : 𝔞 => (z : K.K) with hSkdef
  have hSk : (Sk : Set K.K) ⊆ modelSetK K 𝔞 (R i) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact ⟨z.2, hseq.2.2 i z hz⟩
  have hsa : 0 ≤ sa (xR K (R i)) := EQ.sa_nonneg (hxpos i).le
  have hcardSk : (Sk.card : ℝ) ≤ 2 * Cb * W := by
    have h3 : Sk.card = (S i).card := Finset.card_image_of_injective _ Subtype.val_injective
    have h4 := Geo.card_le_ncard_modelSetK K h𝔞 (hRad i) (S i) (hseq.2.2 i)
    have h5 := (hCb (R i) (hRad i) (hBal i)).2
    have h6 : ((S i).card : ℝ) ≤ (modelSetK K 𝔞 (R i)).ncard := by exact_mod_cast h4
    have h7 : C * (1 + W) ≤ Cb * (1 + W) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    rw [h3]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Cb) (by linarith : (0 : ℝ) ≤ W - 1)]
  obtain ⟨hμ0, hμ1, hμs⟩ := hμ i
  obtain ⟨e, he0, hesum, heT⟩ := hred (R i) Sk (μ i) c₀ ε Q 𝒦 L (hRad i) hSk hμ0 hμ1 hμs hc₀ hε
    hQ h𝒦 hL (fun θ hθ => (hμhat i θ hθ).trans (min_le_left _ _)) (hEE (R i) (hRad i) hx0)
  set N : Set K.F := normsOfType K 𝔞 (R i) (typeBoxAway K 9 c₀) with hNdef
  have hNfin : N.Finite := (Sieve.finite_normsOfType_typeBox (hRad i) 9).subset
    fun ν hν => ⟨hν.1, Sieve.typeBoxAway_subset 9 c₀ le_rfl hν.2⟩
  set A : Set K.F := normsIn K 𝔞 (R i) Vk with hAdef
  have hAN : A ⊆ N := by
    rintro ν ⟨hν, ν', hνν', hV⟩
    refine ⟨hν, ?_⟩
    have h3 : typeAt K (R i) (ν' : K.F) ∈ Aset K c₀ := ((hVk _).1 hV).2.2
    rw [← hνν']
    exact Aset_subset_typeBoxAway h3
  have hgood : ∀ ν ∈ A, ν ∉ E → e ν ≤ c₀ * W * rStar K 𝔞 ν →
      ν ∈ normsOf K (Sk : Set K.K) := by
    intro ν hνA hνE hνe
    have hνN := hAN hνA
    obtain ⟨hν, ν', hνν', hV⟩ := hνA
    obtain ⟨hxO, hps, hA'⟩ := (hVk _).1 hV
    have hrpos : (0 : ℝ) < rStar K 𝔞 ν := by exact_mod_cast FibAlg.rStar_pos K 𝔞 hν
    have hν0 : ν ≠ 0 := by
      obtain ⟨y, -, hy0, hy⟩ := hν
      rw [← hy]
      exact fun h => hy0 ((relNorm_eq_zero K).1 h)
    apply mem_normsOf_of_pairCount_pos K hν0
    have hTν := heT ν hνN
    have hPF := hEF (R i) ν' (hRad i) (hνν' ▸ hν) (hνν' ▸ hνE)
      (by rw [hνν']; exact hνN.2)
    rw [hνν'] at hPF
    have hLb := (hL (R i) (hRad i) ν hνN).2
    have hlow := fibre_sum_lower (hRad i) hSk hμs hH's hW htr ν
    set sg1 : ℝ := ∑ᶠ d ∈ {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν}, H' (emb K 𝔞 (R i) d) with hsg1
    set sg2 : ℝ := ∑ᶠ d ∈ fibre K 𝔞 ν, smoothConv K Sk (μ i) d with hsg2
    set Ψ : ℝ := Psi K 𝔞 H' (typeOf K 𝔞 (R i) ν') with hΨ
    set rr : ℝ := (rStar K 𝔞 ν : ℝ) with hrr
    set n3 : ℝ := ((fibreIn K 𝔞 (R i) 3 ν).ncard : ℝ) with hn3
    have hn30 : 0 ≤ n3 := Nat.cast_nonneg _
    have t1 : rr * (Ψ - c₀ / 8) ≤ sg1 := by
      rw [abs_le] at hPF
      have := hPF.1
      have h3 : Ψ - c₀ / 8 ≤ sg1 / rr := by linarith
      rw [le_div_iff₀ hrpos] at h3
      linarith
    have t2 : c₀ / (8 * (L + 1)) * n3 ≤ c₀ / 8 * rr := by
      have h3 : c₀ / (8 * (L + 1)) * L ≤ c₀ / 8 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc c₀ / (8 * (L + 1)) * n3 ≤ c₀ / (8 * (L + 1)) * (L * rr) :=
            mul_le_mul_of_nonneg_left hLb (by positivity)
        _ = c₀ / (8 * (L + 1)) * L * rr := by ring
        _ ≤ c₀ / 8 * rr := mul_le_mul_of_nonneg_right h3 hrpos.le
    have t3 : ε * Sk.card * L ≤ c₀ * (W / 2) := by
      calc ε * Sk.card * L ≤ ε * (2 * Cb * W) * (L + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcardSk hε.le) (by linarith) hL0
              (by positivity)
        _ = ε * (4 * Cb * (L + 1)) * (W / 2) := by ring
        _ ≤ c₀ * (W / 2) := mul_le_mul_of_nonneg_right hε1 (by positivity)
    have t3' : ε * Sk.card * L * rr ≤ c₀ * (W / 2) * rr :=
      mul_le_mul_of_nonneg_right t3 hrpos.le
    have t1' : W * (rr * (Ψ - c₀ / 8)) ≤ W * sg1 := mul_le_mul_of_nonneg_left t1 hW.le
    have t2' : W * (c₀ / (8 * (L + 1)) * n3) ≤ W * (c₀ / 8 * rr) :=
      mul_le_mul_of_nonneg_left t2 hW.le
    have hP : 0 < W * rr := mul_pos hW hrpos
    have t4 : W * rr * (2 * c₀) < W * rr * Ψ := mul_lt_mul_of_pos_left hps hP
    have hfin : (0 : ℝ) < pairCount K Sk ν := by
      have e1 : W * (c₀ / (8 * (L + 1))) * n3 = W * (c₀ / (8 * (L + 1)) * n3) := by ring
      rw [e1] at hlow
      have h5 := mul_pos hP hc₀
      linarith
    exact_mod_cast hfin
  have key := markov_count hNfin hAN (normsOf_finite K Sk) (rStar K 𝔞)
    (fun ν hν => FibAlg.rStar_pos K 𝔞 hν.1) e he0 hc₀ hW hgood
  have hA1 : a'' * sa (xR K (R i)) ≤ (A.ncard : ℝ) := hx₁ (R i) (hRad i) (hBal i) hx1
  have hEc : ((A ∩ E).ncard : ℝ) ≤ c1 * sa (xR K (R i)) := by
    refine le_trans ?_ (hx₂ (R i) (hRad i) hx2)
    have hfinE : {ν | ν ∈ E ∧ typeAt K (R i) ν ∈ typeBox K 9}.Finite :=
      (Sieve.finite_normsOfType_typeBox (𝔞 := 𝔞) (hRad i) 9).subset
        fun ν hν => ⟨hEsub hν.1, hν.2⟩
    have hsub : A ∩ E ⊆ {ν | ν ∈ E ∧ typeAt K (R i) ν ∈ typeBox K 9} := fun ν hν =>
      ⟨hν.2, Sieve.typeBoxAway_subset 9 c₀ le_rfl (hAN hν.1).2⟩
    exact_mod_cast Set.ncard_le_ncard hsub hfinE
  have hBadc : (∑ᶠ ν ∈ N, e ν / rStar K 𝔞 ν) / (c₀ * W) ≤ c1 * sa (xR K (R i)) := by
    rw [div_le_iff₀ (mul_pos hc₀ hW)]
    refine hesum.trans ?_
    calc ε * Sk.card * sa (xR K (R i)) ≤ ε * (2 * Cb * W) * sa (xR K (R i)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardSk hε.le) hsa
      _ = ε * (2 * Cb) * (W * sa (xR K (R i))) := by ring
      _ ≤ c₀ * c1 * (W * sa (xR K (R i))) :=
          mul_le_mul_of_nonneg_right hε2 (mul_nonneg hW.le hsa)
      _ = c1 * sa (xR K (R i)) * (c₀ * W) := by ring
  rw [D_toPlane]
  have hae : a * sa (xR K (R i)) = a'' * sa (xR K (R i)) - 2 * (c1 * sa (xR K (R i))) := by
    rw [hc1def]; ring
  linarith

variable (K 𝔞)

/-- **`LimitStep`, corrected**: Steps 1 to 3 of the proof of Proposition `nc:prop:limit`, with
Step 1 (Lemma `cm:lem:transfer`, `nc:eq:Hk`, `nc:eq:transfer` and the verification of
hypothesis (i) of Lemma `nc:lem:red`) as an explicit hypothesis. -/
def LimitStep' (c : ℝ) : Prop := Step1 K 𝔞 c → LimitStep K 𝔞 c

/-- `LimitStep'` holds: Steps 2 and 3 are proved. -/
theorem limitStep' (c : ℝ) : LimitStep' K 𝔞 c :=
  fun h1 hE hF hT hred horb hB hC hbox => propLimit_of_step1 h1 hE hF hT hred horb hB hC hbox

/-- `LimitStep` from Step 1. -/
theorem limitStep_of_step1 {c : ℝ} (h1 : Step1 K 𝔞 c) : LimitStep K 𝔞 c := limitStep' K 𝔞 c h1

end

end Lim
end PartIV
end ArithmeticRigidity
