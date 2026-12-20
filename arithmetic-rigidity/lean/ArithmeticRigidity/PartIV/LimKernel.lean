/-
# Part IV, Proposition `nc:prop:limit`, Step 1: smoothing (general `K : CField`)

Paper: `hexagon/part4.tex`, lines 2864-2885 (Step 1: `F_k`, `H_k`, `nc:eq:Hk`), which refer to
Section `cm:sub:compact`, Step 1, of Part III. Port of `PartII/MainProofAux.lean`, with one
change (ISSUES 1).

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `mem_boxC_iff`, `suppInBox_iff`: `𝔅_c` is the closed ball of radius `c` of `K_ℝ`.
* `MA_mem_nhds`, `MA_isOpen`: `M𝔞̂` is an open subgroup of `𝔞̂`.
* `tendsto_translate`: continuity of translation in `L¹(G)`.
* `star_sub_le`: `‖F ⋆ F̃ - F' ⋆ F̃'‖_∞ ≤ 2 ‖F - F'‖₁` for `0 ≤ F, F' ≤ 1` (`cm:eq:starcont` in
  `L¹` form).
* `IsKernel ψ η M`: `ψ ≥ 0` continuous on `G`, of level `M`, `∫ ψ dm = 1`, `ψ(0) > 0`, zero
  outside `𝔅_η × M𝔞̂`. `exists_kernel`: there is one for all `η > 0`, `M ≥ 1`.
* `conv ψ F = ψ * F` (the smoothed function, the paper's `F_k`): `conv_nonneg`, `conv_le_one`,
  `conv_supp`, `conv_level`, `conv_modulus` (uniform continuity), `conv_continuous`,
  `conv_L1` (`‖ψ * F - F‖₁ ≤ sup_{u ∈ supp ψ} ‖F(· - u) - F‖₁`).
* `starConv_conv_level`, `starConv_conv_supp`: `H' = (ψ * F) ⋆ (ψ * F)~` (the paper's `H_k`) has
  level `M` and vanishes outside `𝔅_3 × 𝔞̂`.
* **`exists_smoothing`** (`nc:eq:Hk`): for `ε > 0`, `η₀ > 0` and `Q`, there are `M ≥ 1`
  divisible by all `n ≤ Q`, `η ≤ η₀` and a kernel `ψ` for `(η, M)` with
  `‖(ψ * F) ⋆ (ψ * F)~ - F ⋆ F̃‖_∞ ≤ ε`.

## ISSUES

1. **The smoothing kernel.** The paper takes `F_k = λ(· - B_k)/m(B_k)`, the convolution of
   `λ = F dm` with the normalised indicator of `B_k = [-η_k/2, η_k/2]^{2g} × M_k𝔞̂`, and
   `μ_{i,k}` uniform on `B_{i,k}`. Here the indicator is replaced by a *continuous* kernel
   `ψ` (a tent function of `‖w‖` times the indicator of `M𝔞̂`, normalised), and `μ_i` is
   proportional to `ψ(u/R^{(i)}, u)` on `𝔞` (`LimTransfer.lean`). Everything the paper uses of
   `B_k` holds for the support of `ψ` (it lies in `𝔅_η × M𝔞̂`, a neighbourhood base at `0`),
   and Lemma `cm:lem:transfer` becomes simpler: the weak convergence `λ_i → λ` can be applied
   to the translates of `ψ` directly, with no approximation of an indicator from above and
   below and no count of `B_{i,k}`. The statement of Proposition `nc:prop:limit` is not
   affected (`F_k`, `H_k`, `μ_{i,k}` are internal to its proof). The paper's remark
   (line 2882) that Step 1 "uses nothing about the field" applies.
2. As in Part II (`MainProof.lean`, ISSUES 9), `nc:eq:Hk` is proved through `L¹`
   (`star_sub_le`), not through the Lipschitz bound for `F_k`.
-/
import ArithmeticRigidity.PartIV.LimBasic
import ArithmeticRigidity.PartII.MainProofAux

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Lim

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## Boxes and norms -/

theorem mem_boxC_iff {c : ℝ} {x : mixedSpace K.K} : x ∈ boxC K c ↔ ‖x‖ ≤ c :=
  (Geo.norm_le_iff_normAtPlace K).symm

theorem suppInBox_iff {c : ℝ} {F : G K 𝔞 → ℝ} :
    SuppInBox K 𝔞 c F ↔ ∀ x : G K 𝔞, c < ‖x.1‖ → F x = 0 := by
  constructor
  · intro h x hx
    exact h x fun hb => absurd (mem_boxC_iff.1 hb) (not_le.2 hx)
  · intro h x hx
    exact h x (not_le.1 fun hb => hx (mem_boxC_iff.2 hb))

theorem measurableSet_strip (ρ : ℝ) :
    MeasurableSet (boxC K ρ ×ˢ (Set.univ : Set (AHat K 𝔞))) :=
  (FibM.isClosed_boxC ρ).measurableSet.prod MeasurableSet.univ

theorem mG_strip_lt_top (ρ : ℝ) : mG K 𝔞 (boxC K ρ ×ˢ (Set.univ : Set (AHat K 𝔞))) < ⊤ := by
  unfold mG
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact FibN.volume_boxC_lt_top ρ

/-- A measurable function with values in `[0,1]` that vanishes outside `𝔅_ρ × 𝔞̂` is
integrable. -/
theorem integrable_of_supp {F : G K 𝔞 → ℝ} (hmeas : Measurable F) (h01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    {ρ : ℝ} (hsupp : SuppInBox K 𝔞 ρ F) : Integrable F (mG K 𝔞) :=
  FibN.integrable_of_01 hmeas h01 (FibN.mG_pos_lt_top hsupp)

/-! ## `M𝔞̂` is an open subgroup -/

variable (K 𝔞) in
theorem MA_mem_nhds {M : ℕ} (hM : 1 ≤ M) : Geo.MA K 𝔞 M ∈ 𝓝 (0 : AHat K 𝔞) := by
  have hfin : {p : Nat.Primes | (p : ℕ) ∣ M}.Finite := by
    have h1 : {d : ℕ | d ∣ M}.Finite :=
      (Set.finite_Iic M).subset fun d hd => Nat.le_of_dvd (by omega) hd
    exact h1.preimage Subtype.val_injective.injOn
  have hne : ∀ p : Nat.Primes, ((M : ℕ) : ℤ_[(p : ℕ)]) ≠ 0 := fun p => by
    exact_mod_cast (show M ≠ 0 by omega)
  have hU : ({p : Nat.Primes | (p : ℕ) ∣ M}.pi fun p : Nat.Primes =>
      Metric.closedBall (0 : AHatP K 𝔞 (p : ℕ)) ‖((M : ℕ) : ℤ_[(p : ℕ)])‖)
        ∈ 𝓝 (0 : AHat K 𝔞) :=
    set_pi_mem_nhds hfin fun p _ => Metric.closedBall_mem_nhds _ (norm_pos_iff.mpr (hne p))
  refine Filter.mem_of_superset hU fun x hx => ?_
  have hdvd : ∀ (p : Nat.Primes) (i : IdxA K 𝔞), ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ x p i := by
    intro p i
    by_cases hp : (p : ℕ) ∣ M
    · have h1 := hx p hp
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact PartII.MainProof.padic_dvd_of_norm_le (hne p) ((norm_le_pi_norm (x p) i).trans h1)
    · have h1 : ‖((M : ℕ) : ℤ_[(p : ℕ)])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
        ((Nat.Prime.coprime_iff_not_dvd p.2).mpr hp)
      exact PartII.MainProof.padic_dvd_of_norm_le (hne p) (h1 ▸ PadicInt.norm_le_one _)
  choose c hc using hdvd
  refine ⟨fun p i => c p i, ?_⟩
  funext p i
  show M • c p i = x p i
  rw [nsmul_eq_mul, hc p i]

theorem MA_add {M : ℕ} {x y : AHat K 𝔞} (hx : x ∈ Geo.MA K 𝔞 M) (hy : y ∈ Geo.MA K 𝔞 M) :
    x + y ∈ Geo.MA K 𝔞 M := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp [smul_add]⟩

theorem MA_neg {M : ℕ} {x : AHat K 𝔞} (hx : x ∈ Geo.MA K 𝔞 M) : -x ∈ Geo.MA K 𝔞 M := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by simp [smul_neg]⟩

theorem MA_zero (M : ℕ) : (0 : AHat K 𝔞) ∈ Geo.MA K 𝔞 M := ⟨0, by simp⟩

theorem MA_add_iff {M : ℕ} {x y : AHat K 𝔞} (hy : y ∈ Geo.MA K 𝔞 M) :
    x + y ∈ Geo.MA K 𝔞 M ↔ x ∈ Geo.MA K 𝔞 M := by
  constructor
  · intro h
    have := MA_add h (MA_neg hy)
    rwa [add_neg_cancel_right] at this
  · intro h; exact MA_add h hy

theorem MA_nsmul (M : ℕ) (y : AHat K 𝔞) : M • y ∈ Geo.MA K 𝔞 M := ⟨y, rfl⟩

theorem MA_mono {M M' : ℕ} (h : M ∣ M') : Geo.MA K 𝔞 M' ⊆ Geo.MA K 𝔞 M := by
  rintro x ⟨y, rfl⟩
  obtain ⟨c, rfl⟩ := h
  exact ⟨c • y, by simp [mul_smul]⟩

variable (K 𝔞) in
theorem MA_isOpen {M : ℕ} (hM : 1 ≤ M) : IsOpen (Geo.MA K 𝔞 M) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : Tendsto (fun y : AHat K 𝔞 => y - x) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : AHat K 𝔞 => y - x := by fun_prop
    simpa using this.tendsto x
  refine Filter.mem_of_superset (h1 (MA_mem_nhds K 𝔞 hM)) fun y hy => ?_
  have := MA_add (show y - x ∈ Geo.MA K 𝔞 M from hy) hx
  rwa [sub_add_cancel] at this

/-! ## Continuity of translation in `L¹(G)` -/

/-- Continuity of translation in `L¹(G)`. -/
theorem tendsto_translate {F : G K 𝔞 → ℝ} (hF : Integrable F (mG K 𝔞)) :
    Tendsto (fun u : G K 𝔞 => ∫ x, |F (u + x) - F x| ∂(mG K 𝔞)) (𝓝 0) (𝓝 0) := by
  let iV : VAdd (DomAddAct (G K 𝔞)) (Lp ℝ 1 (mG K 𝔞)) :=
    @DomAddAct.instVAddSubtypeAEEqFunMemAddAddSubgroupLp (G K 𝔞) (G K 𝔞) ℝ _ _ (mG K 𝔞) 1 _ _ _
  have iC : ContinuousVAdd (DomAddAct (G K 𝔞)) (Lp ℝ 1 (mG K 𝔞)) :=
    @MeasureTheory.Lp.instContinuousVAddDomAddAct (G K 𝔞) (G K 𝔞) ℝ _ _ _ _ _ _ _ _ _ _
      (mG K 𝔞) _ _ _ 1 _ ⟨ENNReal.one_ne_top⟩
  have hF1 : MemLp F 1 (mG K 𝔞) := memLp_one_iff_integrable.2 hF
  set f : Lp ℝ 1 (mG K 𝔞) := hF1.toLp F with hf
  have hc : Continuous fun u : G K 𝔞 => (DomAddAct.mk u +ᵥ f) - f :=
    (DomAddAct.continuous_mk.vadd continuous_const).sub continuous_const
  have key : ∀ u : G K 𝔞,
      ‖(DomAddAct.mk u +ᵥ f) - f‖ = ∫ x, |F (u + x) - F x| ∂(mG K 𝔞) := by
    intro u
    have h1 : DomAddAct.mk u +ᵥ f = (hF1.comp_measurePreserving
        (measurePreserving_vadd u (mG K 𝔞))).toLp (fun x => F (u +ᵥ x)) := rfl
    rw [h1, hf, ← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm]
    · exact (integral_norm_eq_lintegral_eNorm (f := fun x => F (u + x) - F x)
        ((hF.comp_add_left u).sub hF).aestronglyMeasurable).symm
    · exact ((hF.comp_add_left u).sub hF).aestronglyMeasurable
  have h0 := (hc.tendsto 0).norm
  simp only [key] at h0
  simpa using h0

/-! ## `F ⋆ F̃` in `L¹` -/

theorem prod_int {F F' : G K 𝔞 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F (mG K 𝔞)) (hF'm : Measurable F') (hF' : ∀ x, |F' x| ≤ 1) (d : G K 𝔞) :
    Integrable (fun u => F u * F' (u - d)) (mG K 𝔞) := by
  refine hFi.mono' (hFm.mul (hF'm.comp (measurable_sub_const d))).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 u)]
  exact mul_le_of_le_one_right (hF0 u) (hF' _)

/-- `cm:eq:starcont`, in `L¹` form: `‖F ⋆ F̃ - F' ⋆ F̃'‖_∞ ≤ 2 ‖F - F'‖₁` for `0 ≤ F, F' ≤ 1`. -/
theorem star_sub_le {F F' : G K 𝔞 → ℝ} (hFm : Measurable F) (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hFi : Integrable F (mG K 𝔞)) (hF'm : Measurable F') (hF'01 : ∀ x, 0 ≤ F' x ∧ F' x ≤ 1)
    (hF'i : Integrable F' (mG K 𝔞)) (d : G K 𝔞) :
    |starConv K 𝔞 F d - starConv K 𝔞 F' d| ≤ 2 * ∫ x, |F x - F' x| ∂(mG K 𝔞) := by
  have hFa : ∀ x, |F x| ≤ 1 := fun x => by rw [abs_of_nonneg (hF01 x).1]; exact (hF01 x).2
  have hF'a : ∀ x, |F' x| ≤ 1 := fun x => by rw [abs_of_nonneg (hF'01 x).1]; exact (hF'01 x).2
  unfold starConv
  rw [← integral_sub (prod_int hFm (fun x => (hF01 x).1) hFi hFm hFa d)
    (prod_int hF'm (fun x => (hF'01 x).1) hF'i hF'm hF'a d)]
  have hint : Integrable (fun x => |F x - F' x|) (mG K 𝔞) := (hFi.sub hF'i).abs
  have hb : Integrable (fun u => |F u - F' u| + |F (u - d) - F' (u - d)|) (mG K 𝔞) :=
    hint.add (hint.comp_sub_right d)
  refine (abs_integral_le_integral_abs).trans ?_
  have h2 : ∫ u, (|F u - F' u| + |F (u - d) - F' (u - d)|) ∂(mG K 𝔞)
      = 2 * ∫ x, |F x - F' x| ∂(mG K 𝔞) := by
    rw [integral_add hint (hint.comp_sub_right d),
      integral_sub_right_eq_self (fun x => |F x - F' x|) d]; ring
  rw [← h2]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hb (ae_of_all _ fun u => ?_)
  show |F u * F (u - d) - F' u * F' (u - d)| ≤ |F u - F' u| + |F (u - d) - F' (u - d)|
  have e : F u * F (u - d) - F' u * F' (u - d)
      = (F u - F' u) * F (u - d) + F' u * (F (u - d) - F' (u - d)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hFa _)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hF'a _)

/-! ## Kernels -/

variable (K 𝔞) in
/-- A smoothing kernel for `(η, M)`: `ψ ≥ 0` continuous, of level `M`, `∫ ψ dm = 1`,
`ψ(0) > 0`, zero outside `𝔅_η × M𝔞̂`. -/
structure IsKernel (ψ : G K 𝔞 → ℝ) (η : ℝ) (M : ℕ) : Prop where
  cont : Continuous ψ
  nonneg : ∀ x, 0 ≤ ψ x
  int_one : ∫ x, ψ x ∂(mG K 𝔞) = 1
  supp : ∀ x, ψ x ≠ 0 → ‖x.1‖ ≤ η ∧ x.2 ∈ Geo.MA K 𝔞 M
  level : LevelFn K 𝔞 M ψ
  pos : 0 < ψ 0

theorem hasCompactSupport_of_supp {ψ : G K 𝔞 → ℝ} {η : ℝ} (h : ∀ x, ψ x ≠ 0 → ‖x.1‖ ≤ η) :
    HasCompactSupport ψ := by
  refine HasCompactSupport.intro
    (K := Metric.closedBall (0 : mixedSpace K.K) η ×ˢ (Set.univ : Set (AHat K 𝔞)))
    ((isCompact_closedBall _ _).prod isCompact_univ) fun x hx => ?_
  by_contra hne
  exact hx ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h x hne, trivial⟩

theorem IsKernel.hasCompactSupport {ψ : G K 𝔞 → ℝ} {η : ℝ} {M : ℕ} (hψ : IsKernel K 𝔞 ψ η M) :
    HasCompactSupport ψ := hasCompactSupport_of_supp fun x hx => (hψ.supp x hx).1

theorem IsKernel.integrable {ψ : G K 𝔞 → ℝ} {η : ℝ} {M : ℕ} (hψ : IsKernel K 𝔞 ψ η M) :
    Integrable ψ (mG K 𝔞) := hψ.cont.integrable_of_hasCompactSupport hψ.hasCompactSupport

theorem IsKernel.bdd {ψ : G K 𝔞 → ℝ} {η : ℝ} {M : ℕ} (hψ : IsKernel K 𝔞 ψ η M) :
    ∃ C : ℝ, ∀ x, |ψ x| ≤ C := by
  obtain ⟨C, hC⟩ := hψ.cont.bounded_above_of_compact_support hψ.hasCompactSupport
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

/-- The unnormalised kernel: a tent function of `‖w‖` times the indicator of `M𝔞̂`. -/
def tentK (η : ℝ) (M : ℕ) (x : G K 𝔞) : ℝ :=
  max 0 (1 - ‖x.1‖ / η) * (Geo.MA K 𝔞 M).indicator (fun _ => (1 : ℝ)) x.2

theorem tentK_nonneg (η : ℝ) (M : ℕ) (x : G K 𝔞) : 0 ≤ tentK η M x :=
  mul_nonneg (le_max_left _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem tentK_supp {η : ℝ} (hη : 0 < η) (M : ℕ) (x : G K 𝔞) (hx : tentK η M x ≠ 0) :
    ‖x.1‖ ≤ η ∧ x.2 ∈ Geo.MA K 𝔞 M := by
  unfold tentK at hx
  constructor
  · by_contra h
    apply hx
    have : 1 - ‖x.1‖ / η ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hη]; push Not at h; linarith
    rw [max_eq_left this, zero_mul]
  · by_contra h
    apply hx
    rw [Set.indicator_of_notMem h, mul_zero]

theorem tentK_continuous (η : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    Continuous (tentK (K := K) (𝔞 := 𝔞) η M) := by
  have hcl : IsClopen (Geo.MA K 𝔞 M) := ⟨Geo.MA_isClosed K 𝔞 M, MA_isOpen K 𝔞 hM⟩
  have h1 : Continuous ((Geo.MA K 𝔞 M).indicator fun _ => (1 : ℝ)) :=
    continuous_const.indicator (by rw [hcl.frontier_eq]; simp)
  unfold tentK
  exact (continuous_const.max (continuous_const.sub
    ((continuous_norm.comp continuous_fst).div_const _))).mul (h1.comp continuous_snd)

theorem tentK_level (η : ℝ) (M : ℕ) : LevelFn K 𝔞 M (tentK η M) := by
  intro w x y
  unfold tentK
  congr 1
  by_cases hx : x ∈ Geo.MA K 𝔞 M
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((MA_add_iff (MA_nsmul M y)).2 hx)]
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem fun h => hx ((MA_add_iff (MA_nsmul M y)).1 h)]

theorem tentK_zero {η : ℝ} (M : ℕ) : tentK (K := K) (𝔞 := 𝔞) η M 0 = 1 := by
  show max 0 (1 - ‖(0 : mixedSpace K.K)‖ / η)
    * (Geo.MA K 𝔞 M).indicator (fun _ => (1 : ℝ)) (0 : AHat K 𝔞) = 1
  rw [Set.indicator_of_mem (MA_zero M)]
  simp

/-- There is a kernel for every `η > 0` and `M ≥ 1`. -/
theorem exists_kernel {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 1 ≤ M) :
    ∃ ψ : G K 𝔞 → ℝ, IsKernel K 𝔞 ψ η M := by
  have hc := tentK_continuous (K := K) (𝔞 := 𝔞) η hM
  have hcs : HasCompactSupport (tentK (K := K) (𝔞 := 𝔞) η M) :=
    hasCompactSupport_of_supp fun x hx => (tentK_supp hη M x hx).1
  have hI : 0 < ∫ x, tentK η M x ∂(mG K 𝔞) :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs (tentK_nonneg η M)
      (x := 0) (by rw [tentK_zero]; exact one_ne_zero)
  set I : ℝ := ∫ x, tentK η M x ∂(mG K 𝔞) with hIdef
  refine ⟨fun x => I⁻¹ * tentK η M x, continuous_const.mul hc,
    fun x => mul_nonneg (inv_nonneg.2 hI.le) (tentK_nonneg η M x), ?_, ?_, ?_, ?_⟩
  · rw [integral_const_mul, ← hIdef, inv_mul_cancel₀ hI.ne']
  · intro x hx
    exact tentK_supp hη M x fun h => hx (by rw [h, mul_zero])
  · intro w x y
    show I⁻¹ * tentK η M (w, x + M • y) = I⁻¹ * tentK η M (w, x)
    rw [tentK_level η M w x y]
  · show 0 < I⁻¹ * tentK η M 0
    rw [tentK_zero, mul_one]
    exact inv_pos.2 hI

/-! ## The smoothed function `ψ * F` -/

/-- `(ψ * F)(x) = ∫ ψ(x - y) F(y) dm(y)`: the smoothed function (the paper's `F_k`). -/
def conv (ψ F : G K 𝔞 → ℝ) (x : G K 𝔞) : ℝ := ∫ y, ψ (x - y) * F y ∂(mG K 𝔞)

section Conv

variable {ψ F : G K 𝔞 → ℝ} {η : ℝ} {M : ℕ}

theorem conv_int (hψ : IsKernel K 𝔞 ψ η M) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F (mG K 𝔞)) (x : G K 𝔞) :
    Integrable (fun y => ψ (x - y) * F y) (mG K 𝔞) := by
  obtain ⟨C, hC⟩ := hψ.bdd
  refine (hFi.const_mul C).mono'
    ((hψ.cont.measurable.comp (measurable_const_sub x)).mul hFm).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 y)]
  exact mul_le_mul_of_nonneg_right (hC _) (hF0 y)

theorem conv_nonneg (hψ : IsKernel K 𝔞 ψ η M) (hF0 : ∀ x, 0 ≤ F x) (x : G K 𝔞) :
    0 ≤ conv ψ F x :=
  integral_nonneg fun y => mul_nonneg (hψ.nonneg _) (hF0 y)

theorem conv_le_one (hψ : IsKernel K 𝔞 ψ η M) (hFm : Measurable F)
    (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hFi : Integrable F (mG K 𝔞)) (x : G K 𝔞) :
    conv ψ F x ≤ 1 := by
  have h1 : ∫ y, ψ (x - y) ∂(mG K 𝔞) = 1 := by
    rw [integral_sub_left_eq_self ψ (mG K 𝔞) x, hψ.int_one]
  rw [← h1]
  refine integral_mono (conv_int hψ hFm (fun x => (hF01 x).1) hFi x)
    (hψ.integrable.comp_sub_left x) fun y => ?_
  exact mul_le_of_le_one_right (hψ.nonneg _) (hF01 y).2

theorem conv_supp (hψ : IsKernel K 𝔞 ψ η M) {ρ : ℝ} (hFs : SuppInBox K 𝔞 ρ F) :
    SuppInBox K 𝔞 (ρ + η) (conv ψ F) := by
  rw [suppInBox_iff] at hFs ⊢
  intro x hx
  unfold conv
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  show ψ (x - y) * F y = 0
  by_cases hy : ρ < ‖y.1‖
  · rw [hFs y hy, mul_zero]
  · have : ψ (x - y) = 0 := by
      by_contra hne
      have h1 := (hψ.supp _ hne).1
      have h2 : ‖x.1‖ - ‖y.1‖ ≤ ‖(x - y).1‖ := norm_sub_norm_le _ _
      push Not at hy
      linarith
    rw [this, zero_mul]

theorem conv_level (hψ : IsKernel K 𝔞 ψ η M) : LevelFn K 𝔞 M (conv ψ F) := by
  intro w x y
  unfold conv
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show ψ ((w, x + M • y) - u) * F u = ψ ((w, x) - u) * F u
  have e : ((w, x + M • y) : G K 𝔞) - u = (((w, x) - u : G K 𝔞).1, ((w, x) - u : G K 𝔞).2 + M • y) := by
    refine Prod.ext rfl ?_
    show x + M • y - u.2 = x - u.2 + M • y
    abel
  rw [e, hψ.level]

/-- Uniform continuity of `ψ * F`. -/
theorem conv_modulus (hψ : IsKernel K 𝔞 ψ η M) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F (mG K 𝔞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (0 : G K 𝔞), ∀ x x' : G K 𝔞, x' - x ∈ W → |conv ψ F x - conv ψ F x'| ≤ ε := by
  set CF : ℝ := ∫ x, F x ∂(mG K 𝔞) with hCF
  have hCF0 : 0 ≤ CF := integral_nonneg hF0
  set ε' : ℝ := ε / (1 + CF) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨W, hW, hWs⟩ : ∃ W ∈ 𝓝 (0 : G K 𝔞), ∀ a b : G K 𝔞, b - a ∈ W → |ψ a - ψ b| ≤ ε' := by
    have huc := hψ.hasCompactSupport.uniformContinuous_of_continuous hψ.cont
    have h1 : {p : G K 𝔞 × G K 𝔞 | dist (ψ p.1) (ψ p.2) < ε'} ∈ uniformity (G K 𝔞) :=
      huc (Metric.dist_mem_uniformity hε'0)
    rw [uniformity_eq_comap_nhds_zero (G K 𝔞)] at h1
    obtain ⟨W, hW, hWs⟩ := Filter.mem_comap.mp h1
    refine ⟨W, hW, fun a b hab => ?_⟩
    have h2 : (a, b) ∈ {p : G K 𝔞 × G K 𝔞 | dist (ψ p.1) (ψ p.2) < ε'} := hWs hab
    have h3 : |ψ a - ψ b| < ε' := by simpa [Real.dist_eq] using h2
    exact h3.le
  refine ⟨W, hW, fun x x' hxx' => ?_⟩
  have hd : ∀ y, |ψ (x - y) - ψ (x' - y)| ≤ ε' := fun y =>
    hWs _ _ (by rw [show x' - y - (x - y) = x' - x by abel]; exact hxx')
  unfold conv
  rw [← integral_sub (conv_int hψ hFm hF0 hFi x) (conv_int hψ hFm hF0 hFi x')]
  have h3 : |∫ y, (ψ (x - y) * F y - ψ (x' - y) * F y) ∂(mG K 𝔞)| ≤ ε' * CF := by
    rw [hCF, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hFi.const_mul ε') (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hF0 y)]
    exact mul_le_mul_of_nonneg_right (hd y) (hF0 y)
  refine h3.trans ?_
  rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem conv_continuous (hψ : IsKernel K 𝔞 ψ η M) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F (mG K 𝔞)) : Continuous (conv ψ F) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, hWs⟩ := conv_modulus hψ hFm hF0 hFi (half_pos hε)
  have h1 : Tendsto (fun y : G K 𝔞 => y - x) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : G K 𝔞 => y - x := by fun_prop
    simpa using this.tendsto x
  filter_upwards [h1 hW] with x' hx'
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hWs x x' hx') (half_lt_self hε)

/-- `‖ψ * F - F‖₁ ≤ sup_{u ∈ supp ψ} ‖F(· - u) - F‖₁`. -/
theorem conv_L1 (hψ : IsKernel K 𝔞 ψ η M) (hFm : Measurable F) (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hFi : Integrable F (mG K 𝔞)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ u, ψ u ≠ 0 → ∫ x, |F (-u + x) - F x| ∂(mG K 𝔞) ≤ ε) :
    ∫ x, |conv ψ F x - F x| ∂(mG K 𝔞) ≤ ε := by
  have hF0 : ∀ x, 0 ≤ F x := fun x => (hF01 x).1
  obtain ⟨C, hC⟩ := hψ.bdd
  have hint1 : ∀ x, Integrable (fun u => ψ u * F (x - u)) (mG K 𝔞) := by
    intro x
    refine (hψ.integrable).mono'
      (hψ.cont.measurable.mul (hFm.comp (measurable_const_sub x))).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ.nonneg u), abs_of_nonneg (hF0 _)]
    exact mul_le_of_le_one_right (hψ.nonneg u) (hF01 _).2
  have e0 : ∀ x, conv ψ F x - F x = ∫ u, ψ u * (F (x - u) - F x) ∂(mG K 𝔞) := by
    intro x
    have h1 : conv ψ F x = ∫ u, ψ u * F (x - u) ∂(mG K 𝔞) := by
      unfold conv
      rw [← integral_sub_left_eq_self (fun u => ψ u * F (x - u)) (mG K 𝔞) x]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show ψ (x - y) * F y = ψ (x - y) * F (x - (x - y))
      rw [sub_sub_cancel]
    have h2 : ∫ u, ψ u * F x ∂(mG K 𝔞) = F x := by
      rw [integral_mul_const, hψ.int_one, one_mul]
    have h3 : ∫ u, ψ u * (F (x - u) - F x) ∂(mG K 𝔞)
        = ∫ u, ψ u * F (x - u) ∂(mG K 𝔞) - ∫ u, ψ u * F x ∂(mG K 𝔞) := by
      rw [← integral_sub (hint1 x) (hψ.integrable.mul_const _)]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      show ψ u * (F (x - u) - F x) = ψ u * F (x - u) - ψ u * F x
      ring
    rw [h3, h2, h1]
  have hpt : ∀ x, ‖conv ψ F x - F x‖ₑ
      ≤ ∫⁻ u, ENNReal.ofReal (ψ u) * ‖F (x - u) - F x‖ₑ ∂(mG K 𝔞) := by
    intro x
    rw [e0]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u => ?_)
    rw [eNorm_mul, Real.eNorm_eq_ofReal (hψ.nonneg u)]
  have hinner : ∀ u, ψ u ≠ 0 → ∫⁻ x, ‖F (x - u) - F x‖ₑ ∂(mG K 𝔞) ≤ ENNReal.ofReal ε := by
    intro u hu
    have hint : Integrable (fun x => F (-u + x) - F x) (mG K 𝔞) :=
      (hFi.comp_add_left (-u)).sub hFi
    have e : ∫⁻ x, ‖F (x - u) - F x‖ₑ ∂(mG K 𝔞)
        = ENNReal.ofReal (∫ x, ‖F (-u + x) - F x‖ ∂(mG K 𝔞)) := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hint]
      refine lintegral_congr fun x => ?_
      rw [sub_eq_neg_add x u]
    rw [e]
    exact ENNReal.ofReal_le_ofReal (hε u hu)
  have hmeasφ : Measurable fun p : G K 𝔞 × G K 𝔞 =>
      ENNReal.ofReal (ψ p.2) * ‖F (p.1 - p.2) - F p.1‖ₑ :=
    (ENNReal.measurable_ofReal.comp (hψ.cont.measurable.comp measurable_snd)).mul
      ((hFm.comp measurable_sub).sub (hFm.comp measurable_fst)).eNorm
  have htot : ∫⁻ x, ‖conv ψ F x - F x‖ₑ ∂(mG K 𝔞) ≤ ENNReal.ofReal ε := by
    calc ∫⁻ x, ‖conv ψ F x - F x‖ₑ ∂(mG K 𝔞)
        ≤ ∫⁻ x, ∫⁻ u, ENNReal.ofReal (ψ u) * ‖F (x - u) - F x‖ₑ ∂(mG K 𝔞) ∂(mG K 𝔞) :=
          lintegral_mono hpt
      _ = ∫⁻ u, ∫⁻ x, ENNReal.ofReal (ψ u) * ‖F (x - u) - F x‖ₑ ∂(mG K 𝔞) ∂(mG K 𝔞) :=
          lintegral_lintegral_swap hmeasφ.aemeasurable
      _ = ∫⁻ u, ENNReal.ofReal (ψ u) * ∫⁻ x, ‖F (x - u) - F x‖ₑ ∂(mG K 𝔞) ∂(mG K 𝔞) := by
          refine lintegral_congr fun u => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ u, ENNReal.ofReal (ψ u) * ENNReal.ofReal ε ∂(mG K 𝔞) := by
          refine lintegral_mono fun u => ?_
          by_cases hu : ψ u = 0
          · simp [hu]
          · exact mul_le_mul_right (hinner u hu) _
      _ = ENNReal.ofReal ε := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal hψ.integrable (ae_of_all _ hψ.nonneg),
            hψ.int_one, ENNReal.ofReal_one, one_mul]
  have hmm : AEStronglyMeasurable (fun x => conv ψ F x - F x) (mG K 𝔞) :=
    ((conv_continuous hψ hFm hF0 hFi).measurable.sub hFm).aestronglyMeasurable
  have e2 : ∫ x, |conv ψ F x - F x| ∂(mG K 𝔞)
      = (∫⁻ x, ‖conv ψ F x - F x‖ₑ ∂(mG K 𝔞)).toReal :=
    integral_norm_eq_lintegral_eNorm hmm
  rw [e2]
  exact ENNReal.toReal_le_of_le_ofReal hε0 htot

/-- `H' = (ψ * F) ⋆ (ψ * F)~` has level `M`. -/
theorem starConv_conv_level (hψ : IsKernel K 𝔞 ψ η M) :
    LevelFn K 𝔞 M (starConv K 𝔞 (conv ψ F)) := by
  intro w x y
  unfold starConv
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show conv ψ F u * conv ψ F (u - (w, x + M • y)) = conv ψ F u * conv ψ F (u - (w, x))
  have e : u - ((w, x + M • y) : G K 𝔞)
      = ((u - ((w, x) : G K 𝔞)).1, (u - ((w, x) : G K 𝔞)).2 + M • (-y)) := by
    refine Prod.ext rfl ?_
    show u.2 - (x + M • y) = u.2 - x + M • (-y)
    rw [smul_neg]; abel
  rw [e, conv_level hψ]

/-- `H'` vanishes outside `𝔅_3 × 𝔞̂` if `η ≤ 1/2`. -/
theorem starConv_conv_supp (hψ : IsKernel K 𝔞 ψ η M) (hη : η ≤ 1 / 2)
    (hFs : SuppInBox K 𝔞 1 F) : SuppInBox K 𝔞 3 (starConv K 𝔞 (conv ψ F)) := by
  have h := FibN.suppInBox_starConv (conv_supp hψ hFs)
  exact fun x hx => h x fun hb => hx (FibC.boxC_mono (by linarith) hb)

end Conv

/-- **`nc:eq:Hk`**: for `ε > 0`, `η₀ > 0` and `Q` there are a level `M ≥ 1` divisible by every
`n ≤ Q`, `η ≤ η₀` and a kernel `ψ` for `(η, M)` with
`‖(ψ * F) ⋆ (ψ * F)~ - F ⋆ F̃‖_∞ ≤ ε`. -/
theorem exists_smoothing {F : G K 𝔞 → ℝ} (hFm : Measurable F) (hF01 : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hFs : SuppInBox K 𝔞 1 F) {ε : ℝ} (hε : 0 < ε) {η₀ : ℝ} (hη₀ : 0 < η₀) (Q : ℕ) :
    ∃ (M : ℕ) (η : ℝ) (ψ : G K 𝔞 → ℝ), 1 ≤ M ∧ (∀ n : ℕ, 1 ≤ n → n ≤ Q → n ∣ M) ∧ 0 < η ∧
      η ≤ η₀ ∧ IsKernel K 𝔞 ψ η M ∧
      ∀ x, |starConv K 𝔞 (conv ψ F) x - starConv K 𝔞 F x| ≤ ε := by
  have hFi := integrable_of_supp hFm hF01 hFs
  have hF0 : ∀ x, 0 ≤ F x := fun x => (hF01 x).1
  have h1 : ∀ᶠ u : G K 𝔞 in 𝓝 0, ∫ x, |F (u + x) - F x| ∂(mG K 𝔞) < ε / 2 :=
    (tendsto_translate hFi).eventually_lt_const (by positivity)
  have h2 : Tendsto (fun u : G K 𝔞 => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := G K 𝔞)).tendsto 0
  have hU : {u : G K 𝔞 | ∫ x, |F (-u + x) - F x| ∂(mG K 𝔞) < ε / 2} ∈ 𝓝 (0 : G K 𝔞) :=
    h2.eventually h1
  have hU' : {u : G K 𝔞 | ∫ x, |F (-u + x) - F x| ∂(mG K 𝔞) < ε / 2}
      ∈ 𝓝 ((0 : mixedSpace K.K), (0 : AHat K 𝔞)) := hU
  obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.mp hU'
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨M₁, hM₁, hMV⟩ := Geo.exists_MA_subset K 𝔞 hV'
  set η : ℝ := min (r / 2) (min η₀ (1 / 2)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (lt_min hη₀ (by norm_num))
  have hηr : η < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηη₀ : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hηhalf : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set M : ℕ := M₁ * Q.factorial with hMdef
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (Nat.factorial_pos Q).ne')
  obtain ⟨ψ, hψ⟩ := exists_kernel (K := K) (𝔞 := 𝔞) hη hM
  refine ⟨M, η, ψ, hM, fun n hn1 hnQ =>
    Dvd.dvd.mul_left (Nat.dvd_factorial (by omega) hnQ) _, hη, hηη₀, hψ, fun x => ?_⟩
  have h3 : ∫ x, |conv ψ F x - F x| ∂(mG K 𝔞) ≤ ε / 2 := by
    refine conv_L1 hψ hFm hF01 hFi (by positivity) fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := hψ.supp u hu
    have hmem : (u.1, u.2) ∈ V ×ˢ V' :=
      ⟨hrV (by rw [Metric.mem_ball, dist_zero_right]; linarith),
        hMV (MA_mono (Dvd.intro _ rfl) hu2)⟩
    exact (hVV hmem).le
  have hcm := (conv_continuous hψ hFm hF0 hFi).measurable
  have hc01 : ∀ x, 0 ≤ conv ψ F x ∧ conv ψ F x ≤ 1 := fun x =>
    ⟨conv_nonneg hψ hF0 x, conv_le_one hψ hFm hF01 hFi x⟩
  have hci : Integrable (conv ψ F) (mG K 𝔞) :=
    integrable_of_supp hcm hc01 (conv_supp hψ hFs)
  have h4 := star_sub_le hcm hc01 hci hFm hF01 hFi x
  linarith

end

end Lim
end PartIV
end ArithmeticRigidity
