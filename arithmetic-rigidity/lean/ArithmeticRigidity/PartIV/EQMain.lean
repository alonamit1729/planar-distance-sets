/-
# Part IV, Section `nc:sec:EQ`: the proof of Theorem `nc:thm:EQ`, Steps 2 and 3

See the header of `EQLemmaT.lean`. Here: `dv`, `mulSet` (scaling of `F_ℝ` by positive vectors),
`dilSet`, `EQDil` (`nc:eq:EQdil`), `normsInOf`, `TheoremEQOf`; `theoremEQOf_of_dil` (Step 3);
`IntegralityDefect` and `eqDil_normSetA` (Step 2); `emb_eq_ext_or`, `xR_eq_prod_Xrad`,
`cvec_mem_normalizedIn`.

ISSUES. `λ = x^{1/g}` is written `x^{2/[K:ℚ]}` (`lam`), since `[K:ℚ] = 2g`
(`PartIII.finrank_K_eq`). In `EQDil` the main term `λ^g/√(g log λ)` is `𝒶(x)` with `x = λ^g`.
`IntegralityDefect` asks for `o(𝒶(x))`; the paper proves `O(λ^g (log λ)^{-1/2-κ₀})`.
-/
import ArithmeticRigidity.PartIV.EQLemmaT
import ArithmeticRigidity.PartIII.ClassNumberForm

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQ

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. Scaling of `F_ℝ` by positive vectors; dilations -/

/-- `t / c` for `t ∈ F_ℝ` and a vector `c = (c_ρ)_ρ` indexed by the places of `F`. -/
def dv (c : InfinitePlace K.F → ℝ) (t : mixedSpace K.F) : mixedSpace K.F :=
  (fun ρ => t.1 ρ / c ρ.1, fun ρ => t.2 ρ / (c ρ.1 : ℂ))

/-- `c 𝒟 = {(c_ρ t_ρ)_ρ : t ∈ 𝒟}`, written as `{t : t / c ∈ 𝒟}`. -/
def mulSet (c : InfinitePlace K.F → ℝ) (𝒟 : Set (mixedSpace K.F)) : Set (mixedSpace K.F) :=
  {t | dv K c t ∈ 𝒟}

theorem typeAt_eq_dv (R : (K.K →+* ℂ) → ℝ) (ν : K.F) :
    typeAt K R ν = dv K (Xrad K R) (mixedEmbedding K.F ν) := rfl

theorem dv_mul (a b : InfinitePlace K.F → ℝ) (t : mixedSpace K.F) :
    dv K (fun ρ => a ρ * b ρ) t = dv K a (dv K b t) := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · show t.1 ρ / (a ρ.1 * b ρ.1) = t.1 ρ / b ρ.1 / a ρ.1
    rw [div_div, mul_comm]
  · show t.2 ρ / ((a ρ.1 * b ρ.1 : ℝ) : ℂ) = t.2 ρ / (b ρ.1 : ℂ) / (a ρ.1 : ℂ)
    rw [div_div, mul_comm]; push_cast; rfl

theorem dv_one (t : mixedSpace K.F) : dv K (fun _ => 1) t = t := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · show t.1 ρ / 1 = t.1 ρ
    rw [div_one]
  · show t.2 ρ / ((1 : ℝ) : ℂ) = t.2 ρ
    simp

theorem mulSet_one (𝒟 : Set (mixedSpace K.F)) : mulSet K (fun _ => 1) 𝒟 = 𝒟 := by
  ext t; simp only [mulSet, Set.mem_ofPred_eq, dv_one]

theorem mulSet_mono (c : InfinitePlace K.F → ℝ) {𝒟 𝒟' : Set (mixedSpace K.F)} (h : 𝒟 ⊆ 𝒟') :
    mulSet K c 𝒟 ⊆ mulSet K c 𝒟' := fun _ ht => h ht

theorem mulSet_mul (a b : InfinitePlace K.F → ℝ) (𝒟 : Set (mixedSpace K.F)) :
    mulSet K (fun ρ => a ρ * b ρ) 𝒟 = mulSet K b (mulSet K a 𝒟) := by
  ext t; simp only [mulSet, Set.mem_ofPred_eq, dv_mul]

/-- `λ = x^{1/g}`, written with `[K : ℚ] = 2g`. -/
def lam (x : ℝ) : ℝ := x ^ (2 / (K.degree : ℝ))

theorem lam_pos {x : ℝ} (hx : 0 < x) : 0 < lam K x := Real.rpow_pos_of_pos hx _

/-- The elements `ν` of a set `𝒩 ⊆ F` that lie in `𝔫₀`, in the dilate `λ 𝒟` (`λ^g = x`) and in
`Ω`. -/
def dilSet (𝒩 : Set K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F)) (Ω : Set (NHat K 𝔞)) : Set K.F :=
  {ν | ν ∈ 𝒩 ∧ ∃ ν' : n0 K 𝔞, (ν' : K.F) = ν ∧
    dv K (fun _ => lam K x) (mixedEmbedding K.F ν) ∈ 𝒟 ∧ diagN K 𝔞 ν' ∈ Ω}

/-- `N(K^×)`. -/
def normK : Set K.F := {ν | ∃ z : K.K, z ≠ 0 ∧ relNorm K z = ν}

theorem normSetA_subset_normK : normSetA K 𝔞 ⊆ normK K := fun _ ⟨y, _, hy, h⟩ => ⟨y, hy, h⟩

/-- **`nc:eq:EQdil`** for a set `𝒩` of norms (`𝒩 = N(K^×)` in Step 1, `𝒩 = 𝒩_𝔞` after Step 2 of
the proof of Theorem `nc:thm:EQ`): for a cell `𝒟` and `Ω` compact open of level `M`, as
`λ → ∞`, `#{ν ∈ 𝒩 ∩ 𝔫₀ ∩ λ𝒟 : ν ∈ Ω} = (𝗇_M(Ω) Leb(𝒟) + o(1)) (β_K/covol 𝔫₀) λ^g/√(g log λ)`.
Here `x = λ^g`, so that `λ^g/√(g log λ) = x/√(log x) = 𝒶(x)`. -/
def EQDil (𝒩 : Set K.F) : Prop :=
  ∀ (M : ℕ) (Ω : Set (NHat K 𝔞)) (𝒟 : Set (mixedSpace K.F)), 1 ≤ M → IsClopen Ω →
    LevelSetN K 𝔞 M Ω → IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      |((dilSet K 𝔞 𝒩 x 𝒟 Ω).ncard : ℝ) -
        (sn K 𝔞 Ω).toReal * (volume 𝒟).toReal * (betaK K / covolN K 𝔞) * sa x| ≤ ε * sa x

theorem dilSet_mono (𝒩 : Set K.F) (x : ℝ) {𝒟 𝒟' : Set (mixedSpace K.F)} (Ω : Set (NHat K 𝔞))
    (h : 𝒟 ⊆ 𝒟') : dilSet K 𝔞 𝒩 x 𝒟 Ω ⊆ dilSet K 𝔞 𝒩 x 𝒟' Ω := by
  rintro ν ⟨h1, ν', h2, h3, h4⟩
  exact ⟨h1, ν', h2, h h3, h4⟩

/-- A set of `F_ℝ` is bounded at every place. -/
def PlaceBounded (𝒟 : Set (mixedSpace K.F)) : Prop :=
  ∃ C : ℝ, ∀ t ∈ 𝒟, ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ C

theorem dilSet_finite (𝒩 : Set K.F) {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    (Ω : Set (NHat K 𝔞)) (h𝒟 : PlaceBounded K 𝒟) : (dilSet K 𝔞 𝒩 x 𝒟 Ω).Finite := by
  obtain ⟨C, hC⟩ := h𝒟
  have hl := lam_pos K hx
  have hR : IsRadii K.K fun _ => Real.sqrt (lam K x) := ⟨fun _ => Real.sqrt_pos.2 hl, fun _ => rfl⟩
  have hX : Xrad K (fun _ => Real.sqrt (lam K x)) = fun _ => lam K x := by
    funext ρ; exact Real.mul_self_sqrt hl.le
  refine (finite_bounded_type K 𝔞 _ hR C).subset ?_
  rintro ν ⟨-, ν', h2, h3, -⟩
  refine ⟨⟨ν', h2⟩, fun ρ => ?_⟩
  rw [typeAt_eq_dv, hX]
  exact hC _ h3 ρ

theorem isCell_placeBounded {𝒟 : Set (mixedSpace K.F)} (h : IsCell K 𝒟) : PlaceBounded K 𝒟 := by
  obtain ⟨I, P, hI, hP, rfl⟩ := h
  have h1 : ∀ ρ, ∃ C : ℝ, ∀ t ∈ I ρ, ‖t‖ ≤ C := fun ρ =>
    isBounded_iff_forall_norm_le.1 (hI ρ).2.1
  have h2 : ∀ ρ, ∃ C : ℝ, ∀ v ∈ P ρ, ‖v‖ ≤ C := by
    intro ρ
    obtain ⟨r₁, r₂, α₁, α₂, -, -, -, -, hPρ⟩ := hP ρ
    exact ⟨r₂, fun v hv => by rw [hPρ] at hv; exact hv.2.1⟩
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  refine ⟨(∑ ρ, |C1 ρ|) + ∑ ρ, |C2 ρ|, fun t ht ρ => ?_⟩
  have hs1 : 0 ≤ ∑ ρ, |C1 ρ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs2 : 0 ≤ ∑ ρ, |C2 ρ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hρ : IsReal ρ
  · rw [normAtPlace_apply_of_isReal hρ]
    have := (hC1 ⟨ρ, hρ⟩ _ (ht.1 ⟨ρ, hρ⟩)).trans (le_abs_self _)
    have h3 := Finset.single_le_sum (f := fun ρ => |C1 ρ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨ρ, hρ⟩ : {ρ : InfinitePlace K.F // IsReal ρ}))
    linarith
  · have hρ' := not_isReal_iff_isComplex.1 hρ
    rw [normAtPlace_apply_of_isComplex hρ']
    have := (hC2 ⟨ρ, hρ'⟩ _ (ht.2 ⟨ρ, hρ'⟩)).trans (le_abs_self _)
    have h3 := Finset.single_le_sum (f := fun ρ => |C2 ρ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (⟨ρ, hρ'⟩ : {ρ : InfinitePlace K.F // IsComplex ρ}))
    linarith

theorem placeBounded_volume_lt_top {𝒟 : Set (mixedSpace K.F)} (h : PlaceBounded K 𝒟) :
    volume 𝒟 < ⊤ := by
  obtain ⟨C, hC⟩ := h
  refine Bornology.IsBounded.measure_lt_top (isBounded_iff_forall_norm_le.2 ⟨|C|, fun t ht => ?_⟩)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (abs_nonneg C),
    pi_norm_le_iff_of_nonneg (abs_nonneg C)]
  refine ⟨fun ρ => ?_, fun ρ => ?_⟩
  · have := hC t ht ρ.1
    rw [normAtPlace_apply_of_isReal ρ.2] at this
    exact this.trans (le_abs_self C)
  · have := hC t ht ρ.1
    rw [normAtPlace_apply_of_isComplex ρ.2] at this
    exact this.trans (le_abs_self C)

/-- `normsIn` of `SettingStatements.lean` with `𝒩_𝔞` replaced by a set `𝒩 ⊆ F`. -/
def normsInOf (𝒩 : Set K.F) (R : (K.K →+* ℂ) → ℝ) (𝒱 : Set (mixedSpace K.F × NHat K 𝔞)) :
    Set K.F :=
  {ν | ν ∈ 𝒩 ∧ ∃ ν' : n0 K 𝔞, (ν' : K.F) = ν ∧ typeOf K 𝔞 R ν' ∈ 𝒱}

theorem normsInOf_normSetA (R : (K.K →+* ℂ) → ℝ) (𝒱 : Set (mixedSpace K.F × NHat K 𝔞)) :
    normsInOf K 𝔞 (normSetA K 𝔞) R 𝒱 = normsIn K 𝔞 R 𝒱 := rfl

/-- **Theorem `nc:thm:EQ`** with `𝒩_𝔞` replaced by a set `𝒩` (for `𝒩 = N(K^×)` this is the last
sentence of the theorem; for `𝒩 = 𝒩_𝔞` it is `TheoremEQ`). -/
def TheoremEQOf (𝒩 : Set K.F) (c : ℝ) : Prop :=
  ∀ (M : ℕ) (Ω : Set (NHat K 𝔞)) (𝒟 : Set (mixedSpace K.F)), 1 ≤ M → IsClopen Ω →
    LevelSetN K 𝔞 M Ω → IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ,
      ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → IsBalanced K c R → x₀ ≤ xR K R →
        |((normsInOf K 𝔞 𝒩 R (𝒟 ×ˢ Ω)).ncard : ℝ) -
          (sn K 𝔞 Ω).toReal * (volume 𝒟).toReal * (betaK K / covolN K 𝔞) * sa (xR K R)|
          ≤ ε * sa (xR K R)

theorem theoremEQOf_normSetA (c : ℝ) : TheoremEQOf K 𝔞 (normSetA K 𝔞) c ↔ TheoremEQ K 𝔞 c :=
  Iff.rfl

/-- The shape `X(R)/λ` of the radii `R`, `λ = x(R)^{1/g}`. -/
def cvec (R : (K.K →+* ℂ) → ℝ) (ρ : InfinitePlace K.F) : ℝ := Xrad K R ρ / lam K (xR K R)

/-- `t_R(ν) ∈ 𝒟` if and only if `ν ∈ λ (X¹ 𝒟)` (Step 3 of the proof of Theorem `nc:thm:EQ`). -/
theorem normsInOf_eq_dilSet (𝒩 : Set K.F) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (𝒟 : Set (mixedSpace K.F)) (Ω : Set (NHat K 𝔞)) :
    normsInOf K 𝔞 𝒩 R (𝒟 ×ˢ Ω) =
      dilSet K 𝔞 𝒩 (xR K R) (mulSet K (cvec K R) 𝒟) Ω := by
  have hl := lam_pos K (xR_pos K hR)
  have key : ∀ e : mixedSpace K.F,
      dv K (cvec K R) (dv K (fun _ => lam K (xR K R)) e) = dv K (Xrad K R) e := by
    intro e
    rw [← dv_mul]
    congr 1
    funext ρ
    exact div_mul_cancel₀ _ hl.ne'
  ext ν
  constructor
  · rintro ⟨h1, ν', h2, h3⟩
    refine ⟨h1, ν', h2, ?_, h3.2⟩
    show dv K (cvec K R) (dv K (fun _ => lam K (xR K R)) (mixedEmbedding K.F ν)) ∈ 𝒟
    rw [key, ← h2]
    exact h3.1
  · rintro ⟨h1, ν', h2, h3, h4⟩
    refine ⟨h1, ν', h2, ?_, h4⟩
    have h5 : dv K (cvec K R) (dv K (fun _ => lam K (xR K R)) (mixedEmbedding K.F ν)) ∈ 𝒟 := h3
    rw [key, ← h2] at h5
    exact h5

/-! ## 2. Step 3 of the proof of Theorem `nc:thm:EQ`: balanced radii -/

/-- The compact set `𝔛` of Step 3: positive vectors with entries in `[C⁻¹, C]` and
`∏_ρ c_ρ^{n_ρ} = 1`. -/
def NormalizedIn (C : ℝ) : Set (InfinitePlace K.F → ℝ) :=
  {c | (∀ ρ, 0 < c ρ ∧ C⁻¹ ≤ c ρ ∧ c ρ ≤ C) ∧ ∏ ρ, c ρ ^ ρ.mult = 1}

/-- **(P) Step 3, the cells `𝒟^±`.** For a cell `𝒟` and `ε > 0` there are `η > 0` and cells
`𝒟⁻ ⊆ 𝒟⁺` with `𝒟⁻ ⊆ u𝒟 ⊆ 𝒟⁺` for all `u` with `|u_ρ - 1| ≤ η`, and
`Leb(𝒟⁺) ≤ Leb(𝒟⁻) + ε`. (The paper: multiply the end points of the intervals and the radii of
the polar rectangles by `e^{±ϱ'}`.) -/
def CellApprox : Prop :=
  ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε →
    ∃ (η : ℝ) (𝒟m 𝒟p : Set (mixedSpace K.F)), 0 < η ∧ IsCell K 𝒟m ∧ IsCell K 𝒟p ∧
      (∀ u : InfinitePlace K.F → ℝ, (∀ ρ, |u ρ - 1| ≤ η) →
        𝒟m ⊆ mulSet K u 𝒟 ∧ mulSet K u 𝒟 ⊆ 𝒟p) ∧
      (volume 𝒟p).toReal ≤ (volume 𝒟m).toReal + ε

/-- **(P) Section `nc:sec:EQ`, "Cells".** For a positive vector `c`, `c𝒟` is again a cell, and
`Leb(c𝒟) = ∏_ρ c_ρ^{n_ρ} Leb(𝒟)`. -/
def CellScale : Prop :=
  ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 → ∀ c : InfinitePlace K.F → ℝ, (∀ ρ, 0 < c ρ) →
    IsCell K (mulSet K c 𝒟) ∧
      volume (mulSet K c 𝒟) = ENNReal.ofReal (∏ ρ, c ρ ^ ρ.mult) * volume 𝒟

/-- **Step 3 of the proof of Theorem `nc:thm:EQ`**: the count for balanced radii, uniformly,
from the count for dilations of each cell (`nc:eq:EQdil` for `𝒩_𝔞`). The hypothesis `hbal` says
that the shapes `X¹ = X(R)/λ` of balanced radii lie in the compact set `𝔛`
(`cvec_mem_normalizedIn` below). -/
theorem theoremEQOf_of_dil (𝒩 : Set K.F) (cK : ℝ) (hG1 : CellApprox K) (hG2 : CellScale K)
    (hbal : ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → IsBalanced K cK R →
      cvec K R ∈ NormalizedIn K (cK ^ 2))
    (hdil : EQDil K 𝔞 𝒩) : TheoremEQOf K 𝔞 𝒩 cK := by
  intro M Ω 𝒟 hM hΩ hlev h𝒟 ε hε
  set β : ℝ := betaK K / covolN K 𝔞 with hβ
  have hβ0 : 0 ≤ β := by
    refine div_nonneg (betaK_nonneg K) ?_
    unfold covolN
    have : (0 : ℝ) ≤ ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg 𝔞
    positivity
  set w : ℝ := (sn K 𝔞 Ω).toReal with hw
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  set ε₁ : ℝ := ε / (2 * (w * β + 1)) with hε₁
  have hwβ : 0 ≤ w * β := mul_nonneg hw0 hβ0
  have hε₁pos : 0 < ε₁ := by positivity
  have hε₁le : w * β * ε₁ ≤ ε / 2 := by
    rw [hε₁, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η, 𝒟m, 𝒟p, hη, hm, hp, hsand, hvol⟩ := hG1 𝒟 h𝒟 ε₁ hε₁pos
  set C : ℝ := cK ^ 2 with hC
  have htb : TotallyBounded (NormalizedIn K C) := by
    refine (isCompact_closedBall (0 : InfinitePlace K.F → ℝ) |C|).totallyBounded.subset ?_
    intro c hc
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg C)]
    intro ρ
    rw [Real.norm_of_nonneg (hc.1 ρ).1.le]
    exact (hc.1 ρ).2.2.trans (le_abs_self C)
  obtain ⟨T, hTsub, hTfin, hTcov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (η / (|C| + 1)) (by positivity)
  have hall : ∀ c₀ : InfinitePlace K.F → ℝ, ∃ x₀ : ℝ, c₀ ∈ T → ∀ x : ℝ, x₀ ≤ x →
      |((dilSet K 𝔞 𝒩 x (mulSet K c₀ 𝒟m) Ω).ncard : ℝ) -
        w * (volume 𝒟m).toReal * β * sa x| ≤ ε / 2 * sa x ∧
      |((dilSet K 𝔞 𝒩 x (mulSet K c₀ 𝒟p) Ω).ncard : ℝ) -
        w * (volume 𝒟p).toReal * β * sa x| ≤ ε / 2 * sa x := by
    intro c₀
    by_cases hc₀ : c₀ ∈ T
    · have hc₀' := hTsub hc₀
      have hpos : ∀ ρ, 0 < c₀ ρ := fun ρ => (hc₀'.1 ρ).1
      obtain ⟨hcm, hvm⟩ := hG2 𝒟m hm c₀ hpos
      obtain ⟨hcp, hvp⟩ := hG2 𝒟p hp c₀ hpos
      rw [hc₀'.2, ENNReal.ofReal_one, one_mul] at hvm hvp
      obtain ⟨x₁, hx₁⟩ := hdil M Ω _ hM hΩ hlev hcm (ε / 2) (by positivity)
      obtain ⟨x₂, hx₂⟩ := hdil M Ω _ hM hΩ hlev hcp (ε / 2) (by positivity)
      refine ⟨max x₁ x₂, fun _ x hx => ⟨?_, ?_⟩⟩
      · have := hx₁ x ((le_max_left _ _).trans hx)
        rwa [hvm] at this
      · have := hx₂ x ((le_max_right _ _).trans hx)
        rwa [hvp] at this
    · exact ⟨0, fun h => absurd h hc₀⟩
  choose x₀ hx₀ using hall
  refine ⟨max 1 (∑ c₀ ∈ hTfin.toFinset, |x₀ c₀|), fun R hR hbalR hx => ?_⟩
  have hx1 : 0 < xR K R := xR_pos K hR
  have hs : 0 ≤ sa (xR K R) := sa_nonneg hx1.le
  have hc := hbal R hR hbalR
  obtain ⟨c₀, hc₀T, hdist⟩ := Set.mem_iUnion₂.1 (hTcov hc)
  have hc₀ := hTsub hc₀T
  rw [Metric.mem_ball] at hdist
  obtain ⟨ρ₀⟩ := (inferInstance : Nonempty (InfinitePlace K.F))
  have hCpos : 0 < C := lt_of_lt_of_le (hc₀.1 ρ₀).1 (hc₀.1 ρ₀).2.2
  -- the ratio `u = c / c₀`
  set u : InfinitePlace K.F → ℝ := fun ρ => cvec K R ρ / c₀ ρ with hu
  have hu1 : ∀ ρ, |u ρ - 1| ≤ η := by
    intro ρ
    have h0 := (hc₀.1 ρ).1
    have h1 : |cvec K R ρ - c₀ ρ| ≤ η / (|C| + 1) := by
      have := dist_le_pi_dist (cvec K R) c₀ ρ
      rw [Real.dist_eq] at this
      exact this.trans hdist.le
    have h2 : u ρ - 1 = (cvec K R ρ - c₀ ρ) / c₀ ρ := by
      rw [hu]; field_simp
    rw [h2, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have h3 : (c₀ ρ)⁻¹ ≤ C := by
      rw [inv_le_comm₀ h0 hCpos]; exact (hc₀.1 ρ).2.1
    have h4 : 1 ≤ C * c₀ ρ := by
      have := mul_le_mul_of_nonneg_right h3 h0.le
      rwa [inv_mul_cancel₀ h0.ne'] at this
    calc |cvec K R ρ - c₀ ρ| ≤ η / (|C| + 1) := h1
      _ ≤ η / (|C| + 1) * (C * c₀ ρ) := le_mul_of_one_le_right (by positivity) h4
      _ = η * (C / (|C| + 1)) * c₀ ρ := by ring
      _ ≤ η * 1 * c₀ ρ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hη.le) h0.le
          rw [div_le_one (by positivity)]
          linarith [le_abs_self C]
      _ = η * c₀ ρ := by ring
  have hset : mulSet K (cvec K R) 𝒟 = mulSet K c₀ (mulSet K u 𝒟) := by
    rw [← mulSet_mul]
    congr 1
    funext ρ
    rw [hu]
    exact (div_mul_cancel₀ _ (hc₀.1 ρ).1.ne').symm
  obtain ⟨hs1, hs2⟩ := hsand u hu1
  obtain ⟨h𝒟m, h𝒟p⟩ := hsand (fun _ => 1) (fun ρ => by simp [hη.le])
  rw [mulSet_one] at h𝒟m h𝒟p
  have hpos : ∀ ρ, 0 < c₀ ρ := fun ρ => (hc₀.1 ρ).1
  have hfinp : (dilSet K 𝔞 𝒩 (xR K R) (mulSet K c₀ 𝒟p) Ω).Finite :=
    dilSet_finite K 𝔞 _ hx1 Ω (isCell_placeBounded K (hG2 𝒟p hp c₀ hpos).1)
  have hsubp : dilSet K 𝔞 𝒩 (xR K R) (mulSet K (cvec K R) 𝒟) Ω ⊆
      dilSet K 𝔞 𝒩 (xR K R) (mulSet K c₀ 𝒟p) Ω := by
    rw [hset]; exact dilSet_mono K 𝔞 _ _ Ω (mulSet_mono K c₀ hs2)
  have hsubm : dilSet K 𝔞 𝒩 (xR K R) (mulSet K c₀ 𝒟m) Ω ⊆
      dilSet K 𝔞 𝒩 (xR K R) (mulSet K (cvec K R) 𝒟) Ω := by
    rw [hset]; exact dilSet_mono K 𝔞 _ _ Ω (mulSet_mono K c₀ hs1)
  have hNp : ((dilSet K 𝔞 𝒩 (xR K R) (mulSet K (cvec K R) 𝒟) Ω).ncard : ℝ) ≤
      ((dilSet K 𝔞 𝒩 (xR K R) (mulSet K c₀ 𝒟p) Ω).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsubp hfinp
  have hNm : ((dilSet K 𝔞 𝒩 (xR K R) (mulSet K c₀ 𝒟m) Ω).ncard : ℝ) ≤
      ((dilSet K 𝔞 𝒩 (xR K R) (mulSet K (cvec K R) 𝒟) Ω).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsubm (hfinp.subset hsubp)
  have hxx : x₀ c₀ ≤ xR K R := by
    refine le_trans ?_ ((le_max_right _ _).trans hx)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |x₀ c|)
      (fun _ _ => abs_nonneg _) (hTfin.mem_toFinset.2 hc₀T))
  obtain ⟨he1, he2⟩ := hx₀ c₀ hc₀T (xR K R) hxx
  have hvp_fin : volume 𝒟p ≠ ⊤ := (placeBounded_volume_lt_top K (isCell_placeBounded K hp)).ne
  have hv1 : (volume 𝒟m).toReal ≤ (volume 𝒟).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top hvp_fin (measure_mono h𝒟p)) (measure_mono h𝒟m)
  have hv2 : (volume 𝒟).toReal ≤ (volume 𝒟p).toReal :=
    ENNReal.toReal_mono hvp_fin (measure_mono h𝒟p)
  rw [normsInOf_eq_dilSet K 𝔞 𝒩 hR]
  set s := sa (xR K R)
  set vm := (volume 𝒟m).toReal
  set vp := (volume 𝒟p).toReal
  set v := (volume 𝒟).toReal
  have hP : 0 ≤ w * β * s := mul_nonneg hwβ hs
  have e1 : w * vp * β * s - w * v * β * s = w * β * s * (vp - v) := by ring
  have e2 : w * v * β * s - w * vm * β * s = w * β * s * (v - vm) := by ring
  have b1 : w * β * s * (vp - v) ≤ ε / 2 * s := by
    calc w * β * s * (vp - v) ≤ w * β * s * ε₁ := mul_le_mul_of_nonneg_left (by linarith) hP
      _ = w * β * ε₁ * s := by ring
      _ ≤ ε / 2 * s := mul_le_mul_of_nonneg_right hε₁le hs
  have b2 : w * β * s * (v - vm) ≤ ε / 2 * s := by
    calc w * β * s * (v - vm) ≤ w * β * s * ε₁ := mul_le_mul_of_nonneg_left (by linarith) hP
      _ = w * β * ε₁ * s := by ring
      _ ≤ ε / 2 * s := mul_le_mul_of_nonneg_right hε₁le hs
  rw [abs_le] at he1 he2 ⊢
  constructor <;> linarith [he1.1, he2.2]

/-! ## 3. Step 2 of the proof: from `N(K^×) ∩ 𝔫₀` to `𝒩_𝔞` -/

/-- **(P) Step 2 of the proof of Theorem `nc:thm:EQ`** (Lemma `nc:lem:integral`, `nc:eq:group`,
Lemma `nc:lem:G0`(c)): the elements of `N(K^×) ∩ 𝔫₀ ∩ λ𝒟` that are not norms of elements of `𝔞`
number `o(λ^g/√(log λ))` (the paper: `O(λ^g (log λ)^{-1/2-κ₀})`). -/
def IntegralityDefect : Prop :=
  ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ((dilSet K 𝔞 (normK K \ normSetA K 𝔞) x 𝒟 Set.univ).ncard : ℝ) ≤ ε * sa x

/-- `nc:eq:EQdil` for `𝒩_𝔞` from `nc:eq:EQdil` for `N(K^×)` and Step 2. -/
theorem eqDil_normSetA (h1 : EQDil K 𝔞 (normK K)) (h2 : IntegralityDefect K 𝔞) :
    EQDil K 𝔞 (normSetA K 𝔞) := by
  intro M Ω 𝒟 hM hΩ hlev h𝒟 ε hε
  obtain ⟨x₁, hx₁⟩ := h1 M Ω 𝒟 hM hΩ hlev h𝒟 (ε / 2) (by positivity)
  obtain ⟨x₂, hx₂⟩ := h2 𝒟 h𝒟 (ε / 2) (by positivity)
  refine ⟨max 1 (max x₁ x₂), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx)
  have hb := isCell_placeBounded K h𝒟
  have hfin : (dilSet K 𝔞 (normK K) x 𝒟 Ω).Finite := dilSet_finite K 𝔞 _ hx0 Ω hb
  have hunion : dilSet K 𝔞 (normK K) x 𝒟 Ω ⊆
      dilSet K 𝔞 (normSetA K 𝔞) x 𝒟 Ω ∪ dilSet K 𝔞 (normK K \ normSetA K 𝔞) x 𝒟 Set.univ := by
    rintro ν ⟨h, ν', h3, h4, h5⟩
    by_cases hν : ν ∈ normSetA K 𝔞
    · exact Or.inl ⟨hν, ν', h3, h4, h5⟩
    · exact Or.inr ⟨⟨h, hν⟩, ν', h3, h4, trivial⟩
  have hsub : dilSet K 𝔞 (normSetA K 𝔞) x 𝒟 Ω ⊆ dilSet K 𝔞 (normK K) x 𝒟 Ω := by
    rintro ν ⟨h, ν', h3, h4, h5⟩
    exact ⟨normSetA_subset_normK K 𝔞 h, ν', h3, h4, h5⟩
  have hle1 : ((dilSet K 𝔞 (normSetA K 𝔞) x 𝒟 Ω).ncard : ℝ) ≤
      ((dilSet K 𝔞 (normK K) x 𝒟 Ω).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hle2 : ((dilSet K 𝔞 (normK K) x 𝒟 Ω).ncard : ℝ) ≤
      ((dilSet K 𝔞 (normSetA K 𝔞) x 𝒟 Ω).ncard : ℝ) +
        ((dilSet K 𝔞 (normK K \ normSetA K 𝔞) x 𝒟 Set.univ).ncard : ℝ) := by
    have hf2 : (dilSet K 𝔞 (normK K \ normSetA K 𝔞) x 𝒟 Set.univ).Finite :=
      dilSet_finite K 𝔞 _ hx0 _ hb
    have := (Set.ncard_le_ncard hunion ((hfin.subset hsub).union hf2)).trans
      (Set.ncard_union_le _ _)
    exact_mod_cast this
  have ha := hx₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hb' := hx₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  rw [abs_le] at ha ⊢
  constructor <;> linarith [ha.1, ha.2]

/-! ## 4. The embeddings of `K` above an embedding of `F`; `x(R) = ∏_ρ X_ρ^{n_ρ}` -/

theorem incl_relTrace (z : K.K) : incl K (relTrace K z) = z + tau K z := Subtype.ext rfl

/-- The two embeddings of `K` above an embedding `φ` of `F` are `σ_φ` and `σ_φ ∘ τ`. -/
theorem emb_eq_ext_or (σ : K.K →+* ℂ) :
    σ = extEmb K (σ.comp (incl K)) ∨ σ = extEmb' K (σ.comp (incl K)) := by
  set φ := σ.comp (incl K) with hφ
  set e := extEmb K φ with he'
  have he : ∀ a : K.F, e (incl K a) = σ (incl K a) := fun a => by
    exact congrArg (fun f : K.F →+* ℂ => f a) (extEmb_comp K φ)
  have hz : ∀ z, σ z = e z ∨ σ z = e (tau K z) := by
    intro z
    have h1 := he (relTrace K z)
    have h2 := he (relNorm K z)
    rw [incl_relTrace, map_add, map_add] at h1
    rw [incl_relNorm, map_mul, map_mul] at h2
    have h3 : σ (tau K z) = e z + e (tau K z) - σ z := by linear_combination -h1
    rw [h3] at h2
    have : (σ z - e z) * (σ z - e (tau K z)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  by_cases hA : ∀ z, σ z = e z
  · exact Or.inl (RingHom.ext hA)
  · right
    push Not at hA
    obtain ⟨a, ha⟩ := hA
    refine RingHom.ext fun b => ?_
    show σ b = e (tau K b)
    by_contra hb
    have hb' : σ b = e b := (hz b).resolve_right hb
    have ha' : σ a = e (tau K a) := (hz a).resolve_left ha
    rcases hz (a + b) with h | h
    · rw [map_add, map_add, hb'] at h; exact ha (add_right_cancel h)
    · rw [map_add, map_add, map_add, ha'] at h; exact hb (add_left_cancel h)

theorem extEmb_ne (φ : K.F →+* ℂ) : extEmb K φ ≠ extEmb' K φ := by
  intro h
  obtain ⟨z, hz, hzim⟩ := K.not_real
  have h1 : extEmb K φ ⟨z, hz⟩ = extEmb K φ (tau K ⟨z, hz⟩) :=
    congrArg (fun f : K.K →+* ℂ => f ⟨z, hz⟩) h
  have h2 : (⟨z, hz⟩ : K.K) = tau K ⟨z, hz⟩ := (extEmb K φ).injective h1
  have h3 : z = (starRingEnd ℂ) z := congrArg Subtype.val h2
  exact hzim (Complex.conj_eq_iff_im.1 h3.symm)

theorem extEmb'_comp (φ : K.F →+* ℂ) : (extEmb' K φ).comp (incl K) = φ := by
  refine RingHom.ext fun a => ?_
  show extEmb K φ (tau K (incl K a)) = φ a
  rw [tau_incl]
  exact congrArg (fun f : K.F →+* ℂ => f a) (extEmb_comp K φ)

theorem xR_eq_prod_emb (R : (K.K →+* ℂ) → ℝ) :
    xR K R = ∏ φ : K.F →+* ℂ, R (extEmb K φ) * R (extEmb' K φ) := by
  unfold xR
  rw [← Finset.prod_fiberwise Finset.univ (fun σ : K.K →+* ℂ => σ.comp (incl K)) R]
  refine Finset.prod_congr rfl fun φ _ => ?_
  have : (Finset.univ.filter fun σ : K.K →+* ℂ => σ.comp (incl K) = φ)
      = {extEmb K φ, extEmb' K φ} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro rfl; exact emb_eq_ext_or K σ
    · rintro (rfl | rfl)
      · exact extEmb_comp K φ
      · exact extEmb'_comp K φ
  rw [this, Finset.prod_pair (extEmb_ne K φ)]

theorem prodExt_conj {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (φ : K.F →+* ℂ) :
    R (extEmb K (ComplexEmbedding.conjugate φ)) * R (extEmb' K (ComplexEmbedding.conjugate φ))
      = R (extEmb K φ) * R (extEmb' K φ) := by
  set σ : K.K →+* ℂ := ComplexEmbedding.conjugate (extEmb K φ) with hσ
  have hcomp : σ.comp (incl K) = ComplexEmbedding.conjugate φ := by
    refine RingHom.ext fun a => ?_
    show (starRingEnd ℂ) (extEmb K φ (incl K a)) = (starRingEnd ℂ) (φ a)
    rw [show extEmb K φ (incl K a) = φ a from
      congrArg (fun f : K.F →+* ℂ => f a) (extEmb_comp K φ)]
  have h := emb_eq_ext_or K σ
  rw [hcomp] at h
  have hτ : ∀ ψ : K.F →+* ℂ, (extEmb' K ψ).comp (tau K).toRingHom = extEmb K ψ := by
    intro ψ
    refine RingHom.ext fun z => ?_
    show extEmb K ψ (tau K (tau K z)) = extEmb K ψ z
    rw [tau_tau]
  have hσ' : σ.comp (tau K).toRingHom = ComplexEmbedding.conjugate (extEmb' K φ) := rfl
  rcases h with h | h
  · have h2 : extEmb' K (ComplexEmbedding.conjugate φ)
        = ComplexEmbedding.conjugate (extEmb' K φ) := by
      rw [← hσ', h]; rfl
    rw [← h, h2, hσ, hR.2, hR.2]
  · have h2 : extEmb K (ComplexEmbedding.conjugate φ)
        = ComplexEmbedding.conjugate (extEmb' K φ) := by
      rw [← hσ', h, hτ]
    rw [← h, h2, hσ, hR.2, hR.2, mul_comm]

/-- `x(R) = ∏_ρ X_ρ(R)^{n_ρ}`. -/
theorem xR_eq_prod_Xrad {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    ∏ ρ : InfinitePlace K.F, Xrad K R ρ ^ ρ.mult = xR K R := by
  rw [xR_eq_prod_emb, ← Finset.prod_fiberwise Finset.univ (fun φ : K.F →+* ℂ => mk φ)]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [← card_filter_mk_eq ρ, ← Finset.prod_const]
  refine (Finset.prod_congr rfl fun φ hφ => ?_).symm
  have hφ' : mk φ = ρ := (Finset.mem_filter.1 hφ).2
  show R (extEmb K φ) * R (extEmb' K φ) = R (extEmb K ρ.embedding) * R (extEmb' K ρ.embedding)
  rw [← hφ']
  rcases embedding_mk_eq φ with h | h
  · rw [h]
  · rw [h, prodExt_conj K hR]

/-- The shapes of balanced radii lie in the compact set `𝔛` of Step 3 (`nc:eq:balanced`). -/
theorem cvec_mem_normalizedIn (cK : ℝ) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (hb : IsBalanced K cK R) : cvec K R ∈ NormalizedIn K (cK ^ 2) := by
  have hx := xR_pos K hR
  set ϱ : ℝ := xR K R ^ (1 / (K.degree : ℝ)) with hϱ
  have hϱpos : 0 < ϱ := Real.rpow_pos_of_pos hx _
  have hlam : lam K (xR K R) = ϱ * ϱ := by
    rw [lam, hϱ, ← Real.rpow_add hx]; congr 1; ring
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (K.K →+* ℂ))
  have hcK : 0 < cK := by
    by_contra h
    have h1 := (hb σ₀).2
    have h2 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hϱpos.le
    linarith [hR.1 σ₀]
  refine ⟨fun ρ => ?_, ?_⟩
  · have h1 := hb (extEmb K ρ.embedding)
    have h2 := hb (extEmb' K ρ.embedding)
    refine ⟨div_pos (mul_pos (hR.1 _) (hR.1 _)) (lam_pos K hx), ?_, ?_⟩
    · rw [cvec, hlam, le_div_iff₀ (by positivity)]
      calc (cK ^ 2)⁻¹ * (ϱ * ϱ) = (cK⁻¹ * ϱ) * (cK⁻¹ * ϱ) := by rw [← inv_pow]; ring
        _ ≤ R (extEmb K ρ.embedding) * R (extEmb' K ρ.embedding) :=
            mul_le_mul h1.1 h2.1 (by positivity) (hR.1 _).le
    · rw [cvec, hlam, div_le_iff₀ (by positivity)]
      calc R (extEmb K ρ.embedding) * R (extEmb' K ρ.embedding)
          ≤ (cK * ϱ) * (cK * ϱ) := mul_le_mul h1.2 h2.2 (hR.1 _).le (by positivity)
        _ = cK ^ 2 * (ϱ * ϱ) := by ring
  · have e : ∏ ρ : InfinitePlace K.F, cvec K R ρ ^ ρ.mult
        = (∏ ρ : InfinitePlace K.F, Xrad K R ρ ^ ρ.mult) /
          ∏ ρ : InfinitePlace K.F, lam K (xR K R) ^ ρ.mult := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [cvec, div_pow]
    rw [e, xR_eq_prod_Xrad K hR, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, lam,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have hg : (0 : ℝ) < Module.finrank ℚ K.F := by
      exact_mod_cast Module.finrank_pos
    have : 2 / (K.degree : ℝ) * (Module.finrank ℚ K.F : ℝ) = 1 := by
      rw [CField.degree, PartIII.finrank_K_eq]; push_cast; field_simp
    rw [this, Real.rpow_one, div_self hx.ne']

end

end EQ
end PartIV
end ArithmeticRigidity
