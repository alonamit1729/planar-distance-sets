/-
Lemma 14.1 of Price's manuscript (Hexagon 2612.03581v1), "Affine correlations on products of
finite fields", as a statement, in the uniform form in which test 2 of Section 15.2 uses it.

Section 14: "Here all asymptotics are along sequences, `P → ∞`, with fixed `m`. Let `F_i` be finite
fields of distinct characteristics `p_i` in `[P, P^{1.1}]`, `1 ≤ i ≤ m`. Write `R = ∏_i F_i`,
`G = ∏_i Aff(F_i)`, with nonzero slopes. Use counting measure unless an average is indicated. For
a function `a` on `R` let `a_J` denote its marginal sum on coordinates `J ⊆ [m]`, and put
`q_J = ∏_{i∈J} p_i`. Projections of an affine map are denoted by `g_J`. The action of `g` on
functions is `(ga)(x) = a(g^{−1}x)`.

Lemma 14.1 (Affine correlations on products of finite fields). Let `P^{0.8} ≤ r ≤ P^{2m}`. Let
`a, b ≥ 0` satisfy the following bounds, displayed for `a` and required for both.
  `‖a‖₁ ≤ rP^{o(1)}, ‖a‖_∞ ≤ P^{o(1)}, ‖a_{{i}}‖_∞ ≤ rP^{−1+o(1)}, ‖a_{[m]∖{i}}‖_∞ ≤ p_iP^{o(1)}.`
                                                                                         (14.1)
Write `M_J(g) = ⟨g_J a_J, b_J⟩`, `M = M_{[m]}`. For `η = P^{−o(1)}`, `0 < η ≤ 1`, the number of
maps satisfying
  `M(g) ≥ ηr,   M_J(g) ≤ 10^{−2m} q_{[m]∖J} M(g)   (J ⊊ [m])`                          (14.2)
is at most `rP^{o(1)}`. The empty projection is included. Thus its correlation is `‖a‖₁‖b‖₁`, with
no dependence on the map. The asymptotic upper bound means that for every fixed `δ > 0`, along any
sequence satisfying the hypotheses, fewer than `rP^δ` maps qualify for all sufficiently large `P`.
The degrees of the finite fields may vary with `P`."

THIS FILE (Claude):
* `corr J g a b`: the correlation `M_J(g) = ⟨g_J a_J, b_J⟩`, written as the weight `a(x)b(y)` of
  the pairs `(x, y)` with `g_i(x_i) = y_i` at every `i ∈ J` (for `J` all coordinates this is
  `∑_x a(x)b(gx) = ⟨ga, b⟩`; for `J = ∅` it is `‖a‖₁‖b‖₁`).
* `CorrBounds a r P X`: the bounds (14.1) with the loss `P^{o(1)}` replaced by `X`: `a ≥ 0`,
  `‖a‖₁ ≤ rX`, `‖a‖_∞ ≤ X`, the marginal sums on one coordinate at most `rX/P` and on all
  coordinates but one, `i`, at most `p_iX`.
* `CorrMap a b m η r g`: the map `g` has nonzero slopes and satisfies (14.2).
* `AffCorrAt m δ κ P₀`, `AffineCorrelations`: **Lemma 14.1** in uniform form: for every `m` and
  `δ > 0` there are `κ > 0` and `P₀` such that for `P ≥ P₀`, fields as above,
  `P^{0.8} ≤ r ≤ P^{2m}`, arrays with the bounds (14.1) for the loss `X = P^κ` and
  `P^{−κ} ≤ η ≤ 1`, every finite set of maps satisfying (14.2) has fewer than `rP^δ` elements.
  This is equivalent to the asymptotic form of the manuscript: along a sequence whose losses
  `P^{o(1)}` and `η^{−1}` are eventually below `P^κ`, the uniform form applies; and if the
  uniform form failed for some `m` and `δ`, counterexamples for `κ = 1/k` and `P ≥ k` would form a
  sequence contradicting the lemma. It is proved from Tao's theorem (`TaoBSG`) in
  `AffineCorrProof.lean` (`affineCorrelations_of_taoBSG`).
* `CorrBounds.mono`, `AffCorrAt.mono`: a smaller loss exponent and a later start keep the lemma.
-/
import ArithmeticRigidity.Defs

open Finset

namespace ArithmeticRigidity.AssertionB

section Correlations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- **The correlation `M_J(g) = ⟨g_J a_J, b_J⟩` of Section 14**: the weight `a(x)b(y)` of the pairs
of points with `g_i(x_i) = y_i` at every coordinate `i ∈ J`, where `g_i(z) = μ_i z + τ_i` for
`g_i = (μ_i, τ_i)`. -/
noncomputable def corr (J : Finset ι) (g : ∀ i, F i × F i) (a b : (∀ i, F i) → ℝ) : ℝ :=
  ∑ x, ∑ y, if ∀ i ∈ J, (g i).1 * x i + (g i).2 = y i then a x * b y else 0

/-- **The bounds (14.1)** on an array `a` with the loss `X` in place of `P^{o(1)}`: `a ≥ 0`,
`‖a‖₁ ≤ rX`, `‖a‖_∞ ≤ X`, `‖a_{{i}}‖_∞ ≤ rX/P` and `‖a_{[m]∖{i}}‖_∞ ≤ p_iX`. -/
def CorrBounds (a : (∀ i, F i) → ℝ) (r P X : ℝ) : Prop :=
  (∀ x, 0 ≤ a x) ∧ ∑ x, a x ≤ r * X ∧ (∀ x, a x ≤ X) ∧
    (∀ (i : ι) (t : F i), ∑ x ∈ univ.filter (fun x : ∀ i, F i => x i = t), a x ≤ r * X / P) ∧
    ∀ (i : ι) (v : ∀ i, F i),
      ∑ x ∈ univ.filter (fun x : ∀ i, F i => ∀ j, j ≠ i → x j = v j), a x ≤
        (ringChar (F i) : ℝ) * X

/-- **The maps of (14.2)**: nonzero slopes, `M(g) ≥ ηr` and `M_J(g) ≤ 10^{−2m}q_{[m]∖J}M(g)` for
every proper `J`, the empty one included. -/
def CorrMap (a b : (∀ i, F i) → ℝ) (m : ℕ) (η r : ℝ) (g : ∀ i, F i × F i) : Prop :=
  (∀ i, (g i).1 ≠ 0) ∧ η * r ≤ corr univ g a b ∧
    ∀ J ⊂ (univ : Finset ι),
      corr J g a b ≤ (100 : ℝ)⁻¹ ^ m * (∏ i ∈ univ \ J, (ringChar (F i) : ℝ)) * corr univ g a b

end Correlations

/-- **Lemma 14.1 for `m` fields and the exponent `δ`**, with the loss exponent `κ` and the start
`P₀`: for `P ≥ P₀`, finite fields `F_1, …, F_m` of distinct characteristics in `[P, P^{1.1}]`,
`P^{0.8} ≤ r ≤ P^{2m}`, arrays `a, b` with the bounds (14.1) for the loss `P^κ` and
`P^{−κ} ≤ η ≤ 1`, fewer than `rP^δ` maps satisfy (14.2). -/
def AffCorrAt (m : ℕ) (δ κ P₀ : ℝ) : Prop :=
  ∀ P : ℝ, P₀ ≤ P →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = m →
    ∀ (F : ι → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)],
    (∀ i, P ≤ ringChar (F i) ∧ (ringChar (F i) : ℝ) ≤ P ^ (11 / 10 : ℝ)) →
    Function.Injective (fun i => ringChar (F i)) →
    ∀ r : ℝ, P ^ (4 / 5 : ℝ) ≤ r → r ≤ P ^ (2 * m : ℝ) →
    ∀ a b : (∀ i, F i) → ℝ, CorrBounds a r P (P ^ κ) → CorrBounds b r P (P ^ κ) →
    ∀ η : ℝ, P ^ (-κ) ≤ η → η ≤ 1 →
    ∀ S : Finset (∀ i, F i × F i), (∀ g ∈ S, CorrMap a b m η r g) →
      (#S : ℝ) < r * P ^ δ

/-- **Lemma 14.1 of the manuscript** (affine correlations on products of finite fields), in
uniform form: for every `m` and `δ > 0` there are `κ > 0` and `P₀` with `AffCorrAt m δ κ P₀`.
Proved from Tao's theorem in `AffineCorrProof.lean` (`affineCorrelations_of_taoBSG`). -/
def AffineCorrelations : Prop :=
  ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∃ P₀ : ℝ, AffCorrAt m δ κ P₀

section Mono

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ i, Field (F i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- The bounds (14.1) with a smaller loss imply those with a larger one. -/
theorem CorrBounds.mono {a : (∀ i, F i) → ℝ} {r P X X' : ℝ} (hr : 0 ≤ r) (hP : 0 < P)
    (h : CorrBounds a r P X) (hX : X ≤ X') : CorrBounds a r P X' := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_left hX hr), fun x => (h2 x).trans hX,
    fun i t => (h3 i t).trans ?_, fun i v => (h4 i v).trans ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hr) hP.le
  · exact mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)

end Mono

/-- **Lemma 14.1 with a smaller loss exponent and a later start**: hypotheses with the loss `P^κ'`,
`κ' ≤ κ`, are stronger than those with `P^κ` once `P ≥ 1`. -/
theorem AffCorrAt.mono {m : ℕ} {δ κ κ' P₀ P₀' : ℝ} (h : AffCorrAt m δ κ P₀) (hκ : κ' ≤ κ)
    (hP₀ : P₀ ≤ P₀') (h1 : 1 ≤ P₀') : AffCorrAt m δ κ' P₀' := by
  intro P hP ι _ _ hm F _ _ _ hchar hinj r hr1 hr2 a b ha hb η hη1 hη2 S hS
  have hP1 : 1 ≤ P := h1.trans hP
  have hP0 : 0 < P := by linarith
  have hr0 : 0 ≤ r := le_trans (Real.rpow_nonneg hP0.le _) hr1
  have hX : P ^ κ' ≤ P ^ κ := Real.rpow_le_rpow_of_exponent_le hP1 hκ
  exact h P (hP₀.trans hP) ι hm F hchar hinj r hr1 hr2 a b (ha.mono hr0 hP0 hX)
    (hb.mono hr0 hP0 hX) η ((Real.rpow_le_rpow_of_exponent_le hP1 (neg_le_neg hκ)).trans hη1)
    hη2 S hS

end ArithmeticRigidity.AssertionB
