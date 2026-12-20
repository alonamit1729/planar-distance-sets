/-
# Part IV, Proposition `nc:prop:onecell`: the fields `weak`, `step2`, `step3` of `EQO.Chain`

Paper: `hexagon/part4.tex`, Lemma `nc:lem:weak`, `nc:eq:group`, Lemma `nc:lem:G0`, Steps 2 and 3 of
the proof of Proposition `nc:prop:onecell` (lines 905 to 1126).

## Result

`chain_weak_step2_step3_of` (axioms `propext`, `Classical.choice`, `Quot.sound`): the three fields
`weak`, `step2`, `step3` of `EQO.Chain K 𝔞` from the hypotheses below; `chain_of`: `Chain K 𝔞`.

Proved here:
* `step3Limits_of : WeakTrunc K 𝔞 → TailsZ K 𝔞 → Step3Limits K 𝔞`: Step 3 up to "Comparing" is
  the truncation `ζ₀ → 0` (`EQW.trunc_limit`): the integrals `I(ζ₀) = ∫ G_1 1[ζ ≥ ζ₀] d𝗆` converge
  because the tails of the count of all lattice points are uniformly small, and the limit is
  `I_𝒟`. No integral is formed in Lean.
* `twistNegligible_of : TwistTrunc K 𝔞 → TailsZ K 𝔞 → TwistNegligible K 𝔞`: Step 2 from its
  truncated form; the tail is bounded by the number of `ν` with `𝔪_ν ∈ S` (`|φ η_J| ≤ 1`).
* `ncard_split`, `twist_split`: the splitting of `𝒟` at `|N t| = ζ` (`truncSet`, `lowSet`).

## Modelling

`𝕋_F` is not constructed. The function `G_{h₀}(θ(𝔪), N𝔪/y)` of `nc:eq:group` is used through the
left side of `nc:eq:group` only: the part `ζ ≥ ζ₀` of `∑_𝔪 Ξ(𝔪) G_{h₀}(θ(𝔪), N𝔪/y)` is the sum
over the `ν ∈ 𝔫₀ ∩ λ𝒟` with `|N(ν/λ)| ≥ ζ₀ D₀` (`ν/λ ∈ truncSet 𝒟 (ζ₀ D₀)`), and the part
`ζ < ζ₀` the sum over `ν/λ ∈ lowSet 𝒟 (ζ₀ D₀)`. So the three hypotheses are statements about
elements of `𝔫₀` in subsets of the dilated cell.

## Hypotheses (all (P))

* `WeakTrunc K 𝔞`: Lemma `nc:lem:weak`(i), (iii) for `f = G_1 1[ζ ≥ ζ₀]` (general form of the
  lemma, Lemma `nc:lem:G0`(b), `nc:eq:group`). The general form of Lemma `nc:lem:weak` follows from
  `LemWeak` (characters) by (SW) and the sandwich: `EQWSandwich.lean` proves both in abstract form.
* `TwistTrunc K 𝔞`: Step 2 for `G_{α_∞} 1[ζ ≥ ζ₀]` (Lemma `nc:lem:char`(i), (ii), Lemma
  `nc:lem:dirichlet`(b), Lemma `nc:lem:weak`(ii) in general form, Lemma `nc:lem:G0`(b)).
* `TailsZ K 𝔞`: Lemma `nc:lem:G0`(a), (c) with `ζ₀ < 1`, for `S_a` and for all ideals
  (`EQS.tails` is the case `ζ₀ = 1`; its proof by shells should extend), with Lemma
  `nc:lem:dirichlet`(a), (c) for the hypothesis of (c).
* and those of `EQWWeak.lean`: `TildeExists`, `WeakDich`, `ChiSgn`, `SgnNe`.

In `chain_weak_step2_step3_of` each hypothesis is taken in the form "from the lemmas the paper
derives it from", so that no hypothesis is stronger than the corresponding step of the paper.

## ISSUES

1. Step 3 (line 1117): "By Lemma `nc:lem:weak`(i), Lemma `nc:lem:G0` and the same truncation": the
   truncation needs that `∫ G_1 1[ζ ≥ ζ₀] d𝗆 → I_𝒟 < ∞` as `ζ₀ → 0`. This follows from Lemma
   `nc:lem:G0`(a) (`G_1 ≤ C (1 + log(1/ζ))^g` is integrable); in `step3Limits_of` it comes out of
   the tail bound for all ideals instead (`trunc_limit`), so `I_𝒟 < ∞` is not a separate input.
2. Step 3 uses the tail bound twice with the same `ζ₀`: for `S_a` (`β' = 1/2`) and for all ideals
   of `𝒞` (`β' = 0`); Step 2 uses it for `𝒜 = S ∩ 𝒞` (`V = ∅`), although the sum is over `S_a`.
   Both are covered by `TailsZ`. Uniformity in the cell or in `(V, a)` is not needed.
3. Lemma `nc:lem:G0`(c): the second term `C₁ √y (log y)^g` is `o(y/√(log y))` for fixed `ζ₀`, so
   for large `y` the bound is `2 C₁ C₀ ζ₀ (1 + log(1/ζ₀))^g y (log y)^{-β'}`; `TailsZ` is stated in
   this form (`δ(ζ) → 0`).
4. `EQO.TwistNegligible` and `EQO.Step3Limits` have no hypothesis `𝔞 ≠ 0`; for `𝔞 = 0` both hold
   trivially (no `ν ∈ 𝔫₀ ∩ λ𝒟`), proved here.
-/
import ArithmeticRigidity.PartIV.EQWWeak
import ArithmeticRigidity.PartIV.EQWSandwich

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQW

open PartIII EQ EQS EQO

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. Truncation of a cell at `|N t| = ζ` -/

/-- `{t ∈ 𝒟 : |N t| ≥ ζ}` (the part `ζ ≥ ζ₀` of `G_{h₀}`; here `ζ` stands for `ζ₀ D₀`). -/
def truncSet (𝒟 : Set (mixedSpace K.F)) (ζ : ℝ) : Set (mixedSpace K.F) :=
  {t | t ∈ 𝒟 ∧ ζ ≤ mixedEmbedding.norm t}

/-- `{t ∈ 𝒟 : |N t| < ζ}` (the tail). -/
def lowSet (𝒟 : Set (mixedSpace K.F)) (ζ : ℝ) : Set (mixedSpace K.F) :=
  {t | t ∈ 𝒟 ∧ mixedEmbedding.norm t < ζ}

variable {K 𝔞}

theorem placeBounded_mono {𝒟 𝒟' : Set (mixedSpace K.F)} (h : 𝒟' ⊆ 𝒟) (hb : PlaceBounded K 𝒟) :
    PlaceBounded K 𝒟' := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun t ht => hC t (h ht)⟩

theorem dilSet_split (𝒩 : Set K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F)) (ζ : ℝ) :
    dilSet K 𝔞 𝒩 x 𝒟 Set.univ = dilSet K 𝔞 𝒩 x (truncSet K 𝒟 ζ) Set.univ ∪
      dilSet K 𝔞 𝒩 x (lowSet K 𝒟 ζ) Set.univ := by
  ext ν
  constructor
  · rintro ⟨h1, ν', h2, h3, h4⟩
    by_cases h : ζ ≤ mixedEmbedding.norm (dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F ν))
    · exact Or.inl ⟨h1, ν', h2, ⟨h3, h⟩, h4⟩
    · exact Or.inr ⟨h1, ν', h2, ⟨h3, not_le.1 h⟩, h4⟩
  · rintro (⟨h1, ν', h2, h3, h4⟩ | ⟨h1, ν', h2, h3, h4⟩)
    · exact ⟨h1, ν', h2, h3.1, h4⟩
    · exact ⟨h1, ν', h2, h3.1, h4⟩

theorem dilSet_disjoint (𝒩 : Set K.F) (x : ℝ) (𝒟 : Set (mixedSpace K.F)) (ζ : ℝ) :
    Disjoint (dilSet K 𝔞 𝒩 x (truncSet K 𝒟 ζ) Set.univ)
      (dilSet K 𝔞 𝒩 x (lowSet K 𝒟 ζ) Set.univ) := by
  rw [Set.disjoint_left]
  rintro ν ⟨-, -, -, h3, -⟩ ⟨-, -, -, h3', -⟩
  exact absurd h3.2 (not_le.2 h3'.2)

/-- `#(𝒩 ∩ λ𝒟) = #(𝒩 ∩ λ𝒟_{≥ζ}) + #(𝒩 ∩ λ𝒟_{<ζ})`. -/
theorem ncard_split (𝒩 : Set K.F) {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    (h𝒟 : PlaceBounded K 𝒟) (ζ : ℝ) :
    ((dilSet K 𝔞 𝒩 x 𝒟 Set.univ).ncard : ℝ) =
      ((dilSet K 𝔞 𝒩 x (truncSet K 𝒟 ζ) Set.univ).ncard : ℝ) +
        ((dilSet K 𝔞 𝒩 x (lowSet K 𝒟 ζ) Set.univ).ncard : ℝ) := by
  rw [dilSet_split 𝒩 x 𝒟 ζ, Set.ncard_union_eq (dilSet_disjoint 𝒩 x 𝒟 ζ)
    (dilSet_finite K 𝔞 𝒩 hx _ (placeBounded_mono (fun t ht => ht.1) h𝒟))
    (dilSet_finite K 𝔞 𝒩 hx _ (placeBounded_mono (fun t ht => ht.1) h𝒟))]
  push_cast
  rfl

variable (K 𝔞)

/-! ## 2. The hypotheses -/

/-- **(P) Lemma `nc:lem:weak`(i), (iii) for `f = G_1 1[ζ ≥ ζ₀]`**, transported to the elements of
`𝔫₀` by `nc:eq:group`: for a cell `𝒟` there is `c > 0` (`c = D₀/N𝔫₀`, `y = c λ^g`) such that for
every `ζ > 0` (the paper's `ζ₀ D₀`) there is `I = I(ζ)` (`= ∫ G_1 1[ζ ≥ ζ₀] d𝗆`) with
`#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| ≥ ζ, 𝔪_ν ∈ S_a} = (d_a b_K (1 + 1[r = 0]) I/h + o(1)) y/√(log y)` and
`#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| ≥ ζ} = (ρ_F I/h + o(1)) y`. (From Lemma `nc:lem:weak`(i), (iii) for
bounded functions with `𝗆`-null set of discontinuities, Lemma `nc:lem:G0`(b), `nc:eq:group`, and
"`G_1` vanishes unless `sgn_E(ϑ) = 1`" when `r = 0`.) -/
def WeakTrunc : Prop :=
  𝔞 ≠ 0 → ∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (𝒟 : Set (mixedSpace K.F)), IsCell K 𝒟 →
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℝ, 0 < ζ → ∃ I : ℝ,
      Tendsto (fun x : ℝ =>
        ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ).ncard : ℝ) *
          (Real.sqrt (Real.log (c * x)) / (c * x))) atTop
        (nhds (dProd K V a * bK K * (if Ram K = ∅ then 2 else 1) / (classNumber K.F : ℝ) * I)) ∧
      Tendsto (fun x : ℝ =>
        ((dilSet K 𝔞 Set.univ x (truncSet K 𝒟 ζ) Set.univ).ncard : ℝ) / (c * x)) atTop
        (nhds (residueF K / (classNumber K.F : ℝ) * I))

/-- **(P) Lemma `nc:lem:G0`(a), (c) (tails), with `nc:eq:group`**, for `𝒜 = S_a` (`β' = 1/2`,
Lemma `nc:lem:dirichlet`(a)) and for all ideals (`β' = 0`, Lemma `nc:lem:dirichlet`(c)): for a
cell `𝒟` there is `δ(ζ) → 0` as `ζ → 0+` (the paper: `δ(ζ) = C ζ (1 + log(1/ζ))^g`) with
`#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| < ζ, 𝔪_ν ∈ S_a} ≤ δ(ζ) λ^g/√(log λ^g)` and
`#{ν ∈ 𝔫₀ ∩ λ𝒟 : |N(ν/λ)| < ζ} ≤ δ(ζ) λ^g` for large `λ`. (`EQS.tails` is the case `ζ₀ = 1`.) -/
def TailsZ : Prop :=
  𝔞 ≠ 0 → ∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (𝒟 : Set (mixedSpace K.F)), IsCell K 𝒟 →
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧ ∀ ζ : ℝ, 0 < ζ → ∀ᶠ x : ℝ in atTop,
      ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (lowSet K 𝒟 ζ) Set.univ).ncard : ℝ) ≤
        δ ζ * sa x ∧
      ((dilSet K 𝔞 Set.univ x (lowSet K 𝒟 ζ) Set.univ).ncard : ℝ) ≤ δ ζ * x

/-- **(P) Step 2 for `G_{α_∞} 1[ζ ≥ ζ₀]`**: if neither `φ η_J` nor `φ η_{Ram ∖ J}` is unramified,
the part `|N(ν/λ)| ≥ ζ` of `Σ(φ η_J)` is `o(λ^g/√(log λ))`, for every `ζ > 0`. (From Lemma
`nc:lem:char`(i) (`α(ν) = ξ(𝔪) ξ(𝔫₀) α_∞(ν¹)`), `nc:eq:group`, Lemma `nc:lem:weak`(ii) for
`f = G_{α_∞} 1[ζ ≥ ζ₀]` (Lemma `nc:lem:G0`(b)), whose hypothesis holds by Lemmas `nc:lem:char`(ii)
and `nc:lem:dirichlet`(b) with `Σ₁ = Σ₂ = V ∪ Ram`.) -/
def TwistTrunc : Prop :=
  ∀ M L : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ν₀ : n0 K 𝔞, NonTail K 𝔞 M L (ν₀ : K.F) →
    ∀ 𝒟 : Set (mixedSpace K.F), IsCell K 𝒟 →
    ∀ (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ) (J J' : Finset (PrimeF K)), Disjoint J J' →
      ((J ∪ J' : Finset (PrimeF K)) : Set (PrimeF K)) = Ram K →
      ¬ Aligned K 𝔞 M N ν₀ φ J → ¬ Aligned K 𝔞 M N ν₀ φ J' →
      ∀ ζ : ℝ, 0 < ζ → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        ‖twist K 𝔞 M N ν₀ x (truncSet K 𝒟 ζ) φ J‖ ≤ ε * sa x

variable {K 𝔞}

/-! ## 3. Step 3 -/

theorem dilSet_zero_empty {𝒩 : Set K.F} {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    (h𝒟 : IsCell K 𝒟) :
    dilSet K (0 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) 𝒩 x 𝒟 Set.univ = ∅ := by
  ext ν
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, ν', rfl, h3, -⟩
  exact (cell_facts K hx h𝒟 h3).1 (n0_zero_eq K _ ν'.2)

theorem sqrt_log_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt (Real.log (c * x)) / (c * x) * sa x ≤ 2 / c := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop c] with x hx hxc
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have h1 : Real.log (c * x) ≤ 4 * Real.log x := by
    rw [Real.log_mul hc.ne' hx0.ne']
    have := Real.log_le_log hc hxc
    linarith
  have h2 : Real.sqrt (Real.log (c * x)) ≤ 2 * Real.sqrt (Real.log x) := by
    calc Real.sqrt (Real.log (c * x)) ≤ Real.sqrt (4 * Real.log x) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt (Real.log x) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hs : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 hl
  unfold sa
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hc]
  nlinarith [mul_pos hc hx0, mul_pos (mul_pos hc hx0) hs]

/-- **Step 3 up to "Comparing"**, from Lemma `nc:lem:weak` applied to `G_1 1[ζ ≥ ζ₀]`
(`WeakTrunc`) and the tails (`TailsZ`): the truncation `ζ₀ → 0`. -/
theorem step3Limits_of (hW : WeakTrunc K 𝔞) (hZ : TailsZ K 𝔞) : Step3Limits K 𝔞 := by
  intro V a 𝒟 h𝒟
  by_cases h𝔞 : 𝔞 = 0
  · subst h𝔞
    refine ⟨1, 0, one_pos, ?_, ?_⟩
    · rw [mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [dilSet_zero_empty hx h𝒟]; simp
    · rw [mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [dilSet_zero_empty hx h𝒟]; simp
  obtain ⟨c, hc, hI⟩ := hW h𝔞 V a 𝒟 h𝒟
  obtain ⟨δ, hδ, hδ'⟩ := hZ h𝔞 V a 𝒟 h𝒟
  choose I hI1 hI2 using hI
  have hpb := isCell_placeBounded K h𝒟
  have hb : 0 < residueF K / (classNumber K.F : ℝ) :=
    div_pos (NumberField.dedekindZeta_residue_pos K.F) (Nat.cast_pos.2 (classNumber_pos K.F))
  have hδ2 : Tendsto (fun ζ => 2 / c * δ ζ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hδ.const_mul (2 / c)
  obtain ⟨I₀, h1, h2⟩ := trunc_limit
    (Y := fun x => ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x 𝒟 Set.univ).ncard : ℝ) *
      (Real.sqrt (Real.log (c * x)) / (c * x)))
    (T := fun x => ((dilSet K 𝔞 Set.univ x 𝒟 Set.univ).ncard : ℝ) / (c * x))
    (Yz := fun ζ x => if 0 < ζ then
      ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (truncSet K 𝒟 ζ) Set.univ).ncard : ℝ) *
        (Real.sqrt (Real.log (c * x)) / (c * x)) else 0)
    (Tz := fun ζ x => if 0 < ζ then
      ((dilSet K 𝔞 Set.univ x (truncSet K 𝒟 ζ) Set.univ).ncard : ℝ) / (c * x) else 0)
    (I := fun ζ => if h : 0 < ζ then I ζ h else 0) hb hδ2
    (fun ζ hζ => by simpa only [hζ, ↓reduceIte, ↓reduceDIte] using hI1 ζ hζ)
    (fun ζ hζ => by simpa only [hζ, ↓reduceIte, ↓reduceDIte] using hI2 ζ hζ)
    (fun ζ hζ => by
      filter_upwards [hδ' ζ hζ, sqrt_log_le hc, eventually_gt_atTop (1 : ℝ)] with x hx hs hx1
      have hx0 : 0 < x := by linarith
      have hsa : 0 < sa x := div_pos hx0 (Real.sqrt_pos.2 (Real.log_pos hx1))
      have hf : 0 ≤ Real.sqrt (Real.log (c * x)) / (c * x) :=
        div_nonneg (Real.sqrt_nonneg _) (mul_pos hc hx0).le
      have hδ0 : 0 ≤ δ ζ := by
        by_contra hneg
        have := hx.1
        have h3 : δ ζ * sa x < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hsa
        have h4 : (0 : ℝ) ≤ ((dilSet K 𝔞 (withIdeal K 𝔞 (Sa K V a)) x (lowSet K 𝒟 ζ)
          Set.univ).ncard : ℝ) := Nat.cast_nonneg _
        linarith
      simp only [hζ, ↓reduceIte]
      rw [ncard_split _ hx0 hpb ζ, add_mul, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hf)]
      calc _ ≤ δ ζ * sa x * (Real.sqrt (Real.log (c * x)) / (c * x)) :=
            mul_le_mul_of_nonneg_right hx.1 hf
        _ = δ ζ * (Real.sqrt (Real.log (c * x)) / (c * x) * sa x) := by ring
        _ ≤ δ ζ * (2 / c) := mul_le_mul_of_nonneg_left hs hδ0
        _ = 2 / c * δ ζ := mul_comm _ _)
    (fun ζ hζ => by
      filter_upwards [hδ' ζ hζ, eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have hcx : 0 < c * x := mul_pos hc hx0
      have hδ0 : 0 ≤ δ ζ := by
        by_contra hneg
        have := hx.2
        have h3 : δ ζ * x < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hx0
        have h4 : (0 : ℝ) ≤ ((dilSet K 𝔞 Set.univ x (lowSet K 𝒟 ζ) Set.univ).ncard : ℝ) :=
          Nat.cast_nonneg _
        linarith
      simp only [hζ, ↓reduceIte]
      rw [ncard_split _ hx0 hpb ζ, add_div, add_sub_cancel_left,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hcx.le), div_le_iff₀ hcx]
      calc _ ≤ δ ζ * x := hx.2
        _ ≤ 2 / c * δ ζ * (c * x) := by
          have : 2 / c * δ ζ * (c * x) = 2 * (δ ζ * x) := by field_simp
          rw [this]; nlinarith [mul_nonneg hδ0 hx0.le])
  exact ⟨c, I₀, hc, h1, h2⟩

/-! ## 4. Step 2 -/

theorem Sa_empty (a : PrimeF K → ℕ) : Sa K ∅ a = SNorm K := by
  ext 𝔪; simp [Sa]

theorem norm_mulChar_le {R : Type*} [CommRing R] [Finite R] (φ : MulChar R ℂ) (r : R) :
    ‖φ r‖ ≤ 1 := by
  by_cases h : IsUnit r
  · obtain ⟨u, rfl⟩ := h
    have h1 : φ (u : R) ^ Nat.card Rˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one h1 Nat.card_pos.ne').le
  · rw [φ.map_nonunit h, norm_zero]; exact zero_le_one

theorem twist_split (M N : ℕ) (ν₀ : K.F) {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    (h𝒟 : PlaceBounded K 𝒟) (ζ : ℝ) (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ) (J : Finset (PrimeF K)) :
    twist K 𝔞 M N ν₀ x 𝒟 φ J = twist K 𝔞 M N ν₀ x (truncSet K 𝒟 ζ) φ J +
      twist K 𝔞 M N ν₀ x (lowSet K 𝒟 ζ) φ J := by
  have hfin : ∀ 𝒟' : Set (mixedSpace K.F), 𝒟' ⊆ 𝒟 →
      {ν | ν ∈ baseSet K 𝔞 x 𝒟' ∧ Rep K 𝔞 M N ν₀ ν}.Finite := fun 𝒟' h =>
    (dilSet_finite K 𝔞 _ hx _ (placeBounded_mono h h𝒟)).subset fun ν hν => hν.1
  have hset : {ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν} =
      {ν | ν ∈ baseSet K 𝔞 x (truncSet K 𝒟 ζ) ∧ Rep K 𝔞 M N ν₀ ν} ∪
        {ν | ν ∈ baseSet K 𝔞 x (lowSet K 𝒟 ζ) ∧ Rep K 𝔞 M N ν₀ ν} := by
    ext ν
    show (ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 (SNorm K)) x 𝒟 Set.univ ∧ _) ↔ _
    rw [dilSet_split _ x 𝒟 ζ]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr h1, h2⟩
  have hdisj : Disjoint {ν | ν ∈ baseSet K 𝔞 x (truncSet K 𝒟 ζ) ∧ Rep K 𝔞 M N ν₀ ν}
      {ν | ν ∈ baseSet K 𝔞 x (lowSet K 𝒟 ζ) ∧ Rep K 𝔞 M N ν₀ ν} :=
    (dilSet_disjoint _ x 𝒟 ζ).mono (fun ν (hν : _ ∧ _) => hν.1) (fun ν (hν : _ ∧ _) => hν.1)
  unfold twist
  rw [hset, finsum_mem_union hdisj (hfin _ fun t ht => ht.1) (hfin _ fun t ht => ht.1)]

theorem norm_twist_le (M N : ℕ) (ν₀ : K.F) {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    (h𝒟 : PlaceBounded K 𝒟) [Finite (RQ K 𝔞 M N ν₀)] (φ : MulChar (RQ K 𝔞 M N ν₀) ℂ)
    (J : Finset (PrimeF K)) :
    ‖twist K 𝔞 M N ν₀ x 𝒟 φ J‖ ≤ ((baseSet K 𝔞 x 𝒟).ncard : ℝ) := by
  have hb : (baseSet K 𝔞 x 𝒟).Finite := dilSet_finite K 𝔞 _ hx _ h𝒟
  have hS : {ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν}.Finite := hb.subset fun ν (hν : _ ∧ _) => hν.1
  unfold twist
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  calc ‖∑ ν ∈ hS.toFinset, φ (gOf K 𝔞 M N ν₀ ν) * etaJ K J ν‖
      ≤ ∑ ν ∈ hS.toFinset, ‖φ (gOf K 𝔞 M N ν₀ ν) * etaJ K J ν‖ := norm_sum_le _ _
    _ ≤ ∑ _ν ∈ hS.toFinset, (1 : ℝ) := Finset.sum_le_sum fun ν _ => by
        rw [norm_mul, norm_etaJ, mul_one]; exact norm_mulChar_le φ _
    _ = (({ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν}).ncard : ℝ) := by
        rw [Finset.sum_const, Set.ncard_eq_toFinset_card _ hS]; simp
    _ ≤ ((baseSet K 𝔞 x 𝒟).ncard : ℝ) := by
        have hsub : {ν | ν ∈ baseSet K 𝔞 x 𝒟 ∧ Rep K 𝔞 M N ν₀ ν} ⊆ baseSet K 𝔞 x 𝒟 :=
          fun ν hν => hν.1
        exact_mod_cast Set.ncard_le_ncard hsub hb

/-- **Step 2**, from its truncated form (`TwistTrunc`) and the tails (`TailsZ` with `V = ∅`,
`𝒜 = S`): the truncation `ζ₀ → 0`. -/
theorem twistNegligible_of (hT : TwistTrunc K 𝔞) (hZ : TailsZ K 𝔞) : TwistNegligible K 𝔞 := by
  intro M L hM
  obtain ⟨N₀, hN₀⟩ := hT M L hM
  refine ⟨N₀, fun N hN ν₀ hν₀ 𝒟 h𝒟 φ J J' hJ hJJ hA hA' ε hε => ?_⟩
  have hpb := isCell_placeBounded K h𝒟
  have hfin : Finite (RQ K 𝔞 M N (ν₀ : K.F)) := finite_RQ K 𝔞 hM N ν₀.2
  by_cases h𝔞 : 𝔞 = 0
  · refine ⟨2, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hsa : 0 ≤ sa x := div_nonneg hx0.le (Real.sqrt_nonneg _)
    have h0 : baseSet K 𝔞 x 𝒟 = ∅ := by
      subst h𝔞
      exact dilSet_zero_empty hx0 h𝒟
    have := norm_twist_le (𝔞 := 𝔞) M N (ν₀ : K.F) hx0 hpb φ J
    rw [h0, Set.ncard_empty, Nat.cast_zero] at this
    exact this.trans (mul_nonneg hε.le hsa)
  obtain ⟨δ, hδ, hδ'⟩ := hZ h𝔞 ∅ (fun _ => 0) 𝒟 h𝒟
  have h1 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), dist (δ ζ) 0 < ε / 2 :=
    Metric.tendsto_nhds.1 hδ _ (by positivity)
  obtain ⟨ζ, hζ1, hζ0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hζ0' : 0 < ζ := hζ0
  obtain ⟨x₁, hx₁⟩ := hN₀ N hN ν₀ hν₀ 𝒟 h𝒟 φ J J' hJ hJJ hA hA' ζ hζ0' (ε / 2) (by positivity)
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.1 ((hδ' ζ hζ0').and (eventually_gt_atTop (1 : ℝ)))
  refine ⟨max x₁ x₂, fun x hx => ?_⟩
  obtain ⟨⟨hlow, -⟩, hx1⟩ := hx₂ x (le_trans (le_max_right _ _) hx)
  have hx0 : 0 < x := by linarith
  have hsa : 0 < sa x := div_pos hx0 (Real.sqrt_pos.2 (Real.log_pos hx1))
  rw [Sa_empty] at hlow
  rw [Real.dist_eq, sub_zero] at hζ1
  have hδζ : δ ζ < ε / 2 := lt_of_le_of_lt (le_abs_self _) hζ1
  rw [twist_split M N _ hx0 hpb ζ]
  calc ‖twist K 𝔞 M N (ν₀ : K.F) x (truncSet K 𝒟 ζ) φ J +
        twist K 𝔞 M N (ν₀ : K.F) x (lowSet K 𝒟 ζ) φ J‖
      ≤ ‖twist K 𝔞 M N (ν₀ : K.F) x (truncSet K 𝒟 ζ) φ J‖ +
        ‖twist K 𝔞 M N (ν₀ : K.F) x (lowSet K 𝒟 ζ) φ J‖ := norm_add_le _ _
    _ ≤ ε / 2 * sa x + δ ζ * sa x :=
        add_le_add (hx₁ x (le_trans (le_max_left _ _) hx))
          ((norm_twist_le M N _ hx0
            (placeBounded_mono (fun t (ht : t ∈ lowSet K 𝒟 ζ) => ht.1) hpb) φ J).trans hlow)
    _ ≤ ε * sa x := by nlinarith

/-! ## 5. The three fields of `EQO.Chain` -/

/-- **The fields `weak`, `step2`, `step3` of `EQO.Chain K 𝔞`** from the hypotheses of
`EQWWeak.lean` (`TildeExists`, `WeakDich`, `ChiSgn`, `SgnNe`) and of this file (`WeakTrunc`,
`TailsZ`, `TwistTrunc`), each in the form in which the paper derives it. -/
theorem chain_weak_step2_step3_of
    (hT : EQLiterature K → TildeExists K)
    (hWD : EQLiterature K → LemHasseB K → LemHasseC K 𝔞 → LemChar K → LemDirichlet K → WeakDich K)
    (hCS : EQLiterature K → LemHasseC K 𝔞 → ChiSgn K) (hSN : SgnNe K)
    (hWT : EQLiterature K → LemDirichlet K → LemWeak K 𝔞 → WeakTrunc K 𝔞)
    (hTZ : LemDirichlet K → TailsZ K 𝔞)
    (hTT : EQLiterature K → LemChar K → LemDirichlet K → LemWeak K 𝔞 → TwistTrunc K 𝔞) :
    (EQLiterature K → LemHasseB K → LemHasseC K 𝔞 → LemChar K → LemDirichlet K → LemWeak K 𝔞) ∧
    (EQLiterature K → LemChar K → LemDirichlet K → LemWeak K 𝔞 → TwistNegligible K 𝔞) ∧
    (EQLiterature K → LemDirichlet K → LemWeak K 𝔞 → Step3Limits K 𝔞) :=
  ⟨fun hL hB hC hCh hD => lemWeak_of (hT hL) (hWD hL hB hC hCh hD) (allDich hCh hD)
      (omegaDet hL.weakApprox) (hCS hL hC) hSN hC hD,
    fun hL hCh hD hW => twistNegligible_of (hTT hL hCh hD hW) (hTZ hD),
    fun hL hD hW => step3Limits_of (hWT hL hD hW) (hTZ hD)⟩

/-- `EQO.Chain K 𝔞` from its four other fields and the hypotheses above. -/
theorem chain_of (hchar : EQLiterature K → LemChar K) (hdir : EQLiterature K → LemDirichlet K)
    (hlat : LatticeCount K 𝔞) (hcm : EQLiterature K → CellMeasureEq K 𝔞)
    (hT : EQLiterature K → TildeExists K)
    (hWD : EQLiterature K → LemHasseB K → LemHasseC K 𝔞 → LemChar K → LemDirichlet K → WeakDich K)
    (hCS : EQLiterature K → LemHasseC K 𝔞 → ChiSgn K) (hSN : SgnNe K)
    (hWT : EQLiterature K → LemDirichlet K → LemWeak K 𝔞 → WeakTrunc K 𝔞)
    (hTZ : LemDirichlet K → TailsZ K 𝔞)
    (hTT : EQLiterature K → LemChar K → LemDirichlet K → LemWeak K 𝔞 → TwistTrunc K 𝔞) :
    Chain K 𝔞 :=
  have h := chain_weak_step2_step3_of hT hWD hCS hSN hWT hTZ hTT
  ⟨hchar, hdir, h.1, h.2.1, h.2.2, hlat, hcm⟩

end
end EQW
end PartIV
end ArithmeticRigidity
