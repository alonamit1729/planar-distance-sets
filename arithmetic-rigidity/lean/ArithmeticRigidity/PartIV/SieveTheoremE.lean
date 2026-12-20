/-
# Part IV, Theorem `nc:thm:E` (fibre sums on minor arcs) for a general `K : CField`

Main result:

* `theoremE_of : LemmaR K 𝔞 → CountingBound K 𝔞 → OrbitGen K 𝔞 → FibreMajorant K 𝔞 CG →
    WindowReduced K 𝔞 CΛ → WindowsExist K → LemmaX K 𝔞 CΛ → SplitMertens K → PrimeZetaTwo K →
    TheoremE K 𝔞`  (with `0 ≤ CΛ`, `0 ≤ CG`).

The proof follows Section `nc:sec:E` of `hexagon/part4.tex` (Steps 1 to 5):
`SieveSecond.lean` (Steps 1 and 3: factorisation of the fibre sum, expansion of the square,
diagonal and off-diagonal terms by Lemma R, the majorant and the average over the random set),
`SieveFirst.lean` (Step 2: Cauchy–Schwarz and the first factor; the sum over the window), and
this file (the transfer of the minor-arc condition, the size conditions on `Y^{x,x'}`, the choice
of the parameters in Step 4, the exceptional norms in Step 5).

Auxiliary results here: `choose_eps1` (choice of `ε₁`), `sum_wT_le` (`nc:eq:second` for one
`m`), `transfer` (off-diagonal terms: `θ ∉ 𝔐(Q, 𝒦; R) ⟹ θ(x - x') ∉ 𝔐(Q₁, 𝒦₁; Y^{x,x'})`),
`Yxx_conditions` (`nc:eq:Ybounds`).

## Hypotheses of `theoremE_of`

* `LemmaR K 𝔞` (Lemma `nc:lem:R`; not proved for general `K`),
* `CountingBound K 𝔞` (`nc:eq:C4`; `SieveCount.countingBound_of` derives it from Lemma R),
* (P) `OrbitGen K 𝔞` (Lemma `nc:lem:orbit`), `FibreMajorant K 𝔞 CG` (`nc:eq:majorant`),
  `WindowReduced K 𝔞 CΛ` (Lemma `nc:lem:reduced`(b),(c)), `LemmaX K 𝔞 CΛ` (Lemma `nc:lem:X`),
* (L) `WindowsExist K`, `SplitMertens K`, `PrimeZetaTwo K`.

## ISSUES

1. (Paper, Step 3, "Diagonal terms"/"Off-diagonal terms", and the choice of `x₀` in Step 4.)
   Lemma R is applied to the radii `Y^{x,x'}` with `𝔢 = (1)`; its hypothesis
   `N𝔢 ≤ log x(Y)` then reads `x(Y^{x,x'}) ≥ e`, which is not among the conditions listed for
   `x₀`. It holds for `x ≥ e · e^{2gC_Λ} ∏_{𝔭 ∈ 𝒲} N𝔭`; here it is part of `x₀`
   (`Yxx_conditions`). Likewise `z = x^{γ₁} ≥ 3` (for `nc:eq:Ppr`) and `z ≥ P₂` are put into `x₀`.
2. (Lean statement.) The constants are those of the paper up to harmless changes:
   `Q = Q₁ · (1 + ∑ |N(x - x')|)`, `𝒦 = max(1, 𝒦₁ e^{C_Λ} √m₊ b₊ / 3)` with `m₊`, `b₊` finite
   sums over the window (`max |ρ(m_T)|` and `max 1/|σ(x - x')|`).
3. Cauchy–Schwarz is applied as described in `SieveFirst.lean`, ISSUES 1; `nc:eq:C4` is used
   with the constant `9` only.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveFirst

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## Elementary inequalities -/

/-- The choice of `ε₁` in Step 4: `A ε₁ / √γ₁ ≤ δ` whenever `γ₁ ≥ c_γ / log(2/ε₁)`. -/
theorem choose_eps1 {cg A δ : ℝ} (hcg : 0 < cg) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧ ∀ γ₁ : ℝ, 0 < γ₁ → cg / Real.log (2 / ε₁) ≤ γ₁ →
      A * ε₁ / Real.sqrt γ₁ ≤ δ := by
  set e := δ ^ 2 * cg / (2 * (A + 1) ^ 2) with he
  have he0 : 0 < e := by positivity
  refine ⟨min (1 / 2) e, lt_min (by norm_num) he0, min_le_left _ _, fun γ₁ hγ h => ?_⟩
  set ε₁ := min (1 / 2) e with hε₁
  have hε0 : 0 < ε₁ := lt_min (by norm_num) he0
  have hεhalf : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hεe : ε₁ ≤ e := min_le_right _ _
  have h2 : 1 < 2 / ε₁ := by rw [lt_div_iff₀ hε0]; linarith
  have hlogpos : 0 < Real.log (2 / ε₁) := Real.log_pos h2
  have hlog : Real.log (2 / ε₁) ≤ 2 / ε₁ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hγ' : cg * ε₁ / 2 ≤ γ₁ := by
    refine le_trans ?_ h
    have : cg * ε₁ / 2 = cg / (2 / ε₁) := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left hcg.le hlogpos hlog
  have hA2 : 2 * (A + 1) ^ 2 * ε₁ ≤ δ ^ 2 * cg := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (A + 1) ^ 2)).1 hεe
    linarith
  have hs : 0 < Real.sqrt γ₁ := Real.sqrt_pos.2 hγ
  have hss : Real.sqrt γ₁ * Real.sqrt γ₁ = γ₁ := Real.mul_self_sqrt hγ.le
  rw [div_le_iff₀ hs]
  by_contra hc
  rw [not_le] at hc
  have h3 := mul_self_lt_mul_self (by positivity) hc
  have h4 : (δ * Real.sqrt γ₁) * (δ * Real.sqrt γ₁) = δ ^ 2 * γ₁ := by
    rw [mul_mul_mul_comm, hss]; ring
  rw [h4] at h3
  have h5 : A ^ 2 * ε₁ ≤ (A + 1) ^ 2 * ε₁ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hε0.le
  have h6 : δ ^ 2 * (cg * ε₁ / 2) ≤ δ ^ 2 * γ₁ := mul_le_mul_of_nonneg_left hγ' (by positivity)
  have h7 : A * ε₁ * (A * ε₁) = A ^ 2 * ε₁ * ε₁ := by ring
  have h8 : A ^ 2 * ε₁ * ε₁ ≤ δ ^ 2 * cg / 2 * ε₁ :=
    mul_le_mul_of_nonneg_right (by linarith) hε0.le
  nlinarith

/-- The exceptional norms: arithmetic of Step 5. -/
theorem bad_arith {B s ε P ϰ E : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P)
    (hϰ : 0 < ϰ) (h1 : 4 * B / (s * ε) ≤ P) (h2 : 16 * B / (ε * s) ≤ ϰ) (hE : E ≤ 4 / ϰ) :
    B / s * (E + 1 / P) ≤ ε / 2 := by
  rw [div_le_iff₀ (by positivity)] at h1 h2
  have h3 : B / s * (1 / P) ≤ ε / 4 := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : B / s * E ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_add]; linarith

theorem exp_neg_le {t : ℝ} (ht : 0 < t) : Real.exp (-(t / 4)) ≤ 4 / t := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) ht]
  have := Real.add_one_le_exp (t / 4)
  nlinarith

/-- The good norms: arithmetic of Step 4. -/
theorem good_arith {G N L' S C₄ CG C₀ V x γ ϰ ε₁ ε : ℝ} (hG : 0 ≤ G) (hN0 : 0 ≤ N)
    (hL' : 0 ≤ L') (hC₄ : 0 ≤ C₄) (hCG : 0 ≤ CG) (hC₀ : 0 ≤ C₀) (hV : 0 ≤ V) (hx : 0 < x)
    (hlx : 0 < Real.log x) (hγ : 0 < γ) (hϰ : 0 < ϰ) (hε₁ : 0 ≤ ε₁) (hε : 0 < ε)
    (h : G ^ 2 ≤ N * (L' * S)) (hN : N ≤ C₄ * sa x)
    (hS : S ≤ CG * (8 / ϰ + ε₁) * (V * x) * (C₀ / Real.sqrt (γ * Real.log x)))
    (h1 : 64 * (L' * C₄ * (CG * C₀ * V)) / (ε ^ 2 * Real.sqrt γ) ≤ ϰ)
    (h2 : L' * C₄ * (CG * C₀ * V) * ε₁ / Real.sqrt γ ≤ ε ^ 2 / 8) :
    G ≤ ε / 2 * sa x := by
  set A := L' * C₄ * (CG * C₀ * V) with hA
  have hA0 : 0 ≤ A := by positivity
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hl : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 hlx
  have hsa : 0 < sa x := div_pos hx hl
  have hSb : CG * (8 / ϰ + ε₁) * (V * x) * (C₀ / Real.sqrt (γ * Real.log x))
      = CG * C₀ * V * ((8 / ϰ + ε₁) / Real.sqrt γ) * sa x := by
    rw [Real.sqrt_mul hγ.le]; unfold sa; field_simp
  rw [hSb] at hS
  have hSb0 : 0 ≤ CG * C₀ * V * ((8 / ϰ + ε₁) / Real.sqrt γ) * sa x := by positivity
  have h3 : G ^ 2 ≤ C₄ * sa x * (L' * (CG * C₀ * V * ((8 / ϰ + ε₁) / Real.sqrt γ) * sa x)) :=
    h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hL') hN0).trans
      (mul_le_mul_of_nonneg_right hN (by positivity)))
  have h4 : A * 8 / (ϰ * Real.sqrt γ) ≤ ε ^ 2 / 8 := by
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  have h5 : C₄ * sa x * (L' * (CG * C₀ * V * ((8 / ϰ + ε₁) / Real.sqrt γ) * sa x))
      = (A * 8 / (ϰ * Real.sqrt γ) + A * ε₁ / Real.sqrt γ) * sa x ^ 2 := by
    rw [hA]; field_simp
  rw [h5] at h3
  have h6 : G ^ 2 ≤ (ε / 2 * sa x) ^ 2 := by
    refine h3.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  exact (pow_le_pow_iff_left₀ hG (by positivity) two_ne_zero).1 h6

/-! ## One element of the window -/

variable (K 𝔞) in
/-- `vol(𝔅₃) / covol(𝔞)`. -/
def V3 : ℝ :=
  Real.pi ^ nrComplexPlaces K.K * (2 : ℝ) ^ nrRealPlaces K.K *
    (3 : ℝ) ^ Fintype.card (K.K →+* ℂ) / covolA K 𝔞

theorem V3_nonneg : 0 ≤ V3 K 𝔞 := div_nonneg (by positivity) covolA_nonneg

section Fixed

variable {CΛ : ℝ} {W : Window K} {T : Finset (PrimeF K)} {X : Finset (𝓞 K.K)}
  {R : (K.K →+* ℂ) → ℝ}

theorem BT_eq : BT 𝔞 W T R = V3 K 𝔞 * xR K R * (1 / W.nT T) := by
  unfold BT V3; ring

/-- **`nc:eq:second` for one `m = m_T`, `T ∈ 𝒢_𝒲`**, normalised by `4^{|T|}`. -/
theorem sum_wT_le {CG : ℝ} (hCG : 0 ≤ CG) (hMaj : FibreMajorant K 𝔞 CG) (hT : T ∈ W.G)
    (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X) (hcard : X.card = 2 ^ T.card)
    {ε₁ Q₁ 𝒦₁ γ₁ Y₀ z : ℝ} (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1)
    (hLR : LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀) (hz : 2 ≤ z)
    {𝒮' : Finset (PrimeF K)} (h𝒮' : ∀ 𝔭 ∈ 𝒮', IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z)
    (hWz : ∀ 𝔭 ∈ W.primes, (qv K 𝔭 : ℝ) ≤ z) (hdisj : Disjoint W.primes 𝒮')
    (hY : ∀ x ∈ X, ∀ x' ∈ X, Y₀ ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ∧
      z ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ^ (2 * γ₁) ∧
      1 ≤ Real.log (xR K (Yxx K R (x : K.K) (x' : K.K))))
    {θ : mixedSpace K.K}
    (hθ : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → θ * mixedEmbedding K.K ((x - x' : 𝓞 K.K) : K.K)
      ∉ majorArcs K 𝔞 Q₁ 𝒦₁ (Yxx K R (x : K.K) (x' : K.K)))
    (hϰ : 0 < W.mass) :
    ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), wT 𝔞 W R X T.card θ y
      ≤ CG * (8 / W.mass + ε₁) * (V3 K 𝔞 * xR K R) *
          (sieveV K W.primes * avgFactor K 𝒮') * (1 / W.nT T) := by
  obtain ⟨hTsub, hTlow, -⟩ := W.mem_G.1 hT
  have h := second_avg hCG hMaj hTsub hR hX hε₁ hLR hz h𝒮' hWz hdisj hY hθ
  have h2 := two_pow_inv_le hϰ hTlow
  have hB : 0 ≤ BT 𝔞 W T R := BT_nonneg hTsub hR
  have hVA : 0 ≤ sieveV K W.primes * avgFactor K 𝒮' :=
    mul_nonneg (sieveV_nonneg K _) (avgFactor_nonneg K _)
  have h4 : (4 : ℝ) ^ T.card = 2 ^ T.card * 2 ^ T.card := by
    rw [← mul_pow]; norm_num
  have h3 : (1 + ε₁) * (1 / 2 ^ T.card) ≤ 8 / W.mass := by
    calc (1 + ε₁) * (1 / 2 ^ T.card) ≤ 2 * (4 / W.mass) :=
          mul_le_mul (by linarith) h2 (by positivity) (by norm_num)
      _ = 8 / W.mass := by ring
  have hsum : ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), wT 𝔞 W R X T.card θ y
      = (∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)),
          sieveInd K 𝔞 W.primes y / (rStar K 𝔞 (relNorm K y) : ℝ) * ‖gsum 𝔞 R X θ y‖ ^ 2)
        / 4 ^ T.card := by
    rw [Finset.sum_div]; rfl
  rw [hsum]
  calc (∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)),
          sieveInd K 𝔞 W.primes y / (rStar K 𝔞 (relNorm K y) : ℝ) * ‖gsum 𝔞 R X θ y‖ ^ 2)
        / 4 ^ T.card
      ≤ CG * (((X.card : ℝ) * (1 + ε₁) + (X.card : ℝ) ^ 2 * ε₁) * BT 𝔞 W T R *
          (sieveV K W.primes * avgFactor K 𝒮')) / 4 ^ T.card :=
        div_le_div_of_nonneg_right h (by positivity)
    _ = CG * ((1 + ε₁) * (1 / 2 ^ T.card) + ε₁) * (BT 𝔞 W T R *
          (sieveV K W.primes * avgFactor K 𝒮')) := by
        rw [hcard, h4]; push_cast; field_simp
    _ ≤ CG * (8 / W.mass + ε₁) * (BT 𝔞 W T R * (sieveV K W.primes * avgFactor K 𝒮')) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB hVA)
        exact mul_le_mul_of_nonneg_left (by linarith) hCG
    _ = _ := by rw [BT_eq]; ring

/-- The transfer of the minor-arc condition from `θ` to `θ(x - x')`. -/
theorem transfer (hT : T ⊆ W.primes) (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {x x' : 𝓞 K.K} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x') {Q Q₁ 𝒦 𝒦₁ Np binv mp : ℝ}
    (hQ₁ : 0 ≤ Q₁) (h𝒦₁ : 0 ≤ 𝒦₁)
    (hN : (Ideal.absNorm (Ideal.span {x - x'}) : ℝ) ≤ Np)
    (hb : ∀ w : InfinitePlace K.K, (w ((x - x' : 𝓞 K.K) : K.K))⁻¹ ≤ binv)
    (hm : ∀ σ : K.K →+* ℂ, ‖σ (incl K (W.m T))‖ ≤ mp)
    (hQ : Q₁ * Np ≤ Q) (h𝒦 : 𝒦₁ * Real.exp CΛ * Real.sqrt mp * binv / 3 ≤ 𝒦)
    {θ : mixedSpace K.K} (hθ : θ ∉ majorArcs K 𝔞 Q 𝒦 R) :
    θ * mixedEmbedding K.K ((x - x' : 𝓞 K.K) : K.K)
      ∉ majorArcs K 𝔞 Q₁ 𝒦₁ (Yxx K R (x : K.K) (x' : K.K)) := by
  intro h
  refine hθ (mem_majorArcs_of_mul (sub_ne_zero.2 hne) hQ₁
    ((mul_le_mul_of_nonneg_left hN hQ₁).trans hQ) (fun w => ?_) h)
  set σ := w.embedding with hσ
  have hY := le_Yxx hT hR hX hx hx' σ
  have hs : 0 < Real.sqrt ‖σ (incl K (W.m T))‖ := Real.sqrt_pos.2 (W.norm_incl_m_pos hT σ)
  have hsm : Real.sqrt ‖σ (incl K (W.m T))‖ ≤ Real.sqrt mp := Real.sqrt_le_sqrt (hm σ)
  have hRσ := hR.1 σ
  have hbw : 0 ≤ (w ((x - x' : 𝓞 K.K) : K.K))⁻¹ := inv_nonneg.2 (apply_nonneg _ _)
  have hbinv : 0 ≤ binv := hbw.trans (hb w)
  have hlow : 0 < 3 * Real.exp (-CΛ) * R σ / Real.sqrt ‖σ (incl K (W.m T))‖ := by positivity
  have h1 : 𝒦₁ / Yxx K R (x : K.K) (x' : K.K) σ
      ≤ 𝒦₁ / (3 * Real.exp (-CΛ) * R σ / Real.sqrt ‖σ (incl K (W.m T))‖) :=
    div_le_div_of_nonneg_left h𝒦₁ hlow hY
  have h2 : 𝒦₁ / (3 * Real.exp (-CΛ) * R σ / Real.sqrt ‖σ (incl K (W.m T))‖)
      = 𝒦₁ * Real.exp CΛ * Real.sqrt ‖σ (incl K (W.m T))‖ / (3 * R σ) := by
    rw [Real.exp_neg]; field_simp
  rw [div_eq_mul_inv _ (w _)]
  calc 𝒦₁ / Yxx K R (x : K.K) (x' : K.K) σ * (w ((x - x' : 𝓞 K.K) : K.K))⁻¹
      ≤ 𝒦₁ * Real.exp CΛ * Real.sqrt ‖σ (incl K (W.m T))‖ / (3 * R σ) * binv :=
        mul_le_mul (h1.trans_eq h2) (hb w) hbw (by positivity)
    _ ≤ 𝒦₁ * Real.exp CΛ * Real.sqrt mp / (3 * R σ) * binv := by
        refine mul_le_mul_of_nonneg_right ?_ hbinv
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hsm (by positivity)
    _ = 𝒦₁ * Real.exp CΛ * Real.sqrt mp * binv / 3 / R σ := by field_simp
    _ ≤ 𝒦 / R σ := div_le_div_of_nonneg_right h𝒦 hRσ.le

/-- The size conditions on the radii `Y^{x,x'}` (`nc:eq:Ybounds` and the choice of `x₀`). -/
theorem Yxx_conditions (hT : T ⊆ W.primes) (hR : IsRadii K.K R)
    (hX : SizeBounds CΛ (W.m T) X) {x x' : 𝓞 K.K} (hx : x ∈ X) (hx' : x' ∈ X)
    {γ₁ Y₀ : ℝ} (hγ0 : 0 < γ₁)
    (h1 : Real.exp (Fintype.card (K.K →+* ℂ) * CΛ) * W.nT W.primes * |Y₀| ≤ xR K R)
    (h2 : Real.exp (Fintype.card (K.K →+* ℂ) * CΛ) * W.nT W.primes * Real.exp 1 ≤ xR K R)
    (h3 : (Real.exp (Fintype.card (K.K →+* ℂ) * CΛ) * W.nT W.primes) ^ 2 ≤ xR K R) :
    Y₀ ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ∧
      xR K R ^ γ₁ ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ^ (2 * γ₁) ∧
      1 ≤ Real.log (xR K (Yxx K R (x : K.K) (x' : K.K))) := by
  set n := Fintype.card (K.K →+* ℂ) with hn
  set E := Real.exp (n * CΛ) with hE
  set NW := W.nT W.primes with hNW
  set xY := xR K (Yxx K R (x : K.K) (x' : K.K)) with hxY
  have hx0 : 0 < xR K R := xR_pos hR
  have hE0 : 0 < E := Real.exp_pos _
  have hNW0 : 0 < NW := W.nT_pos subset_rfl
  have hNT0 : 0 < W.nT T := W.nT_pos hT
  have hNT : W.nT T ≤ NW := W.nT_le hT
  have hA0 : 0 < E * NW := mul_pos hE0 hNW0
  have key : xR K R / (E * NW) ≤ xY := by
    refine le_trans ?_ (le_xR_Yxx hT hR hX hx hx')
    have hEE : ((3 : ℝ) * Real.exp (-CΛ)) ^ n * E = 3 ^ n := by
      rw [mul_pow, ← Real.exp_natCast_mul, hE, mul_assoc, ← Real.exp_add]
      have : (n : ℝ) * -CΛ + n * CΛ = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have h3n : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ hA0 hNT0]
    calc xR K R * W.nT T ≤ 3 ^ n * xR K R * NW := by
          calc xR K R * W.nT T ≤ xR K R * NW := mul_le_mul_of_nonneg_left hNT hx0.le
            _ = 1 * xR K R * NW := by ring
            _ ≤ 3 ^ n * xR K R * NW := by
                refine mul_le_mul_of_nonneg_right ?_ hNW0.le
                exact mul_le_mul_of_nonneg_right h3n hx0.le
      _ = ((3 : ℝ) * Real.exp (-CΛ)) ^ n * xR K R * (E * NW) := by rw [← hEE]; ring
  have hq0 : 0 < xR K R / (E * NW) := div_pos hx0 hA0
  have hxY0 : 0 < xY := hq0.trans_le key
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (le_abs_self _) (le_trans ?_ key)
    rw [le_div_iff₀ hA0]; linarith
  · have h4 : xR K R ≤ (xR K R / (E * NW)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : xR K R ≤ xY ^ 2 := h4.trans (pow_le_pow_left₀ hq0.le key 2)
    have h6 : xY ^ (2 * γ₁) = (xY ^ 2) ^ γ₁ := by
      rw [Real.rpow_mul hxY0.le, Real.rpow_two]
    rw [h6]
    exact Real.rpow_le_rpow hx0.le h5 hγ0.le
  · rw [Real.le_log_iff_exp_le hxY0]
    refine le_trans ?_ key
    rw [le_div_iff₀ hA0]; linarith

end Fixed

/-! ## Theorem E -/

/-- **Theorem `nc:thm:E`** (fibre sums on minor arcs), from Lemma R, the counting bound
`nc:eq:C4`, the orbit count, the majorant `nc:eq:majorant`, the window factorisation
(Lemma `nc:lem:reduced`), Lemma `nc:lem:X`, and the classical inputs. -/
theorem theoremE_of {CΛ CG : ℝ} (hCΛ : 0 ≤ CΛ) (hCG : 0 ≤ CG) (hLR : LemmaR K 𝔞)
    (hCount : CountingBound K 𝔞) (hOrb : OrbitGen K 𝔞) (hMaj : FibreMajorant K 𝔞 CG)
    (hWR : WindowReduced K 𝔞 CΛ) (hWE : WindowsExist K) (hX : LemmaX K 𝔞 CΛ)
    (hM : SplitMertens K) (hZ : PrimeZetaTwo K) : TheoremE K 𝔞 := by
  intro ε hε η₀ hη₀ _
  have hc₁ : 0 < 9 * Real.exp (2 * CΛ) := by positivity
  have hc₁9 : (9 : ℝ) ≤ 9 * Real.exp (2 * CΛ) := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * CΛ)
    linarith
  obtain ⟨L', hL'0, hL'⟩ := hOrb (η₀ / (9 * Real.exp (2 * CΛ))) (div_pos hη₀ hc₁)
  obtain ⟨L₃, hL₃0, hL₃⟩ := orbitBound_of_orbitGen hOrb hη₀
  obtain ⟨C₄, x₁, hC₄⟩ := hCount 9 (by norm_num)
  obtain ⟨C₀, hC₀, hAvg⟩ := avgFactor_le K hM hZ
  obtain ⟨cg, hcg, hLR'⟩ := hLR
  obtain ⟨C₂, hC₂0, hX'⟩ := hX
  have hV3 : 0 ≤ V3 K 𝔞 := V3_nonneg
  have hC₄0 : 0 ≤ max C₄ 0 := le_max_right _ _
  set A := L' * max C₄ 0 * (CG * C₀ * V3 K 𝔞) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨ε₁, hε₁0, hε₁half, hε₁key⟩ := choose_eps1 hcg hA0 (δ := ε ^ 2 / 8) (by positivity)
  obtain ⟨Q₁, 𝒦₁, γ₁, Y₀, hQ₁, h𝒦₁, hγ0, hγ1, hγ, hRAt⟩ := hLR' ε₁ hε₁0 (by linarith)
  have hRAt' : LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀ := hRAt
  have hs : 0 < Real.sqrt γ₁ := Real.sqrt_pos.2 hγ0
  obtain ⟨W, hWP, hWϰ⟩ := hWE (max 5 (4 * (L₃ * C₂) / (Real.sqrt γ₁ * ε))) (le_max_left _ _)
    (max 1 (max (64 * A / (ε ^ 2 * Real.sqrt γ₁)) (16 * (L₃ * C₂) / (ε * Real.sqrt γ₁))))
  have hϰ1 : 1 ≤ W.mass := (le_max_left _ _).trans hWϰ
  have hϰ0 : 0 < W.mass := by linarith
  have hϰA : 64 * A / (ε ^ 2 * Real.sqrt γ₁) ≤ W.mass :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hWϰ
  have hϰB : 16 * (L₃ * C₂) / (ε * Real.sqrt γ₁) ≤ W.mass :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hWϰ
  have hP1 : 4 * (L₃ * C₂) / (Real.sqrt γ₁ * ε) ≤ W.P1 := by rw [hWP]; exact le_max_right _ _
  have hP10 : 0 < W.P1 := by have := W.hP1; linarith
  choose X hXcard hXsize hXfact using hWR W
  obtain ⟨X', hX'def⟩ : ∃ X' : Finset (PrimeF K) → Finset (𝓞 K.K),
      X' = fun T => if h : T ⊆ W.primes then X T h else ∅ := ⟨_, rfl⟩
  have hX'eq : ∀ T (h : T ⊆ W.primes), X' T = X T h := fun T h => by rw [hX'def]; exact dif_pos h
  have hXs : ∀ T, T ⊆ W.primes → SizeBounds CΛ (W.m T) (X' T) := fun T h => by
    rw [hX'eq T h]; exact hXsize T h
  -- the constants of the transfer
  obtain ⟨Np, hNpdef⟩ : ∃ Np : ℝ, Np = 1 + ∑ T ∈ W.primes.powerset, ∑ x ∈ X' T, ∑ x' ∈ X' T,
      (Ideal.absNorm (Ideal.span {x - x'}) : ℝ) := ⟨_, rfl⟩
  obtain ⟨binv, hbinvdef⟩ : ∃ binv : ℝ, binv = 1 + ∑ T ∈ W.primes.powerset, ∑ x ∈ X' T,
      ∑ x' ∈ X' T, ∑ w : InfinitePlace K.K, (w ((x - x' : 𝓞 K.K) : K.K))⁻¹ := ⟨_, rfl⟩
  obtain ⟨mp, hmpdef⟩ : ∃ mp : ℝ, mp = 1 + ∑ T ∈ W.primes.powerset, ∑ σ : K.K →+* ℂ,
      ‖σ (incl K (W.m T))‖ := ⟨_, rfl⟩
  have hNp1 : 1 ≤ Np := by
    rw [hNpdef]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hNp : ∀ T, T ⊆ W.primes → ∀ x ∈ X' T, ∀ x' ∈ X' T,
      (Ideal.absNorm (Ideal.span {x - x'}) : ℝ) ≤ Np := by
    intro T hT x hx x' hx'
    have a1 := Finset.single_le_sum
      (f := fun x' : 𝓞 K.K => (Ideal.absNorm (Ideal.span {x - x'}) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hx'
    have a2 := Finset.single_le_sum
      (f := fun x : 𝓞 K.K => ∑ x' ∈ X' T, (Ideal.absNorm (Ideal.span {x - x'}) : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hx
    have a3 := Finset.single_le_sum
      (f := fun T => ∑ x ∈ X' T, ∑ x' ∈ X' T, (Ideal.absNorm (Ideal.span {x - x'}) : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_powerset.2 hT)
    rw [hNpdef]; linarith
  have hbnn : ∀ (x x' : 𝓞 K.K) (w : InfinitePlace K.K),
      0 ≤ (w ((x - x' : 𝓞 K.K) : K.K))⁻¹ := fun _ _ _ => inv_nonneg.2 (apply_nonneg _ _)
  have hbinv : ∀ T, T ⊆ W.primes → ∀ x ∈ X' T, ∀ x' ∈ X' T, ∀ w : InfinitePlace K.K,
      (w ((x - x' : 𝓞 K.K) : K.K))⁻¹ ≤ binv := by
    intro T hT x hx x' hx' w
    have a0 := Finset.single_le_sum
      (f := fun w : InfinitePlace K.K => (w ((x - x' : 𝓞 K.K) : K.K))⁻¹)
      (fun w _ => hbnn x x' w) (Finset.mem_univ w)
    have a1 := Finset.single_le_sum
      (f := fun x' : 𝓞 K.K => ∑ w : InfinitePlace K.K, (w ((x - x' : 𝓞 K.K) : K.K))⁻¹)
      (fun x' _ => Finset.sum_nonneg fun w _ => hbnn x x' w) hx'
    have a2 := Finset.single_le_sum
      (f := fun x : 𝓞 K.K => ∑ x' ∈ X' T, ∑ w : InfinitePlace K.K,
        (w ((x - x' : 𝓞 K.K) : K.K))⁻¹)
      (fun x _ => Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun w _ => hbnn x x' w) hx
    have a3 := Finset.single_le_sum
      (f := fun T => ∑ x ∈ X' T, ∑ x' ∈ X' T, ∑ w : InfinitePlace K.K,
        (w ((x - x' : 𝓞 K.K) : K.K))⁻¹)
      (fun T _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
        Finset.sum_nonneg fun w _ => hbnn x x' w)
      (Finset.mem_powerset.2 hT)
    rw [hbinvdef]; linarith
  have hmp : ∀ T, T ⊆ W.primes → ∀ σ : K.K →+* ℂ, ‖σ (incl K (W.m T))‖ ≤ mp := by
    intro T hT σ
    have a1 := Finset.single_le_sum
      (f := fun σ : K.K →+* ℂ => ‖σ (incl K (W.m T))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
    have a2 := Finset.single_le_sum
      (f := fun T => ∑ σ : K.K →+* ℂ, ‖σ (incl K (W.m T))‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_powerset.2 hT)
    rw [hmpdef]; linarith
  -- the threshold
  obtain ⟨A₀, hA₀def⟩ : ∃ A₀ : ℝ,
      A₀ = Real.exp (Fintype.card (K.K →+* ℂ) * CΛ) * W.nT W.primes := ⟨_, rfl⟩
  have hA₀ : 0 < A₀ := by
    rw [hA₀def]; exact mul_pos (Real.exp_pos _) (W.nT_pos subset_rfl)
  have hM0 : (0 : ℝ) < max 3 W.P2 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Q₁ * Np, max 1 (𝒦₁ * Real.exp CΛ * Real.sqrt mp * binv / 3),
    |x₁| + |Y₀| + |W.P2 ^ (1 / γ₁)| + Real.exp (W.P2 ^ 2) + A₀ * |Y₀| + A₀ * Real.exp 1
      + A₀ ^ 2 + max 3 W.P2 ^ (1 / γ₁) + Real.exp 1,
    one_le_mul_of_one_le_of_one_le hQ₁ hNp1, le_max_left _ _, fun R hR hx θ hθ => ?_⟩
  have hx0 : 0 < xR K R := xR_pos hR
  have n1 := abs_nonneg x₁
  have n2 := abs_nonneg Y₀
  have n3 := abs_nonneg (W.P2 ^ (1 / γ₁))
  have n4 := Real.exp_pos (W.P2 ^ 2)
  have n5 : 0 ≤ A₀ * |Y₀| := by positivity
  have n6 : 0 < A₀ * Real.exp 1 := by positivity
  have n7 : 0 ≤ A₀ ^ 2 := by positivity
  have n8 : 0 ≤ max 3 W.P2 ^ (1 / γ₁) := Real.rpow_nonneg hM0.le _
  have n9 := Real.exp_pos 1
  have e1 : x₁ ≤ xR K R := (le_abs_self _).trans (by linarith)
  have e2 : Y₀ ≤ xR K R := (le_abs_self _).trans (by linarith)
  have e3 : W.P2 ^ (1 / γ₁) ≤ xR K R := (le_abs_self _).trans (by linarith)
  have e4 : Real.exp (W.P2 ^ 2) ≤ xR K R := by linarith
  have e5 : A₀ * |Y₀| ≤ xR K R := by linarith
  have e6 : A₀ * Real.exp 1 ≤ xR K R := by linarith
  have e7 : A₀ ^ 2 ≤ xR K R := by linarith
  have e8 : max 3 W.P2 ^ (1 / γ₁) ≤ xR K R := by linarith
  have e9 : Real.exp 1 ≤ xR K R := by linarith
  have hlogx : 1 ≤ Real.log (xR K R) := (Real.le_log_iff_exp_le hx0).2 e9
  have hsa : 0 ≤ sa (xR K R) := sa_nonneg_of_pos hx0
  -- the sifting level
  have hMz : max 3 W.P2 ≤ xR K R ^ γ₁ := by
    have h1 := Real.rpow_le_rpow n8 e8 hγ0.le
    rwa [← Real.rpow_mul hM0.le, one_div, inv_mul_cancel₀ hγ0.ne', Real.rpow_one] at h1
  have hz3 : 3 ≤ xR K R ^ γ₁ := (le_max_left _ _).trans hMz
  have hP2z : W.P2 ≤ xR K R ^ γ₁ := (le_max_right _ _).trans hMz
  have hlogz : Real.log (xR K R ^ γ₁) = γ₁ * Real.log (xR K R) := Real.log_rpow hx0 γ₁
  have hWz : ∀ 𝔭 ∈ W.primes, (qv K 𝔭 : ℝ) ≤ xR K R ^ γ₁ := fun 𝔭 h => (W.norm_le 𝔭 h).trans hP2z
  have hWsub : W.primes ⊆ splitUpTo K (xR K R ^ γ₁) := fun 𝔭 h =>
    mem_splitUpTo.2 ⟨W.split 𝔭 h, hWz 𝔭 h⟩
  obtain ⟨𝒮', h𝒮'def⟩ : ∃ 𝒮' : Finset (PrimeF K),
      𝒮' = splitUpTo K (xR K R ^ γ₁) \ W.primes := ⟨_, rfl⟩
  have h𝒮' : ∀ 𝔭 ∈ 𝒮', IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ xR K R ^ γ₁ := fun 𝔭 h => by
    rw [h𝒮'def] at h; exact mem_splitUpTo.1 (Finset.mem_sdiff.1 h).1
  have hdisj : Disjoint W.primes 𝒮' := by rw [h𝒮'def]; exact Finset.disjoint_sdiff
  have havg : avgFactor K 𝒮' * avgFactor K W.primes
      ≤ C₀ / Real.sqrt (γ₁ * Real.log (xR K R)) := by
    have h1 := hAvg _ hz3
    rw [hlogz] at h1
    have h2 : avgFactor K 𝒮' * avgFactor K W.primes
        = avgFactor K (splitUpTo K (xR K R ^ γ₁)) := by
      rw [h𝒮'def]; unfold avgFactor; exact Finset.prod_sdiff hWsub
    rw [h2]; exact h1
  -- one element of the window
  have hsumT : ∀ T ∈ W.G, ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), wT 𝔞 W R (X' T) T.card θ y
      ≤ CG * (8 / W.mass + ε₁) * (V3 K 𝔞 * xR K R) *
          (sieveV K W.primes * avgFactor K 𝒮') * (1 / W.nT T) := by
    intro T hT
    have hTsub := (W.mem_G.1 hT).1
    refine sum_wT_le hCG hMaj hT hR (hXs T hTsub) (by rw [hX'eq T hTsub]; exact hXcard T hTsub)
      hε₁0.le (by linarith) hRAt' (by linarith) h𝒮' hWz hdisj
      (fun x hx x' hx' => Yxx_conditions hTsub hR (hXs T hTsub) hx hx' hγ0
        (by rw [← hA₀def]; exact e5) (by rw [← hA₀def]; exact e6) (by rw [← hA₀def]; exact e7))
      (fun x hx x' hx' hne => transfer hTsub hR (hXs T hTsub) hx hx' hne (by linarith)
        (by linarith) (hNp T hTsub x hx x' hx') (hbinv T hTsub x hx x' hx') (hmp T hTsub)
        le_rfl (le_max_right _ _) hθ) hϰ0
  have hS : ∑ T ∈ W.G, ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), wT 𝔞 W R (X' T) T.card θ y
      ≤ CG * (8 / W.mass + ε₁) * (V3 K 𝔞 * xR K R) *
          (C₀ / Real.sqrt (γ₁ * Real.log (xR K R))) := by
    have hpre : 0 ≤ CG * (8 / W.mass + ε₁) * (V3 K 𝔞 * xR K R) := by positivity
    calc ∑ T ∈ W.G, ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), wT 𝔞 W R (X' T) T.card θ y
        ≤ ∑ T ∈ W.G, CG * (8 / W.mass + ε₁) * (V3 K 𝔞 * xR K R) *
            (sieveV K W.primes * avgFactor K 𝒮') * (1 / W.nT T) := Finset.sum_le_sum hsumT
      _ = CG * (8 / W.mass + ε₁) * (V3 K 𝔞 * xR K R) *
            (avgFactor K 𝒮' * ((∑ T ∈ W.G, 1 / W.nT T) * sieveV K W.primes)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ CG * (8 / W.mass + ε₁) * (V3 K 𝔞 * xR K R) *
            (avgFactor K 𝒮' * avgFactor K W.primes) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_inv_nT_mul_sieveV_le W)
            (avgFactor_nonneg K _)) hpre
      _ ≤ _ := mul_le_mul_of_nonneg_left havg hpre
  -- split the minor-arc sum
  rw [minorSum_eq]
  have hI : ∀ ν ∈ minorIndex K 𝔞 R η₀, ν ∈ normsOfType K 𝔞 R (typeBoxAway K 9 η₀) :=
    fun ν h => mem_minorIndex h
  rw [← Finset.sum_filter_add_sum_filter_not (minorIndex K 𝔞 R η₀) (fun ν => Good K 𝔞 W ν)]
  -- the good norms
  have hgood : ∑ ν ∈ (minorIndex K 𝔞 R η₀).filter (fun ν => Good K 𝔞 W ν),
      ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν ≤ ε / 2 * sa (xR K R) := by
    have hgb := good_bound (CΛ := CΛ) hR W X' (fun T hT => hXs T (W.mem_G.1 hT).1)
      (fun T hT ν₂ hν₂ hpr => by
        rw [hX'eq T (W.mem_G.1 hT).1]; exact hXfact T _ ν₂ hν₂ hpr) hL'0
      ((minorIndex K 𝔞 R η₀).filter (fun ν => Good K 𝔞 W ν))
      (fun ν hν => (Finset.mem_filter.1 hν).2)
      (by
        intro ν hν T hT ν₂ hν₂ heq
        have hTsub := (W.mem_G.1 hT).1
        have hm : ∀ σ : K.K →+* ℂ, 0 < ‖σ (incl K (W.m T))‖ := fun σ =>
          W.norm_incl_m_pos hTsub σ
        have hν' := hI ν (Finset.mem_filter.1 hν).1
        have key := hL' (YT K CΛ R (W.m T)) (isRadii_YT hR hm) ν₂ hν₂ (fun ρ hρ => by
          rw [typeAt_YT hR hm ν₂ ρ, ← heq]
          exact div_le_div_of_nonneg_right (hν'.2.2 ρ hρ) hc₁.le)
        have hset : {d | d ∈ fibre K 𝔞 ν₂ ∧ mixedEmbedding K.K d ∈ box K (YT K CΛ R (W.m T))}
            = ↑((boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂)) := by
          ext d
          simp only [fibre, Finset.coe_filter, Set.mem_ofPred_eq, mem_boxPts, mem_box_iff]
          tauto
        rw [hset, Set.ncard_coe_finset] at key
        exact key) θ
    have hN : (((minorIndex K 𝔞 R η₀).filter (fun ν => Good K 𝔞 W ν)).card : ℝ)
        ≤ max C₄ 0 * sa (xR K R) := by
      have hsub : (↑((minorIndex K 𝔞 R η₀).filter (fun ν => Good K 𝔞 W ν)) : Set K.F)
          ⊆ normsOfType K 𝔞 R (typeBox K 9) := by
        intro ν hν
        have hν' := hI ν (Finset.mem_filter.1 (Finset.mem_coe.1 hν)).1
        exact ⟨hν'.1, hν'.2.1⟩
      have h1 := Set.ncard_le_ncard hsub (finite_normsOfType_typeBox hR 9)
      rw [Set.ncard_coe_finset] at h1
      have h2 := hC₄ R hR e1
      unfold normCount at h2
      calc (((minorIndex K 𝔞 R η₀).filter (fun ν => Good K 𝔞 W ν)).card : ℝ)
          ≤ ((normsOfType K 𝔞 R (typeBox K 9)).ncard : ℝ) := by exact_mod_cast h1
        _ ≤ C₄ * sa (xR K R) := h2
        _ ≤ max C₄ 0 * sa (xR K R) := mul_le_mul_of_nonneg_right (le_max_left _ _) hsa
    exact good_arith
      (Finset.sum_nonneg fun ν _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _) hL'0 hC₄0 hCG hC₀.le hV3 hx0 (by linarith) hγ0 hϰ0 hε₁0.le hε
      hgb hN hS hϰA (hε₁key γ₁ hγ0 hγ)
  -- the exceptional norms
  have hbad : ∑ ν ∈ (minorIndex K 𝔞 R η₀).filter (fun ν => ¬ Good K 𝔞 W ν),
      ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν ≤ ε / 2 * sa (xR K R) := by
    have hterm : ∀ ν ∈ (minorIndex K 𝔞 R η₀).filter (fun ν => ¬ Good K 𝔞 W ν),
        ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν ≤ L₃ := by
      intro ν hν
      have hν' := hI ν (Finset.mem_filter.1 hν).1
      have h' := (norm_fibreSum_le ν θ).trans (hL₃ R hR ν hν').2
      rcases eq_or_lt_of_le (Nat.cast_nonneg (rStar K 𝔞 ν) : (0 : ℝ) ≤ _) with h0 | hpos
      · rw [← h0, div_zero]; exact hL₃0
      · rw [div_le_iff₀ hpos]; exact h'
    have hcard : (((minorIndex K 𝔞 R η₀).filter (fun ν => ¬ Good K 𝔞 W ν)).card : ℝ)
        ≤ C₂ / Real.sqrt γ₁ * (Real.exp (-(W.mass / 4)) + 1 / W.P1) * sa (xR K R) := by
      have h1 := hX' ε₁ Q₁ 𝒦₁ γ₁ Y₀ hε₁0 (by linarith) hγ0 hγ1 hRAt' W R hR e2 e3 e4
      have hsub : (↑((minorIndex K 𝔞 R η₀).filter (fun ν => ¬ Good K 𝔞 W ν)) : Set K.F)
          ⊆ {ν | ν ∈ normsOfType K 𝔞 R (typeBox K (9 * Real.exp (2 * CΛ))) ∧
              ¬ Good K 𝔞 W ν} := by
        intro ν hν
        obtain ⟨hν1, hν2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hν)
        have hν' := hI ν hν1
        exact ⟨⟨hν'.1, typeBoxAway_subset 9 η₀ hc₁9 hν'.2⟩, hν2⟩
      have hfin : {ν | ν ∈ normsOfType K 𝔞 R (typeBox K (9 * Real.exp (2 * CΛ))) ∧
          ¬ Good K 𝔞 W ν}.Finite :=
        (finite_normsOfType_typeBox hR _).subset fun ν h => h.1
      have h2 := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset] at h2
      exact le_trans (by exact_mod_cast h2) h1
    have hE := exp_neg_le hϰ0
    have hB := bad_arith (mul_nonneg hL₃0 hC₂0) hs hε hP10 hϰ0 hP1 hϰB hE
    calc ∑ ν ∈ (minorIndex K 𝔞 R η₀).filter (fun ν => ¬ Good K 𝔞 W ν),
          ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν
        ≤ (((minorIndex K 𝔞 R η₀).filter (fun ν => ¬ Good K 𝔞 W ν)).card : ℝ) * L₃ :=
          (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ C₂ / Real.sqrt γ₁ * (Real.exp (-(W.mass / 4)) + 1 / W.P1) * sa (xR K R) * L₃ :=
          mul_le_mul_of_nonneg_right hcard hL₃0
      _ = L₃ * C₂ / Real.sqrt γ₁ * (Real.exp (-(W.mass / 4)) + 1 / W.P1) * sa (xR K R) := by
          ring
      _ ≤ ε / 2 * sa (xR K R) := mul_le_mul_of_nonneg_right hB hsa
  linarith

end
end Sieve
end PartIV
end ArithmeticRigidity
