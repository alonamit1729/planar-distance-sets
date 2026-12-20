/-
# Part IV, proof of Theorem `nc:thm:E`: Steps 1, 2 (Cauchy–Schwarz and the first factor),
and the sum over the window

* `finite_normsOfType_typeBox`: `{ν ∈ 𝒩_𝔞 : t_R(ν) ∈ 𝔗_c}` is finite (all radii, all `c`).
* `minorSum_eq`: the minor-arc sum is a finite sum.
* `typeAt_YT`: `t_{Y^m}(ν₂)_ρ = t_R(mν₂)_ρ / (9 e^{2C_Λ})` in absolute value.
* `step1_bound`: for `ν = mν₂`,
  `(|S_ν(θ)| / r_*(ν))² ≤ L' ∑_{y ∈ Φ_{ν₂} ∩ 𝔅(Y^m)} W_𝒲(y) |G_m(θ; y)|²`
  (Step 1 and Cauchy–Schwarz inside one fibre; `L'` bounds `#(Φ_{ν₂} ∩ 𝔅(Y^m)) / r_*(ν₂)`).
* `good_bound`: `(∑_{ν good} |S_ν| / r_*(ν))² ≤ #{ν} · L' · ∑_{T} ∑_{y ∈ 𝔞 ∩ 𝔅(Y^{m_T})}
  W_𝒲(y) |G_{m_T}(θ; y)|²` (`nc:eq:CS` with `nc:eq:first`; see ISSUES).
* `sum_inv_nT_mul_sieveV_le`: `(∑_{T ∈ 𝒢} 1/|N m_T|) V_𝒲 ≤ ∏_{𝔭 ∈ 𝒲} (1 - 1/N𝔭 + 1/(2N𝔭²))`
  (the first half of `nc:eq:EV`).

## ISSUES

1. (Presentation, `nc:eq:CS`, `nc:eq:first`.) The paper applies Cauchy–Schwarz to the sum over
   all pairs `(m, y)`, `y ∈ 𝖯_m`, and bounds the first factor by `L' · #{(m, ν₂)}`, where the
   pairs `(m, ν₂)` are counted through `ν = mν₂` with `t_R(ν) ∈ 𝔗_{c₁}` (so `nc:eq:C4` is used
   with `c₁ = 9e^{2C_Λ}`, and the injectivity of `ν ↦ (ν₁, ν₂)`, Lemma `nc:lem:reduced`(a), is
   used). Here Cauchy–Schwarz is applied to the pairs `(ν, y)` with `ν` good,
   `t_R(ν) ∈ 𝔗_9^{η₀}` and `y ∈ Φ_{ν₂} ∩ 𝔅(Y^m)`: the first factor is then `L' · #{ν}`, and
   `nc:eq:C4` is needed only with the constant `9`. The second factor is bounded by the same
   sum over `y ∈ 𝔞 ∩ 𝔅(Y^m)` as in the paper, because for fixed `m` the fibres `Φ_{ν₂}` of
   different `ν = mν₂` are disjoint. Injectivity of `ν ↦ (ν₁, ν₂)` is not needed.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveSecond

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## Finiteness -/

/-- `{ν ∈ 𝒩_𝔞 : t_R(ν) ∈ 𝔗_c}` is finite. -/
theorem finite_normsOfType_typeBox {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (c : ℝ) :
    (normsOfType K 𝔞 R (typeBox K c)).Finite := by
  obtain ⟨a, ha, hint⟩ := 𝔞.isFractional
  have ha0 : (a : K.K) ≠ 0 := by
    have := nonZeroDivisors.ne_zero ha
    exact_mod_cast this
  set α : K.F := relNorm K (a : K.K) with hα
  have hα0 : α ≠ 0 := fun h => ha0 ((relNorm_eq_zero K).1 h)
  set B : ℝ := (∑ φ : K.F →+* ℂ, ‖φ α‖) * (|c| * ∑ ρ : InfinitePlace K.F, Xrad K R ρ) with hB
  have hfin := Embeddings.finite_of_norm_le K.F ℂ B
  refine (hfin.preimage (f := fun ν : K.F => α * ν) ?_).subset ?_
  · intro x _ y _ hxy
    exact mul_left_cancel₀ hα0 hxy
  · rintro ν ⟨⟨y, hy, _, rfl⟩, htype⟩
    refine ⟨?_, fun φ => ?_⟩
    · obtain ⟨w, hw⟩ := hint y hy
      have h1 : (a : K.K) * y = (w : K.K) := by
        rw [Algebra.smul_def] at hw; exact hw.symm
      show IsIntegral ℤ (α * relNorm K y)
      rw [hα, ← relNorm_mul, h1]
      exact (relNormO K w).2
    · show ‖φ (α * relNorm K y)‖ ≤ B
      rw [map_mul, norm_mul, hB]
      have h1 : ‖φ α‖ ≤ ∑ φ : K.F →+* ℂ, ‖φ α‖ :=
        Finset.single_le_sum (f := fun φ : K.F →+* ℂ => ‖φ α‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ φ)
      have h2 : ‖φ (relNorm K y)‖ ≤ |c| * ∑ ρ : InfinitePlace K.F, Xrad K R ρ := by
        have h3 := htype.1 (mk φ)
        rw [normAtPlace_typeAt hR, div_le_iff₀ (Xrad_pos hR _), InfinitePlace.apply] at h3
        have h4 : Xrad K R (mk φ) ≤ ∑ ρ : InfinitePlace K.F, Xrad K R ρ :=
          Finset.single_le_sum (f := fun ρ : InfinitePlace K.F => Xrad K R ρ)
            (fun ρ _ => (Xrad_pos hR ρ).le) (Finset.mem_univ _)
        calc ‖φ (relNorm K y)‖ ≤ c * Xrad K R (mk φ) := h3
          _ ≤ |c| * Xrad K R (mk φ) :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (Xrad_pos hR _).le
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg c)
      exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)

theorem typeBoxAway_subset (c η₀ : ℝ) {c' : ℝ} (h : c ≤ c') :
    typeBoxAway K c η₀ ⊆ typeBox K c' :=
  fun _ ht => ⟨fun ρ => (ht.1.1 ρ).trans h, ht.1.2⟩

variable (K 𝔞)

/-- The norms `ν ∈ 𝒩_𝔞` with `t_R(ν) ∈ 𝔗_9^{η₀}` and `Φ_ν ∩ 𝔅(3R) ≠ ∅`, as a finite set. -/
def minorIndex (R : (K.K →+* ℂ) → ℝ) (η₀ : ℝ) : Finset K.F :=
  ((D3 K 𝔞 R).image (relNorm K)).filter fun ν => ν ∈ normsOfType K 𝔞 R (typeBoxAway K 9 η₀)

variable {K 𝔞}

theorem mem_minorIndex {R : (K.K →+* ℂ) → ℝ} {η₀ : ℝ} {ν : K.F} (h : ν ∈ minorIndex K 𝔞 R η₀) :
    ν ∈ normsOfType K 𝔞 R (typeBoxAway K 9 η₀) := (Finset.mem_filter.1 h).2

/-- The minor-arc sum is a finite sum. -/
theorem minorSum_eq (R : (K.K →+* ℂ) → ℝ) (η₀ : ℝ) (θ : mixedSpace K.K) :
    minorSum K 𝔞 R η₀ θ
      = ∑ ν ∈ minorIndex K 𝔞 R η₀, ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν := by
  unfold minorSum
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext ν
  simp only [Set.mem_inter_iff, Function.mem_support, Finset.mem_coe, minorIndex,
    Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by_contra fun h => h2 ?_, h1⟩, h2⟩
    rw [fibreSum_eq, fib_eq_empty h, Finset.sum_empty, norm_zero, zero_div]
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨h1, h2⟩

/-! ## Types at the radii `Y^m` -/

/-- `X_ρ(Y^m) = 9 e^{2C_Λ} X_ρ(R) / |ρ(m)|`. -/
theorem Xrad_YT (CΛ : ℝ) (R : (K.K →+* ℂ) → ℝ) (m : K.F) (ρ : InfinitePlace K.F)
    (hm : 0 < ρ m) :
    Xrad K (YT K CΛ R m) ρ = 9 * Real.exp (2 * CΛ) * Xrad K R ρ / ρ m := by
  unfold Xrad YT
  have h1 : (extEmb K ρ.embedding) (incl K m) = ρ.embedding m :=
    RingHom.congr_fun (extEmb_comp K ρ.embedding) m
  have h2 : (extEmb' K ρ.embedding) (incl K m) = ρ.embedding m := by
    show (extEmb K ρ.embedding) (tau K (incl K m)) = _
    rw [tau_incl, h1]
  rw [h1, h2, norm_embedding_eq, exp_two_mul]
  have h3 : Real.sqrt (ρ m) * Real.sqrt (ρ m) = ρ m := Real.mul_self_sqrt hm.le
  have h4 : 0 < Real.sqrt (ρ m) := Real.sqrt_pos.2 hm
  field_simp
  simp only [Real.sq_sqrt hm.le]
  try ring

/-- `|t_{Y^m}(ν₂)_ρ| = |t_R(mν₂)_ρ| / (9 e^{2C_Λ})`. -/
theorem typeAt_YT {CΛ : ℝ} {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {m : K.F}
    (hm : ∀ σ : K.K →+* ℂ, 0 < ‖σ (incl K m)‖) (ν₂ : K.F) (ρ : InfinitePlace K.F) :
    normAtPlace ρ (typeAt K (YT K CΛ R m) ν₂)
      = normAtPlace ρ (typeAt K R (m * ν₂)) / (9 * Real.exp (2 * CΛ)) := by
  have hρm : 0 < ρ m := by
    have h1 : (extEmb K ρ.embedding) (incl K m) = ρ.embedding m :=
      RingHom.congr_fun (extEmb_comp K ρ.embedding) m
    have := hm (extEmb K ρ.embedding)
    rwa [h1, norm_embedding_eq] at this
  rw [normAtPlace_typeAt (isRadii_YT hR hm), normAtPlace_typeAt hR, Xrad_YT CΛ R m ρ hρm,
    map_mul]
  have hX := Xrad_pos hR ρ
  have he := Real.exp_pos (2 * CΛ)
  field_simp

/-! ## Step 1 and Cauchy–Schwarz inside one fibre -/

section Fixed

variable {CΛ : ℝ} {W : Window K} {T : Finset (PrimeF K)} {X : Finset (𝓞 K.K)}
  {R : (K.K →+* ℂ) → ℝ}

/-- The weight of the second factor: `W_𝒲(y) |G_m(θ; y)|²`, with
`W_𝒲(y) = ρ_𝒲(y) / r_*(N(y))` and `G_m = gsum / 2^{|T|}`. -/
def wT (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (W : Window K)
    (R : (K.K →+* ℂ) → ℝ) (X : Finset (𝓞 K.K)) (t : ℕ) (θ : mixedSpace K.K) (y : K.K) : ℝ :=
  sieveInd K 𝔞 W.primes y / (rStar K 𝔞 (relNorm K y) : ℝ) * ‖gsum 𝔞 R X θ y‖ ^ 2 / 4 ^ t

theorem wT_nonneg (W : Window K) (R : (K.K →+* ℂ) → ℝ) (X : Finset (𝓞 K.K)) (t : ℕ)
    (θ : mixedSpace K.K) (y : K.K) : 0 ≤ wT 𝔞 W R X t θ y := by
  unfold wT
  have := sieveInd_nonneg K 𝔞 W.primes y
  positivity

/-- **Step 1 with Cauchy–Schwarz inside the fibre `Φ_{ν₂}`.** -/
theorem step1_bound (hT : T ⊆ W.primes) (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {ν₂ : K.F} (hν₂ : ν₂ ∈ normSetA K 𝔞) (hprime : PrimeTo K 𝔞 W ν₂)
    (hr : rStar K 𝔞 (W.m T * ν₂) = 2 ^ T.card * rStar K 𝔞 ν₂)
    (hsurj : ∀ d ∈ fibre K 𝔞 (W.m T * ν₂), ∃ x ∈ X, ∃ y ∈ fibre K 𝔞 ν₂,
      ((x : 𝓞 K.K) : K.K) * y = d)
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ fibre K 𝔞 ν₂, ∀ y' ∈ fibre K 𝔞 ν₂,
      ((x : 𝓞 K.K) : K.K) * y = ((x' : 𝓞 K.K) : K.K) * y' → x = x')
    {L' : ℝ} (hL'0 : 0 ≤ L')
    (hL' : (((boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂)).card : ℝ)
      ≤ L' * rStar K 𝔞 ν₂) (θ : mixedSpace K.K) :
    (‖fibreSum K 𝔞 R (W.m T * ν₂) θ‖ / rStar K 𝔞 (W.m T * ν₂)) ^ 2
      ≤ L' * ∑ y ∈ (boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂),
          wT 𝔞 W R X T.card θ y := by
  set F₂ := (boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂) with hF₂
  set r : ℝ := (rStar K 𝔞 ν₂ : ℝ) with hrdef
  have hν₂0 : ν₂ ≠ 0 := by
    obtain ⟨y, _, hy0, hyν⟩ := hν₂
    rw [← hyν]; exact fun h => hy0 ((relNorm_eq_zero K).1 h)
  have hw : ∀ y ∈ F₂, wT 𝔞 W R X T.card θ y = ‖gsum 𝔞 R X θ y‖ ^ 2 / (r * 4 ^ T.card) := by
    intro y hy
    obtain ⟨hyD, hyν⟩ := Finset.mem_filter.1 hy
    have hy0 : y ≠ 0 := fun h => hν₂0 (by rw [← hyν, h, relNorm_zero])
    unfold wT
    rw [hprime y (mem_boxPts.1 hyD).1 hy0 hyν, hyν]
    rw [one_div, inv_mul_eq_div, div_div]
  rw [Finset.sum_congr rfl hw, ← Finset.sum_div]
  have hsum_nn : 0 ≤ ∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr' : (rStar K 𝔞 (W.m T * ν₂) : ℝ) = 2 ^ T.card * r := by rw [hr]; push_cast; rfl
  rw [hr']
  rcases (Nat.cast_nonneg (rStar K 𝔞 ν₂) : (0 : ℝ) ≤ r).eq_or_lt with h0 | hpos
  · have hr0 : r = 0 := h0.symm
    rw [hr0, mul_zero, div_zero, zero_mul, div_zero, mul_zero]; norm_num
  · have hS : ‖fibreSum K 𝔞 R (W.m T * ν₂) θ‖ ≤ ∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ := by
      rw [fibreSum_eq_sum_gsum hT hR hX hsurj hinj θ]
      exact norm_sum_le _ _
    have hCS : (∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖) ^ 2
        ≤ (F₂.card : ℝ) * ∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    have h1 : ‖fibreSum K 𝔞 R (W.m T * ν₂) θ‖ ^ 2
        ≤ L' * r * ∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ ^ 2 := by
      calc ‖fibreSum K 𝔞 R (W.m T * ν₂) θ‖ ^ 2
          ≤ (∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hS 2
        _ ≤ (F₂.card : ℝ) * ∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ ^ 2 := hCS
        _ ≤ L' * r * ∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hL' hsum_nn
    have h4 : (0 : ℝ) < 4 ^ T.card := by positivity
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc ‖fibreSum K 𝔞 R (W.m T * ν₂) θ‖ ^ 2
        ≤ L' * r * ∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ ^ 2 := h1
      _ = L' * ((∑ y ∈ F₂, ‖gsum 𝔞 R X θ y‖ ^ 2) / (r * 4 ^ T.card)) * (2 ^ T.card * r) ^ 2 := by
          have : ((2 : ℝ) ^ T.card) ^ 2 = 4 ^ T.card := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          field_simp
          rw [this]

end Fixed

/-! ## The good norms: `nc:eq:CS` -/

/-- **`nc:eq:CS` with the first factor** (see ISSUES 1): for a finite set `𝒱g` of good norms
with types in `𝔗_9^{η₀}`,
`(∑_{ν ∈ 𝒱g} |S_ν|/r_*(ν))² ≤ #𝒱g · L' · ∑_{T ∈ 𝒢} ∑_{y ∈ 𝔞 ∩ 𝔅(Y^{m_T})} W_𝒲(y)|G_{m_T}(θ;y)|²`. -/
theorem good_bound {CΛ : ℝ} {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (W : Window K)
    (X : Finset (PrimeF K) → Finset (𝓞 K.K))
    (hXs : ∀ T ∈ W.G, SizeBounds CΛ (W.m T) (X T))
    (hfact : ∀ T ∈ W.G, ∀ ν₂ ∈ normSetA K 𝔞, PrimeTo K 𝔞 W ν₂ →
      rStar K 𝔞 (W.m T * ν₂) = 2 ^ T.card * rStar K 𝔞 ν₂ ∧
      (∀ d ∈ fibre K 𝔞 (W.m T * ν₂), ∃ x ∈ X T, ∃ y ∈ fibre K 𝔞 ν₂,
        ((x : 𝓞 K.K) : K.K) * y = d) ∧
      ∀ x ∈ X T, ∀ x' ∈ X T, ∀ y ∈ fibre K 𝔞 ν₂, ∀ y' ∈ fibre K 𝔞 ν₂,
        ((x : 𝓞 K.K) : K.K) * y = ((x' : 𝓞 K.K) : K.K) * y' → x = x')
    {L' : ℝ} (hL'0 : 0 ≤ L') (𝒱g : Finset K.F) (hgood : ∀ ν ∈ 𝒱g, Good K 𝔞 W ν)
    (hL' : ∀ ν ∈ 𝒱g, ∀ T ∈ W.G, ∀ ν₂ ∈ normSetA K 𝔞, ν = W.m T * ν₂ →
      (((boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂)).card : ℝ)
        ≤ L' * rStar K 𝔞 ν₂) (θ : mixedSpace K.K) :
    (∑ ν ∈ 𝒱g, ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν) ^ 2
      ≤ (𝒱g.card : ℝ) * (L' * ∑ T ∈ W.G, ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)),
          wT 𝔞 W R (X T) T.card θ y) := by
  choose! Tf hTf ν₂f hν₂f hprime heq using hgood
  -- per-`ν` bound
  set b : K.F → ℝ := fun ν =>
    ∑ y ∈ (boxPts K 𝔞 (YT K CΛ R (W.m (Tf ν)))).filter (fun y => relNorm K y = ν₂f ν),
      wT 𝔞 W R (X (Tf ν)) (Tf ν).card θ y with hb
  have hper : ∀ ν ∈ 𝒱g, (‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν) ^ 2 ≤ L' * b ν := by
    intro ν hν
    have hTG := hTf ν hν
    have hTsub := (W.mem_G.1 hTG).1
    obtain ⟨h1, h2, h3⟩ := hfact (Tf ν) hTG (ν₂f ν) (hν₂f ν hν) (hprime ν hν)
    have := step1_bound hTsub hR (hXs _ hTG) (hν₂f ν hν) (hprime ν hν) h1 h2 h3 hL'0
      (hL' ν hν (Tf ν) hTG (ν₂f ν) (hν₂f ν hν) (heq ν hν)) θ
    rw [← heq ν hν] at this
    exact this
  have hCS : (∑ ν ∈ 𝒱g, ‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν) ^ 2
      ≤ (𝒱g.card : ℝ) * ∑ ν ∈ 𝒱g, (‖fibreSum K 𝔞 R ν θ‖ / rStar K 𝔞 ν) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hL'0
  -- regroup by `T`
  rw [← Finset.sum_fiberwise_of_maps_to (g := Tf) (t := W.G) (fun ν hν => hTf ν hν)]
  refine Finset.sum_le_sum fun T hT => ?_
  set AT := 𝒱g.filter (fun ν => Tf ν = T) with hAT
  have hb' : ∀ ν ∈ AT, b ν
      = ∑ y ∈ (boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂f ν),
          wT 𝔞 W R (X T) T.card θ y := by
    intro ν hν
    rw [hb]
    simp only
    rw [(Finset.mem_filter.1 hν).2]
  rw [Finset.sum_congr rfl hb']
  have hinj : ∀ ν ∈ AT, ∀ ν' ∈ AT, ν₂f ν = ν₂f ν' → ν = ν' := by
    intro ν hν ν' hν' h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hν
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hν'
    rw [heq ν h1, heq ν' h1', h2, h2', h]
  rw [← Finset.sum_image (f := fun u => ∑ y ∈ (boxPts K 𝔞 (YT K CΛ R (W.m T))).filter
      (fun y => relNorm K y = u), wT 𝔞 W R (X T) T.card θ y) hinj,
    Finset.sum_fiberwise_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun y _ _ => wT_nonneg W R (X T) T.card θ y

/-! ## The sum over the window -/

theorem two_pow_inv_le {t : ℕ} {ϰ : ℝ} (hϰ : 0 < ϰ) (ht : ϰ / 4 ≤ (t : ℝ)) :
    (1 : ℝ) / 2 ^ t ≤ 4 / ϰ := by
  have h1 : (t : ℝ) + 1 ≤ 2 ^ t := by
    have := Nat.lt_two_pow_self (n := t)
    exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) hϰ]
  nlinarith

/-- `(1 + 1/q)(1 - 1/q)² ≤ 1 - 1/q + 1/(2q²)` for `q ≥ 1`. -/
theorem factor_ineq {q : ℝ} (hq : 1 ≤ q) :
    (1 + 1 / q) * (1 - 1 / q) ^ 2 ≤ 1 - 1 / q + 1 / (2 * q ^ 2) := by
  have hq0 : 0 < q := by linarith
  set u := 1 / q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hq0]; exact hq
  have e : 1 / (2 * q ^ 2) = u ^ 2 / 2 := by rw [hu]; field_simp
  rw [e]
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1)]

/-- **The first half of `nc:eq:EV`**:
`(∑_{T ∈ 𝒢} 1/|N m_T|) V_𝒲 ≤ ∏_{𝔭 ∈ 𝒲} (1 - 1/N𝔭 + 1/(2N𝔭²))`. -/
theorem sum_inv_nT_mul_sieveV_le (W : Window K) :
    (∑ T ∈ W.G, 1 / W.nT T) * sieveV K W.primes ≤ avgFactor K W.primes := by
  have h1 : ∑ T ∈ W.G, 1 / W.nT T ≤ ∏ 𝔭 ∈ W.primes, (1 + 1 / (qv K 𝔭 : ℝ)) := by
    rw [Finset.prod_one_add]
    have h2 : ∀ T ∈ W.G, 1 / W.nT T = ∏ 𝔭 ∈ T, 1 / (qv K 𝔭 : ℝ) := by
      intro T _
      unfold Window.nT
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [Finset.sum_congr rfl h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ => ?_
    exact Finset.prod_nonneg fun 𝔭 _ => by positivity
  calc (∑ T ∈ W.G, 1 / W.nT T) * sieveV K W.primes
      ≤ (∏ 𝔭 ∈ W.primes, (1 + 1 / (qv K 𝔭 : ℝ))) * sieveV K W.primes :=
        mul_le_mul_of_nonneg_right h1 (sieveV_nonneg K _)
    _ = ∏ 𝔭 ∈ W.primes, (1 + 1 / (qv K 𝔭 : ℝ)) * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2 := by
        unfold sieveV; rw [Finset.prod_mul_distrib]
    _ ≤ avgFactor K W.primes := by
        unfold avgFactor
        refine Finset.prod_le_prod₀ (fun 𝔭 h𝔭 => ?_) fun 𝔭 h𝔭 => factor_ineq (W.one_le_qv h𝔭)
        have := W.qv_pos h𝔭
        positivity

end

end Sieve
end PartIV
end ArithmeticRigidity
