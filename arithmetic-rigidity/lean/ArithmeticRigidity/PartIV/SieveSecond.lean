/-
# Part IV, proof of Theorem `nc:thm:E`: Step 1 (factorisation) and Step 3 (the second factor)

For a window `W`, `T ⊆ 𝒲`, `m = m_T`, and a set `X = 𝒳_m ⊂ 𝒪_K` with the size bounds
`nc:eq:22`, let `gsum θ y = ∑_{x ∈ X} 1[xy ∈ 𝔅(3R)] e(⟨θ, xy⟩)` (`= 2^{|T|} G_m(θ; y)` in the
paper).

* `fibreSum_eq_sum_gsum` (Step 1): `S_{mν₂}(θ) = ∑_{y ∈ Φ_{ν₂} ∩ 𝔅(Y^m)} gsum θ y`, from the
  bijection `nc:eq:21`.
* `sum_sieve_gsum` (Step 3, expansion of the square and the box-intersection step):
  `∑_{y ∈ 𝔞 ∩ 𝔅(Y^m)} ρ(y) |gsum θ y|² = ∑_{x,x'} ∑_{y ∈ 𝔞 ∩ 𝔅(Y^{x,x'})} ρ(y) e(⟨θ(x-x'), y⟩)`.
* `second_bound` (Step 3, diagonal and off-diagonal terms): if Lemma R holds for the
  parameters and applies to all boxes `𝔅(Y^{x,x'})`, and `θ(x - x')` is on the minor arcs for
  `x ≠ x'`, then
  `∑_{y ∈ 𝔞 ∩ 𝔅(Y^m)} ρ_𝒬(y) |gsum θ y|² ≤ (|X|(1+ε₁) + |X|² ε₁) V_𝒬 vol(𝔅₃) x / (|N m| covol 𝔞)`.
* `second_avg`: the same with `W_𝒲(y) = ρ_𝒲(y)/r_*(N y)` in place of `ρ_𝒬`, after the majorant
  `nc:eq:majorant` and averaging over the random set (`nc:eq:second` for one `m`).

All proved; no `sorry`, no axioms beyond the three standard ones.
-/
import ArithmeticRigidity.PartIV.SieveBoxes

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- `∑_{x ∈ X} 1[xy ∈ 𝔞 ∩ 𝔅(3R)] e(⟨θ, xy⟩)`; in the paper this is `2^{|T|} G_m(θ; y)`. -/
def gsum (R : (K.K →+* ℂ) → ℝ) (X : Finset (𝓞 K.K)) (θ : mixedSpace K.K) (y : K.K) : ℂ :=
  ∑ x ∈ X, if (x : K.K) * y ∈ D3 K 𝔞 R then eC (ip K θ ((x : K.K) * y)) else 0

/-- `vol(𝔅₃) x / (|N_{F/ℚ}(m_T)| covol(𝔞))`. -/
def BT (W : Window K) (T : Finset (PrimeF K)) (R : (K.K →+* ℂ) → ℝ) : ℝ :=
  Real.pi ^ nrComplexPlaces K.K * (2 : ℝ) ^ nrRealPlaces K.K *
    ((3 : ℝ) ^ Fintype.card (K.K →+* ℂ) * xR K R / W.nT T) / covolA K 𝔞

variable {𝔞}

theorem norm_gsum_le (R : (K.K →+* ℂ) → ℝ) (X : Finset (𝓞 K.K)) (θ : mixedSpace K.K)
    (y : K.K) : ‖gsum 𝔞 R X θ y‖ ≤ X.card := by
  unfold gsum
  calc ‖∑ x ∈ X, if (x : K.K) * y ∈ D3 K 𝔞 R then eC (ip K θ ((x : K.K) * y)) else 0‖
      ≤ ∑ x ∈ X, ‖if (x : K.K) * y ∈ D3 K 𝔞 R then eC (ip K θ ((x : K.K) * y)) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _x ∈ X, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> simp
    _ = X.card := by simp

theorem normSq_gsum (R : (K.K →+* ℂ) → ℝ) (X : Finset (𝓞 K.K)) (θ : mixedSpace K.K)
    (y : K.K) :
    ((‖gsum 𝔞 R X θ y‖ ^ 2 : ℝ) : ℂ)
      = ∑ x ∈ X, ∑ x' ∈ X, if (x : K.K) * y ∈ D3 K 𝔞 R ∧ (x' : K.K) * y ∈ D3 K 𝔞 R
          then eC (ip K θ (((x : K.K) - (x' : K.K)) * y)) else 0 := by
  have h : ((‖gsum 𝔞 R X θ y‖ ^ 2 : ℝ) : ℂ)
      = gsum 𝔞 R X θ y * (starRingEnd ℂ) (gsum 𝔞 R X θ y) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [h]
  unfold gsum
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases h1 : (x : K.K) * y ∈ D3 K 𝔞 R
  · by_cases h2 : (x' : K.K) * y ∈ D3 K 𝔞 R
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, conj_eC, ← eC_add, sub_mul, ip_sub]
      rfl
    · rw [if_neg h2, if_neg (not_and_of_not_right _ h2), map_zero, mul_zero]
  · rw [if_neg h1, if_neg (not_and_of_not_left _ h1), zero_mul]

section Fixed

variable {CΛ : ℝ} {W : Window K} {T : Finset (PrimeF K)} {X : Finset (𝓞 K.K)}
  {R : (K.K →+* ℂ) → ℝ}

/-- **Step 3, expansion of the square and the box-intersection step.** -/
theorem sum_sieve_gsum (hT : T ⊆ W.primes) (hR : IsRadii K.K R)
    (hX : SizeBounds CΛ (W.m T) X) (ρ : K.K → ℝ) (θ : mixedSpace K.K) :
    ((∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), ρ y * ‖gsum 𝔞 R X θ y‖ ^ 2 : ℝ) : ℂ)
      = ∑ x ∈ X, ∑ x' ∈ X, ∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K)),
          (ρ y : ℂ) * eC (ip K θ (((x : K.K) - (x' : K.K)) * y)) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, normSq_gsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  have hfil : boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K))
      = (boxPts K 𝔞 (YT K CΛ R (W.m T))).filter fun y =>
          (x : K.K) * y ∈ D3 K 𝔞 R ∧ (x' : K.K) * y ∈ D3 K 𝔞 R := by
    ext y
    rw [Finset.mem_filter, mem_boxPts_Yxx hT hX hx hx']
    constructor
    · rintro ⟨hy, h1, h2⟩
      exact ⟨mul_mem_D3_imp hT hR hX hx hy h1, h1, h2⟩
    · rintro ⟨hy, h1, h2⟩
      exact ⟨(mem_boxPts.1 hy).1, h1, h2⟩
  rw [hfil, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_ite, mul_zero]

theorem BT_nonneg (hT : T ⊆ W.primes) (hR : IsRadii K.K R) : 0 ≤ BT 𝔞 W T R := by
  unfold BT
  have := W.nT_pos hT
  have := xR_pos hR
  exact div_nonneg (by positivity) covolA_nonneg

/-- `vol 𝔅(Y^{x,x'}) / covol(𝔞) ≤ vol(𝔅₃) x / (|N m| covol(𝔞))`. -/
theorem volBox_Yxx_le (hT : T ⊆ W.primes) (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {x x' : 𝓞 K.K} (hx : x ∈ X) (hx' : x' ∈ X) :
    volBox K (Yxx K R (x : K.K) (x' : K.K)) / covolA K 𝔞 ≤ BT 𝔞 W T R := by
  unfold BT volBox
  refine div_le_div_of_nonneg_right ?_ covolA_nonneg
  exact mul_le_mul_of_nonneg_left (xR_Yxx_le hT hR hX hx hx') (by positivity)

/-- **Step 3: diagonal and off-diagonal terms**, for one realisation `𝒬` of the random set. -/
theorem second_bound (hT : T ⊆ W.primes) (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {ε₁ Q₁ 𝒦₁ γ₁ Y₀ z : ℝ} (hε₁ : 0 ≤ ε₁) (hLR : LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀) (hz : 2 ≤ z)
    {𝒬 : Finset (PrimeF K)} (h𝒬 : ∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z)
    (hY : ∀ x ∈ X, ∀ x' ∈ X, Y₀ ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ∧
      z ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ^ (2 * γ₁) ∧
      1 ≤ Real.log (xR K (Yxx K R (x : K.K) (x' : K.K))))
    {θ : mixedSpace K.K}
    (hθ : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → θ * mixedEmbedding K.K ((x - x' : 𝓞 K.K) : K.K)
      ∉ majorArcs K 𝔞 Q₁ 𝒦₁ (Yxx K R (x : K.K) (x' : K.K))) :
    ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), sieveInd K 𝔞 𝒬 y * ‖gsum 𝔞 R X θ y‖ ^ 2
      ≤ ((X.card : ℝ) * (1 + ε₁) + (X.card : ℝ) ^ 2 * ε₁) * sieveV K 𝒬 * BT 𝔞 W T R := by
  have hV := sieveV_nonneg K 𝒬
  have hB := BT_nonneg (𝔞 := 𝔞) hT hR
  have hexp := sum_sieve_gsum (𝔞 := 𝔞) hT hR hX (fun y => sieveInd K 𝔞 𝒬 y) θ
  -- each inner sum
  have hinner : ∀ x ∈ X, ∀ x' ∈ X,
      ‖∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K)),
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (ip K θ (((x : K.K) - (x' : K.K)) * y))‖
        ≤ ((if x = x' then 1 + ε₁ else 0) + ε₁) * sieveV K 𝒬 * BT 𝔞 W T R := by
    intro x hx x' hx'
    have hYr : IsRadii K.K (Yxx K R (x : K.K) (x' : K.K)) :=
      isRadii_Yxx hR (X_ne_zero hT hX hx) (X_ne_zero hT hX hx')
    obtain ⟨hY1, hY2, hY3⟩ := hY x hx x' hx'
    obtain ⟨h1, h2⟩ := hLR _ z 𝒬 hYr hY1 hz hY2 h𝒬
    have hvol := volBox_Yxx_le (𝔞 := 𝔞) hT hR hX hx hx'
    by_cases hxx : x = x'
    · subst hxx
      have h3 := h1 ⊤ (by simp) (by rw [Ideal.absNorm_top]; exact_mod_cast hY3)
        (fun 𝔓 _ h => 𝔓.isPrime.ne_top (top_le_iff.1 h))
      rw [finsum_top_eq, Ideal.absNorm_top] at h3
      have e : ∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x : K.K)),
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (ip K θ (((x : K.K) - (x : K.K)) * y))
          = ((∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x : K.K)), sieveInd K 𝔞 𝒬 y : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sub_self, zero_mul, ip_zero, eC_zero, mul_one]
      rw [e, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun y _ => sieveInd_nonneg K 𝔞 𝒬 y), if_pos rfl]
      refine h3.trans ?_
      have e2 : volBox K (Yxx K R (x : K.K) (x : K.K)) / (((1 : ℕ) : ℝ) * covolA K 𝔞)
          = volBox K (Yxx K R (x : K.K) (x : K.K)) / covolA K 𝔞 := by norm_num
      rw [e2]
      calc (1 + ε₁) * sieveV K 𝒬 * (volBox K (Yxx K R (x : K.K) (x : K.K)) / covolA K 𝔞)
          ≤ (1 + ε₁) * sieveV K 𝒬 * BT 𝔞 W T R :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ ≤ (1 + ε₁ + ε₁) * sieveV K 𝒬 * BT 𝔞 W T R := by
            have : 0 ≤ ε₁ * sieveV K 𝒬 * BT 𝔞 W T R := by positivity
            nlinarith
    · have h3 := h2 _ (hθ x hx x' hx' hxx)
      have hset : modelSetK K 𝔞 (Yxx K R (x : K.K) (x' : K.K))
          = ↑(boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K))) := by
        unfold boxPts; rw [Set.Finite.coe_toFinset]
      rw [hset, finsum_mem_coe_finset] at h3
      have e : ∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K)),
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (ip K θ (((x : K.K) - (x' : K.K)) * y))
          = ∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K)), (sieveInd K 𝔞 𝒬 y : ℂ) *
              eC (pairing K (θ * mixedEmbedding K.K ((x - x' : 𝓞 K.K) : K.K))
                (mixedEmbedding K.K y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ip_mul]
        push_cast
        rfl
      rw [e, if_neg hxx, zero_add]
      refine h3.trans ?_
      exact mul_le_mul_of_nonneg_left hvol (by positivity)
  -- sum up
  have hre : ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)), sieveInd K 𝔞 𝒬 y * ‖gsum 𝔞 R X θ y‖ ^ 2
      = (∑ x ∈ X, ∑ x' ∈ X, ∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K)),
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (ip K θ (((x : K.K) - (x' : K.K)) * y))).re := by
    rw [← hexp, Complex.ofReal_re]
  rw [hre]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ X, ‖∑ x' ∈ X, ∑ y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K)),
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (ip K θ (((x : K.K) - (x' : K.K)) * y))‖
      ≤ ∑ x ∈ X, ∑ x' ∈ X, ((if x = x' then 1 + ε₁ else 0) + ε₁) * sieveV K 𝒬 * BT 𝔞 W T R :=
        Finset.sum_le_sum fun x hx => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun x' hx' => hinner x hx x' hx')
    _ = ((X.card : ℝ) * (1 + ε₁) + (X.card : ℝ) ^ 2 * ε₁) * sieveV K 𝒬 * BT 𝔞 W T R := by
        have h1 : ∀ x ∈ X, ∑ x' ∈ X,
            ((if x = x' then 1 + ε₁ else 0) + ε₁) * sieveV K 𝒬 * BT 𝔞 W T R
            = ((1 + ε₁) + (X.card : ℝ) * ε₁) * sieveV K 𝒬 * BT 𝔞 W T R := by
          intro x hx
          rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
            if_pos hx, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        ring

/-- **`nc:eq:second` for one `m`**: the second factor with the weight
`W_𝒲(y) = ρ_𝒲(y) / r_*(N(y))`, after the majorant `nc:eq:majorant` and the average over the
random set `𝐐 = 𝒲 ∪ 𝐐'`, `𝐐' ⊆ 𝒮'`. -/
theorem second_avg {CG : ℝ} (hCG : 0 ≤ CG) (hMaj : FibreMajorant K 𝔞 CG) (hT : T ⊆ W.primes)
    (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {ε₁ Q₁ 𝒦₁ γ₁ Y₀ z : ℝ} (hε₁ : 0 ≤ ε₁) (hLR : LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀) (hz : 2 ≤ z)
    {𝒮' : Finset (PrimeF K)} (h𝒮' : ∀ 𝔭 ∈ 𝒮', IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z)
    (hWz : ∀ 𝔭 ∈ W.primes, (qv K 𝔭 : ℝ) ≤ z) (hdisj : Disjoint W.primes 𝒮')
    (hY : ∀ x ∈ X, ∀ x' ∈ X, Y₀ ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ∧
      z ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) ^ (2 * γ₁) ∧
      1 ≤ Real.log (xR K (Yxx K R (x : K.K) (x' : K.K))))
    {θ : mixedSpace K.K}
    (hθ : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → θ * mixedEmbedding K.K ((x - x' : 𝓞 K.K) : K.K)
      ∉ majorArcs K 𝔞 Q₁ 𝒦₁ (Yxx K R (x : K.K) (x' : K.K))) :
    ∑ y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)),
        sieveInd K 𝔞 W.primes y / (rStar K 𝔞 (relNorm K y) : ℝ) * ‖gsum 𝔞 R X θ y‖ ^ 2
      ≤ CG * (((X.card : ℝ) * (1 + ε₁) + (X.card : ℝ) ^ 2 * ε₁) * BT 𝔞 W T R *
          (sieveV K W.primes * avgFactor K 𝒮')) := by
  set D := boxPts K 𝔞 (YT K CΛ R (W.m T)) with hD
  -- the majorant, pointwise
  have hpt : ∀ y ∈ D, sieveInd K 𝔞 W.primes y / (rStar K 𝔞 (relNorm K y) : ℝ)
      ≤ CG * ((1 / 2 : ℝ) ^ 𝒮'.card * ∑ 𝒬 ∈ 𝒮'.powerset, sieveInd K 𝔞 (W.primes ∪ 𝒬) y) := by
    intro y hy
    rw [avg_sieveInd]
    by_cases hy0 : y = 0
    · rw [hy0, sieveInd_zero, zero_div, zero_mul, mul_zero]
    · have h1 := hMaj 𝒮' (fun 𝔭 h => (h𝒮' 𝔭 h).1) y (mem_boxPts.1 hy).1 hy0
      have h2 := sieveInd_nonneg K 𝔞 W.primes y
      calc sieveInd K 𝔞 W.primes y / (rStar K 𝔞 (relNorm K y) : ℝ)
          = sieveInd K 𝔞 W.primes y * (1 / (rStar K 𝔞 (relNorm K y) : ℝ)) := by ring
        _ ≤ sieveInd K 𝔞 W.primes y *
              (CG * (1 / 2 : ℝ) ^ (𝒮'.filter fun 𝔭 => Hits K 𝔞 y 𝔭).card) :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = _ := by ring
  have hbound : ∀ 𝒬 ∈ 𝒮'.powerset,
      ∑ y ∈ D, sieveInd K 𝔞 (W.primes ∪ 𝒬) y * ‖gsum 𝔞 R X θ y‖ ^ 2
        ≤ ((X.card : ℝ) * (1 + ε₁) + (X.card : ℝ) ^ 2 * ε₁) * sieveV K (W.primes ∪ 𝒬) *
          BT 𝔞 W T R := by
    intro 𝒬 h𝒬
    refine second_bound hT hR hX hε₁ hLR hz (fun 𝔭 h𝔭 => ?_) hY hθ
    rcases Finset.mem_union.1 h𝔭 with h | h
    · exact ⟨W.split 𝔭 h, hWz 𝔭 h⟩
    · exact h𝒮' 𝔭 (Finset.mem_powerset.1 h𝒬 h)
  calc ∑ y ∈ D, sieveInd K 𝔞 W.primes y / (rStar K 𝔞 (relNorm K y) : ℝ) *
          ‖gsum 𝔞 R X θ y‖ ^ 2
      ≤ ∑ y ∈ D, CG * ((1 / 2 : ℝ) ^ 𝒮'.card *
          ∑ 𝒬 ∈ 𝒮'.powerset, sieveInd K 𝔞 (W.primes ∪ 𝒬) y) * ‖gsum 𝔞 R X θ y‖ ^ 2 :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hpt y hy) (sq_nonneg _)
    _ = CG * ((1 / 2 : ℝ) ^ 𝒮'.card * ∑ 𝒬 ∈ 𝒮'.powerset,
          ∑ y ∈ D, sieveInd K 𝔞 (W.primes ∪ 𝒬) y * ‖gsum 𝔞 R X θ y‖ ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul]
        ring
    _ ≤ CG * ((1 / 2 : ℝ) ^ 𝒮'.card * ∑ 𝒬 ∈ 𝒮'.powerset,
          ((X.card : ℝ) * (1 + ε₁) + (X.card : ℝ) ^ 2 * ε₁) * sieveV K (W.primes ∪ 𝒬) *
            BT 𝔞 W T R) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)) hCG
    _ = CG * (((X.card : ℝ) * (1 + ε₁) + (X.card : ℝ) ^ 2 * ε₁) * BT 𝔞 W T R *
          (sieveV K W.primes * avgFactor K 𝒮')) := by
        rw [← avg_sieveV K hdisj]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun 𝒬 _ => by ring

/-- **Step 1: factorisation of the fibre sum** (`nc:eq:21`):
`S_{mν₂}(θ) = ∑_{y ∈ Φ_{ν₂} ∩ 𝔅(Y^m)} ∑_{x ∈ 𝒳_m} 1[xy ∈ 𝔅(3R)] e(⟨θ, xy⟩)`. -/
theorem fibreSum_eq_sum_gsum (hT : T ⊆ W.primes) (hR : IsRadii K.K R)
    (hX : SizeBounds CΛ (W.m T) X) {ν₂ : K.F}
    (hsurj : ∀ d ∈ fibre K 𝔞 (W.m T * ν₂), ∃ x ∈ X, ∃ y ∈ fibre K 𝔞 ν₂,
      ((x : 𝓞 K.K) : K.K) * y = d)
    (hinj : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ fibre K 𝔞 ν₂, ∀ y' ∈ fibre K 𝔞 ν₂,
      ((x : 𝓞 K.K) : K.K) * y = ((x' : 𝓞 K.K) : K.K) * y' → x = x') (θ : mixedSpace K.K) :
    fibreSum K 𝔞 R (W.m T * ν₂) θ
      = ∑ y ∈ (boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂),
          gsum 𝔞 R X θ y := by
  set F₂ := (boxPts K 𝔞 (YT K CΛ R (W.m T))).filter (fun y => relNorm K y = ν₂) with hF₂
  have hF₂fib : ∀ y ∈ F₂, y ∈ fibre K 𝔞 ν₂ := fun y hy =>
    ⟨(mem_boxPts.1 (Finset.mem_filter.1 hy).1).1, (Finset.mem_filter.1 hy).2⟩
  rw [fibreSum_eq]
  unfold gsum
  set P := (F₂ ×ˢ X).filter (fun p : K.K × 𝓞 K.K => (p.2 : K.K) * p.1 ∈ D3 K 𝔞 R) with hP
  have hRHS : ∑ y ∈ F₂, (∑ x ∈ X,
        if (x : K.K) * y ∈ D3 K 𝔞 R then eC (ip K θ ((x : K.K) * y)) else 0)
      = ∑ p ∈ P, eC (ip K θ ((p.2 : K.K) * p.1)) := by
    rw [hP, Finset.sum_filter (s := F₂ ×ˢ X), Finset.sum_product]
  have hinjP : ∀ p ∈ P, ∀ p' ∈ P, (p.2 : K.K) * p.1 = (p'.2 : K.K) * p'.1 → p = p' := by
    rintro ⟨y, x⟩ hp ⟨y', x'⟩ hp' h
    rw [hP, Finset.mem_filter, Finset.mem_product] at hp hp'
    have hxx : x = x' :=
      hinj x hp.1.2 x' hp'.1.2 y (hF₂fib y hp.1.1) y' (hF₂fib y' hp'.1.1) h
    subst hxx
    have : y = y' := mul_left_cancel₀ (X_ne_zero hT hX hp.1.2) h
    rw [this]
  have himg : Fib K 𝔞 R (W.m T * ν₂)
      = P.image (fun p : K.K × 𝓞 K.K => (p.2 : K.K) * p.1) := by
    ext d
    rw [Finset.mem_image]
    constructor
    · intro hd
      rw [Fib, Finset.mem_filter] at hd
      obtain ⟨hdD, hdν⟩ := hd
      obtain ⟨x, hx, y, hy, rfl⟩ := hsurj d ⟨(mem_D3.1 hdD).1, hdν⟩
      refine ⟨(y, x), ?_, rfl⟩
      rw [hP, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_filter.2 ⟨mul_mem_D3_imp hT hR hX hx hy.1 hdD, hy.2⟩, hx⟩, hdD⟩
    · rintro ⟨⟨y, x⟩, hp, rfl⟩
      rw [hP, Finset.mem_filter, Finset.mem_product] at hp
      rw [Fib, Finset.mem_filter]
      refine ⟨hp.2, ?_⟩
      rw [relNorm_mul, (hX x hp.1.2).1, (hF₂fib y hp.1.1).2]
  rw [hRHS, himg, Finset.sum_image hinjP]

end Fixed

end

end Sieve
end PartIV
end ArithmeticRigidity
