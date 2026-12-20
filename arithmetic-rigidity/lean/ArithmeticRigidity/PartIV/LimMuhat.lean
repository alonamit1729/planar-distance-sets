/-
# Part IV, Proposition `nc:prop:limit`, Step 1: the hypothesis on `μ̂` of Theorem E

`Lim.muHatStep`: for a probability measure `μ` on `M𝔞 ∩ 𝔅(ηR)`, with `M` divisible by all
`n ≤ Q`, and `θ` on the major arcs `𝔐_𝔞(Q, 𝒦; R)`: `1 - |μ̂(θ)|² ≤ 8π [K:ℚ] 𝒦 η`
(`part4.tex`, lines 2866-2869).  Ingredients:

* `pairing_mixedEmbedding`: `⟨a, b⟩ = Tr_{K/ℚ}(a b)` for `a, b ∈ K`;
* `condIdeal_ne_bot`, `exists_int_trace`: for `u ∈ M𝔞` and `N𝔣_𝔞(t) ∣ M`: `Tr(t u) ∈ ℤ`;
* `abs_pairing_le`: `|⟨ξ, z⟩| ≤ D 𝒦 η` for `|ξ_σ| ≤ 𝒦/R_σ`, `|z_σ| ≤ η R_σ`, with
  `D = r₁ + 2 r₂`.

Then `Lim.limitStep : LimitStep K 𝔞 c` with no hypothesis, and `Lim.ncMainAt_of_sections''`.
-/
import ArithmeticRigidity.PartIV.LimSteps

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

/-! ## The pairing is the trace form -/

theorem trace_eq_sum (x : K.K) :
    ((Algebra.trace ℚ K.K x : ℚ) : ℂ) = ∑ φ : K.K →+* ℂ, φ x := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := K.K) ℂ (x := x)
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K.K ℂ) (fun φ : K.K →+* ℂ => φ x)
    (fun σ : K.K →ₐ[ℚ] ℂ => σ x) (fun _ => rfl)] at h
  rw [← h, eq_ratCast]

theorem fiber_real {w : InfinitePlace K.K} (hw : IsReal w) (x : K.K) :
    ∑ φ ∈ Finset.univ.filter (fun φ : K.K →+* ℂ => InfinitePlace.mk φ = w), φ x
      = w.embedding x := by
  have : Finset.univ.filter (fun φ : K.K →+* ℂ => InfinitePlace.mk φ = w) = {w.embedding} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have h' : InfinitePlace.mk φ = InfinitePlace.mk w.embedding := by rw [mk_embedding]; exact h
      rcases mk_eq_iff.1 h' with h | h
      · exact h
      · have h2 := ComplexEmbedding.isReal_iff.1 (isReal_iff.1 hw)
        have h3 : φ = ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) :=
          (star_star φ).symm
        rw [h3, h, h2]
    · intro h
      rw [h]; exact mk_embedding w
  rw [this, Finset.sum_singleton]

theorem fiber_complex {w : InfinitePlace K.K} (hw : IsComplex w) (x : K.K) :
    ∑ φ ∈ Finset.univ.filter (fun φ : K.K →+* ℂ => InfinitePlace.mk φ = w), φ x
      = w.embedding x + (starRingEnd ℂ) (w.embedding x) := by
  have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun h =>
    (isComplex_iff.1 hw) (ComplexEmbedding.isReal_iff.2 h.symm)
  have : Finset.univ.filter (fun φ : K.K →+* ℂ => InfinitePlace.mk φ = w)
      = {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have h' : InfinitePlace.mk φ = InfinitePlace.mk w.embedding := by rw [mk_embedding]; exact h
      rcases mk_eq_iff.1 h' with h | h
      · exact Or.inl h
      · right
        rw [← h]; exact (star_star φ).symm
    · rintro (h | h)
      · rw [h]; exact mk_embedding w
      · rw [h, mk_conjugate_eq, mk_embedding]
  rw [this, Finset.sum_pair hne]
  rfl

/-- `⟨a, b⟩ = Tr_{K/ℚ}(a b)` for `a, b ∈ K`. -/
theorem pairing_mixedEmbedding (a b : K.K) :
    pairing K (mixedEmbedding K.K a) (mixedEmbedding K.K b)
      = ((Algebra.trace ℚ K.K (a * b) : ℚ) : ℝ) := by
  have h1 : ((Algebra.trace ℚ K.K (a * b) : ℚ) : ℝ) = (∑ φ : K.K →+* ℂ, φ (a * b)).re := by
    rw [← trace_eq_sum]; simp
  rw [h1, ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : K.K →+* ℂ => φ (a * b)),
    Complex.re_sum, ← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K.K => IsReal w)]
  unfold pairing
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [fiber_real w.2, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal, ← map_mul,
      ← embedding_of_isReal_apply w.2, Complex.ofReal_re]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex.symm)
      _ _ fun w => ?_
    rw [mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex, ← map_mul]
    show _ = (∑ φ ∈ Finset.univ.filter (fun φ : K.K →+* ℂ => InfinitePlace.mk φ = w.1),
      φ (a * b)).re
    rw [fiber_complex w.2, Complex.add_re, Complex.conj_re]
    ring

/-! ## Integrality on the rational part -/

theorem condIdeal_ne_bot (h𝔞 : 𝔞 ≠ 0) (t : K.K) : condIdeal K 𝔞 t ≠ ⊥ := by
  have hd : dualA K 𝔞 ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ h𝔞
  obtain ⟨y, hy0, hy⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hd
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K.K) t
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  intro hbot
  have hmem : b * y ∈ condIdeal K 𝔞 t := by
    show ((b * y : 𝓞 K.K) : K.K) * t ∈ dualA K 𝔞
    have hbK : algebraMap (𝓞 K.K) K.K b ≠ 0 := by
      simpa using hb0
    have e : ((b * y : 𝓞 K.K) : K.K) * t = a • algebraMap (𝓞 K.K) K.K y := by
      rw [← hab, Algebra.smul_def]
      show algebraMap (𝓞 K.K) K.K (b * y) * _ = _
      rw [map_mul]
      field_simp
    rw [e]
    exact (dualA K 𝔞 : Submodule (𝓞 K.K) K.K).smul_mem a hy
  rw [hbot, Ideal.mem_bot] at hmem
  exact mul_ne_zero hb0 hy0 hmem

theorem exists_int_trace (h𝔞 : 𝔞 ≠ 0) {t : K.K} {M : ℕ}
    (hdiv : Ideal.absNorm (condIdeal K 𝔞 t) ∣ M) {u' : K.K} (hu' : u' ∈ 𝔞) :
    ∃ k : ℤ, ((Algebra.trace ℚ K.K (t * (M • u')) : ℚ) : ℝ) = k := by
  obtain ⟨m, hm⟩ := hdiv
  have hn : ((Ideal.absNorm (condIdeal K 𝔞 t) : 𝓞 K.K) : K.K) * t ∈ dualA K 𝔞 :=
    Ideal.absNorm_mem (condIdeal K 𝔞 t)
  have hmu : m • u' ∈ 𝔞 := (𝔞 : Submodule (𝓞 K.K) K.K).smul_of_tower_mem m hu'
  unfold dualA at hn
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual h𝔞).1 hn (m • u') hmu
  refine ⟨k, ?_⟩
  have e : t * (M • u')
      = ((Ideal.absNorm (condIdeal K 𝔞 t) : 𝓞 K.K) : K.K) * t * (m • u') := by
    rw [hm]
    simp only [nsmul_eq_mul, Nat.cast_mul, map_natCast]
    ring
  rw [e, ← Algebra.traceForm_apply, ← hk]
  simp

/-! ## The bound for the real part -/

/-- `D = r₁ + 2 r₂`. -/
def Dk (K : CField) : ℝ :=
  Fintype.card {w : InfinitePlace K.K // IsReal w}
    + 2 * Fintype.card {w : InfinitePlace K.K // IsComplex w}

theorem abs_pairing_le {ξ z : mixedSpace K.K} {B : ℝ}
    (hB : ∀ w : InfinitePlace K.K, normAtPlace w ξ * normAtPlace w z ≤ B) :
    |pairing K ξ z| ≤ Dk K * B := by
  unfold pairing Dk
  refine (abs_add_le _ _).trans ?_
  have h1 : |∑ w : {w : InfinitePlace K.K // IsReal w}, ξ.1 w * z.1 w|
      ≤ Fintype.card {w : InfinitePlace K.K // IsReal w} * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ w : {w : InfinitePlace K.K // IsReal w}, |ξ.1 w * z.1 w|
        ≤ ∑ _w : {w : InfinitePlace K.K // IsReal w}, B := Finset.sum_le_sum fun w _ => by
          have := hB w.1
          rw [normAtPlace_apply_of_isReal w.2, normAtPlace_apply_of_isReal w.2,
            Real.norm_eq_abs, Real.norm_eq_abs] at this
          rw [abs_mul]; exact this
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : |∑ w : {w : InfinitePlace K.K // IsComplex w}, 2 * (ξ.2 w * z.2 w).re|
      ≤ 2 * Fintype.card {w : InfinitePlace K.K // IsComplex w} * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ w : {w : InfinitePlace K.K // IsComplex w}, |2 * (ξ.2 w * z.2 w).re|
        ≤ ∑ _w : {w : InfinitePlace K.K // IsComplex w}, 2 * B :=
          Finset.sum_le_sum fun w _ => by
            have := hB w.1
            rw [normAtPlace_apply_of_isComplex w.2, normAtPlace_apply_of_isComplex w.2] at this
            rw [abs_mul, abs_two]
            have h3 := Complex.abs_re_le_norm (ξ.2 w * z.2 w)
            rw [norm_mul] at h3
            linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

theorem one_sub_eC_le (k : ℤ) (s : ℝ) :
    ‖1 - eC (-((k : ℝ) + s))‖ ≤ 2 * Real.pi * |s| := by
  unfold eC
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((-((k : ℝ) + s) : ℝ) : ℂ)
      = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        + Complex.I * ((-(2 * Real.pi * s) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, ← norm_neg, neg_sub]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity)]

/-- **The hypothesis on `μ̂`**: `1 - |μ̂(θ)|² ≤ 8π D 𝒦 η` on the major arcs. -/
theorem muHat_bound (h𝔞 : 𝔞 ≠ 0) {Q 𝒦 η : ℝ} {M : ℕ}
    (hM : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Q → n ∣ M) (h𝒦 : 0 ≤ 𝒦) (hη : 0 ≤ η)
    {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (μ : K.K →₀ ℝ) (hμ0 : ∀ u, 0 ≤ μ u)
    (hμ1 : (μ.sum fun _ m => m) = 1)
    (hsupp : ∀ u ∈ μ.support, (∃ u' : K.K, u' ∈ 𝔞 ∧ u = M • u') ∧
      mixedEmbedding K.K u ∈ box K fun σ => η * R σ)
    {θ : mixedSpace K.K} (hθ : θ ∈ majorArcs K 𝔞 Q 𝒦 R) :
    1 - ‖muHat K μ θ‖ ^ 2 ≤ 2 * (2 * Real.pi * (Dk K * (𝒦 * η))) := by
  obtain ⟨t, hN, hξ⟩ := hθ
  have hD : 0 ≤ Dk K := by unfold Dk; positivity
  set κ : ℝ := 2 * Real.pi * (Dk K * (𝒦 * η)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hn1 : 1 ≤ Ideal.absNorm (condIdeal K 𝔞 t) :=
    Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 (condIdeal_ne_bot h𝔞 t))
  have hdiv := hM _ hn1 hN
  have key : ∀ u ∈ μ.support, ‖1 - eC (-pairing K θ (mixedEmbedding K.K u))‖ ≤ κ := by
    intro u hu
    obtain ⟨⟨u', hu', rfl⟩, hbox⟩ := hsupp u hu
    obtain ⟨k, hk⟩ := exists_int_trace h𝔞 hdiv hu'
    have e : pairing K θ (mixedEmbedding K.K (M • u'))
        = (k : ℝ) + pairing K (θ - mixedEmbedding K.K t) (mixedEmbedding K.K (M • u')) := by
      rw [← hk, ← pairing_mixedEmbedding, ← Sieve.pairing_add_left]
      congr 1
      abel
    rw [e]
    refine (one_sub_eC_le k _).trans ?_
    have hp := abs_pairing_le (K := K) (ξ := θ - mixedEmbedding K.K t)
      (z := mixedEmbedding K.K (M • u')) (B := 𝒦 * η) (fun w => by
        have h1 := hξ w
        have h2 : normAtPlace w (mixedEmbedding K.K (M • u')) ≤ η * R w.embedding := hbox w
        have hRw := hR.1 w.embedding
        calc normAtPlace w (θ - mixedEmbedding K.K t)
              * normAtPlace w (mixedEmbedding K.K (M • u'))
            ≤ 𝒦 / R w.embedding * (η * R w.embedding) :=
              mul_le_mul h1 h2 (normAtPlace_nonneg _ _) (by positivity)
          _ = 𝒦 * η := by field_simp)
    rw [hκ]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hsum1 : ∑ u ∈ μ.support, μ u = 1 := hμ1
  have h1 : 1 - muHat K μ θ
      = ∑ u ∈ μ.support, (μ u : ℂ) * (1 - eC (-pairing K θ (mixedEmbedding K.K u))) := by
    have h0 : (1 : ℂ) = ∑ u ∈ μ.support, (μ u : ℂ) := by
      rw [← Complex.ofReal_sum, hsum1, Complex.ofReal_one]
    unfold muHat Finsupp.sum
    rw [h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← h0]; ring
  have h2 : ‖1 - muHat K μ θ‖ ≤ κ := by
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ μ.support, ‖(μ u : ℂ) * (1 - eC (-pairing K θ (mixedEmbedding K.K u)))‖
        ≤ ∑ u ∈ μ.support, μ u * κ := Finset.sum_le_sum fun u hu => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ0 u)]
          exact mul_le_mul_of_nonneg_left (key u hu) (hμ0 u)
      _ = κ := by rw [← Finset.sum_mul, hsum1, one_mul]
  have h3 : 1 - κ ≤ ‖muHat K μ θ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (muHat K μ θ)
    rw [norm_one] at this
    linarith
  by_cases hκ1 : κ ≤ 1
  · nlinarith [norm_nonneg (muHat K μ θ)]
  · nlinarith [sq_nonneg ‖muHat K μ θ‖]

/-- **`MuHatStep` holds.** -/
theorem muHatStep (h𝔞 : 𝔞 ≠ 0) : MuHatStep K 𝔞 := by
  intro Q 𝒦 ε hε hQ h𝒦
  have hD : 0 ≤ Dk K := by unfold Dk; positivity
  refine ⟨ε / (4 * Real.pi * (Dk K + 1) * 𝒦), by positivity,
    fun M η hM hη hηle R hR μ h0 h1 hs θ hθ => ?_⟩
  refine (muHat_bound h𝔞 hM (by linarith) hη.le hR μ h0 h1 hs hθ).trans ?_
  have h2 : η * (4 * Real.pi * (Dk K + 1) * 𝒦) ≤ ε := by
    rwa [le_div_iff₀ (by positivity)] at hηle
  have h3 : 0 ≤ Real.pi * 𝒦 * η :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hη.le
  nlinarith

/-! ## The limit theorem -/

/-- **Steps 1 to 3 of Proposition `nc:prop:limit`**: `LimitStep K 𝔞 c` holds. -/
theorem limitStep (c : ℝ) : LimitStep K 𝔞 c :=
  limitStep_of_muHat (fun h𝔞 => muHatStep h𝔞) c

/-- **Proposition `nc:prop:limit`** from the section-level results. -/
theorem propLimit {c : ℝ} (hE : TheoremE K 𝔞) (hF : PropositionF K 𝔞) (hT : LemmaT K 𝔞 c)
    (hred : ReductionLemma K 𝔞) (horb : OrbitCount K 𝔞) (hB : FibrePropsB K 𝔞)
    (hC : FibrePropsC K 𝔞) (hbox : BoxCount K 𝔞 c) : PropLimit K 𝔞 c :=
  limitStep c hE hF hT hred horb hB hC hbox

/-- **Theorem `nc:thm:main` (lower bound) for `K` from the section-level results**:
`ncMainAt_of_sections` without the hypothesis `LimitStep`. -/
theorem ncMainAt_of_sections'' {c : ℝ} (hsig : SignatureAgrees K) (hbal : Balancing K c)
    (hbox : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → BoxCount K 𝔞 c)
    (h0 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → Step0 K 𝔞 c)
    (hE : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremE K 𝔞)
    (hF : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionF K 𝔞)
    (hN : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionN K 𝔞)
    (hT : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LemmaT K 𝔞 c)
    (hred : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → ReductionLemma K 𝔞)
    (horb : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → OrbitCount K 𝔞)
    (hB : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsB K 𝔞)
    (hC : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsC K 𝔞) :
    NcMainAt K :=
  ncMainAt_of_sections K hsig hbal hbox h0 hE hF hN hT hred horb hB hC
    fun _ _ => limitStep c

end

end Lim
end PartIV
end ArithmeticRigidity
