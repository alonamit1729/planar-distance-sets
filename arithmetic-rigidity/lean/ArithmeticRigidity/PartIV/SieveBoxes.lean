/-
# Part IV, proof of Theorem `nc:thm:E`, Step 3: the box-intersection step and the transfer of
the major arcs

For a window `W`, `T ⊆ 𝒲`, `m = m_T` and a set `X ⊂ 𝒪_K` of elements of norm `m` with the size
bounds `nc:eq:22`:

* `size_bounds`: `e^{-C_Λ} √|σ(m)| ≤ |σ x| ≤ e^{C_Λ} √|σ(m)|`.
* `prod_norm_X`: `∏_σ |σ x| = |N_{F/ℚ}(m)| = ∏_{𝔭 ∈ T} N𝔭`.
* `mul_mem_D3_imp`: if `xy ∈ 𝔅(3R)` then `y ∈ 𝔅(Y^m)`.
* `mem_boxPts_Yxx`: `y ∈ 𝔞 ∩ 𝔅(Y^{x,x'})` iff `xy, x'y ∈ 𝔞 ∩ 𝔅(3R)` and `y ∈ 𝔞`
  (the box-intersection step).
* `xR_Yxx_le`, `le_xR_Yxx`, `le_Yxx`: the bounds `nc:eq:Ybounds`.
* `not_mem_majorArcs_mul`: if `θ ∉ 𝔐_𝔞(Q, 𝒦; R)` then `θb ∉ 𝔐_𝔞(Q₁, 𝒦₁; Y)`, provided
  `Q₁ |N b| ≤ Q` and `𝒦₁ / (Y_σ |σ b|) ≤ 𝒦 / R_σ` (the claim in "Off-diagonal terms").

All proved; no `sorry`, no axioms beyond the three standard ones.
-/
import ArithmeticRigidity.PartIV.SieveWindow

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

theorem int_mul_mem (x : 𝓞 K.K) {y : K.K} (hy : y ∈ 𝔞) : (x : K.K) * y ∈ 𝔞 := by
  have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem x hy
  rwa [Algebra.smul_def] at this

theorem exp_two_mul (c : ℝ) : Real.exp (2 * c) = Real.exp c ^ 2 := by
  rw [← Real.exp_natCast_mul]; norm_num

/-- From the squared bounds `nc:eq:22` to the bounds themselves. -/
theorem size_of_sq {CΛ a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (h1 : Real.exp (-(2 * CΛ)) * a ≤ s ^ 2) (h2 : s ^ 2 ≤ Real.exp (2 * CΛ) * a) :
    Real.exp (-CΛ) * Real.sqrt a ≤ s ∧ s ≤ Real.exp CΛ * Real.sqrt a := by
  have e1 : Real.exp (-(2 * CΛ)) = Real.exp (-CΛ) ^ 2 := by
    rw [← exp_two_mul]; congr 1; ring
  have e2 := exp_two_mul CΛ
  constructor
  · have : Real.exp (-CΛ) * Real.sqrt a = Real.sqrt (Real.exp (-CΛ) ^ 2 * a) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    rw [this, ← Real.sqrt_sq hs, ← e1]
    exact Real.sqrt_le_sqrt h1
  · have : Real.exp CΛ * Real.sqrt a = Real.sqrt (Real.exp CΛ ^ 2 * a) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    rw [this, ← Real.sqrt_sq hs, ← e2]
    exact Real.sqrt_le_sqrt h2

/-- The size bounds `nc:eq:22` for the elements of `X`. -/
def SizeBounds (CΛ : ℝ) (m : K.F) (X : Finset (𝓞 K.K)) : Prop :=
  ∀ x ∈ X, relNorm K ((x : 𝓞 K.K) : K.K) = m ∧ ∀ σ : K.K →+* ℂ,
    Real.exp (-(2 * CΛ)) * ‖σ (incl K m)‖ ≤ ‖σ ((x : 𝓞 K.K) : K.K)‖ ^ 2 ∧
    ‖σ ((x : 𝓞 K.K) : K.K)‖ ^ 2 ≤ Real.exp (2 * CΛ) * ‖σ (incl K m)‖

section Fixed

variable {CΛ : ℝ} {W : Window K} {T : Finset (PrimeF K)} {X : Finset (𝓞 K.K)}
  {R : (K.K →+* ℂ) → ℝ}

theorem size_bounds (hX : SizeBounds CΛ (W.m T) X) {x : 𝓞 K.K} (hx : x ∈ X) (σ : K.K →+* ℂ) :
    Real.exp (-CΛ) * Real.sqrt ‖σ (incl K (W.m T))‖ ≤ ‖σ (x : K.K)‖ ∧
    ‖σ (x : K.K)‖ ≤ Real.exp CΛ * Real.sqrt ‖σ (incl K (W.m T))‖ :=
  size_of_sq (norm_nonneg _) (norm_nonneg _) ((hX x hx).2 σ).1 ((hX x hx).2 σ).2

theorem norm_X_pos (hT : T ⊆ W.primes) (hX : SizeBounds CΛ (W.m T) X) {x : 𝓞 K.K} (hx : x ∈ X)
    (σ : K.K →+* ℂ) : 0 < ‖σ (x : K.K)‖ :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (W.norm_incl_m_pos hT σ)))
    (size_bounds hX hx σ).1

theorem X_ne_zero (hT : T ⊆ W.primes) (hX : SizeBounds CΛ (W.m T) X) {x : 𝓞 K.K} (hx : x ∈ X) :
    (x : K.K) ≠ 0 := by
  intro h
  have := norm_X_pos hT hX hx (extEmb K (RingHom.id ℂ |>.comp (algebraMap K.F ℂ)))
  rw [h, map_zero, norm_zero] at this
  exact lt_irrefl _ this

theorem prod_sqrt_norm_incl_m (hT : T ⊆ W.primes) :
    ∏ σ : K.K →+* ℂ, Real.sqrt ‖σ (incl K (W.m T))‖ = W.nT T := by
  have h1 : (∏ σ : K.K →+* ℂ, Real.sqrt ‖σ (incl K (W.m T))‖) ^ 2 = W.nT T ^ 2 := by
    rw [← Finset.prod_pow, ← W.prod_norm_incl_m hT]
    exact Finset.prod_congr rfl fun σ _ => Real.sq_sqrt (norm_nonneg _)
  have h2 : 0 ≤ ∏ σ : K.K →+* ℂ, Real.sqrt ‖σ (incl K (W.m T))‖ :=
    Finset.prod_nonneg fun σ _ => Real.sqrt_nonneg _
  exact (sq_eq_sq₀ h2 (W.nT_pos hT).le).1 h1

/-- `∏_σ |σ x| = |N_{K/ℚ} x| = |N_{F/ℚ} m|`. -/
theorem prod_norm_X (hT : T ⊆ W.primes) (hX : SizeBounds CΛ (W.m T) X) {x : 𝓞 K.K}
    (hx : x ∈ X) : ∏ σ : K.K →+* ℂ, ‖σ (x : K.K)‖ = W.nT T := by
  have h1 : (∏ σ : K.K →+* ℂ, ‖σ (x : K.K)‖) ^ 2 = W.nT T ^ 2 := by
    rw [← W.prod_norm_incl_m hT, sq]
    nth_rewrite 2 [← prod_compTau (fun σ => ‖σ (x : K.K)‖)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [← (hX x hx).1, incl_relNorm, map_mul, norm_mul]
    rfl
  have h2 : 0 ≤ ∏ σ : K.K →+* ℂ, ‖σ (x : K.K)‖ := Finset.prod_nonneg fun σ _ => norm_nonneg _
  exact (sq_eq_sq₀ h2 (W.nT_pos hT).le).1 h1

/-- If `xy ∈ 𝔞 ∩ 𝔅(3R)` then `y ∈ 𝔅(Y^m)` (Step 1 of the proof of Theorem E). -/
theorem mul_mem_D3_imp (hT : T ⊆ W.primes) (hR : IsRadii K.K R)
    (hX : SizeBounds CΛ (W.m T) X) {x : 𝓞 K.K} (hx : x ∈ X) {y : K.K} (hy : y ∈ 𝔞)
    (h : (x : K.K) * y ∈ D3 K 𝔞 R) : y ∈ boxPts K 𝔞 (YT K CΛ R (W.m T)) := by
  refine mem_boxPts_of_norm_le hy fun σ => ?_
  -- it suffices to treat the chosen embeddings of the places
  have key : ∀ w : InfinitePlace K.K, ‖w.embedding y‖ ≤ YT K CΛ R (W.m T) w.embedding := by
    intro w
    have h1 := (mem_D3.1 h).2 w
    rw [← norm_embedding_eq, map_mul, norm_mul] at h1
    have h2 := (size_bounds hX hx w.embedding).1
    have h3 : 0 < Real.sqrt ‖w.embedding (incl K (W.m T))‖ :=
      Real.sqrt_pos.2 (W.norm_incl_m_pos hT _)
    have h4 := norm_X_pos hT hX hx w.embedding
    unfold YT
    rw [le_div_iff₀ h3]
    have h5 : Real.exp (-CΛ) * Real.exp CΛ = 1 := by rw [← Real.exp_add]; simp
    have h6 : ‖w.embedding y‖ * (Real.exp (-CΛ) * Real.sqrt ‖w.embedding (incl K (W.m T))‖)
        ≤ ‖w.embedding y‖ * ‖w.embedding (x : K.K)‖ :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h7 : ‖w.embedding y‖ * Real.sqrt ‖w.embedding (incl K (W.m T))‖
        = Real.exp CΛ * (‖w.embedding y‖ *
          (Real.exp (-CΛ) * Real.sqrt ‖w.embedding (incl K (W.m T))‖)) := by
      linear_combination (-(‖w.embedding y‖ * Real.sqrt ‖w.embedding (incl K (W.m T))‖)) * h5
    rw [h7]
    have h8 : Real.exp CΛ * (‖w.embedding y‖ *
        (Real.exp (-CΛ) * Real.sqrt ‖w.embedding (incl K (W.m T))‖))
        ≤ Real.exp CΛ * (3 * R w.embedding) :=
      mul_le_mul_of_nonneg_left (h6.trans (by linarith)) (Real.exp_pos _).le
    linarith
  have hYT := isRadii_YT (CΛ := CΛ) hR (W.norm_incl_m_pos hT)
  rcases embedding_mk_eq σ with h4 | h4
  · have := key (mk σ); rwa [h4] at this
  · have := key (mk σ)
    rw [h4, hYT.2, norm_conjugate] at this
    exact this

/-- **The box-intersection step**: `y ∈ 𝔞 ∩ 𝔅(Y^{x,x'})` iff `y ∈ 𝔞`, `xy ∈ 𝔅(3R)` and
`x'y ∈ 𝔅(3R)`. -/
theorem mem_boxPts_Yxx (hT : T ⊆ W.primes) (hX : SizeBounds CΛ (W.m T) X) {x x' : 𝓞 K.K}
    (hx : x ∈ X) (hx' : x' ∈ X) (y : K.K) :
    y ∈ boxPts K 𝔞 (Yxx K R (x : K.K) (x' : K.K)) ↔
      y ∈ 𝔞 ∧ (x : K.K) * y ∈ D3 K 𝔞 R ∧ (x' : K.K) * y ∈ D3 K 𝔞 R := by
  rw [mem_boxPts]
  have hpos : ∀ {x : 𝓞 K.K}, x ∈ X → ∀ w : InfinitePlace K.K, 0 < ‖w.embedding (x : K.K)‖ :=
    fun hx w => norm_X_pos hT hX hx _
  have aux : ∀ {x : 𝓞 K.K}, x ∈ X → ∀ w : InfinitePlace K.K,
      (w y ≤ 3 * R w.embedding / ‖w.embedding (x : K.K)‖ ↔
        w ((x : K.K) * y) ≤ 3 * R w.embedding) := by
    intro x hx w
    rw [le_div_iff₀ (hpos hx w), map_mul, ← norm_embedding_eq w (x : K.K), mul_comm]
  constructor
  · rintro ⟨hy, hw⟩
    refine ⟨hy, mem_D3.2 ⟨int_mul_mem x hy, fun w => (aux hx w).1 ?_⟩,
      mem_D3.2 ⟨int_mul_mem x' hy, fun w => (aux hx' w).1 ?_⟩⟩
    · exact (hw w).trans (min_le_left _ _)
    · exact (hw w).trans (min_le_right _ _)
  · rintro ⟨hy, h1, h2⟩
    exact ⟨hy, fun w => le_min ((aux hx w).2 ((mem_D3.1 h1).2 w))
      ((aux hx' w).2 ((mem_D3.1 h2).2 w))⟩

/-- `x(Y^{x,x'}) ≤ 9^g x(R) / |N_{F/ℚ}(m)|` (`nc:eq:Ybounds`). -/
theorem xR_Yxx_le (hT : T ⊆ W.primes) (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {x x' : 𝓞 K.K} (hx : x ∈ X) (hx' : x' ∈ X) :
    xR K (Yxx K R (x : K.K) (x' : K.K))
      ≤ (3 : ℝ) ^ Fintype.card (K.K →+* ℂ) * xR K R / W.nT T := by
  have h1 : xR K (Yxx K R (x : K.K) (x' : K.K)) ≤ ∏ σ : K.K →+* ℂ, 3 * R σ / ‖σ (x : K.K)‖ := by
    unfold xR Yxx
    refine Finset.prod_le_prod₀ (fun σ _ => ?_) fun σ _ => min_le_left _ _
    have := hR.1 σ
    have h1 := norm_X_pos hT hX hx σ
    have h2 := norm_X_pos hT hX hx' σ
    exact le_min (by positivity) (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_norm_X hT hX hx, Finset.prod_const,
    Finset.card_univ]
  rfl

/-- `Y^{x,x'}_σ ≥ 3 e^{-C_Λ} R_σ / √|σ(m)|`. -/
theorem le_Yxx (hT : T ⊆ W.primes) (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {x x' : 𝓞 K.K} (hx : x ∈ X) (hx' : x' ∈ X) (σ : K.K →+* ℂ) :
    3 * Real.exp (-CΛ) * R σ / Real.sqrt ‖σ (incl K (W.m T))‖
      ≤ Yxx K R (x : K.K) (x' : K.K) σ := by
  have h3 : 0 < Real.sqrt ‖σ (incl K (W.m T))‖ := Real.sqrt_pos.2 (W.norm_incl_m_pos hT _)
  have hR0 := hR.1 σ
  have aux : ∀ {x : 𝓞 K.K}, x ∈ X → 3 * Real.exp (-CΛ) * R σ / Real.sqrt ‖σ (incl K (W.m T))‖
      ≤ 3 * R σ / ‖σ (x : K.K)‖ := by
    intro x hx
    have h1 := (size_bounds hX hx σ).2
    have h2 := norm_X_pos hT hX hx σ
    rw [div_le_div_iff₀ h3 h2]
    have h5 : Real.exp (-CΛ) * Real.exp CΛ = 1 := by rw [← Real.exp_add]; simp
    have h6 : 3 * Real.exp (-CΛ) * R σ * ‖σ (x : K.K)‖
        ≤ 3 * Real.exp (-CΛ) * R σ * (Real.exp CΛ * Real.sqrt ‖σ (incl K (W.m T))‖) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h6.trans (le_of_eq ?_)
    linear_combination (3 * R σ * Real.sqrt ‖σ (incl K (W.m T))‖) * h5
  exact le_min (aux hx) (aux hx')

/-- `x(Y^{x,x'}) ≥ 9^g e^{-2gC_Λ} x(R) / |N_{F/ℚ}(m)|` (`nc:eq:Ybounds`). -/
theorem le_xR_Yxx (hT : T ⊆ W.primes) (hR : IsRadii K.K R) (hX : SizeBounds CΛ (W.m T) X)
    {x x' : 𝓞 K.K} (hx : x ∈ X) (hx' : x' ∈ X) :
    ((3 : ℝ) * Real.exp (-CΛ)) ^ Fintype.card (K.K →+* ℂ) * xR K R / W.nT T
      ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) := by
  have h1 : ∏ σ : K.K →+* ℂ, 3 * Real.exp (-CΛ) * R σ / Real.sqrt ‖σ (incl K (W.m T))‖
      ≤ xR K (Yxx K R (x : K.K) (x' : K.K)) := by
    unfold xR
    refine Finset.prod_le_prod₀ (fun σ _ => ?_) fun σ _ => le_Yxx hT hR hX hx hx' σ
    have := hR.1 σ
    positivity
  refine le_trans (le_of_eq ?_) h1
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_sqrt_norm_incl_m hT,
    Finset.prod_const, Finset.card_univ]
  rfl

end Fixed

/-! ## Transfer of the major arcs -/

theorem pairing_mul (θ a z : mixedSpace K.K) : pairing K (θ * a) z = pairing K θ (a * z) := by
  unfold pairing
  simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_assoc]

/-- `⟨θ b, y⟩ = ⟨θ, b y⟩`. -/
theorem ip_mul (θ : mixedSpace K.K) (b y : K.K) :
    pairing K (θ * mixedEmbedding K.K b) (mixedEmbedding K.K y) = ip K θ (b * y) := by
  unfold ip; rw [pairing_mul, map_mul]

/-- `𝔣_𝔞(t) (b) ⊆ 𝔣_𝔞(t/b)`, hence `N𝔣_𝔞(t/b) ≤ N𝔣_𝔞(t) |N b|`. -/
theorem absNorm_condIdeal_div (t : K.K) {b : 𝓞 K.K} (hb : b ≠ 0) :
    Ideal.absNorm (condIdeal K 𝔞 (t * (b : K.K)⁻¹))
      ≤ Ideal.absNorm (condIdeal K 𝔞 t) * Ideal.absNorm (Ideal.span {b}) := by
  have hbK : (b : K.K) ≠ 0 := by exact_mod_cast hb
  have hle : condIdeal K 𝔞 t * Ideal.span {b} ≤ condIdeal K 𝔞 (t * (b : K.K)⁻¹) := by
    rw [Ideal.mul_le]
    intro r hr s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    show ((r * (c * b) : 𝓞 K.K) : K.K) * (t * (b : K.K)⁻¹) ∈ dualA K 𝔞
    have h1 : ((r * (c * b) : 𝓞 K.K) : K.K) * (t * (b : K.K)⁻¹) = (c : K.K) * ((r : K.K) * t) := by
      push_cast
      field_simp
    rw [h1]
    exact int_mul_mem c hr
  have hle' : condIdeal K 𝔞 (t * (b : K.K)⁻¹) ≤ condIdeal K 𝔞 t := by
    intro r hr
    show (r : K.K) * t ∈ dualA K 𝔞
    have h1 : (r : K.K) * t = (b : K.K) * ((r : K.K) * (t * (b : K.K)⁻¹)) := by
      field_simp
    rw [h1]
    exact int_mul_mem b hr
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_mul] at hdvd
  by_cases h0 : Ideal.absNorm (condIdeal K 𝔞 t) * Ideal.absNorm (Ideal.span {b}) = 0
  · have hb0 : Ideal.absNorm (Ideal.span {b}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hb
    have h1 : condIdeal K 𝔞 t = ⊥ :=
      Ideal.absNorm_eq_zero_iff.1 ((Nat.mul_eq_zero.1 h0).resolve_right hb0)
    have h2 : condIdeal K 𝔞 (t * (b : K.K)⁻¹) = ⊥ := le_bot_iff.1 (h1 ▸ hle')
    rw [h2]; simp
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd

/-- **The transfer of the major arcs** ("Off-diagonal terms" in the proof of Theorem E): if
`θ b ∈ 𝔐_𝔞(Q₁, 𝒦₁; Y)` then `θ ∈ 𝔐_𝔞(Q, 𝒦; R)`, provided `Q₁ |N_{K/ℚ} b| ≤ Q` and
`𝒦₁ / (Y_σ |σ b|) ≤ 𝒦 / R_σ` at every place. -/
theorem mem_majorArcs_of_mul {Q Q₁ 𝒦 𝒦₁ : ℝ} {R Y : (K.K →+* ℂ) → ℝ} {b : 𝓞 K.K} (hb : b ≠ 0)
    (hQ₁ : 0 ≤ Q₁) (hQ : Q₁ * Ideal.absNorm (Ideal.span {b}) ≤ Q)
    (h𝒦 : ∀ w : InfinitePlace K.K, 𝒦₁ / Y w.embedding / w (b : K.K) ≤ 𝒦 / R w.embedding)
    {θ : mixedSpace K.K} (h : θ * mixedEmbedding K.K (b : K.K) ∈ majorArcs K 𝔞 Q₁ 𝒦₁ Y) :
    θ ∈ majorArcs K 𝔞 Q 𝒦 R := by
  have hbK : (b : K.K) ≠ 0 := by exact_mod_cast hb
  obtain ⟨t, ht, hw⟩ := h
  refine ⟨t * (b : K.K)⁻¹, ?_, fun w => ?_⟩
  · have h1 := absNorm_condIdeal_div (𝔞 := 𝔞) t hb
    have h2 : ((Ideal.absNorm (condIdeal K 𝔞 (t * (b : K.K)⁻¹)) : ℕ) : ℝ)
        ≤ (Ideal.absNorm (condIdeal K 𝔞 t) : ℝ) * (Ideal.absNorm (Ideal.span {b}) : ℝ) := by
      exact_mod_cast h1
    refine h2.trans (le_trans ?_ hQ)
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  · have hwb : 0 < w (b : K.K) := w.pos_iff.2 hbK
    have e1 : θ * mixedEmbedding K.K (b : K.K) - mixedEmbedding K.K t
        = (θ - mixedEmbedding K.K (t * (b : K.K)⁻¹)) * mixedEmbedding K.K (b : K.K) := by
      rw [sub_mul, ← map_mul, inv_mul_cancel_right₀ hbK]
    have h1 := hw w
    rw [e1, map_mul, normAtPlace_apply] at h1
    refine le_trans ?_ (h𝒦 w)
    rw [le_div_iff₀ hwb]
    exact h1

end

end Sieve
end PartIV
end ArithmeticRigidity
