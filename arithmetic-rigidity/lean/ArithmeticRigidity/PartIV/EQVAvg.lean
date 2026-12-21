/-
# Part IV, Lemma `nc:lem:weak`(ii) for continuous functions on `𝕋_F × (0, 1]`, in the form of sums
over ideals

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:weak`, last paragraph ("Finite linear
combinations of the functions `ω(ϑ) 1_{[0, ζ₀]}(ζ)` approximate every continuous function …, by
(SW) and uniform continuity in `ζ`"), for the twisted sums (ii). See `EQVFinal.lean`.

* `cum_negl`: if `∑_{𝔪 ∈ S_a ∩ 𝒞, N𝔪 ≤ y} ξ(𝔪) ω(θ(𝔪)) = o(y/√(log y))` for all characters `ω` of
  `𝕋_F`, the same holds with a continuous function `p` on `𝕋_F` in place of `ω` ((SW):
  `EQW.char_to_cont_zero` on the compact group `EQT.TF K`);
* `ray b t`: the point of the ray `ℝ_{>0} t` of norm `b`; `torusFn_ray`;
* `isum_negl`: for a continuous `U`-invariant function `Q` on `F_ℝ^×` that vanishes outside
  `{r ≤ N ≤ R}` (a continuous function with compact support on `𝕋_F × (0, ∞)`),
  `∑_{𝔪 ∈ S_a ∩ 𝒞} ξ(𝔪) Q(ν_𝔪/λ) = o(λ^g/√(log λ^g))`: the variable `ζ = N(ν_𝔪/λ)` is cut into
  intervals `(b_j, b_{j+1}]` on which `Q` is replaced by its value on the ray at norm `b_{j+1}`
  (`EQV.unif_ray`).

Hypotheses: (L) `EQ.CharactersDense` ((SW)); `EQO.LemDirichlet` (a) (for the total mass).
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.EQVIdeal

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQV

open PartIII EQ EQS EQO EQW EQT

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. Rescaling `o(y/√(log y))` -/

theorem sa_pos {x : ℝ} (hx : 1 < x) : 0 < sa x :=
  div_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos hx))

/-- If `|F(y)| √(log y)/y ≤ c` for large `y`, then `|F(κ x)| ≤ 2 κ c x/√(log x)` for large `x`. -/
theorem rescale {F : ℝ → ℝ} {c κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ y in atTop, |F y| * (Real.sqrt (Real.log y) / y) ≤ c) :
    ∀ᶠ x in atTop, |F (κ * x)| ≤ 2 * κ * c * sa x := by
  have ht : Tendsto (fun x : ℝ => κ * x) atTop atTop := tendsto_id.const_mul_atTop hκ
  filter_upwards [ht.eventually h, eventually_gt_atTop (1 : ℝ),
    ht.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_ge_atTop (Real.exp (2 * |Real.log κ|))] with x h1 hx1 hy1 hx2
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hly : 0 < Real.log (κ * x) := Real.log_pos hy1
  have h3 : 2 * |Real.log κ| ≤ Real.log x := by
    rw [← Real.log_exp (2 * |Real.log κ|)]
    exact Real.log_le_log (Real.exp_pos _) hx2
  have h4 : Real.log x ≤ 4 * Real.log (κ * x) := by
    rw [Real.log_mul hκ.ne' hx0.ne']
    have := neg_abs_le (Real.log κ)
    have := abs_nonneg (Real.log κ)
    linarith
  have h5 : Real.sqrt (Real.log x) ≤ 2 * Real.sqrt (Real.log (κ * x)) := by
    calc Real.sqrt (Real.log x) ≤ Real.sqrt (4 * Real.log (κ * x)) := Real.sqrt_le_sqrt h4
      _ = 2 * Real.sqrt (Real.log (κ * x)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hsx : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.2 hlx
  have hsy : 0 < Real.sqrt (Real.log (κ * x)) := Real.sqrt_pos.2 hly
  have hy0 : 0 < κ * x := by linarith
  have hc : 0 ≤ c := le_trans (mul_nonneg (abs_nonneg _) (div_nonneg hsy.le hy0.le)) h1
  have h6 : |F (κ * x)| ≤ c * (κ * x) / Real.sqrt (Real.log (κ * x)) := by
    rw [le_div_iff₀ hsy]
    have := mul_le_mul_of_nonneg_right h1 hy0.le
    calc |F (κ * x)| * Real.sqrt (Real.log (κ * x))
        = |F (κ * x)| * (Real.sqrt (Real.log (κ * x)) / (κ * x)) * (κ * x) := by field_simp
      _ ≤ c * (κ * x) := this
  refine h6.trans ?_
  unfold sa
  rw [div_le_iff₀ hsy]
  have h7 : x ≤ x / Real.sqrt (Real.log x) * (2 * Real.sqrt (Real.log (κ * x))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsx]
    exact mul_le_mul_of_nonneg_left h5 hx0.le
  calc c * (κ * x) = κ * c * x := by ring
    _ ≤ κ * c * (x / Real.sqrt (Real.log x) * (2 * Real.sqrt (Real.log (κ * x)))) :=
        mul_le_mul_of_nonneg_left h7 (mul_nonneg hκ.le hc)
    _ = _ := by ring

/-- `f = o(y/√(log y))` gives `|f(κ x)| ≤ ε x/√(log x)` for large `x`. -/
theorem negl_scaled {f : ℝ → ℂ} (hf : IsNegl f) {κ : ℝ} (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ‖f (κ * x)‖ ≤ ε * sa x := by
  have h1 : ∀ᶠ y in atTop, |‖f y‖| * (Real.sqrt (Real.log y) / y) ≤ ε / (2 * κ) := by
    have h2 := Metric.tendsto_nhds.1 hf (ε / (2 * κ)) (by positivity)
    filter_upwards [h2, eventually_gt_atTop (1 : ℝ)] with y hy hy1
    rw [dist_eq_norm, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (Real.sqrt_nonneg _) (by linarith))] at hy
    rw [abs_norm]
    exact hy.le
  filter_upwards [rescale hκ h1] with x hx
  rw [abs_norm] at hx
  calc ‖f (κ * x)‖ ≤ 2 * κ * (ε / (2 * κ)) * sa x := hx
    _ = ε * sa x := by field_simp

/-- The number of `𝔪 ∈ S_a` with `N𝔪 ≤ κ x` is `O(x/√(log x))` (Lemma `nc:lem:dirichlet`(a)). -/
theorem mass_scaled (hD : LemDirichlet K) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) {κ : ℝ}
    (hκ : 0 < κ) : ∃ Bm : ℝ, 0 ≤ Bm ∧ ∀ᶠ x in atTop,
      (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ κ * x}).ncard : ℝ) ≤
        Bm * sa x := by
  set L : ℝ := dProd K V a * bK K
  have h1 : ∀ᶠ y in atTop, |(({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ)| * (Real.sqrt (Real.log y) / y) ≤ |L| + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 (hD.1 V a) 1 one_pos] with y hy
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub ((({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) * (Real.sqrt (Real.log y) / y)) L
    have := le_abs_self ((({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) * (Real.sqrt (Real.log y) / y))
    linarith
  refine ⟨2 * κ * (|L| + 1), by positivity, ?_⟩
  filter_upwards [rescale hκ h1] with x hx
  rwa [abs_of_nonneg (Nat.cast_nonneg _)] at hx

/-! ## 2. From characters of `𝕋_F` to continuous functions on `𝕋_F` -/

/-- A function `p` on `𝕋_F` as a function on ideals: `p(θ(𝔪))` for `𝔪 ∈ 𝒞`, `0` otherwise. -/
def tfun (p : TF K → ℂ) (𝔪 : Ideal (𝓞 K.F)) : ℂ :=
  if InC K 𝔞 𝔪 then p (proj K (mixedEmbedding K.F (gen K 𝔞 𝔪))) else 0

variable {K 𝔞}

/-- **Lemma `nc:lem:weak`(ii) for `f = p(ϑ) 1_{[0, ζ₀]}(ζ)`, `p` continuous on `𝕋_F`**, from the
case of characters, by (SW). -/
theorem cum_negl (hSW : CharactersDense) (hD : LemDirichlet K) (V : Finset (PrimeF K))
    (a : PrimeF K → ℕ) (ξ : Ideal (𝓞 K.F) → ℂ) (hξ1 : ∀ 𝔪, ‖ξ 𝔪‖ ≤ 1)
    (Hξ : ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪))
    {p : TF K → ℂ} (hp : Continuous p) :
    IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * tfun K 𝔞 p 𝔪) := by
  set s : ℝ → Finset (Ideal (𝓞 K.F)) := fun y => (idealSet_finite K (Sa K V a) y).toFinset with hs
  set w : ℝ → Ideal (𝓞 K.F) → ℝ := fun y _ => |Real.sqrt (Real.log y) / y| with hw
  set c : Ideal (𝓞 K.F) → ℂ := fun 𝔪 => ξ 𝔪 * (if InC K 𝔞 𝔪 then 1 else 0) with hc
  set θ : ℝ → Ideal (𝓞 K.F) → TF K := fun _ 𝔪 => proj K (mixedEmbedding K.F (gen K 𝔞 𝔪)) with hθ
  have key : ∀ (f : TF K → ℂ) (y : ℝ), 0 < y → avg s w c θ f y =
      idealSum K (Sa K V a) (fun 𝔪 => ξ 𝔪 * tfun K 𝔞 f 𝔪) y *
        ((Real.sqrt (Real.log y) / y : ℝ) : ℂ) := by
    intro f y hy
    unfold avg idealSum
    rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K (Sa K V a) y), Finset.sum_mul]
    refine Finset.sum_congr rfl fun 𝔪 _ => ?_
    simp only [hw, hc, hθ, tfun]
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hy.le)]
    split_ifs <;> ring
  have hcn : ∀ 𝔪, ‖c 𝔪‖ ≤ 1 := by
    intro 𝔪
    simp only [hc]
    split_ifs
    · rw [mul_one]; exact hξ1 𝔪
    · rw [mul_zero, norm_zero]; exact zero_le_one
  have hmass : ∃ B : ℝ, ∀ᶠ y in atTop, ∑ 𝔪 ∈ s y, w y 𝔪 ≤ B := by
    refine ⟨dProd K V a * bK K + 1, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 (hD.1 V a) 1 one_pos, eventually_gt_atTop (0 : ℝ)]
      with y hy hy0
    rw [Real.dist_eq] at hy
    simp only [hw, hs, Finset.sum_const, nsmul_eq_mul]
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hy0.le),
      ← Set.ncard_eq_toFinset_card _ (idealSet_finite K (Sa K V a) y)]
    linarith [(abs_lt.1 hy).2]
  have hχ : ∀ χ : TF K →* Circle, Continuous χ →
      Tendsto (avg s w c θ fun g => (χ g : ℂ)) atTop (𝓝 0) := by
    intro χ hχc
    have h1 := Hξ _ (isTorusChar_of_char χ hχc)
    refine Tendsto.congr' ?_ h1
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [key _ y hy]
    congr 1
    refine idealSum_congr K (fun 𝔪 _ => ?_) y
    rw [thetaChar_gen]
    rfl
  have h2 := char_to_cont_zero hSW (fun _ _ => abs_nonneg _) hcn hmass hχ hp
  refine Tendsto.congr' ?_ h2
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact key p y hy

/-- `idealSum(y₂) - idealSum(y₁)` is the sum over `y₁ < N𝔪 ≤ y₂`. -/
theorem idealSum_diff (𝒜 : Set (Ideal (𝓞 K.F))) (f : Ideal (𝓞 K.F) → ℂ) {y₁ y₂ y₃ : ℝ}
    (h12 : y₁ ≤ y₂) (h23 : y₂ ≤ y₃) :
    idealSum K 𝒜 f y₂ - idealSum K 𝒜 f y₁ = ∑ 𝔪 ∈ (idealSet_finite K 𝒜 y₃).toFinset,
      if y₁ < (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y₂ then f 𝔪 else 0 := by
  have h : ∀ y : ℝ, y ≤ y₃ → idealSum K 𝒜 f y = ∑ 𝔪 ∈ (idealSet_finite K 𝒜 y₃).toFinset,
      if (Ideal.absNorm 𝔪 : ℝ) ≤ y then f 𝔪 else 0 := by
    intro y hy
    unfold idealSum
    rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext 𝔪
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hy⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [h y₂ h23, h y₁ (h12.trans h23), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun 𝔪 _ => ?_
  by_cases h1 : (Ideal.absNorm 𝔪 : ℝ) ≤ y₁
  · rw [if_pos (h1.trans h12), if_pos h1, if_neg (fun h => absurd h.1 (not_lt.2 h1)), sub_self]
  · by_cases h2 : (Ideal.absNorm 𝔪 : ℝ) ≤ y₂
    · rw [if_pos h2, if_neg h1, if_pos ⟨not_le.1 h1, h2⟩, sub_zero]
    · rw [if_neg h2, if_neg h1, if_neg (fun h => h2 h.2), sub_zero]

/-- The bands `(b_j, b_{j+1}]`, `j < n`, partition `(b_0, b_n]`. -/
theorem band_sum {M : Type*} [AddCommMonoid M] (b : ℕ → ℝ) (hb : Monotone b) (n : ℕ) (z : ℝ)
    (c : M) : ∑ j ∈ Finset.range n, (if b j < z ∧ z ≤ b (j + 1) then c else 0) =
      if b 0 < z ∧ z ≤ b n then c else 0 := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, if_neg]
    exact fun h => absurd h.1 (not_lt.2 h.2)
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : z ≤ b n
    · rw [if_neg (fun h : b n < z ∧ z ≤ b (n + 1) => absurd h.1 (not_lt.2 h1)), add_zero]
      by_cases h0 : b 0 < z
      · rw [if_pos ⟨h0, h1⟩, if_pos ⟨h0, h1.trans (hb (Nat.le_succ n))⟩]
      · rw [if_neg (fun h => h0 h.1), if_neg (fun h => h0 h.1)]
    · have h2 : b n < z := not_le.1 h1
      have h0 : b 0 < z := lt_of_le_of_lt (hb (Nat.zero_le n)) h2
      rw [if_neg (fun h : b 0 < z ∧ z ≤ b n => h1 h.2), zero_add]
      by_cases h3 : z ≤ b (n + 1)
      · rw [if_pos ⟨h2, h3⟩, if_pos ⟨h0, h3⟩]
      · rw [if_neg (fun h => h3 h.2), if_neg (fun h => h3 h.2)]

/-! ## 3. The point of a ray of given norm -/

variable (K)

/-- The point of the ray `ℝ_{>0} t` of norm `b`. -/
def ray (b : ℝ) (t : mixedSpace K.F) : mixedSpace K.F :=
  (b / mixedEmbedding.norm t) ^ ((1 : ℝ) / (Module.finrank ℚ K.F : ℝ)) • t

variable {K}

theorem norm_pos_of_mem_Om {t : mixedSpace K.F} (ht : t ∈ Om K) : 0 < mixedEmbedding.norm t :=
  lt_of_le_of_ne (mixedEmbedding.norm_nonneg t) (Ne.symm ht)

theorem finrank_ne_zero : ((Module.finrank ℚ K.F : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Module.finrank_pos.ne'

theorem ray_mem_Om {b : ℝ} (hb : 0 < b) {t : mixedSpace K.F} (ht : t ∈ Om K) : ray K b t ∈ Om K :=
  smul_mem_Om (Real.rpow_pos_of_pos (div_pos hb (norm_pos_of_mem_Om ht)) _) ht

theorem ray_smul {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) {t : mixedSpace K.F} (ht : t ∈ Om K) :
    ray K b (c • t) = ray K b t := by
  have hN := norm_pos_of_mem_Om ht
  unfold ray
  rw [mixedEmbedding.norm_smul, abs_of_pos hc, smul_smul]
  congr 1
  have e : b / (c ^ Module.finrank ℚ K.F * mixedEmbedding.norm t) =
      b / mixedEmbedding.norm t * (c⁻¹) ^ Module.finrank ℚ K.F := by
    rw [inv_pow]; field_simp
  rw [e, Real.mul_rpow (div_pos hb hN).le (pow_nonneg (inv_pos.2 hc).le _), one_div,
    Real.pow_rpow_inv_natCast (inv_pos.2 hc).le Module.finrank_pos.ne', mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

theorem ray_um (b : ℝ) (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F) :
    ray K b (um K u t) = um K u (ray K b t) := by
  unfold ray
  rw [norm_um, um_smul]

theorem continuousOn_ray {b : ℝ} (hb : 0 < b) : ContinuousOn (ray K b) (Om K) := by
  unfold ray
  refine ContinuousOn.smul (ContinuousOn.rpow_const (continuousOn_const.div
    (mixedEmbedding.continuous_norm K.F).continuousOn fun t ht => ht) fun t ht => Or.inl
      (div_pos hb (norm_pos_of_mem_Om ht)).ne') continuousOn_id

/-- `t ↦ Q(ray b t)` is a continuous function on `𝕋_F`. -/
theorem torusFn_ray {Q : mixedSpace K.F → ℝ} (hQc : ContinuousOn Q (Om K))
    (hQU : ∀ (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F), Q (um K u t) = Q t) {b : ℝ} (hb : 0 < b) :
    TorusFn K (fun t => ((Q (ray K b t) : ℝ) : ℂ)) := by
  refine ⟨?_, fun c t hc ht => ?_, fun u t _ => ?_⟩
  · exact Complex.continuous_ofReal.comp_continuousOn
      (hQc.comp (continuousOn_ray hb) fun t ht => ray_mem_Om hb ht)
  · show ((Q (ray K b (c • t)) : ℝ) : ℂ) = _
    rw [ray_smul hb hc ht]
  · show ((Q (ray K b (um K u t)) : ℝ) : ℂ) = _
    rw [ray_um, hQU]

/-- On a band `N(t) ≤ b ≤ (1 + δ) N(t)` the value of `Q` at `t` is close to its value on the ray
at norm `b`. -/
theorem band_close {Q : mixedSpace K.F → ℝ} {a₀ b₀ δ ε : ℝ} (ha₀ : 0 < a₀)
    (hδ : ∀ t : mixedSpace K.F, a₀ ≤ mixedEmbedding.norm t → mixedEmbedding.norm t ≤ b₀ →
      ∀ s : ℝ, 1 ≤ s → s ≤ 1 + δ → |Q (s • t) - Q t| ≤ ε)
    {t : mixedSpace K.F} (h1 : a₀ ≤ mixedEmbedding.norm t) (h2 : mixedEmbedding.norm t ≤ b₀)
    {b : ℝ} (h3 : mixedEmbedding.norm t ≤ b) (h4 : b ≤ (1 + δ) * mixedEmbedding.norm t) :
    |Q (ray K b t) - Q t| ≤ ε := by
  have hN : 0 < mixedEmbedding.norm t := lt_of_lt_of_le ha₀ h1
  have h5 : 1 ≤ b / mixedEmbedding.norm t := (one_le_div hN).2 h3
  have h6 : b / mixedEmbedding.norm t ≤ 1 + δ := (div_le_iff₀ hN).2 h4
  have hg : (0 : ℝ) < (Module.finrank ℚ K.F : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hg1 : (1 : ℝ) ≤ (Module.finrank ℚ K.F : ℝ) := by exact_mod_cast Module.finrank_pos
  refine hδ t h1 h2 _ (Real.one_le_rpow h5 (by positivity)) ?_
  exact (Real.rpow_le_self_of_one_le h5 ((div_le_one hg).2 hg1)).trans h6

/-! ## 4. The main estimate -/

/-- **Lemma `nc:lem:weak`(ii) for a continuous function with compact support on
`𝕋_F × (0, ∞)`**, in the form of a sum over ideals: for a continuous `U`-invariant function `Q` on
`F_ℝ^×` that vanishes outside `{r ≤ N ≤ R}`,
`∑_{𝔪 ∈ S_a ∩ 𝒞} ξ(𝔪) Q(ν_𝔪/λ) = o(λ^g/√(log λ^g))`. -/
theorem isum_negl (hSW : CharactersDense) (hD : LemDirichlet K) (h𝔞 : 𝔞 ≠ 0)
    (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (ξ : Ideal (𝓞 K.F) → ℂ) (hξ1 : ∀ 𝔪, ‖ξ 𝔪‖ ≤ 1)
    (Hξ : ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪))
    {Q : mixedSpace K.F → ℝ} (hQc : ContinuousOn Q (Om K))
    (hQU : ∀ (u : (𝓞 K.F)ˣ) (t : mixedSpace K.F), Q (um K u t) = Q t) {r R : ℝ} (hr : 0 < r)
    (hQs : ∀ t, Q t ≠ 0 → r ≤ mixedEmbedding.norm t ∧ mixedEmbedding.norm t ≤ R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, ‖isum K 𝔞 (Sa K V a) ξ Q x‖ ≤ ε * sa x := by
  intro ε hε
  set Nn : ℝ := ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) with hNn
  have hNn0 : 0 < Nn := EQS.absNormN_pos K 𝔞 h𝔞
  set R' : ℝ := max R r with hR'
  have hrR' : r ≤ R' := le_max_right _ _
  obtain ⟨Bm, hBm0, hBm⟩ := mass_scaled K hD V a (κ := (R' + r) / Nn) (div_pos (by linarith) hNn0)
  set ε₁ : ℝ := ε / (2 * (Bm + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := unif_ray hQc hQU (a := r / 2) (b := R' + r) (half_pos hr) hε₁0
  set η : ℝ := min δ 1 * (r / 2) with hη
  have hη0 : 0 < η := by positivity
  set b : ℕ → ℝ := fun j => r / 2 + j * η with hb
  have hbsucc : ∀ j, b (j + 1) = b j + η := fun j => by simp only [hb]; push_cast; ring
  have hbmono : Monotone b := monotone_nat_of_le_succ fun j => by rw [hbsucc]; linarith
  have hb_lo : ∀ j, r / 2 ≤ b j := fun j => by
    have : (0 : ℝ) ≤ (j : ℝ) * η := by positivity
    simp only [hb]; linarith
  have hbpos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by positivity) (hb_lo j)
  have hbstep : ∀ j, b (j + 1) ≤ (1 + δ) * b j := by
    intro j
    rw [hbsucc]
    have h1 : η ≤ δ * (r / 2) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : δ * (r / 2) ≤ δ * b j := mul_le_mul_of_nonneg_left (hb_lo j) hδ0.le
    linarith
  set n : ℕ := ⌈(R' - r / 2) / η⌉₊ + 1 with hn
  have hcancel : (R' - r / 2) / η * η = R' - r / 2 := div_mul_cancel₀ _ hη0.ne'
  have hηr : η ≤ r / 2 := by
    calc η ≤ 1 * (r / 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = r / 2 := one_mul _
  have hbnR : R' ≤ b n := by
    have h1 := Nat.le_ceil ((R' - r / 2) / η)
    have h2 : (R' - r / 2) / η * η ≤ (⌈(R' - r / 2) / η⌉₊ : ℝ) * η :=
      mul_le_mul_of_nonneg_right h1 hη0.le
    simp only [hb, hn]; push_cast
    linarith
  have hbn_top : b n ≤ R' + r := by
    have hz : 0 ≤ (R' - r / 2) / η := div_nonneg (by linarith) hη0.le
    have h1 := Nat.ceil_lt_add_one hz
    have h2 : (⌈(R' - r / 2) / η⌉₊ : ℝ) * η ≤ ((R' - r / 2) / η + 1) * η :=
      mul_le_mul_of_nonneg_right h1.le hη0.le
    simp only [hb, hn]; push_cast
    linarith
  have hex : ∀ j : ℕ, ∃ p : TF K → ℂ, Continuous p ∧
      ∀ t ∈ Om K, p (proj K t) = ((Q (ray K (b j) t) : ℝ) : ℂ) :=
    fun j => exists_desc (torusFn_ray hQc hQU (hbpos j))
  choose p hpc hpe using hex
  have hn0 : (0 : ℝ) < (n : ℝ) := by simp only [hn]; positivity
  set ε₂ : ℝ := ε / (4 * n) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hneg : ∀ j : ℕ, IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * tfun K 𝔞 (p j) 𝔪) :=
    fun j => cum_negl hSW hD V a ξ hξ1 Hξ (hpc j)
  have hev1 : ∀ᶠ x in atTop, ∀ j ∈ Finset.range n,
      ‖idealSum K (Sa K V a) (fun 𝔪 => ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪) (b (j + 1) / Nn * x)‖ ≤
        ε₂ * sa x ∧
      ‖idealSum K (Sa K V a) (fun 𝔪 => ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪) (b j / Nn * x)‖ ≤
        ε₂ * sa x := by
    rw [Filter.eventually_all_finset]
    intro j _
    exact (negl_scaled (hneg (j + 1)) (div_pos (hbpos (j + 1)) hNn0) hε₂0).and
      (negl_scaled (hneg (j + 1)) (div_pos (hbpos j) hNn0) hε₂0)
  filter_upwards [hBm, hev1, eventually_gt_atTop (1 : ℝ)] with x hmass hx1 hxgt
  have hx0 : 0 < x := by linarith
  have hsa := sa_pos hxgt
  set S : Finset (Ideal (𝓞 K.F)) := (idealSet_finite K (Sa K V a) (b n / Nn * x)).toFinset with hS
  set z : Ideal (𝓞 K.F) → ℝ := fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) * Nn / x with hz
  set G : Ideal (𝓞 K.F) → ℂ := fun 𝔪 =>
    if InC K 𝔞 𝔪 then ξ 𝔪 * (Q (pt K x (gen K 𝔞 𝔪)) : ℂ) else 0 with hG
  have hnorm : ∀ 𝔪, InC K 𝔞 𝔪 → mixedEmbedding.norm (pt K x (gen K 𝔞 𝔪)) = z 𝔪 :=
    fun 𝔪 h => norm_pt hx0 (gen_spec h)
  have hGsupp : ∀ 𝔪, G 𝔪 ≠ 0 → InC K 𝔞 𝔪 ∧ r ≤ z 𝔪 ∧ z 𝔪 ≤ R := by
    intro 𝔪 h
    by_cases hC : InC K 𝔞 𝔪
    · simp only [hG, hC, if_true] at h
      have hQ : Q (pt K x (gen K 𝔞 𝔪)) ≠ 0 := fun h0 => h (by rw [h0]; simp)
      have := hQs _ hQ
      rw [hnorm 𝔪 hC] at this
      exact ⟨hC, this⟩
    · simp only [hG, hC, if_false] at h
      exact absurd rfl h
  have hzN : ∀ (𝔪 : Ideal (𝓞 K.F)) (y : ℝ), z 𝔪 ≤ y ↔ (Ideal.absNorm 𝔪 : ℝ) ≤ y / Nn * x := by
    intro 𝔪 y
    simp only [hz]
    rw [div_le_iff₀ hx0, div_mul_eq_mul_div, le_div_iff₀ hNn0]
  have hzN' : ∀ (𝔪 : Ideal (𝓞 K.F)) (y : ℝ), y < z 𝔪 ↔ y / Nn * x < (Ideal.absNorm 𝔪 : ℝ) := by
    intro 𝔪 y
    simp only [hz]
    rw [lt_div_iff₀ hx0, div_mul_eq_mul_div, div_lt_iff₀ hNn0]
  have hRbn : R ≤ b n := (le_max_left _ _).trans hbnR
  -- the sum over ideals as a finite sum
  have h1 : isum K 𝔞 (Sa K V a) ξ Q x = ∑ 𝔪 ∈ S, G 𝔪 := by
    unfold isum
    have e : (∑ᶠ 𝔪 ∈ {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧ InC K 𝔞 𝔪},
        ξ 𝔪 * (Q (pt K x (gen K 𝔞 𝔪)) : ℂ)) =
        ∑ᶠ 𝔪 ∈ {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧ InC K 𝔞 𝔪}, G 𝔪 :=
      finsum_mem_congr rfl fun 𝔪 h𝔪 => by
        have hC : InC K 𝔞 𝔪 := h𝔪.2
        simp only [hG, hC, if_true]
    rw [e]
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext 𝔪
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe, hS,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      obtain ⟨-, -, h5⟩ := hGsupp 𝔪 h4
      exact ⟨⟨h2, (hzN 𝔪 _).1 (h5.trans hRbn)⟩, h4⟩
    · rintro ⟨⟨h2, -⟩, h4⟩
      exact ⟨⟨h2, (hGsupp 𝔪 h4).1⟩, h4⟩
  -- the bands
  have h2 : ∑ 𝔪 ∈ S, G 𝔪 = ∑ j ∈ Finset.range n, ∑ 𝔪 ∈ S,
      (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then G 𝔪 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun 𝔪 _ => ?_
    rw [band_sum b hbmono n (z 𝔪) (G 𝔪)]
    by_cases hG0 : G 𝔪 = 0
    · rw [hG0]; simp
    · obtain ⟨-, h5, h6⟩ := hGsupp 𝔪 hG0
      have hb0 : b 0 < z 𝔪 := by
        have : b 0 = r / 2 := by simp only [hb]; push_cast; ring
        rw [this]; linarith
      rw [if_pos ⟨hb0, h6.trans hRbn⟩]
  have h3 : ∀ j ∈ Finset.range n,
      ‖∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then G 𝔪 else 0)‖ ≤
        ε₁ * (∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then (1 : ℝ) else 0)) +
          2 * ε₂ * sa x := by
    intro j hj
    obtain ⟨hA, hB⟩ := hx1 j hj
    have hbj1 : b (j + 1) ≤ b n := hbmono (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
    have hxNn : 0 ≤ x / Nn := (div_pos hx0 hNn0).le
    have hle1 : b j / Nn * x ≤ b (j + 1) / Nn * x := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hbmono (Nat.le_succ j)) hxNn
    have hle2 : b (j + 1) / Nn * x ≤ b n / Nn * x := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hbj1 hxNn
    have e1 := idealSum_diff (K := K) (Sa K V a) (fun 𝔪 => ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪) hle1 hle2
    have e2 : ∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then
        ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪 else 0) =
        idealSum K (Sa K V a) (fun 𝔪 => ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪) (b (j + 1) / Nn * x) -
          idealSum K (Sa K V a) (fun 𝔪 => ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪) (b j / Nn * x) := by
      rw [e1]
      refine Finset.sum_congr rfl fun 𝔪 _ => ?_
      simp only [hzN, hzN']
    have e3 : ‖∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then G 𝔪 else 0) -
        ∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then
          ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪 else 0)‖ ≤
        ε₁ * ∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝔪 h𝔪 => ?_)
      by_cases hband : b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1)
      · rw [if_pos hband, if_pos hband, if_pos hband, mul_one]
        by_cases hC : InC K 𝔞 𝔪
        · have h𝔪0 : 𝔪 ≠ ⊥ := ((Set.Finite.mem_toFinset _).1 h𝔪).1.1.1
          have hg0 := gen_ne_zero h𝔞 h𝔪0 hC
          have e4 : tfun K 𝔞 (p (j + 1)) 𝔪 =
              ((Q (ray K (b (j + 1)) (pt K x (gen K 𝔞 𝔪))) : ℝ) : ℂ) := by
            simp only [tfun, hC, if_true]
            rw [hpe (j + 1) _ (emb_mem_Om hg0), pt_eq,
              ray_smul (hbpos _) (inv_pos.2 (EQ.lam_pos K hx0)) (emb_mem_Om hg0)]
          simp only [hG, hC, if_true]
          rw [e4, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_sub_comm]
          have hcl := band_close (K := K) (by positivity : 0 < r / 2) hδ
            (t := pt K x (gen K 𝔞 𝔪)) (by rw [hnorm 𝔪 hC]; exact (hb_lo j).trans hband.1.le)
            (by rw [hnorm 𝔪 hC]; exact hband.2.trans (hbj1.trans hbn_top)) (b := b (j + 1))
            (by rw [hnorm 𝔪 hC]; exact hband.2)
            (by rw [hnorm 𝔪 hC]
                exact (hbstep j).trans (mul_le_mul_of_nonneg_left hband.1.le (by linarith)))
          calc ‖ξ 𝔪‖ * |Q (ray K (b (j + 1)) (pt K x (gen K 𝔞 𝔪))) - Q (pt K x (gen K 𝔞 𝔪))|
              ≤ 1 * ε₁ := mul_le_mul (hξ1 𝔪) hcl (abs_nonneg _) zero_le_one
            _ = ε₁ := one_mul _
        · simp only [hG, tfun, hC, if_false, mul_zero, sub_zero, norm_zero]
          exact hε₁0.le
      · rw [if_neg hband, if_neg hband, if_neg hband, sub_zero, norm_zero, mul_zero]
    have e5 : ‖∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then
        ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪 else 0)‖ ≤ 2 * ε₂ * sa x := by
      rw [e2]
      refine (norm_sub_le _ _).trans ?_
      linarith
    calc ‖∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then G 𝔪 else 0)‖
        = ‖(∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then G 𝔪 else 0) -
            ∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then
              ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪 else 0)) +
            ∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then
              ξ 𝔪 * tfun K 𝔞 (p (j + 1)) 𝔪 else 0)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add e3 e5)
  have h4 : ∑ j ∈ Finset.range n, ∑ 𝔪 ∈ S,
      (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then (1 : ℝ) else 0) ≤ Bm * sa x := by
    rw [Finset.sum_comm]
    have h5 : ∑ 𝔪 ∈ S, ∑ j ∈ Finset.range n,
        (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then (1 : ℝ) else 0) ≤ ∑ _𝔪 ∈ S, (1 : ℝ) :=
      Finset.sum_le_sum fun 𝔪 _ => by
        rw [band_sum b hbmono n (z 𝔪) (1 : ℝ)]
        split_ifs <;> norm_num
    refine h5.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS,
      ← Set.ncard_eq_toFinset_card _ (idealSet_finite K (Sa K V a) (b n / Nn * x))]
    refine le_trans ?_ hmass
    refine EQX.count_mono (Sa K V a) ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hbn_top (div_pos hx0 hNn0).le
  rw [h1, h2]
  have e6 : ε₁ * Bm ≤ ε / 2 := by
    simp only [hε₁]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e7 : (n : ℝ) * (2 * ε₂) = ε / 2 := by
    simp only [hε₂]; field_simp; ring
  calc ‖∑ j ∈ Finset.range n, ∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then G 𝔪 else 0)‖
      ≤ ∑ j ∈ Finset.range n,
          ‖∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then G 𝔪 else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n,
          (ε₁ * (∑ 𝔪 ∈ S, (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then (1 : ℝ) else 0)) +
            2 * ε₂ * sa x) := Finset.sum_le_sum h3
    _ = ε₁ * (∑ j ∈ Finset.range n, ∑ 𝔪 ∈ S,
          (if b j < z 𝔪 ∧ z 𝔪 ≤ b (j + 1) then (1 : ℝ) else 0)) + n * (2 * ε₂ * sa x) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ ε₁ * (Bm * sa x) + n * (2 * ε₂ * sa x) := by
        have := mul_le_mul_of_nonneg_left h4 hε₁0.le
        linarith
    _ = (ε₁ * Bm) * sa x + (n * (2 * ε₂)) * sa x := by ring
    _ ≤ ε / 2 * sa x + ε / 2 * sa x := by
        rw [e7]
        have := mul_le_mul_of_nonneg_right e6 hsa.le
        linarith
    _ = ε * sa x := by ring

end
end EQV
end PartIV
end ArithmeticRigidity
