import ArithmeticRigidity.PartIV.EQWSteps
import ArithmeticRigidity.PartIV.EQIRankin
import ArithmeticRigidity.PartIV.EQOStep4

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQX

open PartIII EQ EQS EQO EQW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## 1. Elementary inequalities -/

theorem floor_add_le {a b : ℝ} (_hb : 0 ≤ b) : ⌊a + b⌋₊ ≤ ⌈a⌉₊ + ⌊b⌋₊ := by
  rw [← Nat.lt_succ_iff, Nat.floor_lt' (Nat.succ_ne_zero _)]
  have h1 := Nat.le_ceil a
  have h2 := Nat.lt_floor_add_one b
  push_cast
  linarith

theorem floor_succ_le {a b : ℝ} (hb : 0 ≤ b) :
    ((⌊a + b⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌊b⌋₊ + 1 : ℕ) : ℝ) * ((1 + ⌈a⌉₊ : ℕ) : ℝ) := by
  have h := floor_add_le (a := a) hb
  have : ⌊a + b⌋₊ + 1 ≤ (⌊b⌋₊ + 1) * (1 + ⌈a⌉₊) := by nlinarith
  exact_mod_cast this

/-- `δ(ζ) = ζ (1 + ⌈log(c/ζ)⌉)^m → 0` as `ζ → 0+`. -/
theorem tendsto_delta {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Tendsto (fun ζ : ℝ => ζ * ((1 + ⌈Real.log (c / ζ)⌉₊ : ℕ) : ℝ) ^ m) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ζ : ℝ => Real.log (c / ζ) + 3) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp ?_)
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr fun ζ => by rw [div_eq_mul_inv]
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp h1
  have h3 := h2.const_mul (c * Real.exp 3)
  rw [mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have : (0 : ℝ) < ζ := hζ
    positivity
  · filter_upwards [Ioc_mem_nhdsGT hc] with ζ hζ
    obtain ⟨hζ0, hζc⟩ := hζ
    have hL : 0 ≤ Real.log (c / ζ) := Real.log_nonneg ((one_le_div hζ0).2 hζc)
    have h4 : (((1 + ⌈Real.log (c / ζ)⌉₊ : ℕ) : ℝ)) ≤ Real.log (c / ζ) + 3 := by
      have := Nat.ceil_lt_add_one hL
      push_cast
      linarith
    have h5 : Real.exp (-(Real.log (c / ζ) + 3)) = ζ / c * Real.exp (-3) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hc hζ0), inv_div]
    have h6 : c * Real.exp 3 * ((Real.log (c / ζ) + 3) ^ m * (ζ / c * Real.exp (-3))) =
        ζ * (Real.log (c / ζ) + 3) ^ m := by
      have : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; simp
      rw [show c * Real.exp 3 * ((Real.log (c / ζ) + 3) ^ m * (ζ / c * Real.exp (-3))) =
        (c / c) * (Real.exp 3 * Real.exp (-3)) * (ζ * (Real.log (c / ζ) + 3) ^ m) by ring, this,
        div_self hc.ne']
      ring
    simp only [Function.comp]
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 _) hζ0.le

/-! ## 2. The norm of a dilated element -/

theorem dv_const' (c : ℝ) (t : mixedSpace K.F) : EQ.dv K (fun _ => c) t = c⁻¹ • t := by
  refine Prod.ext (funext fun ρ => ?_) (funext fun ρ => ?_)
  · show t.1 ρ / c = c⁻¹ * t.1 ρ
    rw [div_eq_inv_mul]
  · show t.2 ρ / (c : ℂ) = c⁻¹ • t.2 ρ
    rw [div_eq_inv_mul, Complex.real_smul]; push_cast; rfl

theorem norm_dv_lam {x : ℝ} (hx : 0 < x) (ν : K.F) :
    mixedEmbedding.norm (EQ.dv K (fun _ => EQ.lam K x) (mixedEmbedding K.F ν)) =
      ((|Algebra.norm ℚ ν| : ℚ) : ℝ) / x := by
  have hl := EQ.lam_pos K hx
  rw [dv_const', mixedEmbedding.norm_smul, mixedEmbedding.norm_eq_norm, abs_of_pos (inv_pos.2 hl),
    inv_pow, EQS.lam_pow K hx, inv_mul_eq_div]

/-! ## 3. The tail bound with `ζ₀ < 1` (Lemma `nc:lem:G0`(a), (c)) -/

/-- **Lemma `nc:lem:G0`(c) with `nc:eq:group`**: if `#{𝔪 ∈ 𝒜 : N𝔪 ≤ y} ≤ C₀ y (log(2+y))^{-β}`
for `y ≥ 1`, then for a set `𝒟` with `|t_ρ| ≤ C` the number of `ν ∈ 𝔫₀ ∩ λ𝒟` with
`|N(ν/λ)| < ζ` and `𝔪_ν ∈ 𝒜` is at most `D ζ (1 + ⌈log(C^g/ζ)⌉)^m x (log x)^{-β}` for large `x`,
with `D = T c_{m,β} C₀ 2^β / N𝔫₀` independent of `ζ`. -/
theorem tailsZ_core (h𝔞 : 𝔞 ≠ 0) (𝒜 : Set (Ideal (𝓞 K.F))) {C₀ β : ℝ} (hβ : 0 ≤ β)
    (h𝒜0 : ∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥)
    (hcount : ∀ y : ℝ, 1 ≤ y → (({𝔪 | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) ≤
      C₀ * y * Real.log (2 + y) ^ (-β))
    {𝒟 : Set (mixedSpace K.F)} {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ t ∈ 𝒟, ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ C) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ x : ℝ in atTop,
      ((dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x (lowSet K 𝒟 ζ) Set.univ).ncard : ℝ) ≤
        ((unitsE K.F).card * shellConst (Fintype.card (InfinitePlace K.F)) β * C₀ * 2 ^ β /
            ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ)) *
          (ζ * ((1 + ⌈Real.log (C ^ Module.finrank ℚ K.F / ζ)⌉₊ : ℕ) : ℝ) ^
            Fintype.card (InfinitePlace K.F)) * (x * Real.log x ^ (-β)) := by
  have hNn := absNormN_pos K 𝔞 h𝔞
  set Nn : ℝ := ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) with hNndef
  set g : ℕ := Module.finrank ℚ K.F with hg
  set m : ℕ := Fintype.card (InfinitePlace K.F) with hm
  have hpb : PlaceBounded K (lowSet K 𝒟 ζ) := ⟨C, fun t ht => hC t ht.1⟩
  have hC' : ∀ t ∈ lowSet K 𝒟 ζ, ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ C :=
    fun t ht => hC t ht.1
  have hC₀ : 0 ≤ C₀ := by
    have h1 := hcount 1 le_rfl
    have h2 : (0 : ℝ) < Real.log (2 + 1) ^ (-β) := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
    have h3 : (0 : ℝ) ≤ C₀ * 1 * Real.log (2 + 1) ^ (-β) := (Nat.cast_nonneg _).trans h1
    rw [mul_one] at h3
    exact nonneg_of_mul_nonneg_left h3 h2
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Nn / ζ),
    eventually_ge_atTop ((Nn / ζ) ^ 2)] with x hx2 hxa hxb
  have hx0 : 0 < x := by linarith
  set y : ℝ := C ^ g * x / Nn with hy
  set Y : ℝ := ζ * x / Nn with hY
  have hY1 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hNn, one_mul]
    rw [div_le_iff₀ hζ] at hxa
    linarith
  have hY0 : 0 < Y := by linarith
  have hfin : (dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x (lowSet K 𝒟 ζ) Set.univ).Finite :=
    dilSet_finite K 𝔞 _ hx0 Set.univ hpb
  set S : Finset K.F := hfin.toFinset with hSdef
  have hS : ∀ ν ∈ S, ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x (lowSet K 𝒟 ζ) Set.univ := fun ν hν =>
    hfin.mem_toFinset.1 hν
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set t : Finset (Ideal (𝓞 K.F)) := S.image (mOf K 𝔞 𝒜) with ht
  have htA : ∀ 𝔪 ∈ t, 𝔪 ∈ 𝒜 := by
    intro 𝔪 h𝔪
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 h𝔪
    exact (mOf_spec K 𝔞 (hS ν hν).1).1
  have hN1 : ∀ 𝔪 ∈ t, (1 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) := fun 𝔪 h𝔪 =>
    absNorm_pos' K (h𝒜0 𝔪 (htA 𝔪 h𝔪))
  have hNY : ∀ 𝔪 ∈ t, (Ideal.absNorm 𝔪 : ℝ) ≤ Y := by
    intro 𝔪 h𝔪
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 h𝔪
    have h1 := abs_norm_eq K 𝔞 (mOf_spec K 𝔞 (hS ν hν).1).2
    obtain ⟨-, ν', rfl, h3, -⟩ := hS ν hν
    have h4 := h3.2
    rw [norm_dv_lam hx0, div_lt_iff₀ hx0] at h4
    rw [hY, le_div_iff₀ hNn, ← h1]
    exact h4.le
  have hcount' : ∀ τ : ℝ, 1 ≤ τ → ((t.filter fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ τ).card : ℝ) ≤
      C₀ * τ * Real.log (2 + τ) ^ (-β) := by
    intro τ hτ
    refine le_trans ?_ (hcount τ hτ)
    have hfin' : {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ τ}.Finite :=
      idealSet_finite K 𝒜 τ
    have hsub : ((t.filter fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ τ : Finset _) : Set (Ideal (𝓞 K.F))) ⊆
        {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ τ} := by
      intro 𝔪 h𝔪
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h𝔪)
      exact ⟨htA 𝔪 h1, h2⟩
    have := Set.ncard_le_ncard hsub hfin'
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hshell := shell_sum t (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ)) m hC₀ hβ hY1 hN1 hNY hcount'
  set Lz : ℕ := 1 + ⌈Real.log (C ^ g / ζ)⌉₊ with hLz
  have hterm : ∀ 𝔪 ∈ t, ((⌊Real.log (y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m ≤
      ((⌊Real.log (Y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m * (Lz : ℝ) ^ m := by
    intro 𝔪 h𝔪
    have hN0 : (0 : ℝ) < (Ideal.absNorm 𝔪 : ℝ) := lt_of_lt_of_le one_pos (hN1 𝔪 h𝔪)
    have hb : 0 ≤ Real.log (Y / (Ideal.absNorm 𝔪 : ℝ)) :=
      Real.log_nonneg ((one_le_div hN0).2 (hNY 𝔪 h𝔪))
    have e : Real.log (y / (Ideal.absNorm 𝔪 : ℝ)) =
        Real.log (C ^ g / ζ) + Real.log (Y / (Ideal.absNorm 𝔪 : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      rw [hy, hY]; field_simp
    rw [← mul_pow, e]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (floor_succ_le hb) _
  have hcard : (S.card : ℝ) ≤ (unitsE K.F).card *
      ∑ 𝔪 ∈ t, ((⌊Real.log (y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m := by
    rw [Finset.card_eq_sum_card_fiberwise (f := mOf K 𝔞 𝒜) (t := t)
      (fun ν hν => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hν)))]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum (fun 𝔪 h𝔪 => ?_)
    obtain ⟨ν₁, hν₁, rfl⟩ := Finset.mem_image.1 h𝔪
    have := fibre_card K 𝔞 h𝔞 h𝒜0 hx0 hCpos hC' S hS hν₁
    exact_mod_cast this
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log x / 2 ≤ Real.log (2 + Y) := by
    have h1 : x ≤ (2 + Y) ^ 2 := by
      have h2 : x ≤ Y ^ 2 := by
        have h3 : (Nn / ζ) ^ 2 * x ≤ x ^ 2 := by rw [sq x]; exact mul_le_mul_of_nonneg_right hxb hx0.le
        have h4 : Y ^ 2 = x ^ 2 / (Nn / ζ) ^ 2 := by rw [hY]; field_simp
        rw [h4, le_div_iff₀ (by positivity)]
        linarith
      nlinarith
    have h4 := Real.log_le_log hx0 h1
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith
  have hrp : Real.log (2 + Y) ^ (-β) ≤ 2 ^ β * Real.log x ^ (-β) := by
    have h1 : Real.log (2 + Y) ^ (-β) ≤ (Real.log x / 2) ^ (-β) :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -β ≤ 0)
        (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by linarith)) hlog
    have h2 : (Real.log x / 2) ^ (-β) = 2 ^ β * Real.log x ^ (-β) := by
      rw [Real.div_rpow hlogx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    rw [h2] at h1; exact h1
  have hsc := shellConst_nonneg m β
  calc (S.card : ℝ) ≤ (unitsE K.F).card *
        ∑ 𝔪 ∈ t, ((⌊Real.log (y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m := hcard
    _ ≤ (unitsE K.F).card *
        ∑ 𝔪 ∈ t, ((⌊Real.log (Y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m * (Lz : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
    _ = (unitsE K.F).card * (Lz : ℝ) ^ m *
        ∑ 𝔪 ∈ t, ((⌊Real.log (Y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (unitsE K.F).card * (Lz : ℝ) ^ m * (shellConst m β * C₀ * Y * Real.log (2 + Y) ^ (-β)) :=
        mul_le_mul_of_nonneg_left hshell (by positivity)
    _ ≤ (unitsE K.F).card * (Lz : ℝ) ^ m * (shellConst m β * C₀ * Y * (2 ^ β * Real.log x ^ (-β))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hrp (by positivity)
    _ = _ := by rw [hY]; field_simp

/-! ## 4. The counts of ideals for all `y ≥ 1` -/

theorem count_mono (𝒜 : Set (Ideal (𝓞 K.F))) :
    Monotone fun y : ℝ => (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) := by
  intro y y' h
  have hsub : {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y} ⊆
      {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y'} :=
    fun 𝔪 h𝔪 => ⟨h𝔪.1, h𝔪.2.trans h⟩
  have := Set.ncard_le_ncard hsub (idealSet_finite K 𝒜 y')
  show ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ)
  exact_mod_cast this

theorem count_Sa (hD : LemDirichlet K) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) ≤
        C * y * Real.log (2 + y) ^ (-(1 / 2 : ℝ)) := by
  refine EQI.bound_of_tendsto (count_mono (Sa K V a)) (by norm_num) le_rfl
    (L := dProd K V a * bK K) ((hD.1 V a).congr' ?_)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  have hl : 0 < Real.log y := Real.log_pos hy
  rw [Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem count_all (hD : LemDirichlet K) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ {𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥} ∧
        (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) ≤ C * y * Real.log (2 + y) ^ (-(0 : ℝ)) := by
  refine EQI.bound_of_tendsto (count_mono {𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥}) le_rfl (e := 0) (by simp)
    (L := residueF K) (hD.2.2.1.congr' ?_)
  filter_upwards with y
  simp

/-! ## 5. `TailsZ` -/

/-- **`TailsZ`** (Lemma `nc:lem:G0`(a), (c) with `ζ₀ < 1`, for `S_a` and for all ideals) from
Lemma `nc:lem:dirichlet`(a), (c): `δ(ζ) = D ζ (1 + ⌈log(C^g/ζ)⌉)^m`. -/
theorem tailsZ (hD : LemDirichlet K) : TailsZ K 𝔞 := by
  intro h𝔞 V a 𝒟 h𝒟
  obtain ⟨Cb, hCb⟩ := isCell_placeBounded K h𝒟
  set C : ℝ := max Cb 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC : ∀ t ∈ 𝒟, ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ C := fun t ht ρ =>
    (hCb t ht ρ).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁⟩ := count_Sa hD V a
  obtain ⟨C₂, hC₂⟩ := count_all hD
  have hNn := absNormN_pos K 𝔞 h𝔞
  set m : ℕ := Fintype.card (InfinitePlace K.F) with hm
  set D₁ : ℝ := (unitsE K.F).card * shellConst m (1 / 2) * |C₁| * 2 ^ (1 / 2 : ℝ) /
    ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) with hD₁
  set D₂ : ℝ := (unitsE K.F).card * shellConst m 0 * |C₂| * 2 ^ (0 : ℝ) /
    ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) with hD₂
  have hD₁0 : 0 ≤ D₁ := by have := shellConst_nonneg m (1 / 2); positivity
  have hD₂0 : 0 ≤ D₂ := by have := shellConst_nonneg m 0; positivity
  refine ⟨fun ζ => (D₁ + D₂) *
    (ζ * ((1 + ⌈Real.log (C ^ Module.finrank ℚ K.F / ζ)⌉₊ : ℕ) : ℝ) ^ m), ?_, fun ζ hζ => ?_⟩
  · have := (tendsto_delta (c := C ^ Module.finrank ℚ K.F) (by positivity) m).const_mul (D₁ + D₂)
    rwa [mul_zero] at this
  have hlog : ∀ y : ℝ, 1 ≤ y → ∀ β : ℝ, 0 ≤ y * Real.log (2 + y) ^ (-β) := fun y hy β =>
    mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have h1 := tailsZ_core h𝔞 (Sa K V a) (C₀ := |C₁|) (β := 1 / 2) (by norm_num)
    (fun 𝔪 h𝔪 => h𝔪.1.1) (fun y hy => (hC₁ y hy).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hlog y hy _))) hCpos hC hζ
  have h2 := tailsZ_core h𝔞 {𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥} (C₀ := |C₂|) (β := 0) le_rfl
    (fun 𝔪 h𝔪 => h𝔪) (fun y hy => (hC₂ y hy).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hlog y hy _))) hCpos hC hζ
  filter_upwards [h1, h2, eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  set Z : ℝ := ζ * ((1 + ⌈Real.log (C ^ Module.finrank ℚ K.F / ζ)⌉₊ : ℕ) : ℝ) ^ m with hZ
  have hZ0 : 0 ≤ Z := by positivity
  constructor
  · have e : x * Real.log x ^ (-(1 / 2 : ℝ)) = sa x := by
      unfold sa
      rw [Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [e] at hx1
    have hsa : 0 ≤ sa x := by rw [← e]; positivity
    refine hx1.trans ?_
    have : D₁ * Z * sa x ≤ (D₁ + D₂) * Z * sa x := by
      have := mul_nonneg (mul_nonneg hD₂0 hZ0) hsa
      nlinarith
    exact this
  · have e : x * Real.log x ^ (-(0 : ℝ)) = x := by simp
    rw [e] at hx2
    have hsub : dilSet K 𝔞 Set.univ x (lowSet K 𝒟 ζ) Set.univ ⊆
        dilSet K 𝔞 (withIdeal K 𝔞 {𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥}) x (lowSet K 𝒟 ζ) Set.univ := by
      rintro ν ⟨-, ν', rfl, h3, h4⟩
      refine ⟨?_, ν', rfl, h3, h4⟩
      obtain ⟨𝔪, h𝔪⟩ := EQS.exists_mIdeal K 𝔞 h𝔞 ν'.2
      refine ⟨𝔪, ?_, h𝔪⟩
      rintro rfl
      have h0 := (cell_facts K hx0 h𝒟 h3.1).1
      have : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ (ν' : K.F) = 0 := by
        rw [← h𝔪]; simp
      exact h0 (FractionalIdeal.spanSingleton_eq_zero_iff.1 this)
    have hfin : (dilSet K 𝔞 (withIdeal K 𝔞 {𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥}) x (lowSet K 𝒟 ζ)
        Set.univ).Finite := dilSet_finite K 𝔞 _ hx0 Set.univ ⟨C, fun t ht => hC t ht.1⟩
    have hle : ((dilSet K 𝔞 Set.univ x (lowSet K 𝒟 ζ) Set.univ).ncard : ℝ) ≤ _ :=
      (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)).trans hx2
    have : D₂ * Z * x ≤ (D₁ + D₂) * Z * x := by
      have := mul_nonneg (mul_nonneg hD₁0 hZ0) hx0.le
      nlinarith
    exact hle.trans this

end
end EQX
end PartIV
end ArithmeticRigidity
