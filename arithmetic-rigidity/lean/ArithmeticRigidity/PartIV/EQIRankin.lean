/-
# Part IV, Lemma `nc:lem:integral`(b): Rankin's trick and the Tauberian step

See the header of `EQIFinal.lean` for the package. Here: the coefficients `coeff`, Rankin's trick
(`rankin`), `bound_of_tendsto`, the exponents `kappaG`, `varpi`, the statement `GenSeries`, and
`integralB_of_genSeries : Delange → (∀ γ ≠ 1, GenSeries K γ (1/2) (varpi K γ (1/2))) → IntegralB K`.
-/
import ArithmeticRigidity.PartIV.EQSFinal
import Mathlib.NumberTheory.NumberField.DedekindZeta

open MeasureTheory Filter Topology NumberField
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQI

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## The coefficients -/

/-- The ideals of `S` of norm at most `N`, as a finite set. -/
def SLe (N : ℕ) : Finset (Ideal (𝓞 K.F)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K.F) N).toFinset.filter (· ∈ SNorm K)

/-- The ideals of `S` of norm `n`, as a finite set. -/
def SEq (n : ℕ) : Finset (Ideal (𝓞 K.F)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K.F) n).toFinset.filter (· ∈ SNorm K)

theorem mem_SLe {N : ℕ} {𝔪 : Ideal (𝓞 K.F)} :
    𝔪 ∈ SLe K N ↔ 𝔪 ∈ SNorm K ∧ Ideal.absNorm 𝔪 ≤ N := by
  simp [SLe, and_comm]

theorem mem_SEq {n : ℕ} {𝔪 : Ideal (𝓞 K.F)} :
    𝔪 ∈ SEq K n ↔ 𝔪 ∈ SNorm K ∧ Ideal.absNorm 𝔪 = n := by
  simp [SEq, and_comm]

theorem absNorm_pos_of_mem {𝔪 : Ideal (𝓞 K.F)} (h : 𝔪 ∈ SNorm K) : 1 ≤ Ideal.absNorm 𝔪 :=
  Nat.one_le_iff_ne_zero.2 (fun h0 => h.1 (Ideal.absNorm_eq_zero_iff.1 h0))

/-- The coefficient `a_n(z) = ∑_{𝔪 ∈ S, N𝔪 = n} z^{𝗉_γ(𝔪)}` of the generating Dirichlet series in
the proof of Lemma `nc:lem:integral`(b). -/
def coeff (γ : Ggrp K) (z : ℝ) (n : ℕ) : ℝ := ∑ 𝔪 ∈ SEq K n, z ^ pGammaI K γ 𝔪

theorem coeff_nonneg (γ : Ggrp K) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ coeff K γ z n :=
  Finset.sum_nonneg (fun _ _ => pow_nonneg hz _)

theorem coeff_zero (γ : Ggrp K) (z : ℝ) : coeff K γ z 0 = 0 := by
  unfold coeff
  rw [Finset.sum_eq_zero]
  intro 𝔪 h𝔪
  have := (mem_SEq K).1 h𝔪
  exact absurd this.2 (Nat.one_le_iff_ne_zero.1 (absNorm_pos_of_mem K this.1))

/-- The partial sums of the coefficients are the sums over the ideals. -/
theorem sum_coeff (γ : Ggrp K) (z : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, coeff K γ z n = ∑ 𝔪 ∈ SLe K N, z ^ pGammaI K γ 𝔪 := by
  have hmaps : ∀ 𝔪 ∈ SLe K N, Ideal.absNorm 𝔪 ∈ Finset.Icc 1 N := fun 𝔪 h𝔪 => by
    have := (mem_SLe K).1 h𝔪
    exact Finset.mem_Icc.2 ⟨absNorm_pos_of_mem K this.1, this.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  unfold coeff
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext 𝔪
  rw [Finset.mem_filter, mem_SLe, mem_SEq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ (Finset.mem_Icc.1 hn).2⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩

/-! ## Rankin's trick -/

/-- The set counted in Lemma `nc:lem:integral`(b), as a finite set. -/
theorem fewSet_eq (γ : Ggrp K) (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    {𝔪 | 𝔪 ∈ fewSet K γ n ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y} =
      ↑((SLe K ⌊y⌋₊).filter (fun 𝔪 => pGammaI K γ 𝔪 < n)) := by
  ext 𝔪
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_SLe, fewSet, Nat.le_floor_iff hy]
  tauto

/-- **Rankin's trick** (last sentence of the proof of Lemma `nc:lem:integral`(b)): for
`0 < z ≤ 1`, `#{𝔪 ∈ S : N𝔪 ≤ y, 𝗉_γ(𝔪) < n} ≤ z^{-n} ∑_{𝔪 ∈ S, N𝔪 ≤ y} z^{𝗉_γ(𝔪)}`. -/
theorem rankin (γ : Ggrp K) (n : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    (({𝔪 | 𝔪 ∈ fewSet K γ n ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) ≤
      (z ^ n)⁻¹ * ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, coeff K γ z k := by
  rw [fewSet_eq K γ n hy, Set.ncard_coe_finset, sum_coeff, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.mul_sum]
  have hzn : 0 < z ^ n := pow_pos hz n
  calc (∑ 𝔪 ∈ (SLe K ⌊y⌋₊).filter (fun 𝔪 => pGammaI K γ 𝔪 < n), ((1 : ℕ) : ℝ))
      ≤ ∑ 𝔪 ∈ (SLe K ⌊y⌋₊).filter (fun 𝔪 => pGammaI K γ 𝔪 < n),
          (z ^ n)⁻¹ * z ^ pGammaI K γ 𝔪 := by
        refine Finset.sum_le_sum (fun 𝔪 h𝔪 => ?_)
        have hlt := (Finset.mem_filter.1 h𝔪).2
        rw [Nat.cast_one, inv_mul_eq_div, le_div_iff₀ hzn, one_mul]
        exact pow_le_pow_of_le_one hz.le hz1 hlt.le
    _ ≤ ∑ 𝔪 ∈ SLe K ⌊y⌋₊, (z ^ n)⁻¹ * z ^ pGammaI K γ 𝔪 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (inv_nonneg.2 hzn.le) (pow_nonneg hz.le _))

/-! ## From the asymptotic formula to the bound for all `y ≥ 1` -/

/-- If `A` is nondecreasing and `A(y) / (y (log y)^e)` converges, with `e ≤ -β ≤ 0`, then
`A(y) ≤ C y (log(2+y))^{-β}` for all `y ≥ 1`. -/
theorem bound_of_tendsto {A : ℝ → ℝ} (hA : Monotone A) {e β L : ℝ} (hβ : 0 ≤ β) (he : e ≤ -β)
    (h : Tendsto (fun y : ℝ => A y / (y * Real.log y ^ e)) atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → A y ≤ C * y * Real.log (2 + y) ^ (-β) := by
  obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds (lt_add_one L)))
  set y₀ : ℝ := max y₁ 3 with hy₀
  have hy₀3 : (3 : ℝ) ≤ y₀ := le_max_right _ _
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlogpos : ∀ y : ℝ, 1 ≤ y → 1 < Real.log (2 + y) := fun y hy =>
    lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by linarith))
  set C₁ : ℝ := |L + 1| * 2 ^ β
  set C₂ : ℝ := |A y₀| * Real.log (2 + y₀) ^ β
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hlogpos y₀ (by linarith)]) _)
  refine ⟨C₁ + C₂, fun y hy => ?_⟩
  have hl2 := hlogpos y hy
  have hpos : 0 < Real.log (2 + y) ^ (-β) := Real.rpow_pos_of_pos (by linarith) _
  have hterm : ∀ c : ℝ, 0 ≤ c → 0 ≤ c * y * Real.log (2 + y) ^ (-β) := fun c hc =>
    mul_nonneg (mul_nonneg hc (by linarith)) hpos.le
  rcases le_total y₀ y with hyy | hyy
  · -- large `y`
    have hy3 : (3 : ℝ) ≤ y := hy₀3.trans hyy
    have hlogy : 1 < Real.log y := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hy3)
    have hden : 0 < y * Real.log y ^ e :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
    have h1 := hy₁ y ((le_max_left _ _).trans hyy)
    rw [div_lt_iff₀ hden] at h1
    have h2 : Real.log y ^ e ≤ Real.log y ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hlogy.le he
    have h3 : Real.log (2 + y) ≤ 2 * Real.log y := by
      rw [show (2 : ℝ) * Real.log y = Real.log (y ^ 2) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h4 : Real.log y ^ (-β) ≤ 2 ^ β * Real.log (2 + y) ^ (-β) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), inv_mul_le_iff₀
          (Real.rpow_pos_of_pos (by linarith) _), ← Real.mul_rpow (by linarith)
          (by norm_num), mul_comm]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hβ
    calc A y ≤ (L + 1) * (y * Real.log y ^ e) := h1.le
      _ ≤ |L + 1| * (y * Real.log y ^ e) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hden.le
      _ ≤ |L + 1| * (y * (2 ^ β * Real.log (2 + y) ^ (-β))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left (h2.trans h4) (by linarith)
      _ = C₁ * y * Real.log (2 + y) ^ (-β) := by simp only [C₁]; ring
      _ ≤ (C₁ + C₂) * y * Real.log (2 + y) ^ (-β) := by
          have := hterm C₂ hC₂
          nlinarith [this]
  · -- small `y`
    have h1 : A y ≤ |A y₀| := (hA hyy).trans (le_abs_self _)
    have hl0 := hlogpos y₀ (by linarith)
    have h2 : Real.log (2 + y) ^ β ≤ Real.log (2 + y₀) ^ β :=
      Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) (by linarith)) hβ
    have h3 : 1 ≤ Real.log (2 + y₀) ^ β * Real.log (2 + y) ^ (-β) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
      exact h2
    calc A y ≤ |A y₀| * 1 := by rw [mul_one]; exact h1
      _ ≤ |A y₀| * (y * (Real.log (2 + y₀) ^ β * Real.log (2 + y) ^ (-β))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          nlinarith [h3]
      _ = C₂ * y * Real.log (2 + y) ^ (-β) := by simp only [C₂]; ring
      _ ≤ (C₁ + C₂) * y * Real.log (2 + y) ^ (-β) := by
          have := hterm C₁ hC₁
          nlinarith [this]

/-! ## The exponents -/

/-- `κ_γ = |{γ, γ⁻¹}| / (2|𝒢|)`: the density of the split primes `𝔭` of `F` with
`γ ∈ {γ_𝔭, γ_𝔭⁻¹}` (proof of Lemma `nc:lem:integral`(b)). -/
def kappaG (γ : Ggrp K) : ℝ := (if γ = γ⁻¹ then 1 else 2) / (2 * (Nat.card (Ggrp K) : ℝ))

/-- `ϖ = 1/2 - (1 - z) κ_γ`. -/
def varpi (γ : Ggrp K) (z : ℝ) : ℝ := 1 / 2 - (1 - z) * kappaG K γ

theorem card_Ggrp_ge_two {γ : Ggrp K} (hγ : γ ≠ 1) : (2 : ℝ) ≤ Nat.card (Ggrp K) := by
  have : Nontrivial (Ggrp K) := ⟨⟨γ, 1, hγ⟩⟩
  exact_mod_cast Finite.one_lt_card (α := Ggrp K)

theorem kappaG_ge (γ : Ggrp K) : 1 / (2 * (Nat.card (Ggrp K) : ℝ)) ≤ kappaG K γ := by
  have hcard : (0 : ℝ) < Nat.card (Ggrp K) := by exact_mod_cast Nat.card_pos
  unfold kappaG
  gcongr
  split_ifs <;> norm_num

theorem kappaG_le {γ : Ggrp K} (hγ : γ ≠ 1) : kappaG K γ ≤ 1 / 2 := by
  have h2 := card_Ggrp_ge_two K hγ
  unfold kappaG
  rw [div_le_iff₀ (by linarith)]
  split_ifs <;> linarith

theorem kappaG_pos (γ : Ggrp K) : 0 < kappaG K γ := by
  have hcard : (0 : ℝ) < Nat.card (Ggrp K) := by exact_mod_cast Nat.card_pos
  exact lt_of_lt_of_le (by positivity) (kappaG_ge K γ)

/-- `ϖ > 0` for `γ ≠ 1`, `0 < z ≤ 1` (the paper's "`ϖ = 1/2 - (1-z) κ_γ > 0`"). -/
theorem varpi_pos {γ : Ggrp K} (hγ : γ ≠ 1) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < varpi K γ z := by
  have h1 := kappaG_le K hγ
  have h2 := kappaG_pos K γ
  unfold varpi
  nlinarith

/-- `ϖ - 1 ≤ -(1/2 + κ₀)` at `z = 1/2` (the paper's "`κ_γ/2 ≥ κ₀`"). -/
theorem varpi_half_le (γ : Ggrp K) :
    varpi K γ (1 / 2) - 1 ≤ -(1 / 2 + 1 / (4 * (Nat.card (Ggrp K) : ℝ))) := by
  have h1 := kappaG_ge K γ
  have hcard : (0 : ℝ) < Nat.card (Ggrp K) := by exact_mod_cast Nat.card_pos
  have h2 : 1 / (4 * (Nat.card (Ggrp K) : ℝ)) = 1 / 2 * (1 / (2 * (Nat.card (Ggrp K) : ℝ))) := by
    field_simp; ring
  unfold varpi
  rw [h2]
  linarith

/-! ## The Tauberian step -/

/-- **(P) The generating series** (proof of Lemma `nc:lem:integral`(b), up to "So the series is
`(s-1)^{-ϖ}` times a holomorphic function near `Re s ≥ 1`"): for `Re s > 1`,
`∑_{𝔪 ∈ S} z^{𝗉_γ(𝔪)} N𝔪^{-s} = (s-1)^{-ϖ} g(s)` with `g` holomorphic near `Re s ≥ 1`,
`g(1) ≠ 0`. (`g(1) ≠ 0` is not said in the paper; it holds, and Delange's theorem as quoted
needs it.) -/
def GenSeries (γ : Ggrp K) (z ϖ : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) ∧ g 1 ≠ 0 ∧
    ∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (coeff K γ z n : ℂ)) s = (s - 1) ^ (-(ϖ : ℂ)) * g s

/-- The number of ideals of `S` of norm at most `N` is `O(N)`. -/
theorem card_SLe_le : ∃ C : ℝ, ∀ N : ℕ, ((SLe K N).card : ℝ) ≤ C * N := by
  have h := (Ideal.tendsto_norm_le_div_atTop K.F).comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨C, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : SLe K 0 = ∅ := by
      ext 𝔪
      simp only [mem_SLe, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      have := absNorm_pos_of_mem K h1
      omega
    simp [this]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := hC (Set.mem_range_self N)
  simp only [Function.comp_apply] at h1
  rw [div_le_iff₀ hN'] at h1
  refine le_trans ?_ h1
  have hfin : Finite {I : Ideal (𝓞 K.F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    simp only [Nat.cast_le]
    exact (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K.F) N).to_subtype
  have : (SLe K N).card ≤ Nat.card {I : Ideal (𝓞 K.F) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective
      (fun 𝔪 : SLe K N => ⟨𝔪.1, by exact_mod_cast ((mem_SLe K).1 𝔪.2).2⟩) ?_
    intro a b hab
    exact Subtype.ext (Subtype.mk.inj hab)
  exact_mod_cast this

/-- The generating series converges absolutely for `Re s > 1` (`0 ≤ z ≤ 1`). -/
theorem coeff_summable (γ : Ggrp K) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (coeff K γ z n : ℂ)) s := by
  obtain ⟨C, hC⟩ := card_SLe_le K
  refine LSeriesSummable_of_sum_range_le_and_nonneg (C := C) (fun n => ?_)
    (coeff_nonneg K γ hz) hs
  have h1 : ∑ k ∈ Finset.range n, coeff K γ z k ≤ ∑ k ∈ Finset.Icc 1 n, coeff K γ z k := by
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun k hk => by
      rw [Finset.mem_range]; have := (Finset.mem_Icc.1 hk).2; omega
    have h0 : ∑ k ∈ Finset.range (n + 1), coeff K γ z k = ∑ k ∈ Finset.Icc 1 n, coeff K γ z k := by
      symm
      refine Finset.sum_subset hsub (fun k hk hk' => ?_)
      have : k = 0 := by
        by_contra h
        exact hk' (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩)
      rw [this, coeff_zero]
    rw [← h0, Finset.sum_range_succ]
    linarith [coeff_nonneg K γ hz n]
  refine h1.trans ?_
  rw [sum_coeff]
  calc ∑ 𝔪 ∈ SLe K n, z ^ pGammaI K γ 𝔪 ≤ ∑ 𝔪 ∈ SLe K n, (1 : ℝ) :=
        Finset.sum_le_sum (fun 𝔪 _ => pow_le_one₀ hz hz1)
    _ = (SLe K n).card := by simp
    _ ≤ C * n := hC n

/-- **The Tauberian step and Rankin's trick** (end of the proof of Lemma `nc:lem:integral`(b)):
Lemma `nc:lem:integral`(b) from Delange's theorem (D) and the form `(s-1)^{-ϖ} g(s)` of the
generating series at `z = 1/2`. -/
theorem integralB_of_genSeries (hD : Delange)
    (h : ∀ γ : Ggrp K, γ ≠ 1 → GenSeries K γ (1 / 2) (varpi K γ (1 / 2))) : IntegralB K := by
  intro γ hγ n
  obtain ⟨g, hg, hg1, hform⟩ := h γ hγ
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hz1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hlim := hD (coeff K γ (1 / 2)) (varpi K γ (1 / 2)) g (fun _ => 0)
    (coeff_nonneg K γ hz.le) (varpi_pos K hγ hz hz1)
    (fun s hs => coeff_summable K γ hz.le hz1 hs) hg (fun _ _ => analyticAt_const) hg1
    (fun s hs => by rw [hform s hs, add_zero])
  have hmono : Monotone (fun y : ℝ => ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, coeff K γ (1 / 2) k) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hab))
      (fun k _ _ => coeff_nonneg K γ hz.le k)
  have hκ : (0 : ℝ) ≤ 1 / 2 + 1 / (4 * (Nat.card (Ggrp K) : ℝ)) := by positivity
  obtain ⟨C, hC⟩ := bound_of_tendsto hmono hκ (varpi_half_le K γ) hlim
  refine ⟨((1 / 2 : ℝ) ^ n)⁻¹ * C, fun y hy => ?_⟩
  have hpos : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ n)⁻¹ := by positivity
  calc _ ≤ ((1 / 2 : ℝ) ^ n)⁻¹ * ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, coeff K γ (1 / 2) k :=
        rankin K γ n hz hz1 (by linarith)
    _ ≤ ((1 / 2 : ℝ) ^ n)⁻¹ * (C * y * Real.log (2 + y) ^
          (-(1 / 2 + 1 / (4 * (Nat.card (Ggrp K) : ℝ))))) :=
        mul_le_mul_of_nonneg_left (hC y hy) hpos
    _ = _ := by ring

end
end EQI
end PartIV
end ArithmeticRigidity
