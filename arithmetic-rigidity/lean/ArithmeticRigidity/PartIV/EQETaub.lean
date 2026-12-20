/-
# Part IV, Section `nc:sec:EQ`: Delange's theorem for sums over ideals (package `EQE`)

See the header of `EQEFinal.lean`. For a number field `k`:

* `idLe`, `coefI`, `sum_coefI`: the partial sums of the coefficients `∑_{N I = n} c(I)` are the
  sums over the ideals of norm `≤ N`;
* `delange_ideals`: (D) for `∑_I c(I) N I^{-s}`, `0 ≤ c ≤ B`;
* `small_of_delange`: if `∑_I w(I) N I^{-s} = (s-1)^{-ϖ} g + h` and the twists by `υ` and `conj υ`
  (`‖υ‖ ≤ 1`) are analytic near `Re s ≥ 1`, then `∑_{N I ≤ y} w(I) υ(I) = o(y (log y)^{ϖ-1})`;
* `finsum_eq_sum_idLe`, `ncard_eq_sum_idLe`: the sums of the paper as sums over `idLe`.
-/
import ArithmeticRigidity.PartIV.EQEAn

open Filter Topology NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open EQ EQI

noncomputable section

variable (k : Type) [Field k] [NumberField k]

/-- The nonzero ideals of norm `≤ N`. -/
def idLe (N : ℕ) : Finset (Ideal (𝓞 k)) := (Finset.Icc 1 N).biUnion (idEq k)

theorem mem_idLe {N : ℕ} {I : Ideal (𝓞 k)} :
    I ∈ idLe k N ↔ 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ N := by
  simp [idLe, mem_idEq]

theorem mem_idLe' {N : ℕ} {I : Ideal (𝓞 k)} :
    I ∈ idLe k N ↔ I ≠ ⊥ ∧ Ideal.absNorm I ≤ N := by
  rw [mem_idLe, Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]

/-- `∑_{N I = n} c(I)`. -/
def coefI (c : Ideal (𝓞 k) → ℝ) (n : ℕ) : ℝ := ∑ I ∈ idEq k n, c I

theorem sum_coefI (c : Ideal (𝓞 k) → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, coefI k c n = ∑ I ∈ idLe k N, c I := by
  unfold idLe coefI
  rw [Finset.sum_biUnion]
  intro i _ j _ hij
  show Disjoint (idEq k i) (idEq k j)
  rw [Finset.disjoint_left]
  intro I hI hJ
  rw [mem_idEq] at hI hJ
  exact hij (hI.symm.trans hJ)

theorem coefI_nonneg {c : Ideal (𝓞 k) → ℝ} (hc0 : ∀ I, 0 ≤ c I) (n : ℕ) : 0 ≤ coefI k c n :=
  Finset.sum_nonneg fun I _ => hc0 I

theorem coefI_zero {c : Ideal (𝓞 k) → ℝ} (hbot : c ⊥ = 0) : coefI k c 0 = 0 := by
  unfold coefI
  refine Finset.sum_eq_zero fun I hI => ?_
  rw [mem_idEq, Ideal.absNorm_eq_zero_iff] at hI
  rw [hI, hbot]

theorem coefI_summable {c : Ideal (𝓞 k) → ℝ} {B : ℝ} (hc0 : ∀ I, 0 ≤ c I) (hcB : ∀ I, c I ≤ B)
    (hbot : c ⊥ = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (coefI k c n : ℂ)) s := by
  obtain ⟨C, hC⟩ := card_idLe_le k
  refine LSeriesSummable_of_sum_range_le_and_nonneg (C := B * C) (fun n => ?_)
    (coefI_nonneg k hc0) hs
  have h1 : ∑ j ∈ Finset.range n, coefI k c j ≤ ∑ j ∈ Finset.Icc 1 n, coefI k c j := by
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun j hj => by
      rw [Finset.mem_range]; have := (Finset.mem_Icc.1 hj).2; omega
    have h0 : ∑ j ∈ Finset.range (n + 1), coefI k c j = ∑ j ∈ Finset.Icc 1 n, coefI k c j := by
      symm
      refine Finset.sum_subset hsub (fun j hj hj' => ?_)
      have : j = 0 := by
        by_contra h
        exact hj' (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h,
          Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)⟩)
      rw [this, coefI_zero k hbot]
    rw [← h0, Finset.sum_range_succ]
    linarith [coefI_nonneg k hc0 n]
  refine h1.trans ?_
  rw [sum_coefI]
  have hB : 0 ≤ B := (hc0 ⊥).trans (hcB ⊥)
  calc ∑ I ∈ idLe k n, c I ≤ ∑ _I ∈ idLe k n, B := Finset.sum_le_sum fun I _ => hcB I
    _ = B * (idLe k n).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ B * (C * n) := mul_le_mul_of_nonneg_left (hC n) hB
    _ = B * C * n := by ring

theorem summable_coef_term {c : Ideal (𝓞 k) → ℂ} {B : ℝ} (hcB : ∀ I, ‖c I‖ ≤ B) {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 k) => c I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)) := by
  refine Summable.of_norm_bounded ((summable_absNorm_rpow k hs).mul_left B) fun I => ?_
  rw [norm_mul]
  by_cases hI : Ideal.absNorm I = 0
  · have hs0 : -s ≠ 0 := by
      intro h; rw [neg_eq_zero] at h; rw [h] at hs; simp at hs; linarith
    simp only [hI, Nat.cast_zero, Complex.zero_cpow hs0, norm_zero, mul_zero,
      Real.zero_rpow (by linarith : -s.re ≠ 0), le_refl]
  · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hI), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hcB I) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **(D) for sums over ideals.** -/
theorem delange_ideals (hD : Delange) (c : Ideal (𝓞 k) → ℝ) (B : ℝ) (hc0 : ∀ I, 0 ≤ c I)
    (hcB : ∀ I, c I ≤ B) (hbot : c ⊥ = 0) (ϖ : ℝ) (g h : ℂ → ℂ) (hϖ : 0 < ϖ)
    (hg : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) (hh : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ h s)
    (hg1 : g 1 ≠ 0)
    (hser : ∀ s : ℂ, 1 < s.re → ∑' I : Ideal (𝓞 k), (c I : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
      (s - 1) ^ (-(ϖ : ℂ)) * g s + h s) :
    Tendsto (fun y : ℝ => (∑ I ∈ idLe k ⌊y⌋₊, c I) / (y * Real.log y ^ (ϖ - 1))) atTop
      (𝓝 ((g 1).re / Real.Gamma ϖ)) := by
  have := hD (coefI k c) ϖ g h (coefI_nonneg k hc0) hϖ (fun s hs => coefI_summable k hc0 hcB hbot hs)
    hg hh hg1 (fun s hs => by
      have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; linarith
      have hB : ∀ I, ‖(c I : ℂ)‖ ≤ B := fun I => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hc0 I)]; exact hcB I
      have := LSeries_eq_tsum_ideals k (fun I => (c I : ℂ)) hs0 (summable_coef_term k hB hs)
      rw [← hser s hs, ← this]
      congr 1
      funext n
      simp [coefI])
  refine this.congr fun y => ?_
  rw [sum_coefI]

/-- **Twisted sums are small**: if the series of `w ≥ 0` has the form `(s-1)^{-ϖ} g + h` and
the series of `w υ` and of `w conj υ` continue analytically to `Re s ≥ 1`, then
`∑_{N I ≤ y} w(I) υ(I) = o(y (log y)^{ϖ-1})`. -/
theorem small_of_delange (hD : Delange) (w : Ideal (𝓞 k) → ℝ) (B : ℝ) (hw0 : ∀ I, 0 ≤ w I)
    (hwB : ∀ I, w I ≤ B) (hbot : w ⊥ = 0) (υ : Ideal (𝓞 k) → ℂ) (hυ : ∀ I, ‖υ I‖ ≤ 1)
    (ϖ : ℝ) (g h H H' : ℂ → ℂ) (hϖ : 0 < ϖ)
    (hg : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) (hh : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ h s)
    (hH : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s) (hH' : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H' s)
    (hg1 : g 1 ≠ 0)
    (hser : ∀ s : ℂ, 1 < s.re → ∑' I : Ideal (𝓞 k), (w I : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
      (s - 1) ^ (-(ϖ : ℂ)) * g s + h s)
    (hserH : ∀ s : ℂ, 1 < s.re →
      ∑' I : Ideal (𝓞 k), ((w I : ℂ) * υ I) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) = H s)
    (hserH' : ∀ s : ℂ, 1 < s.re →
      ∑' I : Ideal (𝓞 k), ((w I : ℂ) * (starRingEnd ℂ) (υ I)) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) =
        H' s) :
    Tendsto (fun y : ℝ => (∑ I ∈ idLe k ⌊y⌋₊, (w I : ℂ) * υ I) /
      ((y * Real.log y ^ (ϖ - 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (hw0 ⊥).trans (hwB ⊥)
  have hre : ∀ I, |(υ I).re| ≤ 1 := fun I => (Complex.abs_re_le_norm _).trans (hυ I)
  have him : ∀ I, |(υ I).im| ≤ 1 := fun I => (Complex.abs_im_le_norm _).trans (hυ I)
  have hsw : ∀ s : ℂ, 1 < s.re →
      Summable fun I : Ideal (𝓞 k) => (w I : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) :=
    fun s hs => summable_coef_term k (B := B) (fun I => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw0 I)]; exact hwB I) hs
  have hswυ : ∀ s : ℂ, 1 < s.re →
      Summable fun I : Ideal (𝓞 k) => ((w I : ℂ) * υ I) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) :=
    fun s hs => summable_coef_term k (B := B) (fun I => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 I)]
      exact (mul_le_mul (hwB I) (hυ I) (norm_nonneg _) hB0).trans (by rw [mul_one])) hs
  have hswυ' : ∀ s : ℂ, 1 < s.re → Summable fun I : Ideal (𝓞 k) =>
      ((w I : ℂ) * (starRingEnd ℂ) (υ I)) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) :=
    fun s hs => summable_coef_term k (B := B) (fun I => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 I), RCLike.norm_conj]
      exact (mul_le_mul (hwB I) (hυ I) (norm_nonneg _) hB0).trans (by rw [mul_one])) hs
  -- the three applications of (D)
  have h0 := delange_ideals k hD w B hw0 hwB hbot ϖ g h hϖ hg hh hg1 hser
  have h1 := delange_ideals k hD (fun I => w I * (1 + (υ I).re)) (B * 2)
    (fun I => mul_nonneg (hw0 I) (by linarith [neg_abs_le (υ I).re, hre I]))
    (fun I => mul_le_mul (hwB I) (by linarith [le_abs_self (υ I).re, hre I])
      (by linarith [neg_abs_le (υ I).re, hre I]) hB0)
    (by simp [hbot]) ϖ g (fun s => h s + (H s + H' s) / 2) hϖ hg
    (fun s hs => (hh s hs).add (((hH s hs).add (hH' s hs)).div_const)) hg1 (fun s hs => by
      rw [← add_assoc, ← hser s hs, ← hserH s hs, ← hserH' s hs,
        ← (hswυ s hs).tsum_add (hswυ' s hs), ← tsum_div_const, ← (hsw s hs).tsum_add
          (((hswυ s hs).add (hswυ' s hs)).div_const 2)]
      refine tsum_congr fun I => ?_
      have : ((υ I).re : ℂ) = (υ I + (starRingEnd ℂ) (υ I)) / 2 := by
        rw [Complex.add_conj]; push_cast; ring
      push_cast
      rw [this]; ring)
  have h2 := delange_ideals k hD (fun I => w I * (1 + (υ I).im)) (B * 2)
    (fun I => mul_nonneg (hw0 I) (by linarith [neg_abs_le (υ I).im, him I]))
    (fun I => mul_le_mul (hwB I) (by linarith [le_abs_self (υ I).im, him I])
      (by linarith [neg_abs_le (υ I).im, him I]) hB0)
    (by simp [hbot]) ϖ g (fun s => h s + (H s - H' s) / (2 * Complex.I)) hϖ hg
    (fun s hs => (hh s hs).add (((hH s hs).sub (hH' s hs)).div_const)) hg1 (fun s hs => by
      rw [← add_assoc, ← hser s hs, ← hserH s hs, ← hserH' s hs,
        ← (hswυ s hs).tsum_sub (hswυ' s hs), ← tsum_div_const, ← (hsw s hs).tsum_add
          (((hswυ s hs).sub (hswυ' s hs)).div_const _)]
      refine tsum_congr fun I => ?_
      have : ((υ I).im : ℂ) = (υ I - (starRingEnd ℂ) (υ I)) / (2 * Complex.I) := by
        rw [Complex.sub_conj]
        field_simp
        push_cast; ring
      push_cast
      rw [this]; ring)
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp (h1.sub h0)).add
    (((Complex.continuous_ofReal.tendsto _).comp (h2.sub h0)).const_mul Complex.I)
  simp only [sub_self, Complex.ofReal_zero, mul_zero, add_zero] at h3
  refine h3.congr fun y => ?_
  simp only [Function.comp_apply]
  rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  push_cast
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  conv_rhs => rw [← Complex.re_add_im (υ I)]
  ring

/-! ## The sums of the paper -/

theorem finsum_eq_sum_idLe (𝒜 : Set (Ideal (𝓞 k))) (hA : ⊥ ∉ 𝒜) (υ : Ideal (𝓞 k) → ℂ) {y : ℝ}
    (hy : 0 ≤ y) :
    ∑ᶠ 𝔪 ∈ {𝔪 : Ideal (𝓞 k) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}, υ 𝔪 =
      ∑ I ∈ idLe k ⌊y⌋₊, ((Set.indicator 𝒜 (fun _ => (1 : ℝ)) I : ℝ) : ℂ) * υ I := by
  classical
  have hset : {𝔪 : Ideal (𝓞 k) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y} =
      ((idLe k ⌊y⌋₊).filter (· ∈ 𝒜) : Finset (Ideal (𝓞 k))) := by
    ext I
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_idLe', Nat.le_floor_iff hy]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h => hA (h ▸ h1), h2⟩, h1⟩
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : I ∈ 𝒜
  · simp [hI]
  · simp [hI]

theorem ncard_eq_sum_idLe (𝒜 : Set (Ideal (𝓞 k))) (hA : ⊥ ∉ 𝒜) {y : ℝ} (hy : 0 ≤ y) :
    (({𝔪 : Ideal (𝓞 k) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ) =
      ∑ I ∈ idLe k ⌊y⌋₊, Set.indicator 𝒜 (fun _ => (1 : ℝ)) I := by
  classical
  have hset : {𝔪 : Ideal (𝓞 k) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y} =
      ((idLe k ⌊y⌋₊).filter (· ∈ 𝒜) : Finset (Ideal (𝓞 k))) := by
    ext I
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_idLe', Nat.le_floor_iff hy]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h => hA (h ▸ h1), h2⟩, h1⟩
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : I ∈ 𝒜
  · simp [hI]
  · simp [hI]

end
end EQE
end PartIV
end ArithmeticRigidity
