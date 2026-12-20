/-
# Part IV, Section `nc:sec:EQ`: the tail bound (`nc:eq:group`, Lemma `nc:lem:G0`(a), (c))

Paper: `hexagon/part4.tex`, lines 983 to 1045. See the header of `EQSIdeal.lean` for the files
of the package.

Proved (no hypotheses):
* `units_box_card`: for a number field `k`, `ν₁ ≠ 0` and `A > 0`, the number of units `u` with
  `|ρ(uν₁)| ≤ A` at all places is at most `T (1 + ⌊log(A^n/|N ν₁|)⌋)^{#places}`, with `T` the
  number of units of height at most `e` (Lemma `nc:lem:G0`(a); by pigeonhole on the integer parts
  of `log(A/|ρ(uν₁)|)`, no unit theorem is used).
* `shell_sum`: the summation over the shells `N𝔪 ∈ (y e^{-j-1}, y e^{-j}]` (Lemma `nc:lem:G0`(c)
  with `ζ₀ = 1`; instead of the paper's separate treatment of `N𝔪 < √y`, the inequality
  `log(2+y) ≤ (1+2j) log(2+y e^{-j})` is used, which gives `C y (log(2+y))^{-β'}` directly).
* `tails : Tails K 𝔞` (the statement that `EQSExc.lean` uses as a hypothesis): if
  `#{𝔪 ∈ 𝒜 : N𝔪 ≤ y} ≤ C₀ y (log(2+y))^{-β'}` then the number of `ν ∈ 𝔫₀ ∩ λ𝒟` with `𝔪_ν ∈ 𝒜` is
  `O(x (log x)^{-β'})`.
* `integralityDefect_of_integralB`: `IntegralityDefect K 𝔞` (Step 2 of the proof of Theorem
  `nc:thm:EQ`) from (P) `IntegralB K` (Lemma `nc:lem:integral`(b)) alone.
-/
import ArithmeticRigidity.PartIV.EQSExc

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQS

open PartIII EQ

noncomputable section

/-! ## 1. Units in a box (`nc:eq:cosetcount`, Lemma `nc:lem:G0`(a)) -/

section Units

variable (k : Type*) [Field k] [NumberField k]

theorem finite_units_le (B : ℝ) :
    {u : (𝓞 k)ˣ | ∀ w : InfinitePlace k, w ((u : 𝓞 k) : k) ≤ B}.Finite := by
  have hinj : Function.Injective (fun u : (𝓞 k)ˣ => ((u : 𝓞 k) : k)) := fun u u' h =>
    Units.ext (RingOfIntegers.ext h)
  refine ((Embeddings.finite_of_norm_le k ℂ B).preimage hinj.injOn).subset ?_
  intro u hu
  exact ⟨RingOfIntegers.isIntegral_coe _, fun φ => hu (InfinitePlace.mk φ)⟩

/-- The units all of whose absolute values are at most `e`. -/
def unitsE : Finset (𝓞 k)ˣ := (finite_units_le k (Real.exp 1)).toFinset

theorem sum_mult_log (x : k) (hx : x ≠ 0) {A : ℝ} (hA : 0 < A) :
    ∑ w : InfinitePlace k, (mult w : ℝ) * Real.log (A / w x) =
      Module.finrank ℚ k * Real.log A - Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
  have hpos : ∀ w : InfinitePlace k, 0 < w x := fun w => InfinitePlace.pos_iff.2 hx
  have h1 : ∀ w : InfinitePlace k, (mult w : ℝ) * Real.log (A / w x) =
      (mult w : ℝ) * Real.log A - Real.log (w x ^ mult w) := by
    intro w
    rw [Real.log_div hA.ne' (hpos w).ne', Real.log_pow]; ring
  rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne'), InfinitePlace.prod_eq_abs_norm]
  congr 2
  exact_mod_cast InfinitePlace.sum_mult_eq (K := k)

/-- The number of units `u` with `uν₁` in the box `|ρ(·)| ≤ A` is at most
`T (1 + log(A^n/|N ν₁|))^{#places}`. -/
theorem units_box_card {ν₁ : k} (hν : ν₁ ≠ 0) {A : ℝ} (hA : 0 < A) (s : Finset (𝓞 k)ˣ)
    (hs : ∀ u ∈ s, ∀ w : InfinitePlace k, w (((u : 𝓞 k) : k) * ν₁) ≤ A) :
    s.card ≤ (unitsE k).card *
      (⌊Module.finrank ℚ k * Real.log A - Real.log ((|Algebra.norm ℚ ν₁| : ℚ) : ℝ)⌋₊ + 1) ^
        Fintype.card (InfinitePlace k) := by
  set Λ : ℝ := Module.finrank ℚ k * Real.log A - Real.log ((|Algebra.norm ℚ ν₁| : ℚ) : ℝ) with hΛ
  set a : (𝓞 k)ˣ → InfinitePlace k → ℝ := fun u w => Real.log (A / w (((u : 𝓞 k) : k) * ν₁))
    with ha
  have hu0 : ∀ u : (𝓞 k)ˣ, (((u : 𝓞 k) : k)) ≠ 0 := fun u => by
    have := u.ne_zero
    exact_mod_cast this
  have hpos : ∀ (u : (𝓞 k)ˣ) (w : InfinitePlace k), 0 < w (((u : 𝓞 k) : k) * ν₁) := fun u w =>
    InfinitePlace.pos_iff.2 (mul_ne_zero (hu0 u) hν)
  have ha0 : ∀ u ∈ s, ∀ w, 0 ≤ a u w := fun u hu w =>
    Real.log_nonneg ((one_le_div (hpos u w)).2 (hs u hu w))
  have hsum : ∀ u : (𝓞 k)ˣ, ∑ w : InfinitePlace k, (mult w : ℝ) * a u w = Λ := by
    intro u
    rw [sum_mult_log k _ (mul_ne_zero (hu0 u) hν) hA, hΛ, map_mul, abs_mul, NumberField.Units.norm,
      one_mul]
  have haΛ : ∀ u ∈ s, ∀ w, a u w ≤ Λ := by
    intro u hu w
    rw [← hsum u]
    calc a u w ≤ (mult w : ℝ) * a u w := le_mul_of_one_le_left (ha0 u hu w) InfinitePlace.one_le_mult
      _ ≤ ∑ w : InfinitePlace k, (mult w : ℝ) * a u w :=
        Finset.single_le_sum (f := fun w => (mult w : ℝ) * a u w)
          (fun w _ => mul_nonneg (Nat.cast_nonneg _) (ha0 u hu w)) (Finset.mem_univ w)
  set c : (𝓞 k)ˣ → InfinitePlace k → ℕ := fun u w => ⌊a u w⌋₊ with hc
  have himg : s.image c ⊆ Fintype.piFinset (fun _ : InfinitePlace k => Finset.range (⌊Λ⌋₊ + 1)) := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hb
    rw [Fintype.mem_piFinset]
    intro w
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (haΛ u hu w)
  have hfib : ∀ b ∈ s.image c, (s.filter fun u => c u = b).card ≤ (unitsE k).card := by
    intro b hb
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.card_le_card_of_injOn (fun u => u * u₀⁻¹) ?_
      (fun u _ u' _ h => mul_left_injective u₀⁻¹ h)
    intro u hu
    obtain ⟨hus, huc⟩ := Finset.mem_filter.1 hu
    show u * u₀⁻¹ ∈ unitsE k
    unfold unitsE
    rw [Set.Finite.mem_toFinset]
    intro w
    have e1 : (((u * u₀⁻¹ : (𝓞 k)ˣ) : 𝓞 k) : k) * (((u₀ : 𝓞 k) : k) * ν₁) =
        ((u : 𝓞 k) : k) * ν₁ := by
      rw [← mul_assoc]
      congr 1
      have : (u * u₀⁻¹ : (𝓞 k)ˣ) * u₀ = u := by group
      have h2 := congrArg (fun v : (𝓞 k)ˣ => ((v : 𝓞 k) : k)) this
      simp
    have e2 : w (((u * u₀⁻¹ : (𝓞 k)ˣ) : 𝓞 k) : k) =
        w (((u : 𝓞 k) : k) * ν₁) / w (((u₀ : 𝓞 k) : k) * ν₁) := by
      rw [eq_div_iff (hpos u₀ w).ne', ← map_mul, e1]
    have e3 : w (((u : 𝓞 k) : k) * ν₁) / w (((u₀ : 𝓞 k) : k) * ν₁) =
        Real.exp (a u₀ w - a u w) := by
      rw [Real.exp_sub, ha]
      simp only
      rw [Real.exp_log (div_pos hA (hpos u₀ w)), Real.exp_log (div_pos hA (hpos u w))]
      have h1 := (hpos u w).ne'
      have h2 := (hpos u₀ w).ne'
      field_simp
    rw [e2, e3]
    apply Real.exp_le_exp.2
    have h1 : a u₀ w < ⌊a u₀ w⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊a u w⌋₊ : ℝ) ≤ a u w := Nat.floor_le (ha0 u hus w)
    have h3 : ⌊a u w⌋₊ = ⌊a u₀ w⌋₊ := congrFun huc w
    rw [← h3] at h1
    linarith
  calc s.card ≤ (unitsE k).card * (s.image c).card := Finset.card_le_mul_card_image s _ hfib
    _ ≤ (unitsE k).card * (⌊Λ⌋₊ + 1) ^ Fintype.card (InfinitePlace k) := by
        refine Nat.mul_le_mul_left _ ((Finset.card_le_card himg).trans ?_)
        rw [Fintype.card_piFinset]
        simp

end Units

/-! ## 2. The sum over shells (Lemma `nc:lem:G0`(c)) -/

theorem pow_mul_exp_le (n j : ℕ) :
    ((j : ℝ) + 3) ^ n * Real.exp (-(j : ℝ)) ≤
      2 ^ n * (n.factorial : ℝ) * Real.exp (3 / 2) * Real.exp (-(j : ℝ) / 2) := by
  have hx : (0 : ℝ) ≤ ((j : ℝ) + 3) / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ (by positivity)] at h1
  have h2 : Real.exp (((j : ℝ) + 3) / 2) * Real.exp (-(j : ℝ)) =
      Real.exp (3 / 2) * Real.exp (-(j : ℝ) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc ((j : ℝ) + 3) ^ n * Real.exp (-(j : ℝ))
      ≤ Real.exp (((j : ℝ) + 3) / 2) * (n.factorial : ℝ) * 2 ^ n * Real.exp (-(j : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 ^ n * (n.factorial : ℝ) * (Real.exp (((j : ℝ) + 3) / 2) * Real.exp (-(j : ℝ))) := by ring
    _ = _ := by rw [h2]; ring

theorem log_shift {y : ℝ} (hy : 1 ≤ y) (j : ℕ) :
    Real.log (2 + y) ≤ (1 + 2 * (j : ℝ)) * Real.log (2 + y * Real.exp (-(j : ℝ))) := by
  have he : 1 ≤ Real.exp (j : ℝ) := Real.one_le_exp (Nat.cast_nonneg j)
  have hpos : 0 < 2 + y * Real.exp (-(j : ℝ)) := by positivity
  have h1 : 2 + y ≤ (2 + y * Real.exp (-(j : ℝ))) * Real.exp (j : ℝ) := by
    have : y * Real.exp (-(j : ℝ)) * Real.exp (j : ℝ) = y := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [add_mul, this]; linarith
  have h2 : Real.log (2 + y) ≤ Real.log (2 + y * Real.exp (-(j : ℝ))) + j := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have h3 : (1 : ℝ) / 2 ≤ Real.log (2 + y * Real.exp (-(j : ℝ))) := by
    have h4 : Real.log 2 ≤ Real.log (2 + y * Real.exp (-(j : ℝ))) :=
      Real.log_le_log (by norm_num) (by have : 0 ≤ y * Real.exp (-(j : ℝ)) := by positivity
                                        linarith)
    have := Real.log_two_gt_d9
    linarith
  have h5 : (j : ℝ) ≤ 2 * (j : ℝ) * Real.log (2 + y * Real.exp (-(j : ℝ))) := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  linarith

theorem rpow_shift {l L β : ℝ} (hl : 0 < l) (hL : 0 < L) (hβ : 0 ≤ β) (j : ℕ)
    (h : L ≤ (1 + 2 * (j : ℝ)) * l) :
    l ^ (-β) ≤ (2 * ((j : ℝ) + 3)) ^ ⌈β⌉₊ * L ^ (-β) := by
  have hj : (0 : ℝ) < 1 + 2 * (j : ℝ) := by positivity
  have h1 : L / (1 + 2 * (j : ℝ)) ≤ l := by rw [div_le_iff₀ hj]; linarith
  have h2 : l ^ (-β) ≤ (L / (1 + 2 * (j : ℝ))) ^ (-β) :=
    Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -β ≤ 0)
      (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 hl) h1
  have h3 : (L / (1 + 2 * (j : ℝ))) ^ (-β) = (1 + 2 * (j : ℝ)) ^ β * L ^ (-β) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hL.le hj.le, Real.rpow_neg hL.le, inv_div,
      div_eq_mul_inv]
  have h4 : (1 + 2 * (j : ℝ)) ^ β ≤ (2 * ((j : ℝ) + 3)) ^ ⌈β⌉₊ := by
    have hb : (1 : ℝ) ≤ 1 + 2 * (j : ℝ) := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    calc (1 + 2 * (j : ℝ)) ^ β ≤ (1 + 2 * (j : ℝ)) ^ ((⌈β⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil β)
      _ = (1 + 2 * (j : ℝ)) ^ ⌈β⌉₊ := Real.rpow_natCast _ _
      _ ≤ (2 * ((j : ℝ) + 3)) ^ ⌈β⌉₊ := pow_le_pow_left₀ hj.le (by linarith) _
  rw [h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hL.le _))

/-- The constant of `shell_sum`. -/
def shellConst (m : ℕ) (β : ℝ) : ℝ :=
  2 ^ ⌈β⌉₊ * (2 ^ (m + ⌈β⌉₊) * ((m + ⌈β⌉₊).factorial : ℝ) * Real.exp (3 / 2)) *
    (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹

theorem shellConst_nonneg (m : ℕ) (β : ℝ) : 0 ≤ shellConst m β := by
  unfold shellConst
  have : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.exp_lt_one_iff.2 (show -(1 / 2 : ℝ) < 0 by norm_num)
    linarith
  positivity

theorem term_bound {y β : ℝ} (hy : 1 ≤ y) (hβ : 0 ≤ β) (m j : ℕ) :
    ((j : ℝ) + 1) ^ m * (y * Real.exp (-(j : ℝ)) *
        Real.log (2 + y * Real.exp (-(j : ℝ))) ^ (-β)) ≤
      2 ^ ⌈β⌉₊ * (2 ^ (m + ⌈β⌉₊) * ((m + ⌈β⌉₊).factorial : ℝ) * Real.exp (3 / 2)) *
        Real.exp (-(j : ℝ) / 2) * (y * Real.log (2 + y) ^ (-β)) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log (2 + y * Real.exp (-(j : ℝ))) :=
    Real.log_pos (by have : 0 ≤ y * Real.exp (-(j : ℝ)) := by positivity
                     linarith)
  have hL : 0 < Real.log (2 + y) := Real.log_pos (by linarith)
  have h1 := rpow_shift hl hL hβ j (log_shift hy j)
  have h2 := pow_mul_exp_le (m + ⌈β⌉₊) j
  have h3 : ((j : ℝ) + 1) ^ m ≤ ((j : ℝ) + 3) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hLβ : 0 ≤ Real.log (2 + y) ^ (-β) := Real.rpow_nonneg hL.le _
  calc ((j : ℝ) + 1) ^ m * (y * Real.exp (-(j : ℝ)) *
        Real.log (2 + y * Real.exp (-(j : ℝ))) ^ (-β))
      ≤ ((j : ℝ) + 3) ^ m * (y * Real.exp (-(j : ℝ)) *
          ((2 * ((j : ℝ) + 3)) ^ ⌈β⌉₊ * Real.log (2 + y) ^ (-β))) := by
        apply mul_le_mul h3 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ ⌈β⌉₊ * (((j : ℝ) + 3) ^ (m + ⌈β⌉₊) * Real.exp (-(j : ℝ))) *
          (y * Real.log (2 + y) ^ (-β)) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ 2 ^ ⌈β⌉₊ * (2 ^ (m + ⌈β⌉₊) * ((m + ⌈β⌉₊).factorial : ℝ) * Real.exp (3 / 2) *
          Real.exp (-(j : ℝ) / 2)) * (y * Real.log (2 + y) ^ (-β)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem sum_exp_half_le (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-(j : ℝ) / 2) ≤ (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
  have hr1 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hr0 : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have h1 : ∀ j : ℕ, Real.exp (-(j : ℝ) / 2) = Real.exp (-(1 / 2 : ℝ)) ^ j := by
    intro j
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), geom_sum_eq hr1.ne]
  rw [← neg_sub (1 : ℝ) (Real.exp (-(1 / 2 : ℝ))), ← neg_sub (1 : ℝ) (Real.exp (-(1 / 2 : ℝ)) ^ n),
    neg_div_neg_eq, div_eq_mul_inv]
  have : 0 ≤ Real.exp (-(1 / 2 : ℝ)) ^ n := by positivity
  exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (by linarith)

/-- **Lemma `nc:lem:G0`(c)** with `ζ₀ = 1`, in abstract form: if `#{i ∈ s : N i ≤ t} ≤
C₀ t (log(2+t))^{-β}` for all `t ≥ 1`, then
`∑_{i ∈ s} (1 + ⌊log(y/N i)⌋)^m ≤ C C₀ y (log(2+y))^{-β}`. -/
theorem shell_sum {ι : Type*} (s : Finset ι) (N : ι → ℝ) {y C₀ β : ℝ} (m : ℕ) (hC₀ : 0 ≤ C₀)
    (hβ : 0 ≤ β) (hy : 1 ≤ y) (hN1 : ∀ i ∈ s, 1 ≤ N i) (hNy : ∀ i ∈ s, N i ≤ y)
    (hcount : ∀ t : ℝ, 1 ≤ t →
      ((s.filter fun i => N i ≤ t).card : ℝ) ≤ C₀ * t * Real.log (2 + t) ^ (-β)) :
    ∑ i ∈ s, ((⌊Real.log (y / N i)⌋₊ + 1 : ℕ) : ℝ) ^ m ≤
      shellConst m β * C₀ * y * Real.log (2 + y) ^ (-β) := by
  have hy0 : 0 < y := by linarith
  set J : ℕ := ⌊Real.log y⌋₊ with hJ
  have hlog0 : ∀ i ∈ s, 0 ≤ Real.log (y / N i) := fun i hi =>
    Real.log_nonneg ((one_le_div (by linarith [hN1 i hi])).2 (hNy i hi))
  have hmaps : ∀ i ∈ s, ⌊Real.log (y / N i)⌋₊ ∈ Finset.range (J + 1) := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    apply Real.log_le_log (div_pos hy0 (by linarith [hN1 i hi]))
    exact div_le_self hy0.le (hN1 i hi)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set K₀ : ℝ := 2 ^ ⌈β⌉₊ * (2 ^ (m + ⌈β⌉₊) * ((m + ⌈β⌉₊).factorial : ℝ) * Real.exp (3 / 2))
    with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hLβ : 0 ≤ Real.log (2 + y) ^ (-β) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hterm : ∀ j ∈ Finset.range (J + 1),
      ∑ i ∈ s with ⌊Real.log (y / N i)⌋₊ = j, ((⌊Real.log (y / N i)⌋₊ + 1 : ℕ) : ℝ) ^ m ≤
        C₀ * (K₀ * Real.exp (-(j : ℝ) / 2) * (y * Real.log (2 + y) ^ (-β))) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hexp : Real.exp (j : ℝ) ≤ y := by
      have h1 : (j : ℝ) ≤ Real.log y :=
        (Nat.cast_le.2 hjJ).trans (Nat.floor_le (Real.log_nonneg hy))
      calc Real.exp (j : ℝ) ≤ Real.exp (Real.log y) := Real.exp_le_exp.2 h1
        _ = y := Real.exp_log hy0
    have ht1 : 1 ≤ y * Real.exp (-(j : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
    have hsub : (s.filter fun i => ⌊Real.log (y / N i)⌋₊ = j) ⊆
        s.filter fun i => N i ≤ y * Real.exp (-(j : ℝ)) := by
      intro i hi
      obtain ⟨his, hij⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_filter.2 ⟨his, ?_⟩
      have hN0 : 0 < N i := by linarith [hN1 i his]
      have h1 : (j : ℝ) ≤ Real.log (y / N i) := by
        rw [← hij]; exact Nat.floor_le (hlog0 i his)
      have h2 : Real.exp (j : ℝ) ≤ y / N i := by
        calc Real.exp (j : ℝ) ≤ Real.exp (Real.log (y / N i)) := Real.exp_le_exp.2 h1
          _ = y / N i := Real.exp_log (div_pos hy0 hN0)
      rw [le_div_iff₀ hN0] at h2
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hcard := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
    have hc2 := hcard.trans (hcount _ ht1)
    have hsum : ∑ i ∈ s with ⌊Real.log (y / N i)⌋₊ = j,
        ((⌊Real.log (y / N i)⌋₊ + 1 : ℕ) : ℝ) ^ m =
        ((s.filter fun i => ⌊Real.log (y / N i)⌋₊ = j).card : ℝ) * ((j : ℝ) + 1) ^ m := by
      rw [Finset.sum_congr rfl (g := fun _ => ((j : ℝ) + 1) ^ m)]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro i hi
        rw [(Finset.mem_filter.1 hi).2]; push_cast; rfl
    rw [hsum]
    calc ((s.filter fun i => ⌊Real.log (y / N i)⌋₊ = j).card : ℝ) * ((j : ℝ) + 1) ^ m
        ≤ (C₀ * (y * Real.exp (-(j : ℝ))) * Real.log (2 + y * Real.exp (-(j : ℝ))) ^ (-β)) *
            ((j : ℝ) + 1) ^ m := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = C₀ * (((j : ℝ) + 1) ^ m * (y * Real.exp (-(j : ℝ)) *
            Real.log (2 + y * Real.exp (-(j : ℝ))) ^ (-β))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (term_bound hy hβ m j) hC₀
  calc ∑ j ∈ Finset.range (J + 1),
        ∑ i ∈ s with ⌊Real.log (y / N i)⌋₊ = j, ((⌊Real.log (y / N i)⌋₊ + 1 : ℕ) : ℝ) ^ m
      ≤ ∑ j ∈ Finset.range (J + 1),
          C₀ * (K₀ * Real.exp (-(j : ℝ) / 2) * (y * Real.log (2 + y) ^ (-β))) :=
        Finset.sum_le_sum hterm
    _ = C₀ * K₀ * (y * Real.log (2 + y) ^ (-β)) *
          ∑ j ∈ Finset.range (J + 1), Real.exp (-(j : ℝ) / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ C₀ * K₀ * (y * Real.log (2 + y) ^ (-β)) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_exp_half_le _) (by positivity)
    _ = _ := by unfold shellConst; rw [← hK₀]; ring

/-! ## 3. From ideals to elements (`nc:eq:group`) -/

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

theorem place_le_of_mem_dilSet {𝒩 : Set K.F} {x : ℝ} (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)}
    {C : ℝ} (hC : ∀ t ∈ 𝒟, ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ C) {ν : K.F}
    (hν : ν ∈ dilSet K 𝔞 𝒩 x 𝒟 Set.univ) (ρ : InfinitePlace K.F) : ρ ν ≤ C * EQ.lam K x := by
  obtain ⟨-, ν', h2, h3, -⟩ := hν
  have hl := EQ.lam_pos K hx
  have hR : IsRadii K.K fun _ => Real.sqrt (EQ.lam K x) := ⟨fun _ => Real.sqrt_pos.2 hl, fun _ => rfl⟩
  have hX : Xrad K (fun _ => Real.sqrt (EQ.lam K x)) = fun _ => EQ.lam K x := by
    funext ρ; exact Real.mul_self_sqrt hl.le
  have h4 : normAtPlace ρ (typeAt K (fun _ => Real.sqrt (EQ.lam K x)) ν) ≤ C := by
    rw [typeAt_eq_dv, hX]; exact hC _ h3 ρ
  rw [normAtPlace_typeAt K _ hR, congrFun hX ρ, div_le_iff₀ hl] at h4
  exact h4

theorem abs_norm_eq {𝔪 : Ideal (𝓞 K.F)} {ν : K.F}
    (h : (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν) :
    ((|Algebra.norm ℚ ν| : ℚ) : ℝ) =
      (Ideal.absNorm 𝔪 : ℝ) * ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) := by
  have := congrArg FractionalIdeal.absNorm h
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton] at this
  exact_mod_cast this.symm

theorem lam_pow {x : ℝ} (hx : 0 < x) : EQ.lam K x ^ Module.finrank ℚ K.F = x := by
  have hg : 0 < Module.finrank ℚ K.F := Module.finrank_pos
  unfold EQ.lam CField.degree
  rw [PartIII.finrank_K_eq K, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have : (2 : ℝ) / ((2 * Module.finrank ℚ K.F : ℕ) : ℝ) * (Module.finrank ℚ K.F : ℝ) = 1 := by
    have : (Module.finrank ℚ K.F : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    push_cast; field_simp
  rw [this, Real.rpow_one]

/-- `𝔪_ν`, chosen in `𝒜` (it is unique if `𝔞 ≠ 0`). -/
def mOf (𝒜 : Set (Ideal (𝓞 K.F))) (ν : K.F) : Ideal (𝓞 K.F) :=
  if h : ∃ 𝔪 ∈ 𝒜, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν then h.choose else ⊥

theorem mOf_spec {𝒜 : Set (Ideal (𝓞 K.F))} {ν : K.F} (h : ν ∈ withIdeal K 𝔞 𝒜) :
    mOf K 𝔞 𝒜 ν ∈ 𝒜 ∧
      (mOf K 𝔞 𝒜 ν : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν := by
  have h' : ∃ 𝔪 ∈ 𝒜, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν := h
  unfold mOf
  rw [dite_eq_left_of_eq_true (eq_true h')]
  exact h'.choose_spec

theorem absNormN_pos (h𝔞 : 𝔞 ≠ 0) : (0 : ℝ) < ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (n0 K 𝔞) ≠ 0 := by
    rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact n0_ne_zero K 𝔞 h𝔞
  have h2 := FractionalIdeal.absNorm_nonneg (n0 K 𝔞)
  exact_mod_cast lt_of_le_of_ne h2 (Ne.symm h1)

theorem absNorm_pos' {𝔪 : Ideal (𝓞 K.F)} (h : 𝔪 ≠ ⊥) : (1 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) := by
  have : Ideal.absNorm 𝔪 ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact h
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

/-- The elements `ν` of the box with a given `𝔪_ν = 𝔪` are the `uν₁`, `u` a unit of `F`; their
number is at most `T (1 + log(y/N𝔪))^{#places}` (`nc:eq:group` and Lemma `nc:lem:G0`(a)). -/
theorem fibre_card (h𝔞 : 𝔞 ≠ 0) {𝒜 : Set (Ideal (𝓞 K.F))} (h𝒜0 : ∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥) {x : ℝ}
    (hx : 0 < x) {𝒟 : Set (mixedSpace K.F)} {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ t ∈ 𝒟, ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ C) (S : Finset K.F)
    (hS : ∀ ν ∈ S, ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x 𝒟 Set.univ) {ν₁ : K.F} (hν₁ : ν₁ ∈ S) :
    (S.filter fun ν => mOf K 𝔞 𝒜 ν = mOf K 𝔞 𝒜 ν₁).card ≤ (unitsE K.F).card *
      (⌊Real.log (C ^ Module.finrank ℚ K.F * x / ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) /
        (Ideal.absNorm (mOf K 𝔞 𝒜 ν₁) : ℝ))⌋₊ + 1) ^ Fintype.card (InfinitePlace K.F) := by
  have hn := n0_ne_zero K 𝔞 h𝔞
  obtain ⟨h𝔪A, h𝔪⟩ := mOf_spec K 𝔞 (hS ν₁ hν₁).1
  set 𝔪 := mOf K 𝔞 𝒜 ν₁ with h𝔪def
  have h𝔪0 : 𝔪 ≠ ⊥ := h𝒜0 𝔪 h𝔪A
  have hν₁0 : ν₁ ≠ 0 := by
    rintro rfl
    have h0 : (𝔪 : FIF K) * n0 K 𝔞 = 0 := by
      rw [h𝔪]; exact FractionalIdeal.spanSingleton_eq_zero_iff.2 rfl
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h𝔪0 (FractionalIdeal.coeIdeal_eq_zero.1 h1)
    · exact hn h1
  have key : ∀ ν ∈ S.filter (fun ν => mOf K 𝔞 𝒜 ν = 𝔪),
      ∃ u : (𝓞 K.F)ˣ, ((u : 𝓞 K.F) : K.F) * ν₁ = ν := by
    intro ν hν
    obtain ⟨hνS, hνm⟩ := Finset.mem_filter.1 hν
    have h2 := (mOf_spec K 𝔞 (hS ν hνS).1).2
    rw [hνm, h𝔪] at h2
    obtain ⟨z, hz⟩ := (FractionalIdeal.spanSingleton_eq_spanSingleton (S := (𝓞 K.F)⁰)).1 h2
    refine ⟨z, ?_⟩
    rw [← hz, Units.smul_def, Algebra.smul_def]
  choose! uOf huOf using key
  have hinj : Set.InjOn uOf (S.filter fun ν => mOf K 𝔞 𝒜 ν = 𝔪 : Set K.F) := by
    intro ν hν ν' hν' h
    rw [← huOf ν hν, ← huOf ν' hν', h]
  rw [← Finset.card_image_of_injOn hinj]
  have hl := EQ.lam_pos K hx
  have hA : 0 < C * EQ.lam K x := mul_pos hCpos hl
  have hbox := units_box_card K.F hν₁0 hA ((S.filter fun ν => mOf K 𝔞 𝒜 ν = 𝔪).image uOf) (by
    intro u hu w
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hu
    rw [huOf ν hν]
    exact place_le_of_mem_dilSet K 𝔞 hx hC (hS ν (Finset.mem_filter.1 hν).1) w)
  have hNn := absNormN_pos K 𝔞 h𝔞
  have hN𝔪 : (0 : ℝ) < (Ideal.absNorm 𝔪 : ℝ) := lt_of_lt_of_le one_pos (absNorm_pos' K h𝔪0)
  have e : (Module.finrank ℚ K.F : ℝ) * Real.log (C * EQ.lam K x) -
      Real.log ((|Algebra.norm ℚ ν₁| : ℚ) : ℝ) =
      Real.log (C ^ Module.finrank ℚ K.F * x / ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) /
        (Ideal.absNorm 𝔪 : ℝ)) := by
    rw [abs_norm_eq K 𝔞 h𝔪, div_div, Real.log_div (by positivity) (by positivity),
      ← Real.log_pow, mul_pow, lam_pow K hx, mul_comm (Ideal.absNorm 𝔪 : ℝ)]
  rw [e] at hbox
  exact hbox

/-- **The tail bound** (`Tails` of `EQSExc.lean`, there a (P) hypothesis): `nc:eq:group` with
`Ξ = 1_𝒜`, `h₀ = 1`, and Lemma `nc:lem:G0`(c) with `ζ₀ = 1`. -/
theorem tails : Tails K 𝔞 := by
  intro h𝔞 𝒜 C₀ β hβ h𝒜0 hcount 𝒟 h𝒟
  obtain ⟨Cb, hCb⟩ := isCell_placeBounded K h𝒟
  set C : ℝ := max Cb 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC : ∀ t ∈ 𝒟, ∀ ρ : InfinitePlace K.F, normAtPlace ρ t ≤ C := fun t ht ρ =>
    (hCb t ht ρ).trans (le_max_left _ _)
  have hNn := absNormN_pos K 𝔞 h𝔞
  set Nn : ℝ := ((FractionalIdeal.absNorm (n0 K 𝔞) : ℚ) : ℝ) with hNndef
  set g : ℕ := Module.finrank ℚ K.F with hg
  set c : ℝ := C ^ g / Nn with hc
  have hcpos : 0 < c := by positivity
  set m : ℕ := Fintype.card (InfinitePlace K.F) with hm
  have hC₀ : 0 ≤ C₀ := by
    have h1 := hcount 1 le_rfl
    have h2 : (0 : ℝ) < Real.log (2 + 1) ^ (-β) := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
    have h3 : (0 : ℝ) ≤ C₀ * 1 * Real.log (2 + 1) ^ (-β) := (Nat.cast_nonneg _).trans h1
    rw [mul_one] at h3
    exact nonneg_of_mul_nonneg_left h3 h2
  refine ⟨(unitsE K.F).card * shellConst m β * C₀ * c * 2 ^ β,
    max 2 (max (1 / c) (1 / c ^ 2)), fun x hx => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hxc : 1 / c ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxc2 : 1 / c ^ 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  set y : ℝ := C ^ g * x / Nn with hy
  have hyc : y = c * x := by rw [hy, hc]; ring
  have hy1 : 1 ≤ y := by
    rw [hyc]; rw [div_le_iff₀ hcpos] at hxc; linarith
  have hfin : (dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x 𝒟 Set.univ).Finite :=
    dilSet_finite K 𝔞 _ hx0 Set.univ (isCell_placeBounded K h𝒟)
  set S : Finset K.F := hfin.toFinset with hSdef
  have hS : ∀ ν ∈ S, ν ∈ dilSet K 𝔞 (withIdeal K 𝔞 𝒜) x 𝒟 Set.univ := fun ν hν =>
    hfin.mem_toFinset.1 hν
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set t : Finset (Ideal (𝓞 K.F)) := S.image (mOf K 𝔞 𝒜) with ht
  have htA : ∀ 𝔪 ∈ t, 𝔪 ∈ 𝒜 := by
    intro 𝔪 h𝔪
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 h𝔪
    exact (mOf_spec K 𝔞 (hS ν hν).1).1
  have hN1 : ∀ 𝔪 ∈ t, (1 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) := fun 𝔪 h𝔪 =>
    absNorm_pos' K (h𝒜0 𝔪 (htA 𝔪 h𝔪))
  have hNy : ∀ 𝔪 ∈ t, (Ideal.absNorm 𝔪 : ℝ) ≤ y := by
    intro 𝔪 h𝔪
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 h𝔪
    have h1 := abs_norm_eq K 𝔞 (mOf_spec K 𝔞 (hS ν hν).1).2
    have h2 : ((|Algebra.norm ℚ ν| : ℚ) : ℝ) ≤ C ^ g * x := by
      rw [← InfinitePlace.prod_eq_abs_norm, ← lam_pow K hx0, ← mul_pow, hg,
        ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun w _ => by positivity) (fun w _ => ?_)
      exact pow_le_pow_left₀ (apply_nonneg _ _) (place_le_of_mem_dilSet K 𝔞 hx0 hC (hS ν hν) w) _
    rw [hy, le_div_iff₀ hNn, ← h1]; exact h2
  have hcount' : ∀ τ : ℝ, 1 ≤ τ → ((t.filter fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ τ).card : ℝ) ≤
      C₀ * τ * Real.log (2 + τ) ^ (-β) := by
    intro τ hτ
    refine le_trans ?_ (hcount τ hτ)
    have hfin' : {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ τ}.Finite := by
      refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K.F) ⌊τ⌋₊).subset ?_
      rintro 𝔪 ⟨-, h⟩
      exact Nat.le_floor h
    have hsub : ((t.filter fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ τ : Finset _) : Set (Ideal (𝓞 K.F))) ⊆
        {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ τ} := by
      intro 𝔪 h𝔪
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h𝔪)
      exact ⟨htA 𝔪 h1, h2⟩
    have := Set.ncard_le_ncard hsub hfin'
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hshell := shell_sum t (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ)) m hC₀ hβ hy1 hN1 hNy hcount'
  have hcard : (S.card : ℝ) ≤ (unitsE K.F).card *
      ∑ 𝔪 ∈ t, ((⌊Real.log (y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m := by
    rw [Finset.card_eq_sum_card_fiberwise (f := mOf K 𝔞 𝒜) (t := t)
      (fun ν hν => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hν)))]
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum (fun 𝔪 h𝔪 => ?_)
    obtain ⟨ν₁, hν₁, rfl⟩ := Finset.mem_image.1 h𝔪
    have := fibre_card K 𝔞 h𝔞 h𝒜0 hx0 hCpos hC S hS hν₁
    exact_mod_cast this
  -- the comparison of `y (log(2+y))^{-β}` with `x (log x)^{-β}`
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log x / 2 ≤ Real.log (2 + y) := by
    have h1 : x ≤ (2 + y) ^ 2 := by
      have h2 : 1 ≤ c ^ 2 * x := by
        rw [div_le_iff₀ (by positivity)] at hxc2; linarith
      have h3 : 0 ≤ c * x := by positivity
      rw [hyc]
      nlinarith
    have h4 := Real.log_le_log hx0 h1
    rw [Real.log_pow] at h4
    push_cast at h4
    linarith
  have hrp : Real.log (2 + y) ^ (-β) ≤ 2 ^ β * Real.log x ^ (-β) := by
    have h1 : Real.log (2 + y) ^ (-β) ≤ (Real.log x / 2) ^ (-β) :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -β ≤ 0)
        (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by linarith)) hlog
    have h2 : (Real.log x / 2) ^ (-β) = 2 ^ β * Real.log x ^ (-β) := by
      rw [Real.div_rpow hlogx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    rw [h2] at h1; exact h1
  have hsc := shellConst_nonneg m β
  calc (S.card : ℝ) ≤ (unitsE K.F).card *
        ∑ 𝔪 ∈ t, ((⌊Real.log (y / (Ideal.absNorm 𝔪 : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m := hcard
    _ ≤ (unitsE K.F).card * (shellConst m β * C₀ * y * Real.log (2 + y) ^ (-β)) :=
        mul_le_mul_of_nonneg_left hshell (Nat.cast_nonneg _)
    _ ≤ (unitsE K.F).card * (shellConst m β * C₀ * y * (2 ^ β * Real.log x ^ (-β))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hrp (by positivity)
    _ = (unitsE K.F).card * shellConst m β * C₀ * c * 2 ^ β * x * Real.log x ^ (-β) := by
        rw [hyc]; ring

/-- **Step 2 of the proof of Theorem `nc:thm:EQ`** from Lemma `nc:lem:integral`(b) alone. -/
theorem integralityDefect_of_integralB (hB : IntegralB K) : IntegralityDefect K 𝔞 :=
  integralityDefect_of K 𝔞 hB (tails K 𝔞)

end
end EQS
end PartIV
end ArithmeticRigidity
