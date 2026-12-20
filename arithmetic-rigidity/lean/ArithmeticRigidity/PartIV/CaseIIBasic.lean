/-
# Part IV, Lemma `nc:lem:R`, case (II): elementary tools

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, items 5 to 7; `part3.tex`, proof of
Lemma `cm:lem:R`, "Case (II)".  See `CaseIIMain.lean` for the summary of the package.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `four_mul_abs_le_norm_one_sub_eC`: `4|s| ≤ |1 - e(s)|` for `|s| ≤ 1/2`;
* `norm_eC_sub_one_le`: `|e(s) - 1| ≤ 2π|s|`;
* `norm_one_sub_eC_of_denominator`: `|1 - e(s)| ≥ 4/M` if `Ms ∈ ℤ`, `s ∉ ℤ`;
* `polylog_le`: `C (log x)^m ≤ x^κ` for `x ≥ Y₀(κ, m, C)`;
* `cosetSum K 𝔟 x₀ Y θ = ∑_{y ∈ (x₀ + 𝔟) ∩ 𝔅(Y)} e(⟨θ, y⟩)` and
  **`shift`** (differencing): for `v ∈ K` with `|σ v| ≤ δ < Y_σ`,
  `|S(x₀ + v + 𝔟) - e(⟨θ, v⟩) S(x₀ + 𝔟)| ≤ #((x₀+v+𝔟) ∩ 𝔅(Y+δ)) - #((x₀+v+𝔟) ∩ 𝔅(Y-δ))`.
-/
import ArithmeticRigidity.PartIV.LemRMinor
import ArithmeticRigidity.PartIV.LemRParams
import ArithmeticRigidity.PartIV.LimMuhat

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace CaseII

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-! ## The exponential -/

theorem eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem norm_eC_sub_one (s : ℝ) : ‖eC s - 1‖ = 2 * |Real.sin (Real.pi * s)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * s)
  have e : eC s = Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) := by
    unfold eC
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) = Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) by
      push_cast; ring]
  rw [e, h, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * s / 2 = Real.pi * s by ring]

theorem norm_one_sub_eC (s : ℝ) : ‖1 - eC s‖ = 2 * |Real.sin (Real.pi * s)| := by
  rw [← norm_neg, neg_sub, norm_eC_sub_one]

theorem norm_eC_sub_one_le (s : ℝ) : ‖eC s - 1‖ ≤ 2 * Real.pi * |s| := by
  rw [norm_eC_sub_one]
  have := Real.abs_sin_le_abs (x := Real.pi * s)
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  linarith

theorem four_mul_abs_le_norm_one_sub_eC {s : ℝ} (hs : |s| ≤ 1 / 2) :
    4 * |s| ≤ ‖1 - eC s‖ := by
  rw [norm_one_sub_eC]
  have h1 : |Real.sin (Real.pi * s)| = Real.sin (Real.pi * |s|) := by
    rcases abs_cases s with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_nonneg s])
    · have hpos : 0 ≤ Real.sin (Real.pi * -s) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, abs_nonneg s])
      have e : Real.sin (Real.pi * s) = -Real.sin (Real.pi * -s) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [e, abs_neg, abs_of_nonneg hpos, h]
  rw [h1]
  have h2 := Real.mul_le_sin (x := Real.pi * |s|) (by positivity)
    (by nlinarith [Real.pi_pos, abs_nonneg s])
  have e : 2 / Real.pi * (Real.pi * |s|) = 2 * |s| := by field_simp
  rw [e] at h2
  linarith

/-- `|1 - e(s)| ≥ 4/M` if `M s` is an integer and `s` is not. -/
theorem norm_one_sub_eC_of_denominator {s : ℝ} {M : ℕ} (hM : 0 < M) {k : ℤ}
    (hk : (M : ℝ) * s = k) (hs : ¬ ∃ n : ℤ, s = n) : 4 / (M : ℝ) ≤ ‖1 - eC s‖ := by
  set r : ℝ := s - round s with hr
  have hr1 : |r| ≤ 1 / 2 := abs_sub_round s
  have e : eC s = eC r := by
    have : s = r + (round s : ℤ) := by rw [hr]; ring
    conv_lhs => rw [this]
    rw [eC_add, eC_int, mul_one]
  have hMr : (M : ℝ) * r = ((k - M * round s : ℤ) : ℝ) := by
    rw [hr, mul_sub, hk]; push_cast; ring
  have hne : (k - M * round s : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hMr
    have hM' : (M : ℝ) ≠ 0 := by positivity
    have : r = 0 := by
      rcases mul_eq_zero.1 hMr with h | h
      · exact absurd h hM'
      · exact h
    exact hs ⟨round s, by rw [hr] at this; linarith⟩
  have h1 : (1 : ℝ) ≤ |((k - M * round s : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  rw [← hMr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M)] at h1
  rw [e]
  refine le_trans ?_ (four_mul_abs_le_norm_one_sub_eC hr1)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < M)]
  nlinarith

/-! ## Powers of logarithms -/

/-- `C (log x)^m ≤ x^κ` for large `x`. -/
theorem polylog_le {κ : ℝ} (hκ : 0 < κ) (m : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ x : ℝ, Y₀ ≤ x → C * Real.log x ^ m ≤ x ^ κ := by
  set δ : ℝ := κ / (2 * (m + 1)) with hδ
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  set B : ℝ := C * (1 / δ) ^ m with hB
  have hB0 : 0 < B := by positivity
  refine ⟨max 3 (B ^ (2 / κ)), le_max_left _ _, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxB : B ^ (2 / κ) ≤ x := (le_max_right _ _).trans hx
  have h1 : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ0
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h2 : Real.log x ^ m ≤ (1 / δ) ^ m * x ^ (κ / 2) := by
    calc Real.log x ^ m ≤ (x ^ δ / δ) ^ m := pow_le_pow_left₀ hl h1 m
      _ = (1 / δ) ^ m * x ^ (δ * m) := by
          rw [div_eq_mul_one_div, mul_comm, mul_pow, ← Real.rpow_natCast (x ^ δ),
            ← Real.rpow_mul hx0.le]
      _ ≤ (1 / δ) ^ m * x ^ (κ / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
          rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h5 : B ≤ x ^ (κ / 2) := by
    calc B = (B ^ (2 / κ)) ^ (κ / 2) := by
          rw [← Real.rpow_mul hB0.le]
          have : 2 / κ * (κ / 2) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ x ^ (κ / 2) := Real.rpow_le_rpow (by positivity) hxB (by positivity)
  have hxk : 0 < x ^ (κ / 2) := Real.rpow_pos_of_pos hx0 _
  calc C * Real.log x ^ m ≤ C * ((1 / δ) ^ m * x ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_left h2 hC.le
    _ = B * x ^ (κ / 2) := by rw [hB]; ring
    _ ≤ x ^ (κ / 2) * x ^ (κ / 2) := mul_le_mul_of_nonneg_right h5 hxk.le
    _ = x ^ κ := by rw [← Real.rpow_add hx0]; congr 1; ring

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## Exponential sums over a coset in a box -/

/-- `S(x₀ + 𝔟; θ) = ∑_{y ∈ (x₀ + 𝔟) ∩ 𝔅(Y)} e(⟨θ, y⟩)`. -/
def cosetSum (𝔟 : FI) (x₀ : K.K) (Y : (K.K →+* ℂ) → ℝ) (θ : mixedSpace K.K) : ℂ :=
  ∑ᶠ y ∈ cosetPts K 𝔟 x₀ Y, eC (pairing K θ (mixedEmbedding K.K y))

theorem typeISum_eq_cosetSum (𝔞 : FI) (𝔠 : Ideal (𝓞 K.K)) (Y : (K.K →+* ℂ) → ℝ)
    (θ : mixedSpace K.K) : typeISum K 𝔞 𝔠 Y θ = cosetSum K ((𝔠 : FI) * 𝔞) 0 Y θ := by
  unfold typeISum cosetSum cosetPts
  simp only [sub_zero]

variable {K}

theorem cosetSum_eq_sum {𝔟 : FI} (h𝔟 : 𝔟 ≠ 0) (x₀ : K.K) {Y : (K.K →+* ℂ) → ℝ}
    (hY : IsRadii K.K Y) (θ : mixedSpace K.K) :
    cosetSum K 𝔟 x₀ Y θ = ∑ y ∈ (cosetPts_finite K h𝔟 hY x₀).toFinset,
      eC (pairing K θ (mixedEmbedding K.K y)) := by
  unfold cosetSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (cosetPts_finite K h𝔟 hY x₀)]

theorem norm_cosetSum_le {𝔟 : FI} (h𝔟 : 𝔟 ≠ 0) (x₀ : K.K) {Y : (K.K →+* ℂ) → ℝ}
    (hY : IsRadii K.K Y) (θ : mixedSpace K.K) :
    ‖cosetSum K 𝔟 x₀ Y θ‖ ≤ ((cosetPts K 𝔟 x₀ Y).ncard : ℝ) := by
  rw [cosetSum_eq_sum h𝔟 x₀ hY, Set.ncard_eq_toFinset_card _ (cosetPts_finite K h𝔟 hY x₀)]
  refine (norm_sum_le _ _).trans ?_
  simp

theorem isRadii_add {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRadii K.K fun σ => Y σ + δ :=
  ⟨fun σ => by have := hY.1 σ; linarith, fun σ => by simp only [hY.2]⟩

theorem isRadii_sub {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) {δ : ℝ} (hδ : ∀ σ, δ < Y σ) :
    IsRadii K.K fun σ => Y σ - δ :=
  ⟨fun σ => by have := hδ σ; linarith, fun σ => by simp only [hY.2]⟩

theorem box_mono {R R' : (K.K →+* ℂ) → ℝ} (h : ∀ σ, R σ ≤ R' σ) {x : mixedSpace K.K}
    (hx : x ∈ box K R) : x ∈ box K R' := fun w => (hx w).trans (h _)

theorem box_add {R : (K.K →+* ℂ) → ℝ} {δ : ℝ} {y v : K.K}
    (hy : mixedEmbedding K.K y ∈ box K R) (hv : ∀ σ : K.K →+* ℂ, ‖σ v‖ ≤ δ) :
    mixedEmbedding K.K (y + v) ∈ box K fun σ => R σ + δ := by
  refine (Sieve.mem_box_iff K _ (y + v)).2 fun w => ?_
  have h1 := (Sieve.mem_box_iff K _ y).1 hy w
  have h2 : w (y + v) ≤ w y + w v := w.1.add_le y v
  have h3 := hv w.embedding
  rw [norm_embedding_eq] at h3
  show w (y + v) ≤ R w.embedding + δ
  linarith

theorem box_sub {R : (K.K →+* ℂ) → ℝ} {δ : ℝ} {y v : K.K}
    (hy : mixedEmbedding K.K y ∈ box K R) (hv : ∀ σ : K.K →+* ℂ, ‖σ v‖ ≤ δ) :
    mixedEmbedding K.K (y - v) ∈ box K fun σ => R σ + δ := by
  rw [sub_eq_add_neg]
  exact box_add hy fun σ => by rw [map_neg, norm_neg]; exact hv σ

/-- **Differencing.** For `v ∈ K` with `|σ v| ≤ δ < Y_σ` for all `σ`:
`|S(x₀ + v + 𝔟) - e(⟨θ, v⟩) S(x₀ + 𝔟)| ≤ #((x₀+v+𝔟) ∩ 𝔅(Y+δ)) - #((x₀+v+𝔟) ∩ 𝔅(Y-δ))`. -/
theorem shift {𝔟 : FI} (h𝔟 : 𝔟 ≠ 0) (x₀ v : K.K) {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ σ, δ < Y σ) (hv : ∀ σ : K.K →+* ℂ, ‖σ v‖ ≤ δ)
    (θ : mixedSpace K.K) :
    ‖cosetSum K 𝔟 (x₀ + v) Y θ - eC (pairing K θ (mixedEmbedding K.K v)) * cosetSum K 𝔟 x₀ Y θ‖
      ≤ ((cosetPts K 𝔟 (x₀ + v) (fun σ => Y σ + δ)).ncard : ℝ)
        - ((cosetPts K 𝔟 (x₀ + v) (fun σ => Y σ - δ)).ncard : ℝ) := by
  have hYp := isRadii_add hY hδ0
  have hYm := isRadii_sub hY hδ
  set P := (cosetPts_finite K h𝔟 hYp (x₀ + v)).toFinset with hP
  set Mi := (cosetPts_finite K h𝔟 hYm (x₀ + v)).toFinset with hMi
  set f : K.K → ℂ := fun y => eC (pairing K θ (mixedEmbedding K.K y)) with hf
  have hup : ∀ σ, Y σ ≤ Y σ + δ := fun σ => by linarith
  have hdown : ∀ σ, Y σ - δ ≤ Y σ := fun σ => by linarith
  have hmm : ∀ {y : K.K}, mixedEmbedding K.K y ∈ box K (fun σ => Y σ - δ) →
      mixedEmbedding K.K (y - v) ∈ box K Y := fun {y} hy =>
    box_mono (fun σ => by show Y σ - δ + δ ≤ Y σ; linarith) (box_sub hy hv)
  -- membership
  have hMiP : Mi ⊆ P := by
    intro y hy
    rw [hMi, Set.Finite.mem_toFinset] at hy
    rw [hP, Set.Finite.mem_toFinset]
    exact ⟨hy.1, box_mono (fun σ => (hdown σ).trans (hup σ)) hy.2⟩
  -- the first sum
  have h1 : cosetSum K 𝔟 (x₀ + v) Y θ
      = ∑ y ∈ P, if mixedEmbedding K.K y ∈ box K Y then f y else 0 := by
    rw [cosetSum_eq_sum h𝔟 _ hY, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, hP, cosetPts, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.1, box_mono hup h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have h2 : eC (pairing K θ (mixedEmbedding K.K v)) * cosetSum K 𝔟 x₀ Y θ
      = ∑ y ∈ P, if mixedEmbedding K.K (y - v) ∈ box K Y then f y else 0 := by
    rw [cosetSum_eq_sum h𝔟 _ hY, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun y _ => y + v) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [Finset.mem_filter, hP, Set.Finite.mem_toFinset]
      exact ⟨⟨by rw [add_sub_add_right_eq_sub]; exact hy.1, box_add hy.2 hv⟩,
        by rw [add_sub_cancel_right]; exact hy.2⟩
    · intro a _ b _ h
      exact add_right_cancel h
    · intro y hy
      rw [Finset.mem_filter, hP, Set.Finite.mem_toFinset] at hy
      refine ⟨y - v, ?_, by ring⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, hy.2⟩
      have : y - v - x₀ = y - (x₀ + v) := by ring
      rw [this]
      exact hy.1.1
    · intro y _
      rw [hf]
      simp only
      rw [map_add, pairing_add_right, eC_add, mul_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h3 : ((cosetPts K 𝔟 (x₀ + v) (fun σ => Y σ + δ)).ncard : ℝ)
      - ((cosetPts K 𝔟 (x₀ + v) (fun σ => Y σ - δ)).ncard : ℝ)
      = ∑ y ∈ P, if y ∈ Mi then (0 : ℝ) else 1 := by
    rw [Set.ncard_eq_toFinset_card _ (cosetPts_finite K h𝔟 hYp (x₀ + v)),
      Set.ncard_eq_toFinset_card _ (cosetPts_finite K h𝔟 hYm (x₀ + v)), ← hP, ← hMi]
    have : ∑ y ∈ P, (if y ∈ Mi then (0 : ℝ) else 1) = ((P \ Mi).card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.filter_notMem_eq_sdiff]
    rw [this, Finset.card_sdiff_of_subset hMiP, Nat.cast_sub (Finset.card_le_card hMiP)]
  rw [h3]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases hyM : y ∈ Mi
  · rw [if_pos hyM]
    rw [hMi, Set.Finite.mem_toFinset] at hyM
    rw [if_pos (box_mono hdown hyM.2), if_pos (hmm hyM.2), sub_self, norm_zero]
  · rw [if_neg hyM]
    split_ifs
    · rw [sub_self, norm_zero]; exact zero_le_one
    · rw [sub_zero, hf]; simp
    · rw [zero_sub, norm_neg, hf]; simp
    · rw [sub_self, norm_zero]; exact zero_le_one

end

end CaseII
end PartIV
end ArithmeticRigidity
