/-
# Part IV, Section `nc:sub:identity`: characters of `K_ℝ`, finite means, lattice points in boxes

Tools for the identity `nc:lem:identity` and the reduction lemma `nc:lem:red`
(`SieveReduction.lean`), for a general field `K : CField`.

* `ip K θ z = ⟨θ, z⟩` for `θ ∈ K_ℝ`, `z ∈ K`, and the character `eC (ip K θ z)`.
* `exists_mean`: for every finite set `A ⊆ K` there is a finite family of points `θ_i ∈ K_ℝ`
  with `∑_i e(⟨θ_i, w⟩) = 0` for every `w ∈ A`, `w ≠ 0`.
  **This replaces the integral over the torus `𝕋_𝔞 = K_ℝ/𝔞*`.** The paper uses of the integral
  only: it is a positive linear functional, and `∫ e(⟨θ, w⟩) dθ = [w = 0]` for `w ∈ 𝔞`. In every
  application only finitely many frequencies `w` occur (all functions are trigonometric
  polynomials with frequencies in a finite subset of `𝔞`, or are compared pointwise with such),
  so the finite mean `f ↦ |ι|⁻¹ ∑_i f(θ_i)` does the same work, and no measure on the torus, no
  dual lattice and no measurability of the major arcs is needed.
* `finite_modelSetK`: `𝔞 ∩ 𝔅(R)` is finite (every `R`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SettingStatements

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## The character `e(t)` -/

theorem eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

@[simp] theorem eC_zero : eC 0 = 1 := by unfold eC; simp

theorem conj_eC (t : ℝ) : (starRingEnd ℂ) (eC t) = eC (-t) := by
  unfold eC; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofNat]

@[simp] theorem norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  have : (2 * (Real.pi : ℂ) * Complex.I * t) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem eC_half : eC (1 / 2) = -1 := by
  unfold eC
  have : (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

variable (K : CField)

/-! ## The pairing -/

theorem pairing_add_right (θ z w : mixedSpace K.K) :
    pairing K θ (z + w) = pairing K θ z + pairing K θ w := by
  unfold pairing
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

theorem pairing_add_left (θ θ' z : mixedSpace K.K) :
    pairing K (θ + θ') z = pairing K θ z + pairing K θ' z := by
  unfold pairing
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

theorem pairing_smul_left (c : ℝ) (θ z : mixedSpace K.K) :
    pairing K (c • θ) z = c * pairing K θ z := by
  unfold pairing
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

@[simp] theorem pairing_zero_left (z : mixedSpace K.K) : pairing K 0 z = 0 := by
  unfold pairing; simp

@[simp] theorem pairing_zero_right (θ : mixedSpace K.K) : pairing K θ 0 = 0 := by
  unfold pairing; simp

/-- `⟨θ, z⟩` for `θ ∈ K_ℝ` and `z ∈ K`. -/
def ip (θ : mixedSpace K.K) (z : K.K) : ℝ := pairing K θ (mixedEmbedding K.K z)

theorem ip_add (θ : mixedSpace K.K) (z w : K.K) : ip K θ (z + w) = ip K θ z + ip K θ w := by
  unfold ip; rw [map_add, pairing_add_right]

@[simp] theorem ip_zero (θ : mixedSpace K.K) : ip K θ 0 = 0 := by
  unfold ip; rw [map_zero, pairing_zero_right]

theorem ip_neg (θ : mixedSpace K.K) (z : K.K) : ip K θ (-z) = -ip K θ z := by
  have h := ip_add K θ z (-z)
  rw [add_neg_cancel, ip_zero] at h
  linarith

theorem ip_sub (θ : mixedSpace K.K) (z w : K.K) : ip K θ (z - w) = ip K θ z - ip K θ w := by
  rw [sub_eq_add_neg, ip_add, ip_neg]; ring

theorem ip_add_left (θ θ' : mixedSpace K.K) (z : K.K) :
    ip K (θ + θ') z = ip K θ z + ip K θ' z := pairing_add_left K _ _ _

@[simp] theorem ip_zero_left (z : K.K) : ip K 0 z = 0 := pairing_zero_left K _

/-- `⟨x, y⟩ = [K : ℚ]` if `x y = 1` in `K_ℝ`. -/
theorem pairing_of_mul_eq_one {θ z : mixedSpace K.K} (h : θ * z = 1) :
    pairing K θ z = (Module.finrank ℚ K.K : ℝ) := by
  unfold pairing
  have h1 : ∀ w, θ.1 w * z.1 w = 1 := fun w => by
    have := congrArg (fun x : mixedSpace K.K => x.1 w) h
    simpa using this
  have h2 : ∀ w, θ.2 w * z.2 w = 1 := fun w => by
    have := congrArg (fun x : mixedSpace K.K => x.2 w) h
    simpa using this
  simp only [h1, h2, Complex.one_re, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← card_add_two_mul_card_eq_rank K.K]
  push_cast
  simp only [nrRealPlaces, nrComplexPlaces]
  ring

/-- For `w ≠ 0` in `K` there is `θ ∈ K_ℝ` with `⟨θ, w⟩ = 1/2`. -/
theorem exists_ip_eq_half {w : K.K} (hw : w ≠ 0) : ∃ θ : mixedSpace K.K, ip K θ w = 1 / 2 := by
  have hn : (0 : ℝ) < (Module.finrank ℚ K.K : ℝ) := by exact_mod_cast Module.finrank_pos
  refine ⟨(1 / (2 * (Module.finrank ℚ K.K : ℝ))) • mixedEmbedding K.K w⁻¹, ?_⟩
  unfold ip
  rw [pairing_smul_left, pairing_of_mul_eq_one]
  · field_simp
  · rw [← map_mul, inv_mul_cancel₀ hw, map_one]

/-! ## Finite means -/

/-- **The finite mean.** For a finite set `A ⊆ K` there are finitely many points `θ_i ∈ K_ℝ`
with `∑_i e(⟨θ_i, w⟩) = 0` for all `w ∈ A ∖ {0}`. (Take the `2^{|A|}` sums of subfamilies of
points `θ_w`, `w ∈ A`, with `⟨θ_w, w⟩ = 1/2`.) -/
theorem exists_mean (A : Finset K.K) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (θ : ι → mixedSpace K.K),
      ∀ w ∈ A, w ≠ 0 → ∑ i, eC (ip K (θ i) w) = 0 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, by simp⟩
  | insert a A _ ih =>
    obtain ⟨ι, _, _, θ, hθ⟩ := ih
    by_cases ha : a = 0
    · refine ⟨ι, inferInstance, inferInstance, θ, fun w hw hw0 => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact absurd ha hw0
      · exact hθ w hw hw0
    obtain ⟨θa, hθa⟩ := exists_ip_eq_half K ha
    refine ⟨ι × Bool, inferInstance, inferInstance,
      fun p => θ p.1 + if p.2 then θa else 0, fun w hw hw0 => ?_⟩
    have hsum : ∑ p : ι × Bool, eC (ip K (θ p.1 + if p.2 then θa else 0) w)
        = (∑ i, eC (ip K (θ i) w)) * (1 + eC (ip K θa w)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp only [ite_true, ite_false, Bool.false_eq_true, add_zero, ip_add_left, eC_add]
      ring
    rw [hsum]
    rcases Finset.mem_insert.1 hw with rfl | hw
    · rw [hθa, eC_half]; ring
    · rw [hθ w hw hw0, zero_mul]

/-! ## Lattice points in a box -/

theorem mem_box_iff (R : (K.K →+* ℂ) → ℝ) (z : K.K) :
    mixedEmbedding K.K z ∈ box K R ↔ ∀ w : InfinitePlace K.K, w z ≤ R w.embedding := by
  unfold box
  simp only [Set.mem_ofPred_eq, normAtPlace_apply]

/-- `𝔞 ∩ 𝔅(R)` is finite. -/
theorem finite_modelSetK (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (R : (K.K →+* ℂ) → ℝ) : (modelSetK K 𝔞 R).Finite := by
  obtain ⟨a, ha, hint⟩ := 𝔞.isFractional
  have ha0 : (a : K.K) ≠ 0 := by
    have := nonZeroDivisors.ne_zero ha
    exact_mod_cast this
  set B : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun σ : K.K →+* ℂ => ‖σ a‖) *
    (Finset.univ.sup' Finset.univ_nonempty fun σ : K.K →+* ℂ => |R σ|) with hB
  have hfin := Embeddings.finite_of_norm_le K.K ℂ B
  refine (hfin.preimage (f := fun z : K.K => (a : K.K) * z) ?_).subset ?_
  · intro x _ y _ hxy
    exact mul_left_cancel₀ ha0 hxy
  · rintro z ⟨hz, hbox⟩
    rw [mem_box_iff] at hbox
    refine ⟨?_, fun σ => ?_⟩
    · obtain ⟨y, hy⟩ := hint z hz
      show IsIntegral ℤ ((a : K.K) * z)
      have : (a : K.K) * z = (y : K.K) := by
        rw [Algebra.smul_def] at hy; exact hy.symm
      rw [this]
      exact y.2
    · show ‖σ ((a : K.K) * z)‖ ≤ B
      rw [map_mul, norm_mul, hB]
      have h1 : ‖σ (a : K.K)‖ ≤ Finset.univ.sup' Finset.univ_nonempty
          fun σ : K.K →+* ℂ => ‖σ a‖ :=
        Finset.le_sup' (fun σ : K.K →+* ℂ => ‖σ (a : K.K)‖) (Finset.mem_univ σ)
      have h2 : ‖σ z‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun σ : K.K →+* ℂ => |R σ| := by
        have h3 := hbox (mk σ)
        rw [InfinitePlace.apply] at h3
        rcases embedding_mk_eq σ with h4 | h4
        · calc ‖σ z‖ ≤ R (mk σ).embedding := h3
            _ ≤ |R (mk σ).embedding| := le_abs_self _
            _ ≤ _ := Finset.le_sup' (fun σ : K.K →+* ℂ => |R σ|) (Finset.mem_univ _)
        · calc ‖σ z‖ ≤ R (mk σ).embedding := h3
            _ ≤ |R (mk σ).embedding| := le_abs_self _
            _ ≤ _ := Finset.le_sup' (fun σ : K.K →+* ℂ => |R σ|) (Finset.mem_univ _)
      exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)

end

end Sieve
end PartIV
end ArithmeticRigidity
