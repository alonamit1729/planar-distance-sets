/-
# Part IV, Lemma `nc:lem:R`, case (II), item 6: the archimedean factor

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, item 5 ("the archimedean integral"),
`nc:eq:J`: `|J(η, Y)| ≤ vol 𝔅(Y) min_σ min(1, (|η_σ| Y_σ)^{-1})`.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `eq_zero_of_pairing`: the pairing `⟨·,·⟩` of `K_ℝ` is nondegenerate;
* `exists_antilipschitz`: `|η| ≤ C max_k |⟨η, b_k⟩|` for a `ℤ`-basis `b_k` of `𝔞`;
* **`archSum : 𝔞 ≠ 0 → ArchSum K 𝔞 c`**: the bound `nc:eq:J` for the lattice sum
  `T(η) = ∑_{y ∈ 𝔞 ∩ 𝔅(Y)} e(⟨η, y⟩)` (which is `J(η, Y)/covol(𝔞)` up to a boundary term):
  `|T(η)| ≤ C 𝓎 / (|η_σ| Y_σ)` for every `σ`, and `|T(η)| ≤ C 𝓎`.

Method (differencing instead of the integral): for a basis vector `b` of `𝔞`,
`(1 - e(⟨η, b⟩)) T(η)` is a sum over the points of `𝔞` in the symmetric difference of `𝔅(Y)` and
`𝔅(Y) + b`, at most `C 𝓎^{1-1/2g}` points (`boundary_count`), and `|1 - e(s)| ≥ 4|s|` for
`|s| ≤ 1/2`; choose `b` with `|⟨η, b⟩| ≥ c|η|`.
-/
import ArithmeticRigidity.PartIV.CaseIILattice
import ArithmeticRigidity.PartIV.CaseIIItems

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

variable {K : CField}

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## The pairing is nondegenerate -/

theorem pairing_comm (θ z : mixedSpace K.K) : pairing K θ z = pairing K z θ := by
  unfold pairing
  simp only [mul_comm]

theorem eq_zero_of_pairing {η : mixedSpace K.K} (h : ∀ z : mixedSpace K.K, pairing K z η = 0) :
    η = 0 := by
  have h0 := h (η.1, fun w => (starRingEnd ℂ) (η.2 w))
  unfold pairing at h0
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h0
  have h1 : ∀ w ∈ (Finset.univ : Finset {w : InfinitePlace K.K // IsReal w}),
      0 ≤ η.1 w * η.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ (Finset.univ : Finset {w : InfinitePlace K.K // IsComplex w}),
      0 ≤ 2 * ((η.2 w).re * (η.2 w).re - -(η.2 w).im * (η.2 w).im) := fun w _ => by
    nlinarith [mul_self_nonneg (η.2 w).re, mul_self_nonneg (η.2 w).im]
  have h3 := Finset.sum_nonneg h1
  have h4 := Finset.sum_nonneg h2
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith)
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.1 (h5 w (Finset.mem_univ _))
  · have := h6 w (Finset.mem_univ _)
    have hre : (η.2 w).re = 0 := by
      nlinarith [mul_self_nonneg (η.2 w).re, mul_self_nonneg (η.2 w).im]
    have him : (η.2 w).im = 0 := by
      nlinarith [mul_self_nonneg (η.2 w).re, mul_self_nonneg (η.2 w).im]
    exact Complex.ext hre him

/-- The linear map `η ↦ (⟨η, b_i⟩)_i`. -/
def pairMap {ι : Type*} (b : ι → mixedSpace K.K) : mixedSpace K.K →ₗ[ℝ] (ι → ℝ) where
  toFun η i := pairing K η (b i)
  map_add' η η' := by funext i; simp [pairing_add_left]
  map_smul' a η := by funext i; simp [pairing_smul_left]

/-- `|η| ≤ C max_i |⟨η, b_i⟩|` for a basis `b_i` of `K_ℝ`. -/
theorem exists_antilipschitz {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (mixedSpace K.K)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : mixedSpace K.K) (r : ℝ), 0 ≤ r →
      (∀ i, |pairing K η (b i)| ≤ r) → ‖η‖ ≤ C * r := by
  have hker : LinearMap.ker (pairMap (K := K) b) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro η hη
    refine eq_zero_of_pairing fun z => ?_
    set L : mixedSpace K.K →ₗ[ℝ] ℝ :=
      { toFun := fun z => pairing K z η
        map_add' := fun z z' => pairing_add_left K z z' η
        map_smul' := fun a z => by simp [pairing_smul_left] } with hL
    have hL0 : L = 0 := by
      refine b.ext fun i => ?_
      have := congrFun hη i
      simp only [LinearMap.zero_apply]
      show pairing K (b i) η = 0
      rw [pairing_comm]
      exact this
    have := congrArg (fun f : mixedSpace K.K →ₗ[ℝ] ℝ => f z) hL0
    exact this
  obtain ⟨Ka, hKa, hanti⟩ := LinearMap.exists_antilipschitzWith _ hker
  refine ⟨Ka, by exact_mod_cast hKa, fun η r hr h => ?_⟩
  have h1 := hanti.le_mul_dist η 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ Ka.coe_nonneg)
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  rw [Real.norm_eq_abs]
  exact h i

/-! ## Cosets -/

theorem cosetPts_add_mem (𝔟 : FI) (x₀ : K.K) {v : K.K} (hv : v ∈ 𝔟) (Y : (K.K →+* ℂ) → ℝ) :
    cosetPts K 𝔟 (x₀ + v) Y = cosetPts K 𝔟 x₀ Y := by
  ext y
  unfold cosetPts
  simp only [Set.mem_ofPred_eq]
  refine and_congr_left fun _ => ?_
  have e : y - x₀ = y - (x₀ + v) + v := by ring
  constructor
  · intro h
    rw [e]
    exact (𝔟 : Submodule (𝓞 K.K) K.K).add_mem h hv
  · intro h
    have e' : y - (x₀ + v) = y - x₀ - v := by ring
    rw [e']
    exact (𝔟 : Submodule (𝓞 K.K) K.K).sub_mem h hv

theorem cosetSum_add_mem (𝔟 : FI) (x₀ : K.K) {v : K.K} (hv : v ∈ 𝔟) (Y : (K.K →+* ℂ) → ℝ)
    (θ : mixedSpace K.K) : cosetSum K 𝔟 (x₀ + v) Y θ = cosetSum K 𝔟 x₀ Y θ := by
  unfold cosetSum
  rw [cosetPts_add_mem 𝔟 x₀ hv]

theorem typeISum_top (𝔞 : FI) (Y : (K.K →+* ℂ) → ℝ) (θ : mixedSpace K.K) :
    typeISum K 𝔞 ⊤ Y θ = cosetSum K 𝔞 0 Y θ := by
  rw [typeISum_eq_cosetSum, FractionalIdeal.coeIdeal_top, one_mul]

/-- `x^{1-1/d} x^{1/d} = x`. -/
theorem rpow_s_mul {x : ℝ} (hx : 0 < x) (d : ℝ) : x ^ (1 - 1 / d) * x ^ (1 / d) = x := by
  rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

theorem div_rpow_le {x n s : ℝ} (hx : 1 ≤ x) (hn : 0 < n) (hs1 : s ≤ 1) :
    (x / n) ^ s ≤ x * (1 / n) ^ s := by
  rw [div_eq_mul_one_div, Real.mul_rpow (by linarith) (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  calc x ^ s ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hs1
    _ = x := Real.rpow_one x

theorem div_rpow_le' {x n : ℝ} (s : ℝ) (hx : 0 ≤ x) (hn : 0 < n) :
    (x / n) ^ s = x ^ s * (1 / n) ^ s := by
  rw [div_eq_mul_one_div, Real.mul_rpow hx (by positivity)]

theorem arch_aux {T B Ka η r : ℝ} (hT : 0 < T) (h4 : η ≤ Ka * r) (hr : r = B / (4 * T)) :
    T * η ≤ Ka * B / 4 := by
  have : T * η ≤ T * (Ka * r) := mul_le_mul_of_nonneg_left h4 hT.le
  rw [hr] at this
  have e : T * (Ka * (B / (4 * T))) = Ka * B / 4 := by field_simp
  linarith

variable (K) in
/-- **Item 6**: `nc:eq:J` for the lattice sum `T_{(1)}(η)`. -/
theorem archSum {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) : ArchSum K 𝔞 c := by
  obtain ⟨Cb, hCb, hbdry⟩ := boundary_count K c
  obtain ⟨C₀, hC₀, hcount⟩ := coset_count K c
  obtain ⟨Ka, hKa, hanti⟩ := exists_antilipschitz (latB K h𝔞)
  have hex : ∀ i, ∃ y : K.K, y ∈ 𝔞 ∧ mixedEmbedding K.K y = latB K h𝔞 i := fun i =>
    (mem_span_latB K h𝔞).1 (Submodule.subset_span ⟨i, rfl⟩)
  choose yv hyv hyv' using hex
  have hδ₀0 := cellDiam_nonneg K h𝔞
  set δ₀ := cellDiam K h𝔞 with hδ₀
  have hyvn : ∀ i (σ : K.K →+* ℂ), ‖σ (yv i)‖ ≤ δ₀ := by
    intro i σ
    have h2 : ‖σ (yv i)‖ = normAtPlace (InfinitePlace.mk σ) (latB K h𝔞 i) := by
      rw [← hyv' i, normAtPlace_apply, InfinitePlace.apply]
    rw [h2]
    refine (normAtPlace_le_norm K _ _).trans ?_
    exact Finset.single_le_sum (f := fun i => ‖latB K h𝔞 i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  have hn := normR_pos h𝔞
  have hV₁ := volBox_one_pos K
  have hcov := Geo.covolA_pos K h𝔞
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast degree_pos K
  have hs0 : (0 : ℝ) ≤ 1 - 1 / (K.degree : ℝ) := by
    rw [sub_nonneg, div_le_one hd0]; exact hd1
  have hs1 : 1 - 1 / (K.degree : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (K.degree : ℝ) := by positivity
    linarith
  have hDk : 0 ≤ Lim.Dk K := by unfold Lim.Dk; positivity
  set ns : ℝ := (1 / normR K 𝔞) ^ (1 - 1 / (K.degree : ℝ)) with hns
  have hns0 : 0 ≤ ns := Real.rpow_nonneg (by positivity) _
  set Ct : ℝ := volBox K (fun _ => 1) / covolA K 𝔞 + C₀ * (1 + ns) with hCt
  set Cb' : ℝ := Cb * (1 + δ₀ / normR K 𝔞 + ns) with hCb'
  have hCt0 : 0 ≤ Ct := by positivity
  have hCb'0 : 0 ≤ Cb' := by positivity
  have p2 : 0 ≤ 2 * Lim.Dk K * δ₀ := mul_nonneg (mul_nonneg zero_le_two hDk) hδ₀0
  have q1 : 0 ≤ 2 * |c| * δ₀ := by positivity
  have q3 : 0 ≤ Ka * Cb' * |c| := by positivity
  refine ⟨1 + Ct + 2 * |c| * δ₀ + 2 * Lim.Dk K * δ₀ + Ka * Cb' * |c|, by linarith,
    fun Y hY hbal hx1 η => ?_⟩
  have hc1 := balanced_one_le hY hbal
  have hc0 : 0 < c := by linarith
  rw [abs_of_pos hc0]
  have hx0 : 0 < xR K Y := by linarith
  have hρ0 := rho_pos K hY
  have hxs1 : 1 ≤ xR K Y ^ (1 - 1 / (K.degree : ℝ)) := Real.one_le_rpow hx1 hs0
  have hxsx : xR K Y ^ (1 - 1 / (K.degree : ℝ)) ≤ xR K Y := by
    calc xR K Y ^ (1 - 1 / (K.degree : ℝ)) ≤ xR K Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 hs1
      _ = xR K Y := Real.rpow_one _
  rw [typeISum_top]
  set T := cosetSum K 𝔞 0 Y η with hT
  have p1 : 0 ≤ 2 * c * δ₀ := by positivity
  have p3 : 0 ≤ Ka * Cb' * c := by positivity
  set Cbig : ℝ := 1 + Ct + 2 * c * δ₀ + 2 * Lim.Dk K * δ₀ + Ka * Cb' * c with hCbig
  have hCbig0 : 0 ≤ Cbig := by linarith
  constructor
  · -- the trivial bound
    have h1 := norm_cosetSum_le h𝔞 0 hY η
    have h2 := (abs_le.1 (hcount 𝔞 h𝔞 Y hY hbal 0).2).2
    rw [volBox_eq K] at h2
    have h3 := div_rpow_le hx1 hn hs1
    have h4 : ‖T‖ ≤ Ct * xR K Y := by
      have e : Ct * xR K Y = volBox K (fun _ => 1) * xR K Y / covolA K 𝔞
          + C₀ * (xR K Y + xR K Y * ns) := by rw [hCt]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h3 hC₀.le
      have h5 : ((cosetPts K 𝔞 0 Y).ncard : ℝ)
          ≤ volBox K (fun _ => 1) * xR K Y / covolA K 𝔞
            + C₀ * (1 + (xR K Y / normR K 𝔞) ^ (1 - 1 / (K.degree : ℝ))) := by linarith
      have h6 : C₀ * 1 ≤ C₀ * xR K Y := mul_le_mul_of_nonneg_left hx1 hC₀.le
      rw [hT]
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hx0.le)
  · intro h hh hη hCh w
    have hCρ : Cbig ≤ rho K Y := by
      have := mul_le_mul_of_nonneg_left hh hCbig0
      linarith
    have h2cδ : 2 * c * δ₀ ≤ rho K Y := by linarith
    have hDkδ : 2 * Lim.Dk K * δ₀ * h ≤ rho K Y :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 * Lim.Dk K * δ₀ ≤ Cbig)
        (by linarith : (0 : ℝ) ≤ h)).trans hCh
    have hδY : ∀ σ, δ₀ < Y σ := fun σ => by
      have h1 := (hbal σ).1
      have h2 : c⁻¹ * rho K Y ≤ Y σ := h1
      have h3 : δ₀ ≤ c⁻¹ * rho K Y / 2 := by
        rw [le_div_iff₀ two_pos, inv_mul_eq_div, le_div_iff₀ hc0]
        linarith
      have h4 : 0 < c⁻¹ * rho K Y := by positivity
      linarith
    -- the estimate for each basis vector
    have hkey : ∀ i, 4 * |pairing K η (latB K h𝔞 i)| * ‖T‖
        ≤ Cb' * xR K Y ^ (1 - 1 / (K.degree : ℝ)) := by
      intro i
      have hsh := shift h𝔞 0 (yv i) hY hδ₀0 hδY (hyvn i) η
      rw [cosetSum_add_mem 𝔞 0 (hyv i), ← hT, hyv' i] at hsh
      have hb := hbdry 𝔞 h𝔞 Y hY hbal (0 + yv i) δ₀ hδ₀0 h2cδ
      have hs : |pairing K η (latB K h𝔞 i)| ≤ 1 / 2 := by
        have h1 := Lim.abs_pairing_le (K := K) (ξ := η) (z := latB K h𝔞 i)
          (B := h / rho K Y * δ₀) (fun w' => by
            have h2 := hη w'
            have h3 : normAtPlace w' (latB K h𝔞 i) ≤ δ₀ := by
              have := hyvn i w'.embedding
              rwa [norm_embedding_eq, ← normAtPlace_apply, hyv' i] at this
            exact mul_le_mul h2 h3 (normAtPlace_nonneg _ _) (by positivity))
        refine h1.trans ?_
        rw [show Lim.Dk K * (h / rho K Y * δ₀) = Lim.Dk K * δ₀ * h / rho K Y by ring,
          div_le_iff₀ hρ0]
        linarith
      have h4 := four_mul_abs_le_norm_one_sub_eC hs
      have e : T - eC (pairing K η (latB K h𝔞 i)) * T
          = (1 - eC (pairing K η (latB K h𝔞 i))) * T := by ring
      rw [e, norm_mul] at hsh
      have h5 : Cb * (1 + δ₀ * xR K Y ^ (1 - 1 / (K.degree : ℝ)) / normR K 𝔞
          + (xR K Y / normR K 𝔞) ^ (1 - 1 / (K.degree : ℝ)))
          ≤ Cb' * xR K Y ^ (1 - 1 / (K.degree : ℝ)) := by
        rw [div_rpow_le' _ hx0.le hn, ← hns, hCb']
        have e2 : Cb * (1 + δ₀ / normR K 𝔞 + ns) * xR K Y ^ (1 - 1 / (K.degree : ℝ))
            = Cb * (xR K Y ^ (1 - 1 / (K.degree : ℝ))
              + δ₀ * xR K Y ^ (1 - 1 / (K.degree : ℝ)) / normR K 𝔞
              + xR K Y ^ (1 - 1 / (K.degree : ℝ)) * ns) := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left (by linarith) hCb.le
      have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg T)
      linarith
    by_cases hT0 : ‖T‖ = 0
    · rw [hT0, zero_mul]
      positivity
    have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hT0)
    set r : ℝ := Cb' * xR K Y ^ (1 - 1 / (K.degree : ℝ)) / (4 * ‖T‖) with hr
    have hr0 : 0 ≤ r := by positivity
    have h7 := hanti η r hr0 fun i => by
      rw [hr, le_div_iff₀ (by positivity)]
      have := hkey i
      linarith
    have h8 : normAtPlace w η ≤ Ka * r := (normAtPlace_le_norm K w η).trans h7
    have h9 := arch_aux hTpos h8 hr
    have hYw : Y w.embedding ≤ c * rho K Y := (hbal w.embedding).2
    have h10 : ‖T‖ * (normAtPlace w η * Y w.embedding)
        ≤ Ka * (Cb' * xR K Y ^ (1 - 1 / (K.degree : ℝ))) / 4 * (c * rho K Y) := by
      rw [← mul_assoc]
      exact mul_le_mul h9 hYw (hY.1 _).le (by positivity)
    have h11 : Ka * (Cb' * xR K Y ^ (1 - 1 / (K.degree : ℝ))) / 4 * (c * rho K Y)
        = Ka * Cb' * c / 4 * xR K Y := by
      have := rpow_s_mul hx0 (K.degree : ℝ)
      unfold rho
      calc Ka * (Cb' * xR K Y ^ (1 - 1 / (K.degree : ℝ))) / 4
            * (c * xR K Y ^ (1 / (K.degree : ℝ)))
          = Ka * Cb' * c / 4 * (xR K Y ^ (1 - 1 / (K.degree : ℝ))
            * xR K Y ^ (1 / (K.degree : ℝ))) := by ring
        _ = Ka * Cb' * c / 4 * xR K Y := by rw [this]
    rw [h11] at h10
    refine h10.trans (mul_le_mul_of_nonneg_right ?_ hx0.le)
    linarith

end

end CaseII
end PartIV
end ArithmeticRigidity
