module

public import Erdos89.Boxes

@[expose] public section

/-!
# Balancing and clearing a box

Minkowski's theorem on the inverse lattice supplies *one* scalar that
simultaneously balances every embedding. At a fixed parameter we can
clear all the remaining denominators with one factorial.
-/

noncomputable section
open Finset NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ComplexConjugate NNReal ENNReal

namespace Erdos89

theorem StableField.degree_pos (F : StableField) : 0 < F.degree := Module.finrank_pos

/-- A continuous size parameter for the degree-d box. -/
def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)

theorem scale_pow {d : ℕ} (hd : 0 < d) (n : ℕ) : scale d n ^ d = (n : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne'

theorem scale_pos (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < scale d n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem scale_one_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale d n := by
  exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

/-- The constant occurring in Minkowski's theorem for the unit ideal. -/
def geomFactor (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowskiBound K 1).toReal

theorem geomFactor_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ geomFactor K :=
  ENNReal.toReal_nonneg

section
variable {K : Type} [Field K] [NumberField K]

theorem bound_toReal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (minkowskiBound K I).toReal =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * geomFactor K := by
  have h : 0 ≤ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg _
  unfold geomFactor minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one, map_one,
    Rat.cast_one, ENNReal.ofReal_one,one_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h, ENNReal.toReal_mul, mul_assoc]

theorem radius_product (R : (K →+* ℂ) → ℝ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) :
    ∏ w : InfinitePlace K, R w.embedding ^ w.mult = ∏ σ, R σ := by
  have he (σ : K →+* ℂ) : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with h|h
    · rw [h]
    · exact paired _ _ fun z => congrArg (fun f => f z) h.symm
  have hm : ∀ σ ∈ (univ : Finset (K →+* ℂ)), InfinitePlace.mk σ ∈ univ :=
    fun _ _ => mem_univ _
  simpa only [prod_const,InfinitePlace.card_filter_mk_eq,he] using
    prod_fiberwise_of_maps_to' hm (fun w => R w.embedding)

theorem body_lower (f : InfinitePlace K → ℝ≥0) :
    (∏ w, (f w : ℝ) ^ w.mult) ≤
      (MeasureTheory.volume (convexBodyLT K f)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp only [NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (NNReal.coe_le_coe.mpr
    (one_le_convexBodyLTFactor K))

theorem exists_small_multiplier (I : FractionalIdeal (𝓞 K)⁰ K) (hi : I ≠ 0)
    (R : (K →+* ℂ) → ℝ) (pos : ∀ σ, 0 < R σ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ)
    {B : ℝ} (hb : 0 < B)
    (vol : geomFactor K * (∏ σ, R σ) <
      B ^ Module.finrank ℚ K * (FractionalIdeal.absNorm I : ℝ)) :
    ∃ a ∈ I⁻¹, a ≠ 0 ∧ ∀ σ : K →+* ℂ, ‖σ a‖ * R σ < B := by
  let J := Units.mk0 I⁻¹ (inv_ne_zero hi)
  let f : InfinitePlace K → ℝ≥0 :=
    fun w => ⟨B / R w.embedding, (div_pos hb (pos _)).le⟩
  have eq : (∏ w, (f w : ℝ) ^ w.mult) =
      B ^ Module.finrank ℚ K / (∏ σ, R σ) := by
    change (∏ w : InfinitePlace K, (B / R w.embedding) ^ w.mult) = _
    simp_rw [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, radius_product R paired]
  have hn : 0 < (FractionalIdeal.absNorm I : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp hi))
  have lt : (minkowskiBound K J).toReal < (∏ w, (f w : ℝ) ^ w.mult) := by
    rw [eq, bound_toReal, show (↑J : FractionalIdeal (𝓞 K)⁰ K) = I⁻¹ from rfl, map_inv₀,
      Rat.cast_inv, inv_mul_eq_div]
    exact (div_lt_div_iff₀ hn (prod_pos fun σ _ => pos σ)).mpr vol
  have htop : MeasureTheory.volume (convexBodyLT K f) ≠ ⊤ := by
    rw [convexBodyLT_volume]
    finiteness
  have hm := (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K J).ne htop).mp
    (lt.trans_le (body_lower f))
  obtain ⟨a,ha,h0,h⟩ := exists_ne_zero_mem_ideal_lt K J hm
  refine ⟨a,ha,h0,fun σ => ?_⟩
  have hR : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with e|e
    · rw [e]
    · exact paired _ _ fun z => congrArg (fun g => g z) e.symm
  have ha' := h (InfinitePlace.mk σ)
  change ‖σ a‖ < B / R (InfinitePlace.mk σ).embedding at ha'
  rw [hR] at ha'
  exact (lt_div_iff₀ (pos _)).mp ha'

end
end Erdos89
