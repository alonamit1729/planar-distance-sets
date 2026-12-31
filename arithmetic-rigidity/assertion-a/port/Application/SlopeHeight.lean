module

public import Application.VolumeIdentity
public import Application.RatioRigidity

/-!
# Logarithmic heights of the realized slopes in Price §28

The field involution pairs the embedding factors of a multiplier with their
reciprocals. Permuting the input radii also preserves their product. These
identities force the sum of logarithms before truncation to be zero.
-/

public section
open Real Finset
open scoped nonZeroDivisors
namespace PriceEntropy.PrimePairs

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ} (P : PrimePairs I T ι)
  [Fintype Y] {x : Y → ℂ} {z : Y → K} {A B : ℂ} {ρ : (K →ₐ[ℚ] ℂ) → ℝ}

include P in
/-- For either orientation, transport to the sample field does not identify
distinct realized slopes. The translation coordinate is immaterial. -/
theorem slope_inj (h : Placement I T x z A B) (b : Bool) :
    Set.InjOn (fun u : ℂ => fieldSlope K A b (u,0)) ↑((orientLabels x b).image Prod.fst) := by
  intro u hu v hv he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  obtain ⟨a', ha', rfl⟩ := mem_image.mp hv
  have hA : orientSource b A ≠ 0 := by
    cases b
    · exact h.scale
    · exact (map_ne_zero (starRingEnd ℂ)).mpr h.scale
  have he' : (fieldSlope K A b a:ℂ) = (fieldSlope K A b a':ℂ) := congrArg K.subtype he
  rw [P.fieldSlope_coe h b ha, P.fieldSlope_coe h b ha', mappedSlope, mappedSlope,
    div_left_inj₀ hA] at he'
  exact mul_left_cancel₀ h.scale he'

/-- The logarithms in the archimedean cost of (28.6) have sum zero before
taking their positive parts, for arbitrary positive embedding radii. -/
theorem log_sum_zero [Module.Finite ℚ K] (h : Placement I T x z A B)
    (hρ : ∀ σ, 0 < ρ σ) (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    (∑ σ : K →ₐ[ℚ] ℂ, log (‖σ (fieldSlope K A b a)‖ *
      (ρ (P.inputEmbedding b σ) / ρ σ))) = 0 := by
  let u := fieldSlope K A b a
  have hu : u * onField P.stable u = 1 := P.fieldSlope_mul_conj h b ha
  have hn : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ u‖) = 1 := by
    apply (sq_eq_sq₀ (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).mp
    rw [sq, one_pow]
    calc
      _ = (∏ σ : K →ₐ[ℚ] ℂ, ‖σ u‖) * (∏ σ, ‖(P.inputEmbedding true σ) u‖) :=
        congrArg ((∏ σ : K →ₐ[ℚ] ℂ, ‖σ u‖) * ·)
          (P.prod_inputEmbedding true (fun σ => ‖σ u‖)).symm
      _ = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (u * onField P.stable u)‖ := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun σ _ => ?_
        rw [map_mul, norm_mul]
        rfl
      _ = _ := by simp [hu]
  have hw (σ : K →ₐ[ℚ] ℂ) : ‖σ u‖ * (ρ (P.inputEmbedding b σ) / ρ σ) ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (P.slope_ne h b ha)))
      (div_ne_zero (hρ _).ne' (hρ _).ne')
  have hp : 0 < ∏ σ, ρ σ := prod_pos fun _ _ => hρ _
  change (∑ σ : K →ₐ[ℚ] ℂ, log (‖σ u‖ * (ρ (P.inputEmbedding b σ) / ρ σ))) = 0
  rw [← log_prod (fun σ _ => hw σ), prod_mul_distrib, prod_div_distrib,
    P.prod_inputEmbedding b ρ, div_self hp.ne', hn, mul_one, log_one]

end PriceEntropy.PrimePairs
