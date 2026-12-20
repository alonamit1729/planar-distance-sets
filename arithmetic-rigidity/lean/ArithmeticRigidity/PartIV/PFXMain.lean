/-
# Part IV, Proposition `nc:prop:F`, Steps 2-5: `nc:eq:xiavg` (`PFW.XiAvg`)

Paper: `hexagon/part4.tex`, lines 2585-2720.

## Results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`xiAvg_of : HeckeThick K 𝔞 → KapSep K 𝔞 → XiAvg K 𝔞`**
* **`xiAvgStep_of_kapSep : KapSep K 𝔞 → XiAvgStep K 𝔞`**, `xiAvgStep_of_kapDense`
* `withinPattern_of_kapSep : HeckeThick K 𝔞 → KapSep K 𝔞 → Unfold K 𝔞 → Approx K 𝔞 →
  PF.WithinPattern K 𝔞`

`XiAvg` and `HeckeThick` are those of `PFWGroup.lean`, unchanged.

## Hypotheses

* (L) `PFW.HeckeThick` (Hecke, `nc:eq:Ppsi`), as before.
* (P) `PFX.KapSep` (`PFXKappa.lean`): a continuous character of `Γ⁺` trivial on `κ(K^{1,(M)})`
  is trivial; it follows from `PFX.KapDense` (Step 1, first claim, lines 2572-2582). It is
  needed: see ISSUES 1 of `PFXKappa.lean`.

## The proof (Step 5)

For `M`, a finite set `Ξ` of characters of `Γ_nc` and `η`: `k₁` with
`|𝒢^{(M)}| (√3/2)^{k₁} ≤ min(η/2, 1/2)`; the thick sets are `𝒫_χ` (`χ ≠ 1` a character of
`𝒢^{(M)}`) and `𝒫_{χ ξ̃}` (every `χ`, `1 ≠ ξ ∈ Ξ`), `ξ̃ = PFX.psiExt`. For typical `ν` and
`d₀ ∈ Φ_ν` with pattern `π`: `| |𝒢| |Φ^π_ν/U¹| - |Box'| | ≤ ρ |Box'|` (`PFC.pattern_count`,
`ρ = |𝒢|(√3/2)^{k₁}`), the sum of `ξ(κ(d/d₀))` over the orbits is
`∑_{k ∈ Box', class 1} ∏ ξ̃(τ𝔓/𝔓)^{k_𝔓}` (`xi_sum_eq`), and `|𝒢|` times its absolute value is
`≤ ρ |Box'|` (`boxSum_bound`, `exists_many_hecke`). So the average is `≤ ρ/(1-ρ) ≤ 2ρ ≤ η`.

## ISSUES (critical reading of Steps 2-5, lines 2585-2720)

1. See `PFXKappa.lean`, ISSUES 1: line 2697 uses the density of `κ` (Step 1); `XiAvgStep` needs
   it as a hypothesis.
2. Lines 2713-2720: no error. The constant `η/(1-η)` is what the proof gives (all `|𝒢^{(M)}|`
   characters `χ`, the trivial one included, contribute `(√3/2)^{k₁}|Box'|/|𝒢|` to the twisted
   sum, which is why `Ψ` must contain `ξ̃` itself, `χ = 1`; it does, line 2695).
3. Line 2714: "`ξ(κ(s'))` depends only on the orbit `dU¹`": yes, because `ξ` is trivial on
   `κ(U¹)` and `κ` is multiplicative (`xi_congr`). The formula
   `ξ(κ(s')) = ξ̃(𝔍'(i'(d))) ξ̃(𝔍'(i'(d_π)))⁻¹` is used here with the box written relative to
   `d_π` (as in `PFC.nOrb_eq_card`), so the second factor does not appear.
4. The class `g_π` of Step 2 is `1` in this normalisation, so `χ̄(g_π)` does not appear either;
   the second claim of Step 1 (weak approximation for the patterns) is not used in Steps 2-5.
-/
import ArithmeticRigidity.PartIV.PFXFibre

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFX

open PartIII PF PFW PFC
open IsDedekindDomain HeightOneSpectrum FractionalIdeal

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FI K)

/-- **`nc:eq:xiavg`** (Step 5) from Hecke's theorem in the form `nc:eq:Ppsi` and `KapSep`
(Step 1: no nontrivial continuous character of `Γ⁺` is trivial on `κ(K^{1,(M)})`). -/
theorem xiAvg_of (hH : HeckeThick K 𝔞) (hD : KapSep K 𝔞) : XiAvg K 𝔞 := by
  intro M hM Ξ η hη
  set c : ℝ := (Nat.card (GM K M) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Nat.card_pos
  set η' : ℝ := min (η / 2) (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by norm_num)
  have hr1 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (div_pos hη'0 hc0) hr1
  have hk₁' : c * (Real.sqrt 3 / 2) ^ k₁ ≤ η' := by
    have := (lt_div_iff₀ hc0).1 hk₁
    linarith
  set PsA : Finset (Set (PrimeF K)) :=
    ((Finset.univ : Finset (GM K M →* ℂˣ)).erase 1).image fun χ => heckeSet K M (chiExt M χ)
    with hPsA
  set PsB : Finset (Set (PrimeF K)) :=
    ((Finset.univ : Finset (GM K M →* ℂˣ)) ×ˢ (Ξ.filter fun ξ => ξ ≠ ncOne K 𝔞 M hM)).image
      fun x => heckeSet K M (chiExt M x.1 * psiExt hM x.2) with hPsB
  refine ⟨PsA ∪ PsB, k₁, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_union.1 hP with hP | hP
    · obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hP
      exact thick_chi hH hM (Finset.ne_of_mem_erase hχ)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      exact thick_chi_psi hH hD hM x.1 (Finset.mem_filter.1 (Finset.mem_product.1 hx).2).2
  intro ν hν htyp d₀ hd₀ ξ hξ hξ1
  obtain ⟨y, hy, hy0, hyν⟩ := id hν
  have hν0 : (ν : K.F) ≠ 0 := by
    rw [← hyν]
    exact fun h => hy0 ((relNorm_eq_zero K).1 h)
  have h𝔞 : 𝔞 ≠ 0 := fun h => hy0 (by rwa [h, FractionalIdeal.mem_zero_iff] at hy)
  obtain ⟨I, hI1, hI2, hI3, hI4⟩ := exists_index 𝔞 M hν0
  have hd0 : (d₀ : K.K) ≠ 0 := fun h => hν0 (by rw [← hd₀.2, h, relNorm_zero])
  have ha := aExp_nonneg 𝔞 hd₀.1 hd0
  have hadd := aExp_add 𝔞 hν0 hd₀
  have hout : ∀ 𝔓 : PrimeK K, tauPrime K 𝔓 ≠ 𝔓 → ¬ aboveM K M 𝔓 → 𝔓 ∉ I → tauPrime K 𝔓 ∉ I →
      aExp 𝔞 (d₀ : K.K) 𝔓 + aExp 𝔞 (d₀ : K.K) (tauPrime K 𝔓) = 0 := by
    intro 𝔓 h1 h2 h3 h4
    rw [hadd]
    by_contra hcon
    rcases hI4 𝔓 h1 h2 hcon with h | h
    · exact h3 h
    · exact h4 h
  set B : ℝ := ∏ i : I, ((eExp 𝔞 (ν : K.F) i.1 : ℝ) + 1) with hB
  have hprod : B = ∏ i : I, (((aExp 𝔞 (d₀ : K.K) i.1 : ℤ) : ℝ)
      - ((-aExp 𝔞 (d₀ : K.K) (tauPrime K i.1) : ℤ) : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hadd i.1]
    push_cast
    ring
  have hB0 : 0 < B := by
    refine Finset.prod_pos fun i _ => ?_
    have h1 := hadd i.1
    have h2 := ha i.1
    have h3 := ha (tauPrime K i.1)
    have : (0 : ℝ) ≤ (eExp 𝔞 (ν : K.F) i.1 : ℝ) := by
      have : 0 ≤ eExp 𝔞 (ν : K.F) i.1 := by omega
      exact_mod_cast this
    linarith
  set N : ℝ := (nOrb K 𝔞 M (ν : K.F) (pat K M (d₀ : K.K)) : ℝ) with hN
  -- the number of orbits (`nc:eq:patterns`)
  have hlow : |c * N - B| ≤ c * (Real.sqrt 3 / 2) ^ k₁ * B := by
    refine pattern_count 𝔞 h𝔞 hν0 hν hI1 hI2 hI3 hI4 (fun χ hχ hfew => ?_) hd₀
    refine htyp (heckeSet K M (chiExt M χ)) (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨χ, Finset.mem_erase.2 ⟨hχ, Finset.mem_univ _⟩, rfl⟩)) ⟨hfew.1, fun ⟨T, hT, hT'⟩ => ?_⟩
    exact hfew.2 ⟨T, hT, fun 𝔭 h𝔭 => ⟨heckeSet_chi_subset χ (hT' 𝔭 h𝔭).1, (hT' 𝔭 h𝔭).2⟩⟩
  -- the twisted sum
  rw [xi_sum_eq hM ξ hν0 hd₀ I hI1 hI2 hout]
  set S : ℂ := ∑ k ∈ boxSol (fun i : I => gOf K M i.1)
      (fun i : I => -aExp 𝔞 (d₀ : K.K) (tauPrime K i.1)) (fun i : I => aExp 𝔞 (d₀ : K.K) i.1),
      ∏ i : I, ((psiExt hM ξ (tp K i.1) : Circle) : ℂ) ^ k i with hS
  have hup : c * ‖S‖ ≤ c * (Real.sqrt 3 / 2) ^ k₁ * B := by
    rw [hprod]
    refine boxSum_bound (fun i : I => gOf K M i.1)
      (fun i : I => ((psiExt hM ξ (tp K i.1) : Circle) : ℂ)) (fun i => Circle.norm_coe _)
      (fun i => ?_) k₁ fun χ => ?_
    · have := ha i.1
      have := ha (tauPrime K i.1)
      omega
    · have hmem : heckeSet K M (chiExt M χ * psiExt hM ξ) ∈ PsA ∪ PsB :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(χ, ξ), Finset.mem_product.2
          ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨hξ, hξ1⟩⟩, rfl⟩)
      obtain ⟨T, hTc, hT⟩ := exists_many_hecke 𝔞 h𝔞 hν0 hν hI4 _ (htyp _ hmem)
      refine ⟨T, hTc, fun i hi => ⟨?_, ?_⟩⟩
      · have h1 := hI3 i.1 i.2
        rw [← hadd i.1] at h1
        have := ha i.1
        have := ha (tauPrime K i.1)
        omega
      · have h1 := hT i hi
        rw [MonoidHom.mul_apply, Circle.coe_mul,
          show tp K i.1 = ((tpM K M i.1 (hI1 i.1 i.2) : JM K M) : (FI K)ˣ) from rfl,
          chiExt_spec] at h1
        show (((χ (gOf K M i.1) : ℂˣ) : ℂ) * _).re ≤ 1 / 2
        unfold gOf
        rw [dif_pos (hI1 i.1 i.2)]
        exact h1
  -- conclusion
  have hρ : c * (Real.sqrt 3 / 2) ^ k₁ * B ≤ η' * B := mul_le_mul_of_nonneg_right hk₁' hB0.le
  have h1 := (abs_le.1 (hlow.trans hρ)).1
  have h2 : η' ≤ η / 2 := min_le_left _ _
  have h3 : η' ≤ 1 / 2 := min_le_right _ _
  have hS0 := norm_nonneg S
  have h5 : B ≤ 2 * (c * N) := by nlinarith
  have h6 : η' * B ≤ η / 2 * B := mul_le_mul_of_nonneg_right h2 hB0.le
  have h7 : η / 2 * B ≤ η / 2 * (2 * (c * N)) := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h4 : c * ‖S‖ ≤ c * (η * N) := by linarith
  exact le_of_mul_le_mul_left h4 hc0

/-- **(P) `PFW.XiAvgStep`** (Steps 2-5 from Hecke's theorem), from `KapSep`. -/
theorem xiAvgStep_of_kapSep (hS : KapSep K 𝔞) : XiAvgStep K 𝔞 := fun hH => xiAvg_of K 𝔞 hH hS

/-- `PFW.XiAvgStep` from the density of `κ(K^{1,(M)})` in `Γ⁺` (Step 1, first claim). -/
theorem xiAvgStep_of_kapDense (hD : KapDense K 𝔞) : XiAvgStep K 𝔞 :=
  xiAvgStep_of_kapSep K 𝔞 (kapSep_of_kapDense hD)

/-- `PF.WithinPattern` (Steps 1-6, first half) with `XiAvgStep` replaced by `KapSep`. -/
theorem withinPattern_of_kapSep (hH : HeckeThick K 𝔞) (hS : KapSep K 𝔞) (hU : Unfold K 𝔞)
    (hA : Approx K 𝔞) : WithinPattern K 𝔞 :=
  withinPattern_of K 𝔞 hH (xiAvgStep_of_kapSep K 𝔞 hS) hU hA

end
end PFX
end PartIV
end ArithmeticRigidity
