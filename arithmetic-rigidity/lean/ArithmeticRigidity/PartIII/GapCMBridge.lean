import Mathlib
import ArithmeticRigidity.PartIII.GapCMQuadratic
import ArithmeticRigidity.PartIII.GapNonCM

/-!
# The gap for CM fields from the same classical statements as the gap for the other fields

`GapNonCM.lean` (fields that are not CM) states the classical inputs as
`NonCM.ChevalleyAmbiguous`, `NonCM.XiMonotone`, `NonCM.DedekindZetaTwoLe`, and the step
`NonCM.RamificationBound`. This file connects them with the hypotheses of `GapCM.lean`:

* `xiResidueBound_of_xiMonotone`     : `NonCM.XiMonotone → XiResidueBound`;
* `genusBound_of_chevalley`          : `NonCM.ChevalleyAmbiguous → UnitNormIndexCM → GenusBound`,
                                       where `UnitNormIndexCM` is the unit index step
                                       `[U : U ∩ N K^×] · Q ≤ 2^g` of Remark `qr:rem:shortgap`;
* `ramificationBound_of_dedekind`    : `DedekindRamified → NonCM.RamificationBound` (the step of
                                       `GapNonCM.lean` follows from Dedekind's discriminant
                                       theorem, since `E` converges: `EulerE.lean`);
* `cmGap_of_literature`              : `CMGap` from these.
-/

open NumberField NumberField.Units NumberField.InfinitePlace

namespace ArithmeticRigidity
namespace PartIII

attribute [local instance] numberField_K numberField_F

theorem xiResidueBound_of_xiMonotone (h : NonCM.XiMonotone) : XiResidueBound := by
  intro L _ _
  have hL := h L
  have hpi := Real.pi_pos
  have hd : 0 < |(discr L : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
  set s := Real.sqrt |(discr L : ℝ)| with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  have hs2 : |(discr L : ℝ)| = s ^ 2 := (Real.sq_sqrt hd.le).symm
  rw [hs2, pow_mul', div_le_div_iff₀ (by positivity) (by positivity)] at hL
  set a : ℝ := Real.pi ^ nrRealPlaces L
  set b : ℝ := (2 * Real.pi) ^ nrComplexPlaces L
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hsb : 0 < s * b := mul_pos hs0 hb
  refine le_of_mul_le_mul_right ?_ hsb
  calc dedekindZeta_residue L * (a * b) * (s * b)
      = s * dedekindZeta_residue L * (a * b ^ 2) := by ring
    _ ≤ 2 * s ^ 2 * (dedekindZeta L 2).re * b := hL
    _ = 2 * s * (dedekindZeta L 2).re * (s * b) := by ring

theorem zetaTwoBound_of_dedekindZetaTwoLe (h : NonCM.DedekindZetaTwoLe) : ZetaTwoBound :=
  fun L _ _ => h L

/-- **The unit index step** (Remark `qr:rem:shortgap`): `[U : U ∩ N(K^×)] ≤ 2^g / Q` for a CM
field, `U = 𝒪_F^×`. (`[U : U²] = 2^g`, the squares are norms, and if `Q = 2` the norm of a unit
of `K` outside `μ_K U` is not a square in `U`, by Kronecker's theorem.) -/
def UnitNormIndexCM : Prop :=
  ∀ (K : CField) (hK : IsCM K), (NonCM.normFieldUnits K).index * hasseQ K hK ≤ 2 ^ degF K

/-- Lemma `qr:lem:52` in the sharpened form `h_K/h_F ≥ Q 2^{r-1}`, from (Ch) and the unit index
step. -/
theorem genusBound_of_chevalley (hCh : NonCM.ChevalleyAmbiguous) (hU : UnitNormIndexCM) :
    GenusBound := by
  intro K hK
  have h1 := hCh K
  have h2 := hU K hK
  rw [sigE_eq K hK] at h1
  have h3 : classNumber K.F * 2 ^ numRam K * hasseQ K hK * 2 ^ degF K ≤
      2 * classNumber K.K * 2 ^ degF K := by
    calc classNumber K.F * 2 ^ numRam K * hasseQ K hK * 2 ^ degF K
        = classNumber K.F * 2 ^ (numRam K + degF K) * hasseQ K hK := by ring
      _ ≤ 2 * classNumber K.K * (NonCM.normFieldUnits K).index * hasseQ K hK :=
          Nat.mul_le_mul_right _ h1
      _ = 2 * classNumber K.K * ((NonCM.normFieldUnits K).index * hasseQ K hK) := by ring
      _ ≤ 2 * classNumber K.K * 2 ^ degF K := Nat.mul_le_mul_left _ h2
  have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity : 0 < 2 ^ degF K)
  have h5 : ((classNumber K.F * 2 ^ numRam K * hasseQ K hK : ℕ) : ℝ) ≤
      ((2 * classNumber K.K : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at h5
  linarith

theorem sqrt_three_factor (N : ℝ) (hN : 2 ≤ N) :
    3 * Real.sqrt 3 / 2 ≤ Real.sqrt N * (1 - N⁻¹)⁻¹ := by
  have hN0 : 0 < N := by linarith
  set s := Real.sqrt N with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg N
  have hs2 : s ^ 2 = N := Real.sq_sqrt hN0.le
  set t := Real.sqrt 3 with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg 3
  have ht2 : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (1 - N⁻¹)⁻¹ = N / (N - 1) := by
    field_simp
  rw [h1, ← mul_div_assoc, le_div_iff₀ (by linarith), ← hs2]
  have key : s * s ^ 2 - 3 * t / 2 * (s ^ 2 - 1) = (s - t) ^ 2 * (s + t / 2) := by
    linear_combination (-(t / 2)) * ht2
  have : 0 ≤ (s - t) ^ 2 * (s + t / 2) := mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- The step `RamificationBound` of `GapNonCM.lean` follows from Dedekind's discriminant
theorem (the convergence of `E` is proved in `EulerE.lean`). -/
theorem ramificationBound_of_dedekind (hD : DedekindRamified) : NonCM.RamificationBound := by
  intro K
  have h := ramifiedFactorBound_gen hD eulerERamified K (3 * Real.sqrt 3 / 2) (by positivity)
    sqrt_three_factor
  calc (3 * Real.sqrt 3 / 2) ^ numRam K
      ≤ Real.sqrt (absDiscrK K) / absDiscrF K * eulerE K := h
    _ = eulerE K * Real.sqrt (absDiscrK K) / absDiscrF K := by ring

/-- **Theorem `qr:thm:C`, first sentence** (`CMGap`), from: Chevalley's formula (Ch), the
monotonicity (Ξ), `ζ_F(2) ≤ ζ(2)^g`, Dedekind's discriminant theorem, the unit index step, and
the numerical statement for the three fields `ℚ(ζ₈)`, `ℚ(ζ₅)`, `ℚ(ζ₁₂)`. -/
theorem cmGap_of_literature (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified) (hU : UnitNormIndexCM)
    (hCyc : QuarticCyclotomicResidue) : CMGap :=
  cmGap_of' (genusBound_of_chevalley hCh hU) hD (xiResidueBound_of_xiMonotone hΞ)
    (zetaTwoBound_of_dedekindZetaTwoLe hζ) hCyc

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII
#print axioms cmGap_of_literature
#print axioms ramificationBound_of_dedekind
end AxiomCheck
