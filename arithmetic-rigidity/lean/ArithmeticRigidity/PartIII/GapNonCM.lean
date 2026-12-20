/-
Part IV, Section 12 (`nc:sec:kappa`): Theorem `nc:thm:kappa`, the lower bound `κ_K² ≥ 1.307`
for every field that is not CM (`PartIII.NonCMGap`), reduced to named statements.

See the ISSUES block at the end of the header for what was checked in the paper.

## Hypotheses

Literature (not in Mathlib):
* `ChevalleyAmbiguous` : (Ch), as the inequality `h_K ≥ h_F 2^{t-1} / [𝒪_F^× : 𝒪_F^× ∩ N K^×]`
                         with `t = r + e` (Chevalley 1933; Lang, *Cyclotomic Fields II*,
                         Ch. 13, Lemma 4.1; Gras, *Class Field Theory*, II.6.2.3).
* `XiMonotone`         : (Ξ), `ξ_F(1) ≤ ξ_F(2)` for the completed zeta function
                         `ξ_F(s) = s(s-1)|d_F|^{s/2}(π^{-s/2}Γ(s/2))^{r₁}((2π)^{-s}Γ(s))^{r₂}ζ_F(s)`.
* `DedekindZetaTwoLe`  : `ζ_F(2) ≤ ζ(2)^{[F:ℚ]}` (elementary, from the Euler product, which
                         Mathlib does not have for `dedekindZeta`).
* `OddRam`             : Lemma `nc:lem:oddram`, from the Hasse norm theorem / the product
                         formula for the norm residue symbol: if `e` is odd, some finite prime
                         of `F` ramifies in `K`. Needed only for the constant `1.307`.

Steps of the paper (stated, not proved here):
* `RamificationBound`  : `∏_{𝔭 ∈ Ram} t'(𝔭) ≥ (3√3/4)^r`, in the form
                         `(3√3/2)^r ≤ E √|d_K| / |d_F|` (Dedekind's discriminant theorem,
                         `N𝔡_𝔭 ≥ N𝔭`, inert Euler factors `≥ 1`; end of the proof of `nc:prop:23`).
                         It contains the convergence of the product `E` (`eulerE`).
* `PackingRegulator`   : `nc:lem:reg` (b) and Theorem `nc:thm:packing`, combined.
* `MinkowskiRegulator` : `nc:lem:reg` (b), `nc:lem:plus` and the first part of the proof of
                         `nc:thm:l1` (Minkowski), combined.

In the last two the index `ι` and the relative regulator `Reg¹` are eliminated:
with `j = [𝒪_F^× : N(𝒪_K^×)] = 2^{e+k}/ι`, Lemma `nc:lem:reg` (b) reads `2 R_K = j R_F Reg¹`,
and the two statements are `2 R_K ≥ j R_F G` for the paper's lower bounds `G` of `Reg¹`.

## Proved here (no `sorry`)

* `signatureFacts`          : `r₁(K) = 2l`, `r₂(K) = e + 2s`, `r₁(F) = e + l`, `e ≥ 1`
                              (`GapNonCMSignature.lean`, with `[K : ℚ] = 2 [F : ℚ]`).
* `unitNormIndexFinite`     : `[𝒪_F^× : N(𝒪_K^×)]` is finite (`nc:lem:reg` (a), in part).

* `residueBound`            : Lemma `nc:lem:residue` from (Ξ) and `ζ_F(2) ≤ ζ(2)^n`.
* `kappa_sq_ge`             : Proposition `nc:prop:23` (in the form (`nc:eq:23`) with the
                              residue bound inserted) from Mathlib's class number formula.
* `nonCMGap_of`             : `NonCMGap` (`κ_K² ≥ 1.307`) from all the hypotheses.
* `nonCMGapWeak_of`         : `κ_K² ≥ 1.186`, hence `1.066 ≤ κ_K`, without `OddRam`.

ISSUES.
1. The constants of the paper were checked by hand: (`nc:eq:cnf1`), (`nc:eq:23`), the residue
   bound, `B_0(1,1) = 1.23696…`, `B_0(2,1) = 1.5336…`, the closed forms and `1.30727`.
   No error was found.
2. We use `0.96` instead of `2 arsinh(1/2) = 0.9624…` and `c = 1` instead of `c = 3/2`. The
   resulting bounds are `κ_K² ≥ 1.419` for `l ≥ 1` (the paper: `1.307`; its loss is the use
   of `min_l v_l` before multiplying by `4^l`) and, for `l = 0`,
   `κ_K² ≥ ∏ t'(𝔭) · 1.186`, `≥ 1.44` unless `(e, s) = (1, 1)`. So the special values
   `B_0(1,1)`, `B_0(2,1)` of the paper are not needed: for `(1,1)` the bound is
   `1.299 · 1.186 > 1.54`.
3. `OddRam` is true for every `l` (the paper states it in the subsection `l = 0`).
-/
import ArithmeticRigidity.PartIII.GapNonCMNumerics
import ArithmeticRigidity.PartIII.GapNonCMSignature

open NumberField

namespace ArithmeticRigidity
namespace PartIII
namespace NonCM

attribute [local instance] numberField_K numberField_F

open Real

/-! ## Unit groups and norms -/

/-- The inclusion `𝒪_Fˣ → ℂˣ`. -/
noncomputable def unitsFToComplex (K : CField) : (𝓞 K.F)ˣ →* ℂˣ :=
  Units.map (((algebraMap K.F ℂ).comp (algebraMap (𝓞 K.F) K.F) : 𝓞 K.F →+* ℂ) : 𝓞 K.F →* ℂ)

/-- The relative norm `x ↦ x · conj x` on `Kˣ`, with values in `ℂˣ`. -/
noncomputable def relNorm (K : CField) : K.Kˣ →* ℂˣ :=
  Units.map ((algebraMap K.K ℂ : K.K →+* ℂ) : K.K →* ℂ) *
    (Units.map ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ)).comp
      (Units.map ((algebraMap K.K ℂ : K.K →+* ℂ) : K.K →* ℂ))

/-- `𝒪_F^× ∩ N_{K/F}(K^×)`. -/
noncomputable def normFieldUnits (K : CField) : Subgroup (𝓞 K.F)ˣ :=
  (relNorm K).range.comap (unitsFToComplex K)

/-- `N_{K/F}(𝒪_K^×)`, a subgroup of `𝒪_F^×`. -/
noncomputable def normUnitUnits (K : CField) : Subgroup (𝓞 K.F)ˣ :=
  ((relNorm K).comp (Units.map ((algebraMap (𝓞 K.K) K.K : 𝓞 K.K →+* K.K) : 𝓞 K.K →* K.K))).range.comap
    (unitsFToComplex K)

theorem normUnitUnits_le (K : CField) : normUnitUnits K ≤ normFieldUnits K := by
  intro η hη
  obtain ⟨u, hu⟩ := hη
  exact ⟨_, hu⟩

/-- The squares of the units of `F` are norms of units of `K`. -/
theorem sq_mem_normUnitUnits (K : CField) (η : (𝓞 K.F)ˣ) : η ^ 2 ∈ normUnitUnits K := by
  refine ⟨Units.map ((RingOfIntegers.mapRingHom (inclFK K : K.F →+* K.K) : 𝓞 K.F →+* 𝓞 K.K) :
    𝓞 K.F →* 𝓞 K.K) η, ?_⟩
  apply Units.ext
  have h : starRingEnd ℂ (((η : 𝓞 K.F) : K.F) : ℂ) = (((η : 𝓞 K.F) : K.F) : ℂ) := conj_F K _
  show (((η : 𝓞 K.F) : K.F) : ℂ) * starRingEnd ℂ (((η : 𝓞 K.F) : K.F) : ℂ) =
    ((unitsFToComplex K (η ^ 2) : ℂˣ) : ℂ)
  rw [h, map_pow, Units.val_pow_eq_pow_val, sq]
  rfl

/-- **Lemma `nc:lem:reg` (a)**, finiteness: `[𝒪_F^× : N(𝒪_K^×)]` is finite. -/
theorem normUnitUnits_index_ne_zero (K : CField) : (normUnitUnits K).index ≠ 0 := by
  have htors : IsMulTorsion ((𝓞 K.F)ˣ ⧸ normUnitUnits K) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H η =>
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨2, by norm_num, ?_⟩
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).2 (sq_mem_normUnitUnits K η)
  have hfg : IsMulFG ((𝓞 K.F)ˣ ⧸ normUnitUnits K) :=
    IsMulFG.of_surjective (QuotientGroup.mk' (normUnitUnits K)) (QuotientGroup.mk'_surjective _)
  have : Finite ((𝓞 K.F)ˣ ⧸ normUnitUnits K) := CommGroup.finite_of_fg_isMulTorsion _ htors
  exact Subgroup.index_ne_zero_of_finite

/-! ## The classical hypotheses -/

/-- **(Ch), Chevalley's ambiguous class number formula** for the quadratic extension `K/F`,
as the inequality that the paper uses: `h_K ≥ |Cl_K^τ| ≥ h_F 2^{t-1} / [𝒪_F^× : 𝒪_F^× ∩ N K^×]`,
where `t = r + e` is the number of places of `F` (finite and real) that ramify in `K`. -/
def ChevalleyAmbiguous : Prop :=
  ∀ K : CField, classNumber K.F * 2 ^ (numRam K + sigE K) ≤
    2 * classNumber K.K * (normFieldUnits K).index

/-- **(Ξ)**: `ξ_F(1) ≤ ξ_F(2)` for the completed zeta function of a number field `F`, where
`ξ_F(1) = √|d_F| (2π)^{-r₂} ρ_F` and `ξ_F(2) = 2 |d_F| π^{-r₁} (2π)^{-2r₂} ζ_F(2)`. -/
def XiMonotone : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    Real.sqrt |(discr F : ℝ)| * dedekindZeta_residue F / (2 * π) ^ InfinitePlace.nrComplexPlaces F ≤
      2 * |(discr F : ℝ)| * (dedekindZeta F 2).re /
        (π ^ InfinitePlace.nrRealPlaces F * (2 * π) ^ (2 * InfinitePlace.nrComplexPlaces F))

/-- `ζ_F(2) ≤ ζ(2)^{[F:ℚ]}`, with `ζ(2) = π²/6`. -/
def DedekindZetaTwoLe : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (dedekindZeta F 2).re ≤ (π ^ 2 / 6) ^ Module.finrank ℚ F

/-- **Lemma `nc:lem:oddram`** (from the Hasse norm theorem): if `e` is odd then some finite
prime of `F` ramifies in `K`. -/
def OddRam : Prop := ∀ K : CField, Odd (sigE K) → 1 ≤ numRam K

/-! ## The steps of the paper: statements -/

/-- The signature: `r₁(K) = 2l`, `r₂(K) = e + 2s`, `r₁(F) = e + l`, and `e ≥ 1`. -/
def SignatureFacts : Prop :=
  ∀ K : CField, InfinitePlace.nrRealPlaces K.K = 2 * sigL K ∧
    InfinitePlace.nrComplexPlaces K.K = sigE K + 2 * sigS K ∧
    InfinitePlace.nrRealPlaces K.F = sigE K + sigL K ∧ 1 ≤ sigE K

/-- `∏_{𝔭 ∈ Ram} t'(𝔭) ≥ (3√3/4)^r`, where `∏ t'(𝔭) ≤ 2^{-r} E √(N𝔡)` and
`√(N𝔡) = √|d_K| / |d_F|` (end of the proof of Proposition `nc:prop:23`). -/
def RamificationBound : Prop :=
  ∀ K : CField, (3 * Real.sqrt 3 / 2) ^ numRam K ≤
    eulerE K * Real.sqrt (absDiscrK K) / absDiscrF K

/-- `[𝒪_F^× : N(𝒪_K^×)]` is finite (Lemma `nc:lem:reg` (a)). -/
def UnitNormIndexFinite : Prop := ∀ K : CField, (normUnitUnits K).index ≠ 0

theorem signatureFacts : SignatureFacts := signature_facts

theorem unitNormIndexFinite : UnitNormIndexFinite := normUnitUnits_index_ne_zero

/-- **Lemma `nc:lem:reg` (b) and Theorem `nc:thm:packing`**: with `j = [𝒪_F^× : N(𝒪_K^×)]`,
`2 R_K = j R_F Reg¹` and `Reg¹ = 2^s covol(Λ) ≥ 2^s w_K (α/π)^e (c/2)^l (b²/2)^s`. -/
def PackingRegulator : Prop :=
  ∀ K : CField, ∀ α c b : ℝ, 0 < α → α ≤ π / 2 → 0 < c → 0 < b → b < π / 2 →
    (2 * Real.sin α) ^ sigE K * (2 * Real.sinh (c / 2)) ^ sigL K *
      (2 * Real.sinh b) ^ (2 * sigS K) ≤ 1 →
    (normUnitUnits K).index * Units.regulator K.F *
      (2 ^ sigS K * Units.torsionOrder K.K * (α / π) ^ sigE K * (c / 2) ^ sigL K *
        (b ^ 2 / 2) ^ sigS K) ≤ 2 * Units.regulator K.K

/-- **Lemma `nc:lem:reg` (b), Lemma `nc:lem:plus` and Minkowski** (proof of Theorem
`nc:thm:l1`): for `l ≥ 1`, `S, c > 0` with
`(2 sinh (S/(2l)))^l (2 cosh (c/2))^{2s} < 2^{-e}`,
`Reg¹ ≥ 2^s 2^{1-l} S^l c^s / l!`. -/
def MinkowskiRegulator : Prop :=
  ∀ K : CField, 1 ≤ sigL K → ∀ S c : ℝ, 0 < S → 0 < c →
    (2 * Real.sinh (S / (2 * sigL K))) ^ sigL K * (2 * Real.cosh (c / 2)) ^ (2 * sigS K) <
      1 / 2 ^ sigE K →
    (normUnitUnits K).index * Units.regulator K.F *
      (2 * (2 ^ sigS K * S ^ sigL K * c ^ sigS K) / (2 ^ sigL K * (sigL K).factorial)) ≤
        2 * Units.regulator K.K

/-! ## Lemma `nc:lem:residue` -/

/-- **Lemma `nc:lem:residue`**: `√|d_F| / ρ_F ≥ ½ (6/π)^{r₁} (72/π³)^{r₂}`. -/
theorem residueBound (hΞ : XiMonotone) (hζ : DedekindZetaTwoLe)
    (F : Type) [Field F] [NumberField F] :
    1 / 2 * (6 / π) ^ InfinitePlace.nrRealPlaces F * (72 / π ^ 3) ^ InfinitePlace.nrComplexPlaces F ≤
      Real.sqrt |(discr F : ℝ)| / dedekindZeta_residue F := by
  have hπ := Real.pi_pos
  have h1 := hΞ F
  have h2 := hζ F
  rw [← InfinitePlace.card_add_two_mul_card_eq_rank] at h2
  set r1 := InfinitePlace.nrRealPlaces F
  set r2 := InfinitePlace.nrComplexPlaces F
  have hd : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have hsd : 0 < Real.sqrt |(discr F : ℝ)| := Real.sqrt_pos.2 hd
  have hρ := dedekindZeta_residue_pos F
  set ρ := dedekindZeta_residue F
  have hdd : |(discr F : ℝ)| = Real.sqrt |(discr F : ℝ)| * Real.sqrt |(discr F : ℝ)| :=
    (Real.mul_self_sqrt hd.le).symm
  set sd := Real.sqrt |(discr F : ℝ)|
  rw [hdd] at h1
  -- ρ ≤ 2 sd ζ / (π^r1 (2π)^r2)
  have h3 : ρ ≤ 2 * sd * (π ^ 2 / 6) ^ (r1 + 2 * r2) / (π ^ r1 * (2 * π) ^ r2) := by
    have h4 : sd * ρ / (2 * π) ^ r2 ≤
        2 * (sd * sd) * (π ^ 2 / 6) ^ (r1 + 2 * r2) / (π ^ r1 * (2 * π) ^ (2 * r2)) :=
      h1.trans (by gcongr)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h4
    rw [le_div_iff₀ (by positivity)]
    have e1 : (2 * π) ^ (2 * r2) = (2 * π) ^ r2 * (2 * π) ^ r2 := by ring
    rw [e1] at h4
    have hpos : 0 < sd * (2 * π) ^ r2 := by positivity
    have h5 : (ρ * (π ^ r1 * (2 * π) ^ r2)) * (sd * (2 * π) ^ r2) ≤
        (2 * sd * (π ^ 2 / 6) ^ (r1 + 2 * r2)) * (sd * (2 * π) ^ r2) := by
      calc _ = sd * ρ * (π ^ r1 * ((2 * π) ^ r2 * (2 * π) ^ r2)) := by ring
        _ ≤ 2 * (sd * sd) * (π ^ 2 / 6) ^ (r1 + 2 * r2) * (2 * π) ^ r2 := h4
        _ = _ := by ring
    exact le_of_mul_le_mul_right h5 hpos
  rw [le_div_iff₀ hρ]
  have h6 : 1 / 2 * (6 / π) ^ r1 * (72 / π ^ 3) ^ r2 *
      (2 * sd * (π ^ 2 / 6) ^ (r1 + 2 * r2) / (π ^ r1 * (2 * π) ^ r2)) = sd := by
    have a1 : (π ^ 2 / 6 : ℝ) ^ (r1 + 2 * r2) = (π ^ 2 / 6) ^ r1 * ((π ^ 2 / 6) ^ 2) ^ r2 := by
      rw [pow_add, pow_mul]
    have a2 : (6 / π : ℝ) ^ r1 * (π ^ 2 / 6) ^ r1 = π ^ r1 := by
      rw [← mul_pow]; congr 1; field_simp
    have a3 : (72 / π ^ 3 : ℝ) ^ r2 * ((π ^ 2 / 6) ^ 2) ^ r2 = (2 * π) ^ r2 := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [a1]
    calc _ = sd * ((6 / π : ℝ) ^ r1 * (π ^ 2 / 6) ^ r1) *
          ((72 / π ^ 3 : ℝ) ^ r2 * ((π ^ 2 / 6) ^ 2) ^ r2) / (π ^ r1 * (2 * π) ^ r2) := by ring
      _ = sd := by rw [a2, a3]; field_simp
  calc 1 / 2 * (6 / π) ^ r1 * (72 / π ^ 3) ^ r2 * ρ
      ≤ 1 / 2 * (6 / π) ^ r1 * (72 / π ^ 3) ^ r2 *
        (2 * sd * (π ^ 2 / 6) ^ (r1 + 2 * r2) / (π ^ r1 * (2 * π) ^ r2)) := by gcongr
    _ = sd := h6

/-! ## Proposition `nc:prop:23` with the residue bound inserted -/

/-- The hypotheses about one field that the bound uses. -/
structure FieldData (K : CField) (G T0 : ℝ) : Prop where
  sig : InfinitePlace.nrRealPlaces K.K = 2 * sigL K ∧
    InfinitePlace.nrComplexPlaces K.K = sigE K + 2 * sigS K ∧
    InfinitePlace.nrRealPlaces K.F = sigE K + sigL K ∧ 1 ≤ sigE K
  chev : classNumber K.F * 2 ^ (numRam K + sigE K) ≤
    2 * classNumber K.K * (normFieldUnits K).index
  fin : (normUnitUnits K).index ≠ 0
  reg : (normUnitUnits K).index * Units.regulator K.F * G ≤ 2 * Units.regulator K.K
  G_nonneg : 0 ≤ G
  T0_pos : 0 < T0
  ram : T0 ≤ eulerE K * Real.sqrt (absDiscrK K) / (2 ^ numRam K * absDiscrF K)

/-- **Proposition `nc:prop:23`, (`nc:eq:23`), with Lemma `nc:lem:residue`**: if `G ≤ Reg¹`
and `T0 ≤ ∏ t'(𝔭)`, then
`κ_K² ≥ (1/π) (48/π²)^e (12/π)^l (1296/π⁴)^s · T0 · G / w_K`. -/
theorem kappa_sq_ge (hΞ : XiMonotone) (hζ : DedekindZetaTwoLe) (K : CField) {G T0 : ℝ}
    (h : FieldData K G T0) :
    1 / π * (48 / π ^ 2) ^ sigE K * (12 / π) ^ sigL K * (1296 / π ^ 4) ^ sigS K * T0 *
      (G / Units.torsionOrder K.K) ≤ kappa K ^ 2 := by
  obtain ⟨hr1K, hr2K, hr1F, -⟩ := h.sig
  have hπ := Real.pi_pos
  have hdK : 0 < absDiscrK K := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K.K))
  have hdF : 0 < absDiscrF K := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K.F))
  have hsK : 0 < Real.sqrt (absDiscrK K) := Real.sqrt_pos.2 hdK
  have hsF : 0 < Real.sqrt (absDiscrF K) := Real.sqrt_pos.2 hdF
  have hsF2 : Real.sqrt (absDiscrF K) ^ 2 = absDiscrF K := Real.sq_sqrt hdF.le
  have hsK2 : Real.sqrt (absDiscrK K) ^ 2 = absDiscrK K := Real.sq_sqrt hdK.le
  have hq : (0 : ℝ) < 2 ^ numRam K := by positivity
  have hE : 0 < eulerE K := by
    have h1 := lt_of_lt_of_le h.T0_pos h.ram
    have h2 : 0 < 2 ^ numRam K * absDiscrF K := by positivity
    have h3 := (div_pos_iff_of_pos_right h2).1 h1
    exact (pos_iff_pos_of_mul_pos h3).2 hsK
  have hρK0 : 0 < residueK K := dedekindZeta_residue_pos K.K
  have hρF0 : 0 < residueF K := dedekindZeta_residue_pos K.F
  have hΨ := residueBound hΞ hζ K.F
  rw [hr1F] at hΨ
  have hρK : residueK K = 2 ^ (2 * sigL K) * (2 * π) ^ (sigE K + 2 * sigS K) *
      Units.regulator K.K * classNumber K.K /
        (Units.torsionOrder K.K * Real.sqrt (absDiscrK K)) := by
    rw [← hr1K, ← hr2K]
    rfl
  have hρF : residueF K = 2 ^ (sigE K + sigL K) * (2 * π) ^ sigS K *
      Units.regulator K.F * classNumber K.F /
        (Units.torsionOrder K.F * Real.sqrt (absDiscrF K)) := by
    rw [← hr1F]
    rfl
  have hwF : (2 : ℝ) ≤ Units.torsionOrder K.F := by
    have h1 := Units.even_torsionOrder K.F
    have h2 := Units.torsionOrder_pos K.F
    have : 2 ≤ Units.torsionOrder K.F := by
      obtain ⟨m, hm⟩ := h1
      omega
    exact_mod_cast this
  have hκ : kappa K ^ 2 = (2 / 2 ^ numRam K) ^ 2 *
      (residueK K / residueF K * eulerE K / (π * residueF K)) *
      ((2 / π) ^ sigE K) ^ 2 * ((3 / π) ^ sigS K) ^ 2 *
      (Real.sqrt (absDiscrK K) ^ 2 / Real.sqrt (absDiscrF K) ^ 2) := by
    unfold kappa betaK LOneChi
    have hz : (2 : ℝ) ^ (1 - (numRam K : ℤ)) = 2 / 2 ^ numRam K := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
    have hnn : 0 ≤ residueK K / residueF K * eulerE K / (π * residueF K) := by positivity
    rw [hz, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hnn,
      Real.sq_sqrt (div_pos hdK hdF).le, hsK2, hsF2]
  have hidx : ((normFieldUnits K).index : ℝ) ≤ (normUnitUnits K).index := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h.fin)
      (Subgroup.index_dvd_of_le (normUnitUnits_le K))
  have hchev : (classNumber K.F : ℝ) * 2 ^ numRam K * 2 ^ sigE K ≤
      2 * classNumber K.K * (normFieldUnits K).index := by
    have := h.chev
    rw [pow_add] at this
    have h' : ((classNumber K.F * (2 ^ numRam K * 2 ^ sigE K) : ℕ) : ℝ) ≤
        ((2 * classNumber K.K * (normFieldUnits K).index : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hT : T0 ≤ eulerE K * Real.sqrt (absDiscrK K) /
      (2 ^ numRam K * Real.sqrt (absDiscrF K) ^ 2) := by
    rw [hsF2]; exact h.ram
  exact kappa_sq_lower (sigE K) (sigL K) (sigS K) hq hsK hsF (Units.regulator_pos K.K)
    (Units.regulator_pos K.F) (Nat.cast_pos.2 (classNumber_pos K.K))
    (Nat.cast_pos.2 (classNumber_pos K.F)) (Nat.cast_pos.2 (Units.torsionOrder_pos K.K))
    hwF h.G_nonneg h.T0_pos hE hρK hρF hκ hchev hidx h.reg hT hΨ

/-! ## Theorems `nc:thm:l0`, `nc:thm:l1`, `nc:thm:kappa` -/

theorem sqrt_three_bound : (1.299 : ℝ) ≤ 3 * Real.sqrt 3 / 4 := by
  have h : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- The lower bound `T0 = (3√3/4)^r` for `∏ t'(𝔭)`, from `RamificationBound`. -/
theorem ram_T0 (hram : RamificationBound) (K : CField) :
    (3 * Real.sqrt 3 / 4) ^ numRam K ≤
      eulerE K * Real.sqrt (absDiscrK K) / (2 ^ numRam K * absDiscrF K) := by
  have h := hram K
  have hdF : 0 < absDiscrF K := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K.F))
  have e1 : (3 * Real.sqrt 3 / 4 : ℝ) ^ numRam K = (3 * Real.sqrt 3 / 2) ^ numRam K / 2 ^ numRam K := by
    rw [← div_pow]; congr 1; ring
  have e2 : eulerE K * Real.sqrt (absDiscrK K) / (2 ^ numRam K * absDiscrF K) =
      eulerE K * Real.sqrt (absDiscrK K) / absDiscrF K / 2 ^ numRam K := by
    field_simp
  rw [e1, e2]
  gcongr

theorem one_le_T0 (r : ℕ) : (1 : ℝ) ≤ (3 * Real.sqrt 3 / 4) ^ r :=
  one_le_pow₀ (le_trans (by norm_num) sqrt_three_bound)

theorem T0_ge_of_pos {r : ℕ} (hr : 1 ≤ r) : (1.299 : ℝ) ≤ (3 * Real.sqrt 3 / 4) ^ r :=
  calc (1.299 : ℝ) ≤ 3 * Real.sqrt 3 / 4 := sqrt_three_bound
    _ = (3 * Real.sqrt 3 / 4) ^ 1 := (pow_one _).symm
    _ ≤ (3 * Real.sqrt 3 / 4) ^ r :=
      pow_le_pow_right₀ (le_trans (by norm_num) sqrt_three_bound) hr

/-- **Theorem `nc:thm:l0`** (closed form): for `l = 0`, `s ≥ 1`,
`κ_K² ≥ ∏ t'(𝔭) · (1/π) (12/π²)^e (298.5984/π⁴)^s`. -/
theorem kappa_sq_l0 (hCh : ChevalleyAmbiguous) (hΞ : XiMonotone) (hζ : DedekindZetaTwoLe)
    (hram : RamificationBound)
    (hpack : PackingRegulator) (K : CField) (hl : sigL K = 0) (hs : 1 ≤ sigS K) :
    (3 * Real.sqrt 3 / 4) ^ numRam K *
      (1 / π * (12 / π ^ 2) ^ sigE K * (298.5984 / π ^ 4) ^ sigS K) ≤ kappa K ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨b, hb0, hb1, hb2, hb3⟩ := exists_l0_param (sigE K) (sigS K) hs
  have hw : (0 : ℝ) < Units.torsionOrder K.K := Nat.cast_pos.2 (Units.torsionOrder_pos K.K)
  have hreg := hpack K (π / 2) 1 b (by positivity) le_rfl one_pos hb0 hb1
    (by rw [hl, pow_zero, mul_one, Real.sin_pi_div_two, mul_one]; exact hb2)
  have hdata : FieldData K (2 ^ sigS K * Units.torsionOrder K.K * (π / 2 / π) ^ sigE K *
      (1 / 2) ^ sigL K * (b ^ 2 / 2) ^ sigS K) ((3 * Real.sqrt 3 / 4) ^ numRam K) :=
    { sig := signatureFacts K
      chev := hCh K
      fin := unitNormIndexFinite K
      reg := hreg
      G_nonneg := by positivity
      T0_pos := lt_of_lt_of_le one_pos (one_le_T0 _)
      ram := ram_T0 hram K }
  refine le_of_eq_of_le ?_ (kappa_sq_ge hΞ hζ K hdata)
  rw [hl, hb3]
  have e1 : (48 / π ^ 2 : ℝ) ^ sigE K = (12 / π ^ 2) ^ sigE K * 2 ^ sigE K * 2 ^ sigE K := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have e2 : (π / 2 / π : ℝ) ^ sigE K = 1 / 2 ^ sigE K := by
    rw [show (π / 2 / π : ℝ) = 1 / 2 by field_simp, one_div, inv_pow, one_div]
  have e3 : (298.5984 / π ^ 4 : ℝ) ^ sigS K = (1296 / π ^ 4) ^ sigS K * 2 ^ sigS K *
      0.1152 ^ sigS K := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  rw [e1, e2, e3]
  have h2e : (0 : ℝ) < 2 ^ sigE K := by positivity
  generalize (12 / π ^ 2 : ℝ) ^ sigE K = X1
  generalize (1296 / π ^ 4 : ℝ) ^ sigS K = X2
  generalize (2 : ℝ) ^ sigE K = X3 at h2e ⊢
  generalize ((Units.torsionOrder K.K : ℕ) : ℝ) = w at hw ⊢
  field_simp

/-- **Theorem `nc:thm:l1`**: for `l ≥ 1`, `κ_K² ≥ 1.419` (the paper has `1.307`). -/
theorem kappa_sq_l1 (hCh : ChevalleyAmbiguous) (hΞ : XiMonotone) (hζ : DedekindZetaTwoLe)
    (hram : RamificationBound)
    (hmink : MinkowskiRegulator) (K : CField) (hl : 1 ≤ sigL K) :
    1.419 ≤ kappa K ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨hr1K, -, -, he⟩ := signatureFacts K
  obtain ⟨S, hS0, hS1, hS2⟩ := exists_l1_param (sigE K) (sigL K) (sigS K) hl
  have hwK : Units.torsionOrder K.K = 2 :=
    Units.torsionOrder_eq_two_of_nrRealPlaces_pos (by rw [hr1K]; omega)
  have hreg := hmink K hl S 1 hS0 one_pos (by simpa using hS1)
  have hdata : FieldData K (2 * (2 ^ sigS K * S ^ sigL K * 1 ^ sigS K) /
      (2 ^ sigL K * (sigL K).factorial)) ((3 * Real.sqrt 3 / 4) ^ numRam K) :=
    { sig := signatureFacts K
      chev := hCh K
      fin := unitNormIndexFinite K
      reg := hreg
      G_nonneg := by positivity
      T0_pos := lt_of_lt_of_le one_pos (one_le_T0 _)
      ram := ram_T0 hram K }
  have h1 := kappa_sq_ge hΞ hζ K hdata
  have h2 := l1_closed (sigE K) (sigL K) (sigS K) he hl
  rw [hwK, one_pow, mul_one, hS2] at h1
  refine le_trans h2 (le_trans ?_ h1)
  have hT := one_le_T0 (numRam K)
  set X : ℝ := 1 / π * (48 / π ^ 2) ^ sigE K * (12 / π) ^ sigL K * (1296 / π ^ 4) ^ sigS K
    with hX
  have hX0 : 0 ≤ X := by positivity
  have hc : (1 : ℝ) ≤ Real.cosh (1 / 2) := Real.one_le_cosh _
  set Y : ℝ := 2 ^ sigS K * ((0.96 * (sigL K : ℝ)) ^ sigL K /
    (2 ^ sigE K * (2 * Real.cosh (1 / 2)) ^ (2 * sigS K))) /
      (2 ^ sigL K * ((sigL K).factorial : ℝ)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hY' : 2 * (2 ^ sigS K * ((0.96 * (sigL K : ℝ)) ^ sigL K /
      (2 ^ sigE K * (2 * Real.cosh (1 / 2)) ^ (2 * sigS K)))) /
      (2 ^ sigL K * ((sigL K).factorial : ℝ)) / ((2 : ℕ) : ℝ) = Y := by
    rw [hY]; push_cast; ring
  rw [hY']
  calc X * Y = X * 1 * Y := by ring
    _ ≤ X * (3 * Real.sqrt 3 / 4) ^ numRam K * Y := by gcongr

/-- **Theorem `nc:thm:kappa` with the constant `1.186`**, which needs neither Lemma
`nc:lem:oddram` nor the Hasse norm theorem: `κ_K² ≥ 1.186` for every field that is not CM. -/
theorem kappa_sq_ge_weak (hCh : ChevalleyAmbiguous) (hΞ : XiMonotone) (hζ : DedekindZetaTwoLe)
    (hram : RamificationBound)
    (hpack : PackingRegulator) (hmink : MinkowskiRegulator) (K : CField) (hK : ¬ IsCM K) :
    1.186 ≤ kappa K ^ 2 := by
  rcases Nat.eq_zero_or_pos (sigL K) with hl | hl
  · have hs : 1 ≤ sigS K := by
      by_contra h
      exact hK ⟨hl, by omega⟩
    have h1 := kappa_sq_l0 hCh hΞ hζ hram hpack K hl hs
    have h2 := (l0_closed (sigE K) (sigS K) (signatureFacts K).2.2.2 hs).1
    have h3 := one_le_T0 (numRam K)
    nlinarith
  · linarith [kappa_sq_l1 hCh hΞ hζ hram hmink K hl]

/-- `1.066 ≤ κ_K` for every field that is not CM (the bound that `Gap` and the rigidity
theorems use), without Lemma `nc:lem:oddram`. -/
theorem nonCMGapWeak_of (hCh : ChevalleyAmbiguous) (hΞ : XiMonotone) (hζ : DedekindZetaTwoLe)
    (hram : RamificationBound)
    (hpack : PackingRegulator) (hmink : MinkowskiRegulator) :
    ∀ K : CField, ¬ IsCM K → 1.066 ≤ kappa K := by
  intro K hK
  have h := kappa_sq_ge_weak hCh hΞ hζ hram hpack hmink K hK
  have h0 := kappa_nonneg K
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- **Theorem `nc:thm:kappa`**, first sentence: `κ_K² ≥ 1.307` for every field that is not
CM, from the classical statements (Ch), (Ξ), `ζ_F(2) ≤ ζ(2)^n`, Lemma `nc:lem:oddram`, and
the three steps of the paper listed in the header. -/
theorem nonCMGap_of (hCh : ChevalleyAmbiguous) (hΞ : XiMonotone) (hζ : DedekindZetaTwoLe)
    (hodd : OddRam)
    (hram : RamificationBound)
    (hpack : PackingRegulator) (hmink : MinkowskiRegulator) : NonCMGap := by
  intro K hK
  rcases Nat.eq_zero_or_pos (sigL K) with hl | hl
  · have hs : 1 ≤ sigS K := by
      by_contra h
      exact hK ⟨hl, by omega⟩
    have he := (signatureFacts K).2.2.2
    have h1 := kappa_sq_l0 hCh hΞ hζ hram hpack K hl hs
    obtain ⟨h2, h3⟩ := l0_closed (sigE K) (sigS K) he hs
    have hT1 := one_le_T0 (numRam K)
    by_cases h11 : sigE K = 1 ∧ sigS K = 1
    · have hr : 1 ≤ numRam K := hodd K (by rw [h11.1]; exact odd_one)
      have hT := T0_ge_of_pos hr
      nlinarith
    · have h4 := h3 (by omega)
      nlinarith
  · linarith [kappa_sq_l1 hCh hΞ hζ hram hmink K hl]

end NonCM
end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity.PartIII.NonCM
#print axioms nonCMGap_of
#print axioms nonCMGapWeak_of
end AxiomCheck
