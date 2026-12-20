/-
# EQLatDens: the lower bound for the Haar measure of the local norms, and `LocalNorms`

Results (no hypotheses beyond `𝔞 ≠ 0`):

* `count_ge`: at every level `p^j`, `j ≥ 1`, the number of norm classes is at least
  `densityM K p · #(𝒪_F/p^j)` (from `NKLevel.normKneserLevel`, Theorem `cm:thm:NK` at a level,
  for the full set).
* `normDensityGe : 𝔞 ≠ 0 → NormDensityGe K 𝔞` (the range of `normHatP` is closed, hence the
  intersection of its level-`p^j` thickenings, each of measure `≥ densityM K p`).
* `localNorms : 𝔞 ≠ 0 → LocalNorms K 𝔞` (Lemma `nc:lem:localnorms`, measures; the upper bound is
  `Adl.normDensityLe_of_count` with `NCC.normClassCount`).
* `cellMeasureEq_of_normIffEta : (𝔞 ≠ 0 → NormIffEta K 𝔞) → CellMeasureEq K 𝔞`.

Remaining hypothesis of `CellMeasureEq`: `NormIffEta K 𝔞` (P), see `EQLatMeasure.lean`.
-/
import ArithmeticRigidity.PartIV.EQLatQ
import ArithmeticRigidity.PartIV.WildMain

open MeasureTheory Filter Topology Set NumberField
open scoped ENNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace EQL

open PartIII PartII.NormKneser PartII.Fibres Adl

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **The number of norm classes at the level `p^j` is at least `∏_{v ∣ p} d_v · #(𝒪_F/p^j)`**
(the lower half of Lemma `cm:lem:local`(a)), from Theorem `cm:thm:NK` at the level `p^j` for the
set `X = 𝒪_K/p^j`. -/
theorem count_ge (p : Nat.Primes) {j : ℕ} (hj : 1 ≤ j) :
    ENNReal.ofReal (densityM K (p : ℕ)) ≤
      ((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ≥0∞) *
        (Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T : ℝ≥0∞)⁻¹ := by
  have hOne : (LF K (p : ℕ) p.2.ne_zero j).OneSet :=
    NKLevel.normKneserLevel K ((p : ℕ) ^ j) (pow_ne_zero j p.2.ne_zero)
  generalize hF : LF K (p : ℕ) p.2.ne_zero j = F at hOne ⊢
  have h1 := hOne Finset.univ Finset.univ_nonempty
  have : Nonempty F.T := ⟨F.N 0⟩
  have : Nonempty F.Λ := ⟨0⟩
  have hT : (0 : ℝ) < Fintype.card F.T := by exact_mod_cast Fintype.card_pos
  have hΛ : (0 : ℝ) < Fintype.card F.Λ := by exact_mod_cast Fintype.card_pos
  have hhaar : F.haar Finset.univ = 1 := by
    unfold NormFactor.haar; rw [Finset.card_univ, div_self hΛ.ne']
  have hd : 0 < densityM K (p : ℕ) := EQS.densityM_pos K _
  have hw : ∀ c, F.w c = (densityM K (p : ℕ))⁻¹ * (Fintype.card F.T : ℝ)⁻¹ := by
    intro c
    subst hF
    show 1 / (|densityM K ((p : ℕ) ^ j)| * (Nat.card (LF K (p : ℕ) p.2.ne_zero j).T : ℝ)) = _
    rw [Adl.densityM_pow K _ hj, abs_of_pos hd, Nat.card_eq_fintype_card, one_div, mul_inv]
  have hnu : F.nu (F.normDiff Finset.univ Finset.univ) =
      ((F.normDiff Finset.univ Finset.univ).card : ℝ) *
        ((densityM K (p : ℕ))⁻¹ * (Fintype.card F.T : ℝ)⁻¹) := by
    unfold NormFactor.nu
    rw [Finset.sum_congr rfl (fun c _ => hw c), Finset.sum_const, nsmul_eq_mul]
  have hcard : ((F.normDiff Finset.univ Finset.univ).card : ℝ) ≤ ((Set.range F.N).ncard : ℝ) := by
    have hsub : ((F.normDiff Finset.univ Finset.univ : Finset F.T) : Set F.T) ⊆ Set.range F.N := by
      intro s hs
      rw [Finset.mem_coe] at hs
      unfold NormFactor.normDiff at hs
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨_, rfl⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hreal : densityM K (p : ℕ) ≤ ((Set.range F.N).ncard : ℝ) / Fintype.card F.T := by
    rw [hhaar, hnu] at h1
    rw [le_div_iff₀ hT]
    have h2 : 1 ≤ ((Set.range F.N).ncard : ℝ) *
        ((densityM K (p : ℕ))⁻¹ * (Fintype.card F.T : ℝ)⁻¹) :=
      h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    have h3 : ((Set.range F.N).ncard : ℝ) * ((densityM K (p : ℕ))⁻¹ * (Fintype.card F.T : ℝ)⁻¹) =
        ((Set.range F.N).ncard : ℝ) / (densityM K (p : ℕ) * Fintype.card F.T) := by
      field_simp
    rw [h3, le_div_iff₀ (by positivity)] at h2
    linarith
  calc ENNReal.ofReal (densityM K (p : ℕ))
      ≤ ENNReal.ofReal (((Set.range F.N).ncard : ℝ) / Fintype.card F.T) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          div_eq_mul_inv]

variable {K 𝔞}

/-- **Lemma `nc:lem:localnorms` (measures), lower half** (`NormDensityGe`):
`Haar(N(𝔞_p)) ≥ ∏_{v ∣ p} d_v`. -/
theorem normDensityGe (h𝔞 : 𝔞 ≠ 0) : NormDensityGe K 𝔞 := by
  intro p
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hRc : IsClosed (Set.range (normHatP K 𝔞 p)) := FibAd.isClosed_range_normHatP K 𝔞 p
  let W : ℕ → Set (NHatP K 𝔞 p) := fun j =>
    {y | ∃ z ∈ lvl (p : ℕ) ((p : ℕ) ^ j), y + z ∈ Set.range (normHatP K 𝔞 p)}
  have hWopen : ∀ j, IsOpen (W j) := by
    intro j
    have : W j = ⋃ r ∈ Set.range (normHatP K 𝔞 p),
        (fun y : NHatP K 𝔞 p => r - y) ⁻¹' lvl (p : ℕ) ((p : ℕ) ^ j) := by
      ext y
      simp only [W, Set.mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop]
      constructor
      · rintro ⟨z, hz, hy⟩
        exact ⟨y + z, hy, by simpa using hz⟩
      · rintro ⟨r, hr, hz⟩
        exact ⟨r - y, hz, by simpa using hr⟩
    rw [this]
    exact isOpen_biUnion fun r _ =>
      (isOpen_lvl (pow_ne_zero j p.2.ne_zero)).preimage (by fun_prop)
  have hanti : Antitone W := antitone_nat_of_succ_le fun j y ⟨z, hz, hy⟩ =>
    ⟨z, lvl_pow_succ_subset _ j hz, hy⟩
  have hinter : ⋂ j, W j ⊆ Set.range (normHatP K 𝔞 p) := by
    intro y hy
    rw [mem_iInter] at hy
    choose z hz hzR using hy
    have t : Tendsto (fun j => y + z j) atTop (𝓝 y) :=
      tendsto_of_sub_mem_lvl (dvd_refl _) _ _ fun j => by simpa using hz j
    exact hRc.mem_of_tendsto t (Eventually.of_forall hzR)
  have hlim := tendsto_measure_iInter_atTop (μ := haarNP K 𝔞 p) (s := W)
    (fun j => (hWopen j).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hge : ∀ j, 1 ≤ j → ENNReal.ofReal (densityM K (p : ℕ)) ≤ haarNP K 𝔞 p (W j) := by
    intro j hj
    obtain ⟨φ⟩ := Adl.nonempty_levelMaps (K := K) (𝔞 := 𝔞) h𝔞 p.2.ne_zero j
    have hsub : φ.r ⁻¹' Set.range (LF K (p : ℕ) p.2.ne_zero j).N ⊆
        (fun δ : NHat K 𝔞 => δ p) ⁻¹' W j := by
      rintro δ ⟨c, hc⟩
      obtain ⟨x, rfl⟩ := φ.q_surj c
      have h1 : φ.r δ = φ.r (normFin K 𝔞 x) := by rw [φ.r_norm]; exact hc.symm
      have h2 := (φ.r_eq _ _).1 h1 p ((Adl.mem_primesDvd_prime p p).2 rfl)
      refine ⟨normFin K 𝔞 x p - δ p, ?_, ?_⟩
      · have := neg_mem_lvl h2
        simpa using this
      · show δ p + (normFin K 𝔞 x p - δ p) ∈ Set.range (normHatP K 𝔞 p)
        rw [add_sub_cancel]
        exact ⟨x p, rfl⟩
    have hmeas : muN K 𝔞 (φ.r ⁻¹' Set.range (LF K (p : ℕ) p.2.ne_zero j).N) =
        ((Set.range (LF K (p : ℕ) p.2.ne_zero j).N).ncard : ℝ≥0∞) *
          (Fintype.card (LF K (p : ℕ) p.2.ne_zero j).T : ℝ≥0∞)⁻¹ := by
      obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (LF K (p : ℕ) p.2.ne_zero j).T,
          (Fs : Set (LF K (p : ℕ) p.2.ne_zero j).T) = Set.range (LF K (p : ℕ) p.2.ne_zero j).N :=
        ⟨(Set.toFinite _).toFinset, Set.Finite.coe_toFinset _⟩
      rw [← hFs, Set.ncard_coe_finset, ← sum_measure_preimage_singleton _ fun c _ =>
        (isOpen_fibre p.2.ne_zero φ.r φ.r_eq φ.r_surj c).measurableSet]
      simp only [φ.muN_fibre', Finset.sum_const, nsmul_eq_mul]
    calc ENNReal.ofReal (densityM K (p : ℕ)) ≤ _ := count_ge K p hj
      _ = muN K 𝔞 (φ.r ⁻¹' Set.range (LF K (p : ℕ) p.2.ne_zero j).N) := hmeas.symm
      _ ≤ muN K 𝔞 ((fun δ : NHat K 𝔞 => δ p) ⁻¹' W j) := measure_mono hsub
      _ = haarNP K 𝔞 p (W j) := Adl.muN_eval p (hWopen j).measurableSet
  have h3 : ENNReal.ofReal (densityM K (p : ℕ)) ≤ haarNP K 𝔞 p (⋂ j, W j) :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hge⟩)
  exact h3.trans (measure_mono hinter)

/-- **Lemma `nc:lem:localnorms`** (measures), for `𝔞 ≠ 0`. -/
theorem localNorms (h𝔞 : 𝔞 ≠ 0) : LocalNorms K 𝔞 := fun p =>
  le_antisymm (Adl.normDensityLe_of_count h𝔞 (NCC.normClassCount K) p) (normDensityGe h𝔞 p)

/-- **Lemma `nc:lem:cellmeasure`** from the description of the local norms on `𝔫₀` alone. -/
theorem cellMeasureEq_of_normIffEta (hEta : 𝔞 ≠ 0 → NormIffEta K 𝔞) : EQO.CellMeasureEq K 𝔞 :=
  cellMeasureEq_of_local (fun h => normDensityGe h) hEta

end

end EQL
end PartIV
end ArithmeticRigidity
