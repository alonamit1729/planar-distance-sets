-- Apache-2.0. PriceC48 for Alon Amit. Adapted from Claude's PriceKBridge.Common
-- to Goel's actual definitions. See CREDITS.md.
import Erdos89.BoxImprovement
import PlanarDistinctDistances.Defs.Assertions

set_option autoImplicit false
open NumberField Filter Real
open Erdos89 PlanarDistinctDistances
open Erdos89.Rotation.Signal.Wide.Terminal.Rebox (exponent)
namespace PriceCBridge

theorem count_eq (P : Finset ℂ) :
    PlanarDistinctDistances.D P = distinctDistances P := by
  unfold PlanarDistinctDistances.D distinctDistances
  congr 1
  unfold PlanarDistinctDistances.distSet Erdos89.distanceSet
  have eq : (P ×ˢ P).filter (fun xy => xy.1 ≠ xy.2) = P.offDiag := by
    ext x
    simp [Finset.mem_offDiag, and_assoc]
  rw [eq]

theorem ratio_of_bound {C : ℝ} {P : Finset ℂ} (hp : 2 ≤ P.card)
    (hd : DistBound C P) : ratio P ≤ C := by
  have hn : (2 : ℝ) ≤ P.card := by exact_mod_cast hp
  have hl : 0 < log (2 * (P.card : ℝ)) := log_pos (by linarith)
  unfold DistBound at hd
  rw [count_eq, le_div_iff₀ (sqrt_pos.2 hl)] at hd
  rw [ratio, div_le_iff₀ (by linarith : (0:ℝ) < P.card)]
  exact hd

theorem input_box {P : Finset ℂ} {T B : ℝ} {K : IntermediateField ℚ ℂ}
    {a b : ℂ} (box : PriceBoxIn P T K a b) (deg : (Module.finrank ℚ K : ℝ) ≤ B) :
    InBox P T B := by
  obtain ⟨hfin, ha, hc, hdisc, I, hi, R, hR, hpair, hvol, pts⟩ := box
  let F : StableField :=
    { K := K.toSubfield
      nf := @NumberField.mk K _ inferInstance hfin
      stable := hc }
  refine ⟨F, deg, ⟨?_⟩⟩
  exact
    { u := a
      v := b
      hu := ha
      image := fun z hz => (pts z hz).fst
      lattice := I
      nonzero := hi
      R := R
      pos := hR
      paired := fun σ τ he => by
        have e : τ = (starRingEnd ℂ).comp σ := RingHom.ext fun z => he z
        subst τ
        exact (hpair σ).symm
      discr := hdisc
      volume := hvol
      bounded := fun z hz => (pts z hz).snd.1
      clears := fun z hz => (pts z hz).snd.2 }

theorem output_box {Q : Finset ℂ} {U B : ℝ} (h : InBox Q U B) :
    ∃ (K : IntermediateField ℚ ℂ) (a b : ℂ), PriceBoxIn Q U K a b ∧
      (Module.finrank ℚ K : ℝ) ≤ B := by
  obtain ⟨F, hd, ⟨b⟩⟩ := h
  let K : IntermediateField ℚ ℂ := F.K.toIntermediateField (fun q => by simp)
  have hf : FiniteDimensional ℚ K := F.nf.to_finiteDimensional
  exact ⟨K, b.u, b.v, ⟨hf, b.hu, F.stable, b.discr, b.lattice, b.nonzero,
    b.R, b.pos, fun σ => (b.paired σ _ fun z => rfl).symm, b.volume,
    fun z hz => ⟨b.image z hz, b.bounded z hz, b.clears z hz⟩⟩, hd⟩

theorem of_fixed (C : ℝ)
    (fixed : ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P exponent t → ratio P ≤ C →
      ∃ Q ⊆ P, (P.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox Q (exp (t/2)) ((t/2)^3)) :
    PlanarDistinctDistances.Prop45 C := by
  obtain ⟨t₀, step⟩ := eventually_atTop.mp fixed
  have he : 0 < exponent := by unfold exponent; norm_num
  refine ⟨exponent, 1, max 2 (exp t₀), he, zero_le_one, ?_⟩
  intro P T K a b hd hb deg ht cap
  have hT : 2 ≤ T := le_of_max_le_left ht
  have htpos : 0 < T := by linarith
  have hp : 2 ≤ P.card := by
    by_contra! hn
    have hl : log (2 * (P.card : ℝ)) ≤ 1 := by
      rcases (show P.card = 0 ∨ P.card = 1 by omega) with e | e
      · simp [e]
      · simp only [e, Nat.cast_one, mul_one]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hl0 : 0 ≤ log (2 * (P.card : ℝ)) := by
      rcases (show P.card = 0 ∨ P.card = 1 by omega) with e | e
      · simp [e]
      · apply Real.log_nonneg
        simp [e]
    exact (by norm_num : ¬ (2:ℝ) ≤ 1) (hT.trans (cap.trans
      (Real.rpow_le_one hl0 hl he.le)))
  have hL : 0 < L P.card := by
    have hn : (2:ℝ) ≤ P.card := by exact_mod_cast hp
    exact log_pos (by linarith)
  have hscale : log T ≤ exponent * W P.card := by
    change T ≤ L P.card ^ exponent at cap
    rw [Real.rpow_def_of_pos hL, mul_comm] at cap
    exact (Real.log_le_iff_le_exp htpos).2 cap
  have had : Admissible P exponent (log T) := by
    refine ⟨hp, hscale, ?_⟩
    rw [Real.exp_log htpos]
    exact input_box hb deg
  obtain ⟨Q, hsub, hsize, hbox⟩ := step (log T)
    ((Real.le_log_iff_exp_le htpos).2 (le_of_max_le_right ht)) P had (ratio_of_bound hp hd)
  have hs : log (√T) = log T / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow htpos]
    ring
  rw [← hs, Real.exp_log (Real.sqrt_pos.2 htpos)] at hbox
  exact ⟨Q, hsub, hsize, output_box hbox⟩

theorem prop45 (C : ℝ) : PlanarDistinctDistances.Prop45 C :=
  of_fixed C (Erdos89.box_improvement_fixed C)

theorem prop45_ten : PlanarDistinctDistances.Prop45 10 := prop45 10
end PriceCBridge

#check PriceCBridge.prop45
#check PriceCBridge.prop45_ten
#print axioms PriceCBridge.prop45
#print axioms PriceCBridge.prop45_ten
