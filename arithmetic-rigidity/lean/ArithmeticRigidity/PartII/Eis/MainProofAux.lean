import ArithmeticRigidity.PartII.Eis.Fibres
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Part II, Section 7: analytic lemmas for Steps 0 and 1

Auxiliary file for `MainProof.lean`. Proved here, for the group `G = ℂ × Ô` with Haar measure `m`:

* `tendsto_translate`: continuity of translation in `L¹(G)` (from Mathlib's continuity of the
  action of `G` on `L^p`);
* `Adm.star_continuous`, `Adm.star_abs_le`, `Adm.star_sub_le`: `F ⋆ F̃` is continuous and bounded,
  and `‖F ⋆ F̃ - F' ⋆ F̃'‖_∞ ≤ 2‖F - F'‖₁` for measurable `0 ≤ F, F' ≤ 1` (the `L¹` form of
  `ds:eq:starcont`; the paper's `L²` form is not needed);
* `avg_L1`: `‖A_B F - F‖₁ ≤ sup_{u ∈ B} ‖F(· - u) - F‖₁` for the average over a set `B`;
* the sets `B_k`: closed, of positive finite measure, a neighbourhood base at `0`
  (`Bk_subset_eventually`); `M Ô` is a neighbourhood of `0` in `Ô` (`range_nsmul_mem_nhds`);
* `Hk_props`, `Hk_tendsto`: Step 1 of Section 7 for `H_k` (`ds:eq:Hk`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.Eis.MainProof

open ArithmeticRigidity.PartII.Eis.Fibres

noncomputable section

instance : Measure.IsAddLeftInvariant mG := by unfold mG haarOhat; infer_instance
instance : Measure.Regular mG := by unfold mG haarOhat; infer_instance
instance : SFinite mG := by unfold mG haarOhat; infer_instance

/-- Continuity of translation in `L¹(G)`. -/
theorem tendsto_translate {F : G → ℝ} (hF : Integrable F mG) :
    Tendsto (fun u : G => ∫ x, |F (u + x) - F x| ∂mG) (𝓝 0) (𝓝 0) := by
  let iV : VAdd (DomAddAct G) (Lp ℝ 1 mG) :=
    @DomAddAct.instVAddSubtypeAEEqFunMemAddAddSubgroupLp G G ℝ _ _ mG 1 _ _ _
  have iC : ContinuousVAdd (DomAddAct G) (Lp ℝ 1 mG) :=
    @MeasureTheory.Lp.instContinuousVAddDomAddAct G G ℝ _ _ _ _ _ _ _ _ _ _ mG _ _ _ 1 _ ⟨ENNReal.one_ne_top⟩
  have hF1 : MemLp F 1 mG := memLp_one_iff_integrable.2 hF
  set f : Lp ℝ 1 mG := hF1.toLp F with hf
  have hc : Continuous fun u : G => (DomAddAct.mk u +ᵥ f) - f :=
    (DomAddAct.continuous_mk.vadd continuous_const).sub continuous_const
  have key : ∀ u : G, ‖(DomAddAct.mk u +ᵥ f) - f‖ = ∫ x, |F (u + x) - F x| ∂mG := by
    intro u
    have h1 : DomAddAct.mk u +ᵥ f = (hF1.comp_measurePreserving
        (measurePreserving_vadd u mG)).toLp (fun x => F (u +ᵥ x)) := rfl
    rw [h1, hf, ← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm]
    · exact (integral_norm_eq_lintegral_eNorm (f := fun x => F (u + x) - F x)
        ((hF.comp_add_left u).sub hF).aestronglyMeasurable).symm
    · exact ((hF.comp_add_left u).sub hF).aestronglyMeasurable
  have h0 := (hc.tendsto 0).norm
  simp only [key] at h0
  simpa using h0

/-- The functions of Section 7: measurable, with values in `[0,1]`, integrable. -/
structure Adm (F : G → ℝ) : Prop where
  meas : Measurable F
  nonneg : ∀ x, 0 ≤ F x
  le_one : ∀ x, F x ≤ 1
  int : Integrable F mG

theorem measurableSet_strip (ρ : ℝ) :
    MeasurableSet (Metric.closedBall (0 : ℂ) ρ ×ˢ (Set.univ : Set Ohat)) :=
  Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ

theorem mG_strip_lt_top (ρ : ℝ) :
    mG (Metric.closedBall (0 : ℂ) ρ ×ˢ (Set.univ : Set Ohat)) < ⊤ := by
  rw [mG, Measure.prod_prod, measure_univ, mul_one]
  exact measure_closedBall_lt_top

theorem adm_of_supp {F : G → ℝ} (hmeas : Measurable F) (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1)
    {ρ : ℝ} (hsupp : ∀ x : G, ρ < ‖x.1‖ → F x = 0) : Adm F := by
  refine ⟨hmeas, h0, h1, ?_⟩
  have hs : Function.support F ⊆ Metric.closedBall (0 : ℂ) ρ ×ˢ (Set.univ : Set Ohat) := by
    intro x hx
    refine ⟨?_, trivial⟩
    by_contra h
    exact hx (hsupp x (by simpa [Metric.mem_closedBall, dist_zero_right] using h))
  refine (integrableOn_iff_integrable_of_support_subset hs).1 ?_
  refine Measure.integrableOn_of_bounded (M := 1) (mG_strip_lt_top ρ).ne
    hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (h0 x)]; exact h1 x

theorem Adm.abs_le {F : G → ℝ} (hF : Adm F) (x : G) : |F x| ≤ 1 := by
  rw [abs_of_nonneg (hF.nonneg x)]; exact hF.le_one x

theorem Adm.prod_int {F F' : G → ℝ} (hF : Adm F) (hF' : Adm F') (d : G) :
    Integrable (fun u => F u * F' (u - d)) mG := by
  refine hF.int.mono' (hF.meas.mul (hF'.meas.comp (measurable_sub_const d))).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF.nonneg u)]
  exact mul_le_of_le_one_right (hF.nonneg u) (hF'.abs_le _)

/-- `|F ⋆ F̃| ≤ ∫ F`. -/
theorem Adm.star_abs_le {F : G → ℝ} (hF : Adm F) (d : G) : |starConv F d| ≤ ∫ x, F x ∂mG := by
  unfold starConv
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hF.int (ae_of_all _ fun u => ?_))
  show |F u * F (u - d)| ≤ F u
  rw [abs_mul, abs_of_nonneg (hF.nonneg u)]
  exact mul_le_of_le_one_right (hF.nonneg u) (hF.abs_le _)

/-- `ds:eq:starcont`, in `L¹` form: `‖F ⋆ F̃ - F' ⋆ F̃'‖_∞ ≤ 2 ‖F - F'‖₁` for `0 ≤ F, F' ≤ 1`. -/
theorem Adm.star_sub_le {F F' : G → ℝ} (hF : Adm F) (hF' : Adm F') (d : G) :
    |starConv F d - starConv F' d| ≤ 2 * ∫ x, |F x - F' x| ∂mG := by
  unfold starConv
  rw [← integral_sub (hF.prod_int hF d) (hF'.prod_int hF' d)]
  have hint : Integrable (fun x => |F x - F' x|) mG := (hF.int.sub hF'.int).abs
  have hb : Integrable (fun u => |F u - F' u| + |F (u - d) - F' (u - d)|) mG :=
    hint.add (hint.comp_sub_right d)
  refine (abs_integral_le_integral_abs).trans ?_
  have h2 : ∫ u, (|F u - F' u| + |F (u - d) - F' (u - d)|) ∂mG = 2 * ∫ x, |F x - F' x| ∂mG := by
    rw [integral_add hint (hint.comp_sub_right d),
      integral_sub_right_eq_self (fun x => |F x - F' x|) d]; ring
  rw [← h2]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hb (ae_of_all _ fun u => ?_)
  show |F u * F (u - d) - F' u * F' (u - d)| ≤ |F u - F' u| + |F (u - d) - F' (u - d)|
  have e : F u * F (u - d) - F' u * F' (u - d)
      = (F u - F' u) * F (u - d) + F' u * (F (u - d) - F' (u - d)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hF.abs_le _)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hF'.abs_le _)

theorem Adm.star_diff_le {F : G → ℝ} (hF : Adm F) (d d' : G) :
    |starConv F d - starConv F d'| ≤ ∫ x, |F ((d' - d) + x) - F x| ∂mG := by
  unfold starConv
  rw [← integral_sub (hF.prod_int hF d) (hF.prod_int hF d')]
  have hint : Integrable (fun x => |F ((d' - d) + x) - F x|) mG :=
    ((hF.int.comp_add_left (d' - d)).sub hF.int).abs
  rw [← integral_sub_right_eq_self (fun x => |F ((d' - d) + x) - F x|) d']
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hint.comp_sub_right d')
    (ae_of_all _ fun u => ?_)
  show |F u * F (u - d) - F u * F (u - d')| ≤ |F ((d' - d) + (u - d')) - F (u - d')|
  have e : d' - d + (u - d') = u - d := by abel
  rw [e, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hF.abs_le _)

/-- `F ⋆ F̃` is continuous. -/
theorem Adm.star_continuous {F : G → ℝ} (hF : Adm F) : Continuous (starConv F) := by
  rw [continuous_iff_continuousAt]
  intro d'
  have h1 : Tendsto (fun d : G => d' - d) (𝓝 d') (𝓝 0) := by
    have : Continuous fun d : G => d' - d := by fun_prop
    simpa using this.tendsto d'
  have h2 := (tendsto_translate hF.int).comp h1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) h2)
  rw [Real.norm_eq_abs]
  exact hF.star_diff_le d d'

/-! ## Averages over a set -/

/-- `m(B)⁻¹ ∫_B F(x - u) dm(u)`. -/
def avg (B : Set G) (F : G → ℝ) (x : G) : ℝ := (mG B).toReal⁻¹ * ∫ u in B, F (x - u) ∂mG

section Avg

variable {B : Set G} {F : G → ℝ}

theorem avg_intOn (hfin : mG B < ⊤) (hF : Adm F) (x : G) :
    IntegrableOn (fun u => F (x - u)) B mG :=
  Measure.integrableOn_of_bounded (M := 1) hfin.ne
    (hF.meas.comp (measurable_const_sub x)).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hF.abs_le _)

theorem avg_meas (hF : Adm F) : Measurable (avg B F) := by
  have h : StronglyMeasurable fun x : G => ∫ u, F (x - u) ∂(mG.restrict B) :=
    (hF.meas.comp measurable_sub).stronglyMeasurable.integral_prod_right'
      (f := fun p : G × G => F (p.1 - p.2))
  exact h.measurable.const_mul _

theorem avg_nonneg (hF : Adm F) (x : G) : 0 ≤ avg B F x :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun u => hF.nonneg _)

theorem avg_le_one (hpos : 0 < mG B) (hfin : mG B < ⊤) (hF : Adm F) (x : G) :
    avg B F x ≤ 1 := by
  have hm : 0 < (mG B).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have h1 : ∫ u in B, F (x - u) ∂mG ≤ ∫ u in B, (1 : ℝ) ∂mG :=
    integral_mono (avg_intOn hfin hF x) (integrableOn_const hfin.ne) fun u => hF.le_one _
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  unfold avg
  rw [inv_mul_le_iff₀ hm, mul_one]
  exact h1

theorem avg_supp (hBs : ∀ u ∈ B, ‖u.1‖ ≤ 1) {ρ : ℝ} (hsupp : ∀ x : G, ρ < ‖x.1‖ → F x = 0)
    (x : G) (hx : ρ + 1 < ‖x.1‖) : avg B F x = 0 := by
  unfold avg
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro u hu
  apply hsupp
  have h1 : ‖x.1‖ - ‖u.1‖ ≤ ‖(x - u).1‖ := norm_sub_norm_le _ _
  linarith [hBs u hu]

theorem avg_adm (hpos : 0 < mG B) (hfin : mG B < ⊤) (hBs : ∀ u ∈ B, ‖u.1‖ ≤ 1) (hF : Adm F)
    {ρ : ℝ} (hsupp : ∀ x : G, ρ < ‖x.1‖ → F x = 0) : Adm (avg B F) :=
  adm_of_supp (avg_meas hF) (avg_nonneg hF) (avg_le_one hpos hfin hF) (avg_supp hBs hsupp)

/-- `‖A_B F - F‖₁ ≤ sup_{u ∈ B} ‖F(· - u) - F‖₁`. -/
theorem avg_L1 (hB : MeasurableSet B) (hpos : 0 < mG B) (hfin : mG B < ⊤) (hF : Adm F) {ε : ℝ}
    (hε : ∀ u ∈ B, ∫ x, |F (-u + x) - F x| ∂mG ≤ ε) :
    ∫ x, |avg B F x - F x| ∂mG ≤ ε := by
  have hm : 0 < (mG B).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hε0 : 0 ≤ ε := by
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact (integral_nonneg fun _ => abs_nonneg _).trans (hε u hu)
  have hpt : ∀ x, ‖avg B F x - F x‖ₑ
      ≤ ENNReal.ofReal (mG B).toReal⁻¹ * ∫⁻ u in B, ‖F (x - u) - F x‖ₑ ∂mG := by
    intro x
    have e : avg B F x - F x = (mG B).toReal⁻¹ * ∫ u in B, (F (x - u) - F x) ∂mG := by
      rw [integral_sub (avg_intOn hfin hF x) (integrableOn_const hfin.ne), setIntegral_const,
        smul_eq_mul, Measure.real, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
      rfl
    rw [e, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hm.le)]
    exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
  have hinner : ∀ u ∈ B, ∫⁻ x, ‖F (x - u) - F x‖ₑ ∂mG ≤ ENNReal.ofReal ε := by
    intro u hu
    have hint : Integrable (fun x => F (-u + x) - F x) mG := (hF.int.comp_add_left (-u)).sub hF.int
    have e : ∫⁻ x, ‖F (x - u) - F x‖ₑ ∂mG = ENNReal.ofReal (∫ x, ‖F (-u + x) - F x‖ ∂mG) := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hint]
      refine lintegral_congr fun x => ?_
      rw [sub_eq_neg_add x u]
    rw [e]
    exact ENNReal.ofReal_le_ofReal (hε u hu)
  have hmeasφ : Measurable fun p : G × G => ‖F (p.1 - p.2) - F p.1‖ₑ :=
    ((hF.meas.comp measurable_sub).sub (hF.meas.comp measurable_fst)).eNorm
  have htot : ∫⁻ x, ‖avg B F x - F x‖ₑ ∂mG ≤ ENNReal.ofReal ε := by
    calc ∫⁻ x, ‖avg B F x - F x‖ₑ ∂mG
        ≤ ∫⁻ x, ENNReal.ofReal (mG B).toReal⁻¹ * ∫⁻ u in B, ‖F (x - u) - F x‖ₑ ∂mG ∂mG :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (mG B).toReal⁻¹ * ∫⁻ x, ∫⁻ u in B, ‖F (x - u) - F x‖ₑ ∂mG ∂mG :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (mG B).toReal⁻¹ * ∫⁻ u in B, ∫⁻ x, ‖F (x - u) - F x‖ₑ ∂mG ∂mG := by
          rw [lintegral_lintegral_swap hmeasφ.aemeasurable]
      _ ≤ ENNReal.ofReal (mG B).toReal⁻¹ * ∫⁻ u in B, ENNReal.ofReal ε ∂mG :=
          mul_le_mul_right (setLIntegral_mono' hB hinner) _
      _ = ENNReal.ofReal ε := by
          rw [setLIntegral_const, ← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal hm.le]
          congr 1; field_simp
  have hmm : AEStronglyMeasurable (fun x => avg B F x - F x) mG :=
    ((avg_meas hF).sub hF.meas).aestronglyMeasurable
  have e2 : ∫ x, |avg B F x - F x| ∂mG = (∫⁻ x, ‖avg B F x - F x‖ₑ ∂mG).toReal :=
    integral_norm_eq_lintegral_eNorm hmm
  rw [e2]
  exact ENNReal.toReal_le_of_le_ofReal hε0 htot

end Avg

/-! ## The sets `B_k` -/

/-- `η_k = 2^{-k}`. -/
def eta (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

/-- `B_k = [-η_k/2, η_k/2]² × M_k Ô`, `M_k = k!`. -/
def Bk (k : ℕ) : Set G :=
  {x | |x.1.re| ≤ eta k / 2 ∧ |x.1.im| ≤ eta k / 2 ∧ ∃ y : Ohat, x.2 = k.factorial • y}

/-- `F_k(x) = m(B_k)⁻¹ ∫_{B_k} F(x - u) dm(u)`. -/
def Fk (F : G → ℝ) (k : ℕ) (x : G) : ℝ := (mG (Bk k)).toReal⁻¹ * ∫ u in Bk k, F (x - u) ∂mG

/-- `H_k = F_k ⋆ F̃_k`. -/
def Hk (F : G → ℝ) (k : ℕ) : G → ℝ := starConv (Fk F k)

theorem eta_pos (k : ℕ) : 0 < eta k := by unfold eta; positivity

theorem eta_le_one (k : ℕ) : eta k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem Bk_closed (k : ℕ) : IsClosed (Bk k) := by
  have h1 : IsClosed {x : G | |x.1.re| ≤ eta k / 2} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {x : G | |x.1.im| ≤ eta k / 2} :=
    isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed (Prod.snd ⁻¹' Set.range fun y : Ohat => k.factorial • y : Set G) :=
    (isCompact_range (continuous_nsmul _)).isClosed.preimage continuous_snd
  have e : Bk k = {x : G | |x.1.re| ≤ eta k / 2} ∩ {x : G | |x.1.im| ≤ eta k / 2}
      ∩ (Prod.snd ⁻¹' Set.range fun y : Ohat => k.factorial • y) := by
    ext x
    simp only [Bk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨a, b, y, hy⟩; exact ⟨⟨a, b⟩, y, hy.symm⟩
    · rintro ⟨⟨a, b⟩, y, hy⟩; exact ⟨a, b, y, hy.symm⟩
  rw [e]; exact (h1.inter h2).inter h3

theorem Bk_norm_le (k : ℕ) : ∀ u ∈ Bk k, ‖u.1‖ ≤ eta k := by
  rintro u ⟨h1, h2, -⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem Bk_fin (k : ℕ) : mG (Bk k) < ⊤ :=
  lt_of_le_of_lt (measure_mono fun u hu =>
    (⟨by simpa [Metric.mem_closedBall, dist_zero_right] using Bk_norm_le k u hu, trivial⟩ :
      u ∈ Metric.closedBall (0 : ℂ) (eta k) ×ˢ (Set.univ : Set Ohat))) (mG_strip_lt_top _)

/-- In `ℤ_p`, `‖a‖ ≤ ‖b‖` implies `b ∣ a`. -/
theorem padic_dvd_of_norm_le {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} (hb : b ≠ 0)
    (h : ‖a‖ ≤ ‖b‖) : b ∣ a := by
  rw [PadicInt.norm_eq_zpow_neg_valuation hb] at h
  have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow a b.valuation).mp h
  rw [Ideal.mem_span_singleton] at h1
  have h2 := PadicInt.unitCoeff_spec hb
  have h3 : b ∣ (p : ℤ_[p]) ^ b.valuation :=
    ⟨((PadicInt.unitCoeff hb)⁻¹ : ℤ_[p]ˣ), by
      conv_lhs => rw [← Units.inv_mul_cancel_left (PadicInt.unitCoeff hb) ((p : ℤ_[p]) ^ b.valuation), ← h2]
      ring⟩
  exact h3.trans h1

theorem range_nsmul_mem_nhds {M : ℕ} (hM : 1 ≤ M) :
    (Set.range fun y : Ohat => M • y) ∈ 𝓝 (0 : Ohat) := by
  have hfin : {p : Nat.Primes | (p : ℕ) ∣ M}.Finite := by
    have h1 : {d : ℕ | d ∣ M}.Finite :=
      (Set.finite_Iic M).subset fun d hd => Nat.le_of_dvd (by omega) hd
    exact h1.preimage Subtype.val_injective.injOn
  have hne : ∀ p : Nat.Primes, ((M : ℕ) : ℤ_[(p : ℕ)]) ≠ 0 := fun p => by
    exact_mod_cast (show M ≠ 0 by omega)
  have hU : ({p : Nat.Primes | (p : ℕ) ∣ M}.pi fun p : Nat.Primes =>
      Metric.closedBall (0 : Op p) ‖((M : ℕ) : ℤ_[(p : ℕ)])‖) ∈ 𝓝 (0 : Ohat) :=
    set_pi_mem_nhds hfin fun p _ => Metric.closedBall_mem_nhds _ (norm_pos_iff.mpr (hne p))
  refine Filter.mem_of_superset hU fun x hx => ?_
  have hdvd : ∀ p : Nat.Primes, ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ (x p).1 ∧ ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ (x p).2 := by
    intro p
    by_cases hp : (p : ℕ) ∣ M
    · have h1 := hx p hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h1
      exact ⟨padic_dvd_of_norm_le (hne p) h1.1, padic_dvd_of_norm_le (hne p) h1.2⟩
    · have h1 : ‖((M : ℕ) : ℤ_[(p : ℕ)])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
        ((Nat.Prime.coprime_iff_not_dvd p.2).mpr hp)
      exact ⟨padic_dvd_of_norm_le (hne p) (h1 ▸ PadicInt.norm_le_one _),
        padic_dvd_of_norm_le (hne p) (h1 ▸ PadicInt.norm_le_one _)⟩
  choose c hc using fun p => (hdvd p).1
  choose c' hc' using fun p => (hdvd p).2
  refine ⟨fun p => (c p, c' p), ?_⟩
  funext p
  show M • ((c p, c' p) : Op p) = x p
  refine Prod.ext ?_ ?_
  · show M • c p = (x p).1
    rw [nsmul_eq_mul, hc p]
  · show M • c' p = (x p).2
    rw [nsmul_eq_mul, hc' p]

theorem Bk_mem_nhds (k : ℕ) : Bk k ∈ 𝓝 (0 : G) := by
  have h1 : Metric.ball (0 : ℂ) (eta k / 2) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds _ (by have := eta_pos k; positivity)
  have h2 := range_nsmul_mem_nhds (Nat.factorial_pos k)
  have h3 : Metric.ball (0 : ℂ) (eta k / 2) ×ˢ (Set.range fun y : Ohat => k.factorial • y)
      ∈ 𝓝 (0 : G) := prod_mem_nhds h1 h2
  refine Filter.mem_of_superset h3 ?_
  rintro x ⟨hx1, y, hy⟩
  rw [Metric.mem_ball, dist_zero_right] at hx1
  exact ⟨(Complex.abs_re_le_norm _).trans hx1.le, (Complex.abs_im_le_norm _).trans hx1.le, y, hy.symm⟩

theorem Bk_pos (k : ℕ) : 0 < mG (Bk k) := by
  obtain ⟨U, hU, hUo, h0⟩ := mem_nhds_iff.mp (Bk_mem_nhds k)
  have : Measure.IsOpenPosMeasure mG := by unfold mG haarOhat; infer_instance
  exact lt_of_lt_of_le (hUo.measure_pos mG ⟨0, h0⟩) (measure_mono hU)

/-- The sets `B_k` form a neighbourhood base at `0`. -/
theorem Bk_subset_eventually {U : Set G} (hU : U ∈ 𝓝 (0 : G)) : ∀ᶠ k in atTop, Bk k ⊆ U := by
  have hU' : U ∈ 𝓝 ((0 : ℂ), (0 : Ohat)) := hU
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hU'
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, hI, t, ht, htW⟩ := hW
  have h1 : ∀ᶠ k in atTop, eta k < r :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const hr
  have h2 : ∀ p ∈ I, ∀ᶠ k : ℕ in atTop, ∀ y : Op p, k.factorial • y ∈ t p := by
    intro p _
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp (ht p)
    have hp1 : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
    filter_upwards [eventually_ge_atTop ((p : ℕ) ^ n)] with k hk y
    apply hεt
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (pow_pos p.2.pos n) hk
    have hnorm : ‖((k.factorial : ℕ) : ℤ_[(p : ℕ)])‖ ≤ ((p : ℕ) : ℝ)⁻¹ ^ n := by
      rw [hc]; push_cast
      rw [norm_mul, norm_pow, PadicInt.norm_p]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    have hcomp : ∀ a : ℤ_[(p : ℕ)], ‖k.factorial • a‖ < ε := by
      intro a
      rw [nsmul_eq_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _))
        (lt_of_le_of_lt hnorm hn)
    show dist (k.factorial • y) (0 : Op p) < ε
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hcomp y.1, hcomp y.2⟩
  have h3 := (Filter.eventually_all_finite hI).2 h2
  filter_upwards [h1, h3] with k hk1 hk3
  rintro x hx
  have hx' := Bk_norm_le k x hx
  obtain ⟨-, -, y, hy⟩ := hx
  have hmem : (x.1, x.2) ∈ V ×ˢ W := by
    refine ⟨hrV ?_, htW ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx' hk1
    · intro p hp
      show x.2 p ∈ t p
      rw [hy]; exact hk3 p hp (y p)
  exact hVW hmem

theorem Fk_eq_avg (F : G → ℝ) (k : ℕ) : Fk F k = avg (Bk k) F := rfl

theorem Fk_adm {F : G → ℝ} (hF : Adm F) {ρ : ℝ} (hsupp : ∀ x : G, ρ < ‖x.1‖ → F x = 0) (k : ℕ) :
    Adm (Fk F k) :=
  avg_adm (Bk_pos k) (Bk_fin k) (fun u hu => (Bk_norm_le k u hu).trans (eta_le_one k)) hF hsupp

theorem Fk_supp {F : G → ℝ} {ρ : ℝ} (hsupp : ∀ x : G, ρ < ‖x.1‖ → F x = 0) (k : ℕ) :
    ∀ x : G, ρ + 1 < ‖x.1‖ → Fk F k x = 0 :=
  avg_supp (fun u hu => (Bk_norm_le k u hu).trans (eta_le_one k)) hsupp

/-- `F_k` has level `M_k`. -/
theorem Fk_level (F : G → ℝ) (k : ℕ) (w : ℂ) (x y : Ohat) :
    Fk F k (w, x + k.factorial • y) = Fk F k (w, x) := by
  unfold Fk
  congr 1
  rw [← integral_indicator (Bk_closed k).measurableSet, ← integral_indicator (Bk_closed k).measurableSet,
    ← integral_add_right_eq_self
      (fun u => (Bk k).indicator (fun u => F ((w, x + k.factorial • y) - u)) u)
      ((0, k.factorial • y) : G)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hmem : u + ((0, k.factorial • y) : G) ∈ Bk k ↔ u ∈ Bk k := by
    simp only [Bk, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y', hy'⟩
      exact ⟨y' - y, by rw [smul_sub, ← hy']; abel⟩
    · rintro ⟨y', hy'⟩
      exact ⟨y' + y, by rw [smul_add, ← hy']⟩
  have harg : ((w, x + k.factorial • y) : G) - (u + ((0, k.factorial • y) : G)) = (w, x) - u := by
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_sub, Prod.snd_add]; abel
  show (Bk k).indicator (fun u => F ((w, x + k.factorial • y) - u)) (u + ((0, k.factorial • y) : G))
    = (Bk k).indicator (fun u => F ((w, x) - u)) u
  by_cases hu : u ∈ Bk k
  · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, harg]
  · rw [Set.indicator_of_notMem (fun h => hu (hmem.mp h)), Set.indicator_of_notMem hu]

/-- `H_k` has level `M_k`. -/
theorem Hk_level (F : G → ℝ) (k : ℕ) : LevelFn k.factorial (Hk F k) := by
  intro w x y
  unfold Hk starConv
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show Fk F k u * Fk F k (u - (w, x + k.factorial • y)) = Fk F k u * Fk F k (u - (w, x))
  have e : u - ((w, x + k.factorial • y) : G)
      = ((u - (w, x)).1, (u - (w, x)).2 + k.factorial • (-y)) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_sub, smul_neg]; abel
  rw [e, Fk_level]

/-- `F ⋆ F̃` vanishes for `|w| > 2ρ` if `F` vanishes for `|w| > ρ`. -/
theorem star_eq_zero' {F : G → ℝ} {ρ : ℝ} (hF : ∀ x : G, ρ < ‖x.1‖ → F x = 0) {d : G}
    (hd : 2 * ρ < ‖d.1‖) : starConv F d = 0 := by
  unfold starConv
  have h : ∀ u : G, F u * F (u - d) = 0 := by
    intro u
    by_cases h : ρ < ‖u.1‖
    · rw [hF u h, zero_mul]
    · have h2 : ρ < ‖(u - d).1‖ := by
        have h1 : ‖d.1‖ ≤ ‖u.1‖ + ‖(u - d).1‖ := by
          have h3 : d.1 = u.1 - (u - d).1 := by simp
          rw [h3]; exact norm_sub_le _ _
        push Not at h; linarith
      rw [hF _ h2, mul_zero]
  simp [h]

theorem Hk_props {F : G → ℝ} (hF : Adm F) (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) (k : ℕ) :
    Continuous (Hk F k) ∧ HasCompactSupport (Hk F k) ∧ LevelFn k.factorial (Hk F k) := by
  refine ⟨(Fk_adm hF hsupp k).star_continuous, ?_, Hk_level F k⟩
  refine HasCompactSupport.intro
    (K := Metric.closedBall (0 : ℂ) 4 ×ˢ (Set.univ : Set Ohat))
    ((isCompact_closedBall _ _).prod isCompact_univ) fun x hx => ?_
  refine star_eq_zero' (ρ := 1 + 1) (Fk_supp hsupp k) ?_
  by_contra h
  exact hx ⟨by rw [Metric.mem_closedBall, dist_zero_right]; push Not at h; linarith, trivial⟩

theorem Hk_tendsto {F : G → ℝ} (hF : Adm F) (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ k : ℕ in atTop, ∀ x, |Hk F k x - starConv F x| ≤ c := by
  have h1 : ∀ᶠ u : G in 𝓝 0, ∫ x, |F (u + x) - F x| ∂mG < c / 2 :=
    (tendsto_translate hF.int).eventually_lt_const (by positivity)
  have h2 : Tendsto (fun u : G => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := G)).tendsto 0
  filter_upwards [Bk_subset_eventually (h2.eventually h1)] with k hk x
  have h3 : ∫ x, |Fk F k x - F x| ∂mG ≤ c / 2 :=
    avg_L1 (Bk_closed k).measurableSet (Bk_pos k) (Bk_fin k) hF fun u hu => (hk hu).le
  have h4 := (Fk_adm hF hsupp k).star_sub_le hF x
  unfold Hk
  linarith
end
end ArithmeticRigidity.PartII.Eis.MainProof
