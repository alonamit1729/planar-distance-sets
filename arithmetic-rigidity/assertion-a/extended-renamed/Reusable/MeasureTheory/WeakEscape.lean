module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Sequential compactness and uniform avoidance of a closed boundary

On a compact metrizable space, bounded finite measures admit weakly
converging subsequences. A strict common upper bound on the mass of a
closed boundary in all limit laws already holds eventually on a fixed
closed neighborhood of the boundary when it is given as a zero locus.

The extraction proof splits the measure into mass and normalized
probability. It only uses metrizability of the weak topology on probability
measures. It also permits a limit with zero mass.
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory.FiniteMeasure

variable {Ω : Type*} [TopologicalSpace Ω] [MetrizableSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

/-- A uniformly mass-bounded sequence of finite measures on a compact
metrizable Borel space has a weakly convergent subsequence with the same
upper bound on the mass of its limit. -/
theorem isSeqCompact_setOf_mass_le (C : ℝ≥0) :
    IsSeqCompact {ν : FiniteMeasure Ω | ν.mass ≤ C} := by
  intro μ hμ
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · refine ⟨μ 0, hμ 0, id, strictMono_id, tendsto_const_nhds.congr' ?_⟩
    exact Eventually.of_forall fun _ => toMeasure_injective (Subsingleton.elim _ _)
  let x := fun i => ((μ i).mass, (μ i).normalize)
  have hK : IsCompact (Icc 0 C ×ˢ (univ : Set (ProbabilityMeasure Ω))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨y, _, φ, hφ, h⟩ := hK.tendsto_subseq (x := x)
    (fun i => ⟨⟨zero_le, hμ i⟩, mem_univ _⟩)
  have hy : Tendsto (μ ∘ φ) atTop (𝓝 (y.1 • y.2.toFiniteMeasure)) := by
    have hp := (ProbabilityMeasure.toFiniteMeasure_isEmbedding Ω).continuous
    refine (h.fst_nhds.smul (hp.continuousAt.tendsto.comp h.snd_nhds)).congr' ?_
    exact Eventually.of_forall fun i => (μ (φ i)).self_eq_mass_smul_normalize.symm
  refine ⟨_, ?_, φ, hφ, hy⟩
  change (y.1 • y.2.toFiniteMeasure).mass ≤ C
  apply le_of_tendsto hy.mass
  exact Eventually.of_forall fun i => hμ (φ i)

variable {μ : ℕ → FiniteMeasure Ω} {C : ℝ≥0} {ε : ℝ≥0∞}

/-- Let closed sets decrease to a boundary. If every subsequential weak
limit gives that boundary mass strictly less than an upper bound, some
fixed set in the family eventually has mass strictly below the bound. -/
theorem exists_eventually_measure_lt_of_antitone_closed (hm : ∀ n, (μ n).mass ≤ C)
    {F : ℕ → Set Ω} (hF : ∀ k, IsClosed (F k)) (hmono : Antitone F)
    (hlim : ∀ (ν : FiniteMeasure Ω) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (μ ∘ φ) atTop (𝓝 ν) → (ν : Measure Ω) (⋂ k, F k) < ε) :
    ∃ k, ∀ᶠ n in atTop, (μ n : Measure Ω) (F k) < ε := by
  by_contra h
  have hbad (k : ℕ) : ∃ n, k ≤ n ∧ ε ≤ (μ n : Measure Ω) (F k) := by
    have hn : ¬ ∀ᶠ n in atTop, (μ n : Measure Ω) (F k) < ε := fun hk => h ⟨k, hk⟩
    obtain ⟨n, hkn, hne⟩ := frequently_atTop.mp (not_eventually.mp hn) k
    exact ⟨n, hkn, le_of_not_gt hne⟩
  choose u hu hε using hbad
  have hut : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  obtain ⟨v, hv, huv⟩ := strictMono_subseq_of_tendsto_atTop hut
  obtain ⟨ν, _, ψ, hψ, ht⟩ := isSeqCompact_setOf_mass_le C (x := μ ∘ (u ∘ v))
    (fun k => hm (u (v k)))
  apply (hlim ν _ (huv.comp hψ) ht).not_ge
  refine ge_of_tendsto (tendsto_measure_iInter_atTop
    (fun k => (hF k).measurableSet.nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩) ?_
  refine Eventually.of_forall fun k => ?_
  apply le_trans _ (limsup_measure_closed_le_of_tendsto ht (hF k))
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [(hv.comp hψ).tendsto_atTop (eventually_ge_atTop k)] with n hn
  exact (hε (v (ψ n))).trans (measure_mono (hmono hn))

/-- If the zero locus of a real-valued continuous function is null in
every weak subsequential limit, then the measures eventually assign
arbitrarily little mass to a common closed sublevel neighborhood. -/
theorem exists_eventually_measure_abs_le_lt (hm : ∀ n, (μ n).mass ≤ C)
    {f : Ω → ℝ} (hf : Continuous f)
    (hlim : ∀ (ν : FiniteMeasure Ω) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (μ ∘ φ) atTop (𝓝 ν) → (ν : Measure Ω) {x | f x = 0} = 0)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (μ n : Measure Ω) {x | |f x| ≤ δ} < ε := by
  obtain ⟨r, hr, hpos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let F := fun k => {x | |f x| ≤ r k}
  have hF (k : ℕ) : IsClosed (F k) := isClosed_le hf.abs continuous_const
  have hmF : Antitone F := fun _ _ hij _ hx => le_trans hx (hr.antitone hij)
  have hsub : (⋂ k, F k) ⊆ {x | f x = 0} := by
    intro x hx
    have hle : |f x| ≤ 0 := ge_of_tendsto ht (Eventually.of_forall (mem_iInter.mp hx))
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  obtain ⟨k, hk⟩ := exists_eventually_measure_lt_of_antitone_closed hm hF hmF
    (fun ν φ hφ hν => lt_of_le_of_lt (measure_mono hsub)
      ((hlim ν φ hφ hν).trans_lt hε))
  exact ⟨r k, hpos k, hk⟩

end MeasureTheory.FiniteMeasure
