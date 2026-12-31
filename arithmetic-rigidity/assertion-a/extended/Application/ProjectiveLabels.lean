module

public import Application.ProjectiveOutputs

/-!
# Graph law as a pushforward of the actual directional pair
Both graph labels read the same recovered point. Thus the only random
inputs needed to generate the observations are a base sample and,
independently, a pair with the prescribed chordal law.
-/

@[expose] public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

open MeasureTheory Metric Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K

local notation "Obs" => X × X × Set.Icc (0:ℝ) 1
local notation "Base" => RadialBase K
local notation "Sing" => Base × Obs
local notation "Pair" => Base × Obs × Obs

local notation "S" => hopfSection K
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

/-- Read a graph from an output direction and a recovered point. -/
noncomputable def projectiveLabel (p : Base × Z) : Z × V :=
  (p.2, offset (S p.2).val p.1.recover.2)

/-- Read two graphs using the same point. -/
noncomputable def projectiveLabels (p : Base × Z × Z) : (Z × V) × (Z × V) :=
  (projectiveLabel (p.1,p.2.1),projectiveLabel (p.1,p.2.2))

section
variable (K)

theorem measurable_projectiveLabel :
    Measurable (projectiveLabel (K := K)) := by
  exact (measurable_planeLabel K).comp
    (((RadialBase.measurable_recover K).comp measurable_fst).snd.prodMk measurable_snd)

theorem measurable_projectiveLabels :
    Measurable (projectiveLabels (K := K)) :=
  ((measurable_projectiveLabel K).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_projectiveLabel K).comp (measurable_fst.prodMk measurable_snd.snd))

theorem measurable_paired_projectiveChange :
    Measurable (fun p : Base × Z × Z =>
      (p.1, Prod.map (projectiveChange p.1.det_sl) (projectiveChange p.1.det_sl) p.2)) := by
  have hg : Measurable (fun p : Base × Z × Z => Matrix.of.symm p.1.sl) :=
    (RadialBase.measurable_sl K).comp measurable_fst
  have hd : ∀ p : Base × Z × Z, p.1.sl.det = 1 := fun p => p.1.det_sl
  exact measurable_fst.prodMk
    ((measurable_projectiveChange hd hg measurable_snd.fst).prodMk
      (measurable_projectiveChange hd hg measurable_snd.snd))

end

variable {J : Type*} {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {l : Filter J} [l.NeBot] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- The two output graphs produced by one random projective change
of the target pair are independent, each with the single canonical law. -/
theorem NearEquality.projective_graph_product (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {a : J → FiniteMeasure Sing} {b : J → FiniteMeasure Pair}
    {ρ : FiniteMeasure Sing} {τ : FiniteMeasure Pair}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p
      ((r n).singleData (N n) ((r n).radial (N n))))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) ((r n).radial (N n))))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    ∃ μ : ProbabilityMeasure Base, (μ : Measure Base) = (ρ : Measure Sing).map Prod.fst ∧
      (((μ : Measure Base).prod Π₂).map (fun p =>
        (p.1, Prod.map (projectiveChange p.1.det_sl)
          (projectiveChange p.1.det_sl) p.2))).map projectiveLabels =
        ((ρ : Measure Sing).map readCanonicalGraph).prod
          ((ρ : Measure Sing).map readCanonicalGraph) := by
  have ht := fun n => (r n).measurable_radial (N n)
  obtain ⟨μ,h₁,h₂⟩ := h.lifted_inputs r N ht hs hp ha hb
  have hn : Measurable (fun x : Pair => (x.1, H x.2.1.1, H x.2.2.1)) := by fun_prop
  have hg := measurable_projectiveLabels K
  have hm := measurable_paired_projectiveChange K
  refine ⟨μ, ?_, ?_⟩
  · have e := congrArg (Measure.map Prod.fst) h₁
    have hn₁ : Measurable (fun x : Sing => (x.1, H x.2.1)) := by fun_prop
    rw [Measure.map_map measurable_fst hn₁, Measure.map_fst_prod, measure_univ, one_smul] at e
    exact e.symm
  rw [← h₂, Measure.map_map hg hm, Measure.map_map (hg.comp hm) hn,
    ← h.canonical_graph_independent r N hs hp ha hb]
  apply Measure.map_congr
  filter_upwards [h.ae_projective_outputs r N hs hp ha hb] with p hp'
  simp only [Function.comp_apply, Prod.map_apply, projectiveLabels, projectiveLabel,
    readCanonicalGraph_eq, hp'.1, hp'.2]

end PriceEntropy.BlockLaw
