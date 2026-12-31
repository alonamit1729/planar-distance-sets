module

public import Application.LiftedLimit
public import Application.LiftedSupport
public import Application.RankBoundary
public import Application.InteriorMass
public import Application.OffsetEscape

/-!
# The simultaneous boundary exclusions in Price §3.4

One enlarged compactification supports both arguments. The first
one proves an atomless direction law, the second one removes escape
of the point. The same base law is used throughout.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 360000

open MeasureTheory EuclideanGeometry Metric Set Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "Y" => V × V
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι}

local notation "Obs" => X × X × Set.Icc (0:ℝ) 1

variable {T J : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  {l : Filter J} [l.NeBot] {κ : J → Type*} [∀ n, Fintype (κ n)]
  {Q : ∀ n, BlockLaw K (κ n)}

omit [MetricSpace T] [BorelSpace T] in
private theorem forget_second {U A : Type*} [MeasurableSpace U] [MeasurableSpace A]
    {f : U → A} (hf : Measurable f) {m : Measure (T × U)}
    {μ : Measure T} {ν : Measure A} [IsProbabilityMeasure ν]
    (h : m.map (fun x => (x.1, f x.2)) = μ.prod ν) :
    m.map Prod.fst = μ := by
  have he := congrArg (Measure.map Prod.fst) h
  have hm : Measurable fun x : T × U => (x.1, f x.2) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  rw [Measure.map_map measurable_fst hm,Measure.map_fst_prod,measure_univ,one_smul] at he
  exact he

variable [SecondCountableTopology T] [∀ n, Nonempty (κ n)] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {L : T → Matrix (Fin 2) (Fin 2) K}
  {D : T → EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)}

/-- Every simultaneous weak limit of actual lifted records under near
equality excludes both singular matrices and points at infinity. -/
theorem NearEquality.lifted_no_boundary
    (h : NearEquality Q W j l) (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {t : J → Y → T} (ht : ∀ n, Measurable (t n))
    (hL : Continuous L) (hD : Continuous D) (hnz : ∀ a, L a ≠ 0)
    (hc : ∀ n y, ∃ c : K, L (t n y) = c • ((N n).A * ((r n).B y)⁻¹))
    (hd : ∀ n y, D (t n y) = (1 + ‖affineColumns (N n).A (N n).R (N n).T y‖)⁻¹ •
        affineColumns (N n).A (N n).R (N n).T y)
    {a : J → FiniteMeasure (T × Obs)} {b : J → FiniteMeasure (T × Obs × Obs)}
    {ρ : FiniteMeasure (T × Obs)} {τ : FiniteMeasure (T × Obs × Obs)}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p ((r n).singleData (N n) (t n)))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) (t n)))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    IsProbabilityMeasure (ρ : Measure (T × Obs)) ∧
    NullSingletonClass ((ρ : Measure (T × Obs)).map (fun x => H x.2.2.1)) ∧
    ∀ᵐ u ∂((ρ : Measure (T × Obs)).map Prod.fst), (L u).det ≠ 0 ∧ ‖D u‖ ≠ 1 := by
  obtain ⟨μ,h₁,h₂⟩ := h.lifted_inputs r N ht hs hp ha hb
  have hx : (ρ : Measure (T × Obs)).map Prod.fst = (μ : Measure T) :=
    forget_second (f := fun v : Obs => H v.1) ((H).continuous.measurable.comp measurable_fst) h₁
  have hy : (τ : Measure (T × Obs × Obs)).map Prod.fst = (μ : Measure T) :=
    forget_second (f := fun v : Obs × Obs => (H v.1.1,H v.2.1))
      (((H).continuous.measurable.comp measurable_fst.fst).prodMk
        ((H).continuous.measurable.comp measurable_snd.fst)) h₂
  have hprob : IsProbabilityMeasure (ρ : Measure (T × Obs)) := by
    apply (Measure.isProbabilityMeasure_map_iff (measurable_fst (α := T) (β := Obs)).aemeasurable).mp
    rw [hx]
    infer_instance
  have hdir : IsProbabilityMeasure ((ρ : Measure (T × Obs)).map (fun x => H x.2.2.1)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((H).continuous.measurable.comp measurable_snd.snd.fst).aemeasurable).mpr hprob
  have ho := h.lifted_outputs r N hs hp ha hb
    (F := fun p => H p.1) ((H).continuous.comp continuous_fst)
  have hq := h.lifted_outputs r N hs hp ha hb
    (F := fun p => p.2.val) continuous_snd.subtype_val
  have hi := Route.limit_incidence r N hL hD hc hd hp hb
  have hi₁ := hi.mono fun _ hx' => hx'.1.1
  have hi₂ := hi.mono fun _ hx' => hx'.2.1
  have hh := Normalization.center_limit r N hs ha
  obtain ⟨hnull,hr⟩ := projective_no_singular_mass (ν := (ρ : Measure (T × Obs)).map (fun x => H x.2.2.1))
    (P := (τ : Measure (T × Obs × Obs))) (t := Prod.fst) (z := fun x => x.2.1.1) (z' := fun x => x.2.2.1)
    (w := fun x => x.2.1.2.1) (w' := fun x => x.2.2.2.1)
    hL measurable_fst measurable_snd.fst.fst measurable_snd.snd.fst
    measurable_snd.fst.snd.fst measurable_snd.snd.snd.fst
    (ae_of_all _ fun x => hnz x.1) h₂ ho hh hi₁ hi₂
  have hbnd := Normalization.limit_interior_mass (P := (τ : Measure (T × Obs × Obs))) (u := Prod.fst) (t := Prod.fst) N hD continuous_fst hs
    (fun n y _ => hd n y) ha measurable_fst (hy.trans hx.symm)
  have he := ae_no_point_escape
    (P := (τ : Measure (T × Obs × Obs))) (t := Prod.fst) (z := fun x => x.2.1.1) (z' := fun x => x.2.2.1)
    (w := fun x => x.2.1.2.1) (w' := fun x => x.2.2.2.1)
    (q := fun x => x.2.1.2.2.val) (q' := fun x => x.2.2.2.2.val)
    hL hD measurable_fst measurable_snd.fst.fst measurable_snd.snd.fst
    h₂ hr hi₁ hi₂ (hi.mono fun _ hh' => hh'.1.2) (hi.mono fun _ hh' => hh'.2.2)
    (measurable_subtype_coe.comp measurable_snd.fst.snd.snd)
    (measurable_subtype_coe.comp measurable_snd.snd.snd.snd) hq hbnd
  refine ⟨hprob,hnull,?_⟩
  rw [hx,← hy]
  exact (ae_map_iff measurable_fst.aemeasurable
    (((isOpen_ne_fun hL.matrix_det continuous_const).inter
      (isOpen_ne_fun hD.norm continuous_const)).measurableSet)).mpr (hr.and he)

end PriceEntropy.BlockLaw
