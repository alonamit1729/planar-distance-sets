module

public import Application.ArrayNormalization
public import Reusable.MeasureTheory.ProductLimit

/-!
# Product law of the graph projection in §3.4

The comparison in (3.10) acts on ordered graph labels. A recorded
sample may include more than the label. Test its graph projection only,
and identify the independent term with the observed single marginal
by integrating the true tangent density. Any measurable recoding of the
graph is allowed, depending on the row.
-/

public section

open MeasureTheory Real Filter Topology Finset BoundedContinuousFunction

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

variable {ι : Type*} [Fintype ι] (P : BlockLaw K ι)

private theorem point_formula (g : Y → ℝ) :
    (∫ y, g y ∂(P.pointLaw : Measure Y)) = ∫ y, P.f y * g y := by
  change (∫ y, g y ∂volume.withDensity (fun y => ENNReal.ofReal (P.f y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ P.int.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.pos _).le, smul_eq_mul]

/-- A bounded test of the sampled graph has its single-graph expectation
against the actual marginal density. This allows repetitions among labels. -/
theorem single_graph_test (F : ι → V → ℝ) (hF : ∀ i, Measurable (F i))
    (hb : ∀ i s, |F i s| ≤ 1) :
    (∫ y, ∑ i, P.p y i * F i (offset (P.u i) y) ∂(P.pointLaw : Measure Y)) =
    ∑ i, ∫ s, graphMarginal P.u P.f P.p i s * F i s := by
  have hq (i : ι) : Integrable (fun y => P.f y * P.p y i) := by
    refine P.int.mono' (P.int.aemeasurable.mul
      (P.meas.eval (a := i)).aemeasurable).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (P.pos y).le (P.nonneg y i))]
    exact mul_le_of_le_one_right (P.pos y).le
      ((single_le_sum (fun k _ => P.nonneg y k) (mem_univ i)).trans_eq (P.prob y))
  have h (i : ι) := offsetMarginal_test (P.ref.unit i) (hq i)
    (fun y => mul_nonneg (P.pos y).le (P.nonneg y i)) (g := F i)
    ((P.ref.graph_int i).mul_bdd (hF i).aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hb i s))
  rw [P.point_formula]
  simp only [mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_congr rfl fun i _ => (h i).2

/-- The independent term in the full graph discrepancy factors exactly
into the expectations of the two single tests, with no diagonal deletion. -/
theorem product_graph_test (F G : ι → V → ℝ)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hb : ∀ i s, |F i s| ≤ 1) (hc : ∀ i s, |G i s| ≤ 1) :
    productTestMean (graphMarginal P.u P.f P.p) (fun i k z => F i z.1 * G k z.2) =
      (∫ y, ∑ i, P.p y i * F i (offset (P.u i) y) ∂(P.pointLaw : Measure Y)) *
      (∫ y, ∑ i, P.p y i * G i (offset (P.u i) y) ∂(P.pointLaw : Measure Y)) := by
  rw [P.single_graph_test F hF hb, P.single_graph_test G hG hc, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  let a := graphMarginal P.u P.f P.p
  have he := integral_prod_mul (μ := volume) (ν := volume) (fun s => a i s * F i s) (fun s => a k s * G k s)
  refine Eq.trans ?_ he
  exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)

variable {P}

/-- The tensor test error on the observations is precisely a discrepancy
on the original graph space. -/
theorem Route.graph_discrepancy (R : P.Route) (F G : ι → V → ℝ)
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i))
    (hb : ∀ i s, |F i s| ≤ 1) (hc : ∀ i s, |G i s| ≤ 1) :
    (∫ y, ∑ i, ∑ k, R.weights y i k *
      (F i (offset (P.u i) y) * G k (offset (P.u k) y)) ∂(P.pointLaw : Measure Y)) -
    (∫ y, ∑ i, P.p y i * F i (offset (P.u i) y) ∂(P.pointLaw : Measure Y)) *
    (∫ y, ∑ i, P.p y i * G i (offset (P.u i) y) ∂(P.pointLaw : Measure Y)) =
    R.discrepancy (fun i k z => F i z.1 * G k z.2) := by
  rw [Route.discrepancy, P.product_graph_test F G hF hG hb hc, P.point_formula]
  simp only [pairedTest, mul_sum, ← mul_assoc]

variable {J Ω Γ A : Type*}
  [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [TopologicalSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [HasOuterApproxClosed A]

/-- In any simultaneous weak limits of enlarged paired and single records,
the paired graph projection is a product of two copies of the single graph
projection. Here `d` can be any measurable encoding of a direction label
and its offset. In particular it may use any common affine normalization.
No assumption on the limiting conditional laws or on the comparison
integral for endpoints is needed. -/
theorem NearEquality.graph_product {l : Filter J} [l.NeBot] {j : J → ℕ}
    {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    {W : ℕ → Finset (Y → ℝ)} {Q : ∀ n, BlockLaw K (κ n)} (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (d : ∀ n, κ n → V → A) (hd : ∀ n i, Measurable (d n i))
    {ρ : J → FiniteMeasure Ω} {μ : J → FiniteMeasure Γ}
    {ξ : FiniteMeasure Ω} {ν : FiniteMeasure Γ}
    (hρ : Tendsto ρ l (𝓝 ξ)) (hμ : Tendsto μ l (𝓝 ν))
    {U V' : Ω → A} {T : Γ → A}
    (hU : Continuous U) (hV : Continuous V') (hT : Continuous T)
    (hp : ∀ n (f g : A →ᵇ ℝ),
      (∫ x, f (U x) * g (V' x) ∂(ρ n : Measure Ω)) =
      ∫ y, ∑ i, ∑ k, (r n).weights y i k *
        (f (d n i (offset ((Q n).u i) y)) * g (d n k (offset ((Q n).u k) y)))
        ∂((Q n).pointLaw : Measure Y))
    (hs : ∀ n (f : A →ᵇ ℝ),
      (∫ x, f (T x) ∂(μ n : Measure Γ)) =
      ∫ y, ∑ i, (Q n).p y i * f (d n i (offset ((Q n).u i) y))
        ∂((Q n).pointLaw : Measure Y)) :
    (ξ : Measure Ω).map (fun x => (U x, V' x)) =
      ((ν : Measure Γ).map T).prod ((ν : Measure Γ).map T) := by
  refine FiniteMeasure.map_eq_prod_map_of_tendsto_test hρ hμ hU hV hT hT ?_
  intro f g hf hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(h.limits r).2.2.1 ε hε] with n hn
  let F := fun i s => f (d n i s)
  let G := fun i s => g (d n i s)
  have hF (i) : Measurable (F i) := f.continuous.measurable.comp (hd n i)
  have hG (i) : Measurable (G i) := g.continuous.measurable.comp (hd n i)
  rw [Real.dist_eq, sub_zero, hp n, hs n, hs n,
    (r n).graph_discrepancy F G hF hG (fun _ _ => hf _) (fun _ _ => hg _)]
  exact hn _ (fun i k =>
    ((hF i).comp measurable_fst).mul ((hG k).comp measurable_snd))
    (fun _ _ _ => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hf _))

end PriceEntropy.BlockLaw
