module

public import Application.GaussianMarginal
public import Application.RoutedBlock
public import Application.EndpointInformation
import Reusable.MeasureTheory.EntropyMixture

/-!
# Finite Gaussian input laws for the single-block argument

Each occupied direction label pools one or more atoms. The full point
density and the joint density for every label are finite Gaussian sums.
Their normal projections are finite Gaussian sums in one column. Absolute
entropy integrability follows for all three, using only the component
Gaussian entropy integral. The endpoint references can be arbitrary
positive probability densities whose product dominates the point law
up to a finite factor.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy

variable {K α ι : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "EndPt" => (V × V) →ₗ[ℝ] V

private theorem int_one {σ : ℝ} (hs : 0 < σ) (z : V) :
    Integrable (gaussianColumn σ z) :=
  integrable_of_integral_eq_one (integral_gaussianColumn hs z)

private theorem log_one {σ : ℝ} (hs : 0 < σ) (z : V) :
    Integrable (fun x => gaussianColumn σ z x * log (gaussianColumn σ z x)) :=
  (integral_radialGaussian_mul_log z hs).1

private theorem log_two {σ : ℝ} (hs : 0 < σ) (z : Y) :
    Integrable (fun y => gaussianColumns σ z y * log (gaussianColumns σ z y)) :=
  integrable_mul_log_mul_prod (int_one hs z.1) (int_one hs z.2)
    (log_one hs z.1) (log_one hs z.2)

/-- A pair of independent translated Gaussian columns has total mass one. -/
theorem integral_gaussianColumns {σ : ℝ} (hs : 0 < σ) (z : Y) :
    (∫ y, gaussianColumns σ z y) = 1 := by
  change (∫ y : Y, gaussianColumn σ z.1 y.1 * gaussianColumn σ z.2 y.2
    ∂volume.prod volume) = 1
  rw [integral_prod_mul, integral_gaussianColumn hs, integral_gaussianColumn hs, mul_one]

/-- Pushing a finite mixture onto an orthogonal endpoint yields the
mixture at the projected centers, with unchanged weights and variance.
Swap the two endpoints to obtain the other marginal. -/
theorem map_gaussianColumns_endpoint {σ : ℝ} (hs : 0 < σ) {X C : EndPt}
    (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    (z : α → Y) {s : Finset α} {w : α → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) :
    (volume.withDensity fun y =>
      ENNReal.ofReal (∑ a ∈ s, w a * gaussianColumns σ (z a) y)).map X =
    volume.withDensity (fun x => ENNReal.ofReal (∑ a ∈ s, w a * gaussianColumn σ (X (z a)) x)) := by
  let e := (LinearEquiv.ofBijective (X.prod C)
    (orthogonal_endpoints_bijective ho)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hv : MeasurePreserving e.symm (volume.prod volume) volume :=
    MeasurePreserving.symm e (volume_preserving_prod_of_norm_sq ho)
  have hx (x t : V) : X (e.symm (x,t)) = x := congrArg Prod.fst (e.apply_symm_apply (x,t))
  have hc (x t : V) : C (e.symm (x,t)) = t := congrArg Prod.snd (e.apply_symm_apply (x,t))
  let f := fun y => ∑ a ∈ s, w a * gaussianColumns σ (z a) y
  have fi : Integrable f := integrable_finsetSum _ fun a _ =>
    (integrable_of_integral_eq_one (integral_gaussianColumns hs (z a))).const_mul _
  have fn (y : Y) : 0 ≤ f y := sum_nonneg fun a ha =>
    mul_nonneg (hw a ha) (mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _)).le
  refine (hv.map_withDensity_fst X.continuous_of_finiteDimensional.measurable hx fi fn).trans ?_
  congr 1
  funext x
  unfold f
  simp only [gaussianColumns_endpoints ho, hx, hc, ← mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_gaussianColumn hs, mul_one]
  · intro a _
    exact (int_one hs (C (z a))).const_mul _

variable [Fintype α] [Fintype ι] [DecidableEq ι]

/-- A normalized finite law on atoms, with occupied direction labels and
isotropic Gaussian noise, induces a block law with exactly the pooled
posterior. The geometric fields are those for the unsmoothed directions.
No logarithmic integrability or posterior hypothesis is required. -/
theorem exists_gaussianBlock (w : α → ℝ) (z : α → Y) (t : α → ι)
    (u : ι → V) (X C : EndPt) (b c : V → ℝ) {σ D M B : ℝ}
    (hw : ∀ a, 0 < w a) (h1 : ∑ a, w a = 1) (ht : Function.Surjective t)
    (hs : 0 < σ) (hD : 1 ≤ D) (hu : ∀ i, ‖u i‖ = 1)
    (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    (hl : ∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) X)|)
    (hr : ∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) C)|)
    (hb : ∀ x, 0 < b x) (hc : ∀ x, 0 < c x)
    (hb1 : (∫ x, b x) = 1) (hc1 : (∫ x, c x) = 1)
    (hdom : ∀ y, (∑ a, w a * gaussianColumns σ (z a) y) ≤ B * (b (X y) * c (C y))) :
    ∃ P : BlockLaw K ι, P.M = M ∧ P.D = D ∧ P.u = u ∧ P.X = X ∧ P.C = C ∧
      P.b = b ∧ P.c = c ∧ P.f = (fun y => ∑ a, w a * gaussianColumns σ (z a) y) ∧
      ∀ i y, P.f y * P.p y i = ∑ a with t a = i, w a * gaussianColumns σ (z a) y := by
  let k := fun a y => w a * gaussianColumns σ (z a) y
  let S := fun i => univ.filter fun a => t a = i
  let q := fun i y => ∑ a ∈ S i, k a y
  let f := fun y => ∑ a, k a y
  let p := fun y i => q i y / f y
  have hS (i : ι) : (S i).Nonempty := by
    obtain ⟨a,ha⟩ := ht i
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have km (a : α) : Measurable (k a) :=
    measurable_const.mul (((measurable_gaussianColumn σ (z a).1).comp measurable_fst).mul
      ((measurable_gaussianColumn σ (z a).2).comp measurable_snd))
  have kp (a : α) (y : Y) : 0 < k a y :=
    mul_pos (hw a) (mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _))
  have ki (a : α) : Integrable (k a) :=
    (integrable_of_integral_eq_one (integral_gaussianColumns hs (z a))).const_mul _
  have fm : Measurable f := measurable_fun_sum _ (fun a _ => km a)
  have fp (y : Y) : 0 < f y :=
    sum_pos (fun a _ => kp a y) (nonempty_of_sum_ne_zero (h1.trans_ne one_ne_zero))
  have fi : Integrable f := integrable_finsetSum _ (fun a _ => ki a)
  have f1 : (∫ y, f y) = 1 := by
    refine (integral_finsetSum _ (fun a _ => ki a)).trans ?_
    simp only [k, integral_const_mul, integral_gaussianColumns hs, mul_one, h1]
  have pm : Measurable p := Measurable.of_eval fun i =>
    (measurable_fun_sum (S i) (fun a _ => km a)).div fm
  have pn (y : Y) (i : ι) : 0 ≤ p y i :=
    div_nonneg (sum_nonneg fun a _ => (kp a y).le) (fp y).le
  have p1 (y : Y) : ∑ i, p y i = 1 := by
    simp only [p,q,S,← sum_div,sum_fiberwise]
    exact div_self (fp y).ne'
  have he (i : ι) (y : Y) : f y * p y i = ∑ a ∈ S i, w a * gaussianColumns σ (z a) y :=
    mul_div_cancel₀ _ (fp y).ne'
  have hlog (s : Finset α) :
      Integrable (fun y => (∑ a ∈ s, k a y) * log (∑ a ∈ s, k a y)) :=
    integrable_mul_log_finsetSum (fun a _ => ki a) (fun a _ => ae_of_all _ fun y => (kp a y).le)
      (fun a _ => integrable_mul_log_const_mul
        (integrable_of_integral_eq_one (integral_gaussianColumns hs (z a))) (log_two hs (z a)) (w a))
  have jlog (i : ι) : Integrable (fun y => f y * p y i * log (f y * p y i)) := by
    simp_rw [he i]
    exact hlog (S i)
  let g := graphMarginal u f p
  have ge (i : ι) (x : V) : g i x =
      ∑ a ∈ S i, w a * gaussianColumn σ (offset (u i) (z a)) x :=
    graphMarginal_gaussian hs i (hu i) (he i) x
  have gp (i : ι) (x : V) : 0 < g i x := by
    rw [ge]
    exact sum_pos (fun a _ => mul_pos (hw a) (gaussianColumn_pos hs _ _)) (hS i)
  have gi (i : ι) : Integrable (g i) ∧ (∫ x, g i x) = ∫ y, q i y := by
    unfold g graphMarginal
    rw [funext (he i)]
    exact offsetMarginal_mass (hu i) (integrable_finsetSum _ (fun a _ => ki a))
  have g1 : (∑ i, ∫ x, g i x) = 1 := by
    simp_rw [fun i => (gi i).2]
    rw [← integral_finsetSum _ (fun i _ => show Integrable (q i) from
      integrable_finsetSum _ (fun a _ => ki a))]
    simp only [q,S,sum_fiberwise]
    exact f1
  have glog (i : ι) : Integrable (fun x => g i x * log (g i x)) := by
    simp_rw [ge i]
    let v := fun a => offset (u i) (z a)
    exact integrable_mul_log_finsetSum (s := S i)
      (f := fun a x => w a * gaussianColumn σ (v a) x)
      (fun a _ => (int_one hs (v a)).const_mul _)
      (fun a _ => ae_of_all _ fun x => (mul_pos (hw a) (gaussianColumn_pos hs _ x)).le)
      (fun a _ => integrable_mul_log_const_mul (int_one hs (v a)) (log_one hs (v a)) _)
  have bi := integrable_of_integral_eq_one hb1
  have ci := integrable_of_integral_eq_one hc1
  have ilog := integrable_mul_log_div_of_le_const_mul fi (endpoint_product_mass ho bi ci).1
    (ae_of_all _ fun y => (fp y).le) (ae_of_all _ fun y => (mul_pos (hb _) (hc _)).le)
    (ae_of_all _ hdom)
  have h : BlockReference M u X C g b c :=
    ⟨hu,ho,hl,hr,gp,hb,hc,fun i => (gi i).1,bi,ci,g1,hb1,hc1⟩
  exact ⟨⟨M,D,u,X,C,b,c,f,p,h,fi,fp,f1,pn,p1,pm,jlog,glog,hlog univ,ilog,hD⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,he⟩

/-- The actual conditional mixture yields the two marginal densities
appearing in mutual information. This specializes the block construction
to endpoint references with the original weights. Only finite atom,
scale and geometric hypotheses are needed. -/
theorem exists_gaussianBlock_actual (w : α → ℝ) (z : α → Y) (t : α → ι)
    (u : ι → V) (X C : EndPt) {σ D M : ℝ}
    (hw : ∀ a, 0 < w a) (h1 : ∑ a, w a = 1) (ht : Function.Surjective t)
    (hs : 0 < σ) (hD : 1 ≤ D) (hu : ∀ i, ‖u i‖ = 1)
    (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    (hl : ∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) X)|)
    (hr : ∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) C)|) :
    ∃ P : BlockLaw K ι,
      let μ := volume.withDensity fun y => ENNReal.ofReal (P.f y)
      P.M = M ∧ P.D = D ∧ P.u = u ∧ P.X = X ∧ P.C = C ∧
      P.b = (fun x => ∑ a, w a * gaussianColumn σ (X (z a)) x) ∧
      P.c = (fun x => ∑ a, w a * gaussianColumn σ (C (z a)) x) ∧
      P.f = (fun y => ∑ a, w a * gaussianColumns σ (z a) y) ∧
      (∀ i y, P.f y * P.p y i = ∑ a with t a = i, w a * gaussianColumns σ (z a) y) ∧
      μ.map P.X = volume.withDensity (fun x => ENNReal.ofReal (P.b x)) ∧
      μ.map P.C = volume.withDensity (fun x => ENNReal.ofReal (P.c x)) ∧
      InformationTheory.klDiv (μ.map (fun y => (P.X y, P.C y))) ((μ.map P.X).prod (μ.map P.C)) =
        ENNReal.ofReal (∫ y, P.f y * log (P.f y / (P.b (P.X y) * P.c (P.C y)))) := by
  obtain ⟨hb,hc,hb1,hc1,B,hdom⟩ := gaussianColumns_cover hs ho z hw hw hw h1 h1
  obtain ⟨P,hM',hD',hu',hX,hC,hb',hc',hf,hp⟩ :=
    exists_gaussianBlock w z t u X C _ _ hw h1 ht hs hD hu ho hl hr hb hc hb1 hc1 hdom
  let μ := volume.withDensity fun y => ENNReal.ofReal (P.f y)
  have hw' : ∀ a ∈ univ, 0 ≤ w a := fun a _ => (hw a).le
  have hx : μ.map P.X = volume.withDensity (fun x => ENNReal.ofReal (P.b x)) := by
    unfold μ
    rw [hf,hb',hX]
    exact map_gaussianColumns_endpoint hs ho z hw'
  have hc'' : μ.map P.C = volume.withDensity (fun x => ENNReal.ofReal (P.c x)) := by
    unfold μ
    rw [hf,hc',hC]
    exact map_gaussianColumns_endpoint hs (X := C) (C := X)
      (fun y => (add_comm _ _).trans (ho y)) z hw'
  refine ⟨P,hM',hD',hu',hX,hC,hb',hc',hf,hp,hx,hc'',?_⟩
  rw [hx,hc'']
  exact (P.ref.endpoint_klDiv P.int P.pos P.mass P.endpointLog).2

end PriceEntropy
