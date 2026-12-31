module

public import Application.GaussianStep
import Application.GaussianCross
import Reusable.InformationTheory.MixtureCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the strict conditional Gaussian bound

All likelihood and selected score integrals are justified here for
unbounded past spaces, without lower bounds on the posterior weights.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

universe u v w

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "EndPt" => (V × V) →ₗ[ℝ] V

section
variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : Ω → α → ℝ} {σ : ℝ}

omit [MeasurableSpace Ω] in
private theorem prob_le_one (hp0 : ∀ x a, 0 < p x a) (hp1 : ∀ x, ∑ a, p x a = 1)
    (x : Ω) (a : α) : p x a ≤ 1 :=
  (single_le_sum (s := univ) (fun b _ => (hp0 x b).le) (mem_univ a)).trans_eq (hp1 x)

private theorem measurable_columns (σ : ℝ) (z : Y) : Measurable (gaussianColumns σ z) := by
  unfold gaussianColumns gaussianColumn radialGaussian
  fun_prop

private theorem selected_int {z : α → Y} {n : ℕ} (s : Finset α) (l : Fin n → ℝ)
    {g : Ω × Y → Fin n} (hg : Measurable g)
    (hp : Measurable p) (hp0 : ∀ x a, 0 < p x a) (hp1 : ∀ x, ∑ a, p x a = 1)
    (hs : 0 < σ) :
    Integrable (fun a : Ω × Y =>
      (∑ i ∈ s, p a.1 i * gaussianColumns σ (z i) a.2) * l (g a)) (μ.prod volume) := by
  have hq (i : α) : Integrable (fun a : Ω × Y => p a.1 i * gaussianColumns σ (z i) a.2)
      (μ.prod volume) := by
    have hi := integrable_of_integral_eq_one (integral_gaussianColumns hs (z i))
    apply (hi.comp_snd μ).bdd_mul (c := 1) ((hp.eval (a := i)).comp measurable_fst).aestronglyMeasurable
    filter_upwards with a
    change ‖p a.1 i‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_pos (hp0 _ _)]
    exact prob_le_one hp0 hp1 _ _
  apply (integrable_finsetSum s (fun i _ => hq i)).mul_bdd (c := ∑ k, ‖l k‖)
    ((measurable_of_finite l).comp hg).aestronglyMeasurable
  exact ae_of_all _ fun a => single_le_sum (fun k _ => norm_nonneg (l k)) (mem_univ (g a))

private theorem normalized_log_int {z : α → Y}
    (s : Finset α) (hne : s.Nonempty)
    (hp : Measurable p) (hp0 : ∀ x a, 0 < p x a) (hp1 : ∀ x, ∑ a, p x a = 1)
    (hs : 0 < σ) :
    let q := fun (x : Ω) y => ∑ i ∈ s, p x i * gaussianColumns σ (z i) y
    Integrable (fun a : Ω × Y => q a.1 a.2 * log (q a.1 a.2 / ∑ i ∈ s, p a.1 i))
      (μ.prod volume) := by
  classical
  intro q
  let d := fun x i => if i ∈ s then p x i else 0
  let m := fun x => ∑ i ∈ s, p x i
  have hm (x) : 0 < m x := sum_pos (fun i _ => hp0 x i) hne
  have me : Measurable m := Finset.measurable_fun_sum _ fun i _ => hp.eval
  have md : Measurable d := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ s
    · simp only [d,ite_eq_left h]; exact hp.eval
    · simp only [d,ite_eq_right h]; exact measurable_const
  have h0 (x i) : 0 ≤ d x i := by unfold d; split <;> first | exact (hp0 _ _).le | exact le_rfl
  have h1 (x i) : d x i ≤ 1 := by
    unfold d
    split
    · exact prob_le_one hp0 hp1 _ _
    · exact zero_le_one
  have ht (x) : ∑ i, d x i / m x = 1 := by
    rw [← sum_div, show ∑ i, d x i = m x by simp [d,m], div_self (hm x).ne']
  have hi := integrable_mixture_mul_log_mixture (μ := μ)
    (fun i => measurable_columns σ (z i)) (fun i => measurable_columns σ (z i))
    (fun j y => mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _))
    (fun i j => integrable_gaussianColumns_log hs (z i) (z j))
    md h0 h1 (v := fun x i => d x i / m x)
    (Measurable.of_eval fun i => (md.eval (a := i)).div me)
    (fun x i => div_nonneg (h0 _ _) (hm x).le) ht
  refine hi.congr (ae_of_all _ fun a => ?_)
  simp only [q,d,div_mul_eq_mul_div,← sum_div,ite_mul,zero_mul,← sum_filter,m,
    show univ.filter (fun i => i ∈ s) = s by ext; simp]

private theorem point_endpoint_log_int {z : α → Y} {X C : EndPt}
    {v r : Ω → α → ℝ}
    (hp : Measurable p) (hp0 : ∀ x a, 0 < p x a) (hp1 : ∀ x, ∑ a, p x a = 1)
    (hv : Measurable v) (hv0 : ∀ x a, 0 < v x a) (hv1 : ∀ x, ∑ a, v x a = 1)
    (hr : Measurable r) (hr0 : ∀ x a, 0 < r x a) (hr1 : ∀ x, ∑ a, r x a = 1)
    (hs : 0 < σ)
    (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) :
    let f := fun (x : Ω) y => ∑ a, p x a * gaussianColumns σ (z a) y
    let L := fun (x : Ω) y => ∑ a, v x a * gaussianColumn σ (X (z a)) (X y)
    let R := fun (x : Ω) y => ∑ a, r x a * gaussianColumn σ (C (z a)) (C y)
    Integrable (fun a : Ω × Y => f a.1 a.2 * log (f a.1 a.2)) (μ.prod volume) ∧
    Integrable (fun a : Ω × Y =>
      f a.1 a.2 * log (f a.1 a.2 / (L a.1 a.2 * R a.1 a.2))) (μ.prod volume) := by
  intro f L R
  let φ := fun i => gaussianColumns σ (z i)
  let ψ := fun i : α × α => fun y =>
    gaussianColumn σ (X (z i.1)) (X y) * gaussianColumn σ (C (z i.2)) (C y)
  let d := fun x (i : α × α) => v x i.1 * r x i.2
  have hφ (i : α) : Measurable (φ i) := measurable_columns σ (z i)
  have hψ (i : α × α) : Measurable (ψ i) := by
    have hx := X.continuous_of_finiteDimensional
    have hc := C.continuous_of_finiteDimensional
    unfold ψ gaussianColumn radialGaussian
    fun_prop
  have hfi := integrable_mixture_mul_log_mixture (μ := μ) hφ hφ
    (fun j y => mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _))
    (fun i j => integrable_gaussianColumns_log hs (z i) (z j))
    hp (fun x i => (hp0 x i).le) (prob_le_one hp0 hp1) hp (fun x i => (hp0 x i).le) hp1
  refine ⟨hfi,?_⟩
  have hd (x) : ∑ i, d x i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [d,← mul_sum,hr1,mul_one,hv1]
  have hji := integrable_mixture_mul_log_mixture (μ := μ) hφ hψ
    (fun j y => mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _))
    (fun i j => integrable_gaussianColumns_endpoints_log hs ho (z i) _ _)
    hp (fun x i => (hp0 x i).le) (prob_le_one hp0 hp1)
    (Measurable.of_eval fun i => (hv.eval (a := i.1)).mul (hr.eval (a := i.2)))
    (fun x i => (mul_pos (hv0 _ _) (hr0 _ _)).le) hd
  refine (hfi.sub hji).congr (ae_of_all _ ?_)
  intro a
  have hne : (univ : Finset α).Nonempty := by
    by_contra h
    have he := hp1 a.1
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at he
    exact zero_ne_one he
  have hf : 0 < f a.1 a.2 := sum_pos (fun i _ => mul_pos (hp0 _ _)
    (mul_pos (gaussianColumn_pos hs _ _) (gaussianColumn_pos hs _ _))) hne
  have hl : 0 < L a.1 a.2 := sum_pos (fun i _ => mul_pos (hv0 _ _) (gaussianColumn_pos hs _ _)) hne
  have hr' : 0 < R a.1 a.2 := sum_pos (fun i _ => mul_pos (hr0 _ _) (gaussianColumn_pos hs _ _)) hne
  have he : (∑ i, d a.1 i * ψ i a.2) = L a.1 a.2 * R a.1 a.2 := by
    rw [Fintype.sum_prod_type]
    unfold d ψ L R
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  change f a.1 a.2 * log (f a.1 a.2) - f a.1 a.2 * log (∑ i, d a.1 i * ψ i a.2) = _
  dsimp only
  rw [he, log_div hf.ne' (mul_pos hl hr').ne', mul_sub]

end

set_option maxHeartbeats 1500000 in
/-- The averaged obstruction for a single coordinate and any probability
law of its past. All entropy terms are finite under the finite Gaussian
hypotheses, even at arbitrarily small posterior weights. The predictor
enters only through the last term and its integrability. -/
theorem gaussian_step_average {W : ℕ → Finset (Y → ℝ)} (hW : SliceLists W) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ j ≥ N, ∀ D : ℝ, N ≤ D →
      ∀ {ι : Type u} [Fintype ι] [Nonempty ι] [DecidableEq ι]
        (u : ι → V), (∀ i, ‖u i‖ = 1) →
      ∃ (n : ℕ) (w : Fin n → Y → ℝ) (B : Fin n → Mat),
        (∀ k, w k ∈ W j ∧ (B k).det = 1 ∧
          ‖(B k).toEuclideanLin.toContinuousLinearMap‖ ≤ exp (10 * D)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {α : Type w} [Fintype α]
        (z : α → Y) (t : α → ι), Function.Surjective t →
      ∀ (X C : EndPt) (σ M : ℝ), 0 < σ → M - D ≤ -(N : ℝ) →
        (∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) →
        (∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) X)|) →
        (∀ i, exp (-M) ≤ |LinearMap.det (endpointAlong (u i) C)|) →
      ∀ (p v r : Ω → α → ℝ), Measurable p → Measurable v → Measurable r →
        (∀ x a, 0 < p x a) → (∀ x, ∑ a, p x a = 1) →
        (∀ x a, 0 < v x a) → (∀ x, ∑ a, v x a = 1) →
        (∀ x a, 0 < r x a) → (∀ x, ∑ a, r x a = 1) →
      ∃ g : Ω × Y → Fin n, Measurable g ∧
        Measurable (fun a : (Ω × Y) × Y => w (g a.1) (leftColumns (B (g a.1)) a.2)) ∧
        ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → ι → V),
          let m := fun x i => ∑ a with t a = i, p x a
          let q := fun x i y => ∑ a with t a = i, p x a * gaussianColumns σ (z a) y
          let f := fun x y => ∑ a, p x a * gaussianColumns σ (z a) y
          let L := fun x y => ∑ a, v x a * gaussianColumn σ (X (z a)) (X y)
          let R := fun x y => ∑ a, r x a * gaussianColumn σ (C (z a)) (C y)
          let A := fun x y => ∑ i, q x i y *
            log (sliceC (u i) (w (g (x,y)) ∘ leftColumns (B (g (x,y)))))
          let H := (Module.finrank ℝ V : ℝ) / 2 * (log (2 * π) + 2 * log σ + 1)
          let E := fun x => ∑ a, p x a * ((‖offset (u (t a)) (z a) - b x (t a)‖ / σ) ^ 2 / 2)
          let J := fun x => ∑ i, ∫ y, q x i y * log (q x i y / m x i)
          let S := fun x => ∫ y, A x y
          let F := fun x => ∫ y, f x y * log (f x y)
          let I := fun x => ∫ y, f x y * log (f x y / (L x y * R x y))
          Integrable J μ ∧ Integrable S μ ∧ Integrable F μ ∧ Integrable I μ ∧
          (Integrable E μ → δ ≤ (∫ x, J x ∂μ) + (∫ x, S x ∂μ) + H -
            (∫ x, F x ∂μ) / 2 + (∫ x, I x ∂μ) + ∫ x, E x ∂μ) := by
  obtain ⟨N,δ,hδ,h⟩ := gaussian_step.{u,v,w} hW
  refine ⟨N,δ,hδ,?_⟩
  intro j hj D hD ι _ _ _ u hu
  obtain ⟨n,w,B,hB,hw⟩ := h j hj D hD u hu
  refine ⟨n,w,B,hB,?_⟩
  intro Ω _ α _ z t ht X C σ M hσ hM ho hl hr p v r hp hv hr' hp0 hp1 hv0 hv1 hr0 hr1
  obtain ⟨g,hg,hm,he⟩ := hw z t ht X C σ M hσ hM ho hl hr p v r hp hp0 hp1 hv0 hv1 hr0 hr1
  refine ⟨g,hg,hm,?_⟩
  intro μ _ b m q f L R A H E J S F I
  have hJ : Integrable J μ := by
    refine integrable_finsetSum _ fun i _ => ?_
    obtain ⟨a,ha⟩ := ht i
    exact (normalized_log_int (μ := μ) (z := z) (univ.filter fun a => t a = i)
      ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩⟩ hp hp0 hp1 hσ).integral_prod_left
  have hS : Integrable S μ := by
    have hi : Integrable (fun a : Ω × Y => A a.1 a.2) (μ.prod volume) :=
      integrable_finsetSum _ fun i _ => selected_int (z := z) (univ.filter fun a => t a = i)
        (fun k => log (sliceC (u i) (w k ∘ leftColumns (B k)))) hg hp hp0 hp1 hσ
    exact hi.integral_prod_left
  obtain ⟨hfi,hii⟩ := point_endpoint_log_int (μ := μ) (z := z) hp hp0 hp1 hv hv0 hv1 hr' hr0 hr1 hσ ho
  have hF : Integrable F μ := hfi.integral_prod_left
  have hI : Integrable I μ := hii.integral_prod_left
  refine ⟨hJ,hS,hF,hI,?_⟩
  intro hE
  have h0 : Integrable (fun _ : Ω => H) μ := integrable_const _
  have hstep (x : Ω) : δ ≤ J x + S x + H - F x / 2 + I x + E x :=
    (he x (b x)).2.2.2.2
  have hA := (hJ.add hS).add h0
  have hT := hA.sub (hF.div_const 2)
  have hb := integral_mono (integrable_const δ) ((hT.add hI).add hE) hstep
  erw [integral_add (hT.add hI) hE, integral_add hT hI, integral_sub hA (hF.div_const 2),
    integral_add (hJ.add hS) h0, integral_add hJ hS, integral_div, integral_const,
    integral_const, probReal_univ, one_smul, one_smul] at hb
  exact hb

end PriceEntropy
