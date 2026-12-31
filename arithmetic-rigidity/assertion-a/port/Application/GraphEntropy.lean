module

public import Application.TangentMixture
public import Application.GraphSections
public import Application.MatchMarginal
public import Application.OutputIntegrability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The affine graph entropy comparison

Orthogonal coordinates identify every tangent and normal factor with a copy
of T. At fixed positive motion mass the first observation is an actual mixture
of translated Gaussians. Its distribution is independent of the chosen test.
-/

public section

open MeasureTheory Real Finset InformationTheory

namespace PriceEntropy

variable {X Y T G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {Z : Y → X} {σ R J : ℝ}

private theorem first_log {S : Finset Y} {P : Y × Y → ℝ} {c : X → ℝ}
    (hs : 0 < σ) (hp : ∀ i ∈ S ×ˢ S, 0 ≤ P i)
    (hc : Measurable c) (hJ : ∀ x, |log (c x)| ≤ J)
    (h₁ : (∫ x, firstOutput S P σ Z x) = 1) :
    let Y₀ := firstOutput S P σ Z
    Measurable Y₀ ∧ Integrable (fun x => Y₀ x * (log (Y₀ x) + log (c x))) volume := by
  intro Y₀
  let D := Module.finrank ℝ X
  let B := (2 * π) ^ (-(D : ℝ) / 2) / σ ^ D
  let φ := fun i : Y × Y => fun x => gaussianDifference σ (x,Z i.1)
  have hφ (i) : Measurable (φ i) := (gaussianDifference_measurable σ).comp
    (measurable_id.prodMk measurable_const)
  have hy : Measurable Y₀ :=
    measurable_fun_sum _ fun i _ => measurable_const.mul (hφ i)
  have hn (x) : 0 ≤ Y₀ x :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi) (gaussianDifference_nonneg hs _)
  have hb (x) : Y₀ x ≤ ∑ i ∈ S ×ˢ S, P i * B := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
    change B * exp (-(‖x - Z i.1‖ ^ 2) / (2 * σ ^ 2)) ≤ B
    exact mul_le_of_le_one_right (by unfold B; positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))
  have hi (i : Y × Y) : Integrable (fun x => ‖x‖ ^ 2 * φ i x) volume := by
    let M := 2 * ‖Z i.1‖ ^ 2 + 2 * σ ^ 2
    have hh := (integral_radialGaussian_quadratic (Z i.1) hs).1
    refine (hh.const_mul M).mono_nonneg
      (((measurable_id.norm.pow_const 2).mul (hφ i)).aestronglyMeasurable)
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gaussianDifference_nonneg hs _)) ?_
    refine ae_of_all _ fun x => ?_
    change ‖x‖ ^ 2 * φ i x ≤ M * (φ i x * (1 + (‖x - Z i.1‖ / σ) ^ 2))
    rw [mul_left_comm, mul_comm (φ i x)]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianDifference_nonneg hs _)
    have ht : σ ^ 2 * (‖x - Z i.1‖ / σ) ^ 2 = ‖x - Z i.1‖ ^ 2 := by
      rw [← mul_pow, mul_div_cancel₀ _ hs.ne']
    unfold M
    linarith only [ht, pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x (Z i.1)) 2,
      sq_nonneg (‖x - Z i.1‖ - ‖Z i.1‖), sq_nonneg σ,
      mul_nonneg (sq_nonneg ‖Z i.1‖) (sq_nonneg (‖x - Z i.1‖ / σ))]
  have hiY : Integrable Y₀ volume := integrable_of_integral_eq_one h₁
  have hM : Integrable (fun x => ‖x‖ ^ 2 * Y₀ x) volume := by
    simp only [Y₀, firstOutput, mixtureDensity, mul_sum, mul_left_comm (‖_‖ ^ 2) (P _)]
    exact integrable_finsetSum _ fun i _ => (hi i).const_mul (P i)
  have he := integrable_mul_log_of_bounded_secondMoment (ae_of_all _ hn)
    (ae_of_all _ hb) hiY hM
  have hlog := hiY.mul_bdd hc.log.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hJ x))
  refine ⟨hy, ?_⟩
  simp_rw [mul_add]
  exact he.add hlog

variable [Fintype G] {S : G → Finset Y} {P : G → Y × Y → ℝ} {m : G → ℝ}
  {w : X × X → Y → ℝ} {ρ : G → X × X → ℝ} {c : G → X → ℝ}

private theorem joint_log {H : ℝ}
    (hs : 0 < σ) (hm : ∀ g, 0 ≤ m g) (hp : ∀ g, ∀ i ∈ S g ×ˢ S g, 0 ≤ P g i)
    (hk : ∀ g, ∀ a ∈ S g, Measurable (fun u => w u a * ρ g u / c g u.1))
    (hn : ∀ g, ∀ a ∈ S g, ∀ u, 0 ≤ w u a * ρ g u / c g u.1)
    (hb : ∀ g, ∀ a ∈ S g, ∀ u, w u a * ρ g u / c g u.1 ≤ H)
    (hu : ∀ u g, ∀ a ∈ S g, w u a ≠ 0 → ‖u.2 - Z a‖ ≤ R)
    (h₁ : ∀ g, ∀ a ∈ S g, ∀ x, (∫ y, w (x,y) a * ρ g (x,y) / c g x) = 1) :
    let p := fun g => matchOutput (S g) (P g) σ Z w (ρ g) (fun u => c g u.1)
    let L := fun u => ∑ g, m g * p g u
    Integrable (fun u => L u * log (L u)) (volume.prod volume) := by
  intro p L
  let s : Finset (Σ _ : G, Y × Y) := univ.sigma fun g => S g ×ˢ S g
  have ha (i : Σ _ : G, Y × Y) (hi : i ∈ s) : i.2.1 ∈ S i.1 :=
    (mem_product.mp (mem_sigma.mp hi).2).1
  have h := integrable_output_mul_log (s := s) (p := fun i => m i.1 * P i.1 i.2)
    (k := fun i u => w u i.2.1 * ρ i.1 u / c i.1 u.1) (Z := fun i => Z i.2.1) (R := R) hs
    (fun i hi => mul_nonneg (hm i.1) (hp _ _ (mem_sigma.mp hi).2))
    (fun i hi => hk _ _ (ha i hi)) (fun i hi => hn _ _ (ha i hi)) (fun i hi => hb _ _ (ha i hi))
    (fun i hi u h => hu u _ _ (ha i hi) fun he => h (by rw [he, zero_mul, zero_div]))
    (fun i hi => h₁ _ _ (ha i hi))
  simpa only [s, sum_sigma, L, p, matchOutput, mixtureDensity, matchKernel, mul_sum,
    mul_assoc] using h

variable [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [MeasurableSpace T] [BorelSpace T] [Fintype Y] [DecidableEq Y]

/-- Finite affine graph entropy inequality, preceding the use of the grid bounds
(4.3), (4.6) and the perturbation bound (4.5). The only entropy bounds in the
hypotheses are on the discrete input. The floor and weighted integrals come
directly from Gaussian incidence. All kernel normalizations, finite entropy
and log integrability needed for the conclusion are consequences. -/
theorem graph_entropy {M H n δ A C D U : ℝ} {V : Finset Y} {W : X × X → ℝ}
    {E : Set (X × X)} (e : G → X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (b : G → T) (r : G → X → T → ℝ)
    (hn : 2 ≤ n) (hs : 0 < σ) (hR : 0 ≤ R) (hd : 0 < δ)
    (hm : ∀ g, 0 ≤ m g) (hm₁ : ∑ g, m g = 1)
    (hp : ∀ g, ∀ i ∈ S g ×ˢ S g, 0 ≤ P g i)
    (hp₁ : ∀ g, 0 < m g → ∑ i ∈ S g ×ˢ S g, P g i = 1)
    (h₁ : (∑ g, m g * log (m g / refMass n (S g))) +
      (∑ g, m g * pairCost (S g) (P g)) ≤ A)
    (h₂ : (∑ g, m g * pairCost (S g) (P g)) ≤ A + C)
    (hV : ∀ g, S g ⊆ V) (hg : ∀ g, ∀ a ∈ S g, (e g (Z a)).snd = b g)
    (hW : Measurable W) (hw : ∀ u, 0 ≤ W u) (hu : ∀ u, W u ≤ M)
    (hsupp : ∀ u, W u ≠ 0 → ‖u.2‖ ≤ R)
    (hr : ∀ g x s, r g x s = ∫ t, W (x, (e g).symm (WithLp.toLp 2 (t,s))))
    (hc : ∀ g x, c g x = ∫ s, r g x s ^ 2)
    (hc₀ : ∀ g x, 0 < c g x) (hJ : ∀ g x, |log (c g x)| ≤ J)
    (hD : 0 < D) (hU : 0 < U) :
    let ν := (volume : Measure X).prod (volume : Measure X)
    let w := shiftedTest V Z W
    let ρ := fun g => normalFactor (e g) (b g) (r g)
    let φ := (gaussianDifference σ : X × X → ℝ)
    let B := floorPower n δ E w
    let y := fun g => firstOutput (S g) (P g) σ Z
    let p := fun g => matchOutput (S g) (P g) σ Z w (ρ g) (fun u => c g u.1)
    let L := fun u => ∑ g, m g * p g u
    (∀ g, ∀ a ∈ S g, ∀ u, w u a * ρ g u / c g u.1 ≤ H) →
    (∀ u ∉ E, ∀ a, w u a = 0) →
    Integrable (fun u => B u * φ u) ν → (∫ u, B u * φ u ∂ν) ≤ U →
    (∀ g, Integrable (motionTest n δ E w φ (S g)) ν) →
    (∑ g, refMass n (S g) * ∫ u, matchMean (S g) (w u) ^ 2 / √(B u) * φ u ∂ν) ≤ D →
    Integrable (fun u => L u * log (L u)) ν ∧
    (∀ g, 0 < m g → Integrable (fun x => y g x * (log (y g x) + log (c g x))) volume) ∧
    (∑ g, m g * ∫ x, y g x * (log (y g x) + log (c g x))) -
      (∫ u, L u * log (L u) ∂ν) / 2 ≤
      2 * A + C + log D + log U / 2 + tangentError (Module.finrank ℝ X) σ R := by
  intro ν w ρ φ B y p L hH ho hBi hBU hti htD
  have sec (g) := graph_sections hs (e g) (b g) W (r g) (c g) hW hw hu hsupp
    (hr g) (hc g) (hc₀ g)
  have hnρ (g) : ∀ u, 0 ≤ ρ g u := (sec g).2.1
  have hmc (g) := (sec g).2.2.1
  have hw' (u a) : 0 ≤ w u a := by
    unfold w shiftedTest
    split
    · exact hw _
    · exact le_rfl
  have hdist (u g a) (ha : a ∈ S g) (h : w u a ≠ 0) : ‖u.2 - Z a‖ ≤ R := by
    rw [show w u a = W (u.1, u.2 - Z a) from ite_eq_left (hV g ha)] at h
    exact hsupp (u.1, u.2 - Z a) h
  have hkm (g a) (_ : a ∈ S g) : Measurable (fun u => w u a * ρ g u / c g u.1) :=
    ((measurable_shiftedTest V Z hW a).mul (sec g).1).div ((hmc g).comp measurable_fst)
  have hkn (g a) (_ : a ∈ S g) (u) : 0 ≤ w u a * ρ g u / c g u.1 :=
    div_nonneg (mul_nonneg (hw' u a) (hnρ g u)) (hc₀ g _).le
  have hk₁ (g a) (ha : a ∈ S g) (x) : (∫ z, w (x,z) a * ρ g (x,z) / c g x) = 1 := by
    simp only [w, shiftedTest, ite_eq_left (hV g ha)]
    exact (sec g).2.2.2.1 (Z a) (hg g a ha) x
  have hL : Integrable (fun u => L u * log (L u)) ν :=
    joint_log hs hm hp hkm hkn hH hdist hk₁
  have marg (g) (h : 0 < m g) := match_marginal (Z := Z) hs hw' (hnρ g) (hc₀ g)
    (hp g) (hp₁ g h) (hkm g) (hk₁ g)
  have hy (g) (h : 0 < m g) :=
    first_log hs (hp g) (hmc g) (hJ g) (marg g h).2.1
  let τ := fun g (u : X × X) => gaussianDifference σ (tangentMap (e g) u.1, tangentMap (e g) u.2)
  have hτ (g u) : 0 < τ g u := by unfold τ gaussianDifference radialGaussian; positivity
  have hτm (g) : Measurable (τ g) := by
    have he := (tangentMap (e g)).continuous.measurable
    exact (gaussianDifference_measurable σ).comp
      ((he.comp measurable_fst).prodMk (he.comp measurable_snd))
  have hv (g) (h : 0 < m g) :
      (∫ u, y g u.1 * (τ g u * ρ g u ^ 2 / c g u.1) ∂ν) = 1 := by
    refine integral_prod_mul_of_integral_eq_one (p := y g)
      (k := fun x z => τ g (x,z) * ρ g (x,z) ^ 2 / c g x) (marg g h).2.1
      (ae_of_all _ (sec g).2.2.2.2) ?_ ?_
    · exact (((hy g h).1.comp measurable_fst).mul
        (((hτm g).mul ((sec g).1.pow_const 2)).div ((hmc g).comp measurable_fst))).aestronglyMeasurable
    · exact ae_of_all _ fun u => mul_nonneg ((marg g h).1 u.1).le
        (div_nonneg (mul_nonneg (hτ g u).le (sq_nonneg _)) (hc₀ g _).le)
  let a := fun g (u : X × X) => log (y g u.1) + log (c g u.1)
  let t := fun g => tangentTerm (e g) σ R
  let f := fun g u => tangentScore (y g u.1) (τ g u) (c g u.1) (L u) (φ u) (shiftError σ R u)
  refine ⟨hL, fun g h => (hy g h).2,
    remove_tangent_term (p := p) (a := a) (t := t) (f := f) hm hm₁ ?_ hL ?_ ?_⟩
  · intro g h
    obtain ⟨hi,he⟩ := (marg g h).2.2.2 (fun x => log (y g x) + log (c g x))
      ((hy g h).1.log.add (hmc g).log) (hy g h).2
    exact ⟨hi,he,match_tangent_average (e g) hs hR (hp g) (hp₁ g h) (hkm g) (hkn g)
      (hk₁ g) (fun u => hdist u g)⟩
  · intro g u
    unfold f a t τ φ tangentScore tangentTerm
    ring
  · exact smoothing_entropy (y := fun g u => y g u.1) (c := fun g u => c g u.1)
      (τ := τ) hn hs hR hd hw' ho hdist hm hm₁ (fun g _ => hp g) hp₁ h₁ h₂
      (fun g _ => hnρ g) (fun g _ u => hc₀ g u.1) (fun g h u => (marg g h).1 u.1)
      (fun g _ => hτ g) (fun g h => (marg g h).2.2.1) hv hD hU hBi hBU hti htD

end PriceEntropy
