module

public import Application.ScoreAggregation
public import Application.MatchChannel
public import Application.ReferenceRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Direct comparison with a tangent density

Use the normal factor twice, once per occurrence of the uniform reference.
An auxiliary density with the same squared normal factor eliminates the
conditional entropy chain rule at Price v1 (4.9). The comparison uses only
the total integral of that density. The test and kernel can depend on the
first coordinate of the observed pair.
-/

@[expose] public section

open Finset MeasureTheory Real InformationTheory

namespace PriceEntropy

/-- Conditional input cost for a motion, against two independent uniform matches. -/
noncomputable def pairCost {Y : Type*} (S : Finset Y) (P : Y × Y → ℝ) :=
  ∑ ab ∈ S ×ˢ S, P ab * log (P ab / ((S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹))

/-- The comparison with a candidate conditional density on the first output
and a tangent density. `L` denotes the unconditional joint output density. -/
noncomputable def tangentScore (y τ c L φ ε : ℝ) :=
  log y + log τ + log c - (log L + log φ) / 2 - 2 * ε

private theorem cancel_normal {y τ c ρ b φ q F ε : ℝ} (L : ℝ)
    (hy : 0 < y) (hτ : 0 < τ) (hc : 0 < c) (hb : 0 < b) (hφ : 0 < φ)
    (hρ : 0 < ρ) (hF : 0 < F) (hq : 0 < q) (hu : q ≤ exp ε * φ * F * ρ / c) :
    tangentScore y τ c L φ ε - (log (b * φ) - log L) / 2 ≤
      log (y * (τ * ρ ^ 2 / c)) - 2 * log q + log (F ^ 2 / √b * φ) := by
  have h := Real.log_le_log hq hu
  rw [log_div (by positivity) hc.ne', log_mul (by positivity) hρ.ne',
    log_mul (by positivity) hF.ne', log_mul (exp_pos _).ne' hφ.ne', log_exp] at h
  rw [tangentScore, log_mul hb.ne' hφ.ne', log_mul hy.ne' (by positivity),
    log_div (by positivity) hc.ne', log_mul hτ.ne' (by positivity), log_pow,
    log_mul (by positivity) hφ.ne', log_div (by positivity) (by positivity),
    log_pow, log_sqrt hb.le]
  norm_num
  linarith only [h]

variable {X Y G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace X] [Fintype Y] [Fintype G]
  {μ : Measure (X × X)} {S : G → Finset Y} {P : G → Y × Y → ℝ} {m : G → ℝ}
  {A C D U n δ σ R : ℝ} {E : Set (X × X)} {Z : Y → X} {w : X × X → Y → ℝ}
  {ρ c y τ : G → X × X → ℝ}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] in
private theorem floor_sign (hd : 0 < δ) (hw : ∀ u a, 0 ≤ w u a) (u : X × X) :
    0 ≤ floorPower n δ E w u ∧ (u ∈ E → 0 < floorPower n δ E w u) := by
  have hp : 0 ≤ testPower n (w u) :=
    div_nonneg (sum_nonneg fun a _ => rpow_nonneg (hw u a) _) (sq_nonneg _)
  by_cases hu : u ∈ E
  · rw [floorPower, Set.indicator_of_mem hu]
    exact ⟨by positivity, fun _ => by positivity⟩
  · simp [floorPower, hu]

omit [Fintype G] [MeasurableSpace X] in
private theorem support_factors (hs : 0 < σ) (hR : 0 ≤ R) (hd : 0 < δ)
    (hw : ∀ u a, 0 ≤ w u a) (ho : ∀ u ∉ E, ∀ a, w u a = 0)
    (hdist : ∀ u g, ∀ a ∈ S g, w u a ≠ 0 → ‖u.2 - Z a‖ ≤ R)
    (g : G) (u : X × X) (hρ : 0 ≤ ρ g u) (hc : 0 < c g u)
    (hq : 0 < uniformOutput (S g) σ Z w (ρ g) (c g) u) :
    0 < matchMean (S g) (w u) ∧ 0 < ρ g u ∧ 0 < floorPower n δ E w u ∧
    uniformOutput (S g) σ Z w (ρ g) (c g) u ≤
      exp (shiftError σ R u) * gaussianDifference σ u * matchMean (S g) (w u) * ρ g u / c g u := by
  have hu := uniform_smoothing_le hs hR hρ hc u (fun a _ => hw u a) (hdist u g)
  have h := (lt_div_iff₀ hc).mp (lt_of_lt_of_le hq hu)
  rw [zero_mul] at h
  have hf := pos_of_mul_pos_left h hρ
  have hf' := pos_of_mul_pos_right hf (mul_nonneg (exp_pos _).le (gaussianDifference_nonneg hs u))
  have hm : u ∈ E := by
    by_contra h'
    simp [matchMean, ho u h'] at hf'
  exact ⟨hf', pos_of_mul_pos_right h hf.le, (floor_sign hd hw u).2 hm, hu⟩

/-- Direct form of the §4.3 comparison after removal of the floor. For each
positive-mass motion, the conditional channel densities must have unit mass.
The second normalization is that of a tangent test against the squared
normal density. No motion-conditional differential entropy or normal entropy
is assumed to exist. `h₁,h₂` are supplied by (2.5), and the floor and
incidence bounds by (4.8). -/
theorem smoothing_entropy
    (hn : 2 ≤ n) (hs : 0 < σ) (hR : 0 ≤ R) (hd : 0 < δ)
    (hw : ∀ u a, 0 ≤ w u a) (ho : ∀ u ∉ E, ∀ a, w u a = 0)
    (hdist : ∀ u g, ∀ a ∈ S g, w u a ≠ 0 → ‖u.2 - Z a‖ ≤ R)
    (hm : ∀ g, 0 ≤ m g) (hm₁ : ∑ g, m g = 1)
    (hp : ∀ g, 0 < m g → ∀ ab ∈ S g ×ˢ S g, 0 ≤ P g ab)
    (hp₁ : ∀ g, 0 < m g → ∑ ab ∈ S g ×ˢ S g, P g ab = 1)
    (h₁ : (∑ g, m g * log (m g / refMass n (S g))) +
      (∑ g, m g * pairCost (S g) (P g)) ≤ A)
    (h₂ : (∑ g, m g * pairCost (S g) (P g)) ≤ A + C)
    (hρ : ∀ g, 0 < m g → ∀ u, 0 ≤ ρ g u)
    (hc : ∀ g, 0 < m g → ∀ u, 0 < c g u)
    (hy : ∀ g, 0 < m g → ∀ u, 0 < y g u) (hτ : ∀ g, 0 < m g → ∀ u, 0 < τ g u)
    (hk : ∀ g, 0 < m g → ∀ ab ∈ S g ×ˢ S g,
      (∫ u, matchKernel σ Z w (ρ g) (c g) ab u ∂μ) = 1)
    (hv : ∀ g, 0 < m g → (∫ u, y g u * (τ g u * ρ g u ^ 2 / c g u) ∂μ) = 1)
    (hD : 0 < D) (hU : 0 < U) :
    let φ := (gaussianDifference σ : X × X → ℝ)
    let b := floorPower n δ E w
    let p := fun g => matchOutput (S g) (P g) σ Z w (ρ g) (c g)
    let L := fun u => ∑ g, m g * p g u
    let f := fun g u => tangentScore (y g u) (τ g u) (c g u) (L u) (φ u) (shiftError σ R u)
    Integrable (fun u => b u * φ u) μ → (∫ u, b u * φ u ∂μ) ≤ U →
    (∀ g, Integrable (motionTest n δ E w φ (S g)) μ) →
    (∑ g, refMass n (S g) * ∫ u, matchMean (S g) (w u) ^ 2 / √(b u) * φ u ∂μ) ≤ D →
    Integrable (fun u => ∑ g, m g * (p g u * f g u)) μ →
    (∫ u, ∑ g, m g * (p g u * f g u) ∂μ) ≤ 2 * A + C + log D + log U / 2 := by
  intro φ b p L f hiB hBU hti htD hi
  let t := fun g u => matchMean (S g) (w u) ^ 2 / √(b u) * φ u
  have hφ (u) : 0 < φ u := by unfold φ gaussianDifference radialGaussian; positivity
  have hn' : 0 < n := by linarith
  have hL := one_le_log_twice hn
  have hr (g) : 0 ≤ refMass n (S g) := by unfold refMass; positivity
  have ht (g u) : 0 ≤ t g u :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sqrt_nonneg _)) (hφ u).le
  have hb (u) : 0 ≤ b u * φ u := mul_nonneg (floor_sign hd hw u).1 (hφ u).le
  refine aggregate_scores (p := p) (f := f) hm hm₁ hr h₁ h₂ hD ht htD hU hb hiB hBU ?_ hi
  intro g hg
  have hr' : 0 < refMass n (S g) := by
    have hnS : 0 < (S g).card := by
      apply card_pos.mpr
      apply nonempty_iff_ne_empty.mpr
      intro he
      have h := hp₁ g hg
      simp [he] at h
    unfold refMass
    positivity
  obtain ⟨_,hp1,hpn,hq,hiK,hK⟩ :=
    match_channel hs hw (hρ g hg) (hc g hg) (hk g hg) (hp g hg) (hp₁ g hg)
  have hY := hy g hg
  have hT := hτ g hg
  have hC := hc g hg
  have hpos (u) (hu : 0 < p g u) :=
    support_factors (n := n) hs hR hd hw ho hdist g u (hρ g hg u) (hC u) (hq u hu)
  refine ⟨hpn, hp1, fun u hu => mul_pos (hpos u hu).2.2.1 (hφ u), ?_⟩
  have hti' := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr'.ne') (t g)).mp (hti g)
  let v := fun u => y g u * (τ g u * ρ g u ^ 2 / c g u)
  have hvn (u) : 0 ≤ v u := mul_nonneg (hY u).le
    (div_nonneg (mul_nonneg (hT u).le (sq_nonneg _)) (hC u).le)
  have hvi : Integrable v μ := Integrable.of_integral_ne_zero ((hv g hg).trans_ne one_ne_zero)
  let score := fun u => f g u - (log (b u * φ u) - log (L u)) / 2
  have hlog (u) (hu : 0 < p g u) :
      let q := uniformOutput (S g) σ Z w (ρ g) (c g) u
      0 < q ∧ 0 < t g u ∧ 0 < v u ∧ score u ≤ log (v u) - 2 * log q + log (t g u) := by
    obtain ⟨hF,hρ',hb',hu'⟩ := hpos u hu
    refine ⟨hq u hu, mul_pos (div_pos (pow_pos hF _) (sqrt_pos_of_pos hb')) (hφ u),
      mul_pos (hY u) (div_pos (mul_pos (hT u) (pow_pos hρ' _)) (hC u)), ?_⟩
    exact cancel_normal (L u) (hY u) (hT u) (hC u) hb' (hφ u) hρ' hF (hq u hu) hu'
  obtain ⟨H,hHi,hHp,hH⟩ := exists_integrable_log_majorant (f := score) hg hr' hD hpn hp1
    hiK (ht g) hti' hvn hvi (hv g hg).le hlog
  refine ⟨H,hHi,hHp,hH.trans ?_⟩
  rw [mul_assoc 2 (m g)]
  exact add_le_add_left (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hg.le) (by norm_num : (0:ℝ) ≤ 2))
    _) _) _

end PriceEntropy
