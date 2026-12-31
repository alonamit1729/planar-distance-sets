module

public import Application.AffineGrid
public import Application.BlockFactors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite version of (4.10)

One inequality for all admissible block tests, with explicit constant and
the actual conditional fine-label deficit. The spatial incidence input
is retained in the middle geometry assumption.
-/

public section

open MeasureTheory Real Finset

namespace PriceEntropy

private theorem affine_cost {C Q V : ℝ} (hc : 1 ≤ C) (hq : 0 ≤ Q) (hv : 1 ≤ V) :
    let B := testConstant C (V ^ (3 / 2 : ℝ)) * (4 * exp (exp (-Q)) + 1)
    let U := exp (exp (-Q)) + exp (-Q)
    log (80 * C ^ 2) + log B + log U / 2 + 3 * exp (-Q) ≤
      5 * log C + 3 * log V + 35 := by
  intro B U
  have hc' := lt_of_lt_of_le zero_lt_one hc
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have he' := one_le_exp_iff.mpr (exp_pos (-Q)).le
  have h2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hpow {a : ℝ} (ha : 0 < a) {k : ℕ} (h : a ≤ 2 ^ k) : log a ≤ k := by
    refine (log_le_log ha h).trans ?_
    rw [log_pow]
    exact mul_le_of_le_one_right (by positivity) h2
  have hu : log U ≤ 2 := by
    have h : U ≤ 2 * exp (exp (-Q)) := by unfold U; linarith only [he,he']
    refine (log_le_log (by unfold U; positivity) h).trans ?_
    rw [log_mul (by norm_num) (by positivity), log_exp]
    linarith only [h2,he]
  have ht : log (4 * exp (exp (-Q)) + 1) ≤ 4 := by
    have h : 4 * exp (exp (-Q)) + 1 ≤ 5 * exp (exp (-Q)) := by linarith only [he']
    refine (log_le_log (by positivity) h).trans ?_
    rw [log_mul (by norm_num) (by positivity), log_exp]
    have h5 := hpow (by norm_num : (0:ℝ)<5) (k:=3) (by norm_num)
    norm_num at h5
    linarith only [h5,he]
  have hb : log (2 * (1 + V ^ (3/2:ℝ))) ≤ 2 + 3/2 * log V := by
    have h : 2 * (1 + V ^ (3/2:ℝ)) ≤ 2 ^ 2 * V ^ (3/2:ℝ) := by
      linarith only [Real.one_le_rpow hv (by norm_num : (0:ℝ) ≤ 3/2)]
    refine (log_le_log (by positivity) h).trans ?_
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow hv',Nat.cast_ofNat]
    linarith only [h2]
  have h80 := hpow (by norm_num : (0:ℝ)<80) (k:=7) (by norm_num)
  have h100 := hpow (by norm_num : (0:ℝ)<100) (k:=7) (by norm_num)
  have h8 := hpow (by norm_num : (0:ℝ)<8) (k:=3) (by norm_num)
  unfold B testConstant
  rw [log_mul (by positivity) (by positivity),log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow, log_mul (by norm_num : (100 : ℝ) ≠ 0) (by positivity),
    log_pow, log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity)]
  push_cast at *
  linarith only [hu, ht, h80, h100, h8, hb, he]

variable {X T : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
  {Q J : ℝ} {W : X × X → ℝ}

variable {Y G ι : Type*} [DecidableEq Y] [Fintype G] [DecidableEq G]
    {M : G → Finset Y} {tr : Finset G} {n C A V : ℝ}
    {s : Finset ι} {P : ι → ℝ} {g : ι → G} {z : ι → Y × Y} {S : Finset Y}
    {Z : Y → X}

variable [Fintype Y] {κ Λ : Type*} [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
  {cells : Finset κ} {group : κ → Λ} {fine : ι → κ}

  {I : Type*} [Fintype I] {F : I → Type*} [∀ i, MeasureSpace (F i)]
  [∀ i, SigmaFinite (volume : Measure (F i))]

/-- Quantitative (4.10) for any jointly measurable test with the indicated
regularity and factorization in comparison-plane coordinates. All entropy
integrals displayed in the inequality are absolutely convergent on positive
motion fibers. The exact fine-grid deficit enters with coefficient one half. -/
theorem MiddleGeometry.affine_blocks
    (h : MiddleGeometry M tr n (exp (log (2 * n) ^ (3 / 20 : ℝ))) C)
    (hk : (8 * C) ^ 2 ≤ exp (log (2 * n) ^ (3 / 20 : ℝ)))
    (hQ : 4096 ≤ Q) (hV : Q ^ 30 ≤ V) (hVL : V ≤ log (2 * n) ^ (2 / 25 : ℝ))
    (hJ : Q ^ 12 ≤ J) (hd : (Module.finrank ℝ X : ℝ) ≤ 80 * Q ^ 2)
    (hp : ∀ i ∈ s, 0 < P i) (hp₁ : ∑ i ∈ s, P i = 1)
    (hsq : ∑ i ∈ s, P i ^ 2 ≤ exp A / (n ^ 3 * log (2 * n)))
    (hz : ∀ i ∈ s, z i ∈ (M (g i) ∩ S) ×ˢ (M (g i) ∩ S))
    (hi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → z i = z j → i = j)
    (e f : G → X ≃ₗᵢ[ℝ] WithLp 2 (T × T)) (b : G → T)
    (hZ : ∀ a ∈ S, ‖Z a‖ ≤ 2 * exp V)
    (hg : ∀ j, ∀ a ∈ M j ∩ S, (e j (Z a)).snd = b j)
    (hw : GraphTest W Q) (grid : NestedGrid X cells group Q J)
    (hf : ∀ i ∈ s, fine i ∈ cells)
    (hcell : ∀ i ∈ s, Z (z i).1 ∈ grid.region (fine i))
    (hm : ∀ j, 0 < ∑ a ∈ cells with group a = j, ∑ i ∈ s with fine i = a, P i)
    (rep : Λ → X ≃ₗᵢ[ℝ] WithLp 2 (T × T))
    (hrep : ∀ i ∈ s, ‖(e (g i)).firstSubspace.starProjection -
      (rep (group (fine i))).firstSubspace.starProjection‖ ≤ exp (Q ^ 8) * exp (-J) / 2)
    (hcomp : ∀ j, ‖(e j).firstSubspace.starProjection - (f j).firstSubspace.starProjection‖ ≤
      exp (-3 * J))
    (blocks : ∀ j, BlockFactors F W (f j)) :
    let σ := exp (J / 8)
    let D := Module.finrank ℝ X
    let hN := (D : ℝ) / 4 * (log (2 * π) + 2 * log σ + 1)
    let Δ := NestedGrid.deficit D J cells group s P fine
    let m := fun j => ∑ i ∈ s with g i = j, P i
    let law := fun j a => (∑ i ∈ s with g i = j ∧ z i = a, P i) / m j
    let y := fun j => firstOutput (M j ∩ S) (law j) σ Z
    let Y₀ := fun x => ∑ i ∈ s, P i * gaussianDifference σ (x, Z (z i).1)
    let score := fun j x => y j x * (log (y j x) + ∑ i, log ((blocks j).factor x i))
    Integrable (fun x => Y₀ x * log (Y₀ x)) volume ∧
    (∀ j, 0 < m j → Integrable (score j) volume) ∧
    (∑ j, m j * ∫ x, score j x) + hN - (∫ x, Y₀ x * log (Y₀ x)) / 2 ≤
      2 * A + 5 * log C + 3 * log V + 35 + Δ / 2 := by
  intro σ D hN Δ m law y Y₀ score
  obtain ⟨-,hy,hiY,ha⟩ := h.affine_grid hk hQ hV hVL hJ hd hp hp₁ hsq hz hi e f b hZ hg
    hw grid hf hcell hm rep hrep (fun j => (hcomp j).trans (BlockFactors.projector_scale hQ hJ))
  have he (j x) : log (graphC W (f j) x) = ∑ i, log ((blocks j).factor x i) :=
    (blocks j).log_product hw x
  simp only [he] at hiY ha
  refine ⟨hy,hiY,ha.trans ?_⟩
  have hv : 1 ≤ V := (one_le_pow₀ (by linarith only [hQ] : 1 ≤ Q)).trans hV
  have hb := affine_cost h.constant (by linarith only [hQ] : 0 ≤ Q) hv
  dsimp only at hb
  linarith only [hb]

end PriceEntropy
