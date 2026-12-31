module

public import Application.BoxWord
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Application.BoxOrbitBlock
import Reusable.Combinatorics.InvolutionPartition
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact mixed Minkowski blocks for an involutive field

The point map is normalized by the smaller radius in each ordinary conjugate
pair. This allows asymmetric input radii. The translation is common to all
matches carrying a given label and no embeddings are discarded.
-/

public section
open Real Finset Module
namespace PriceEntropy
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 5000000

/-- Realize all embeddings at once, including any mixture of the three orbit
types, with exact real dimension and no loss in the coordinate domination. -/
theorem exists_box_embedding_blocks {K Y γ : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (ι : K →ₐ[ℚ] ℂ) (τ : K ≃ₐ[ℚ] K) (hτ : ∀ a, ι (τ a) = star (ι a))
    (hne : ∃ a, τ a ≠ a) (z : Y → K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ)
    (hρ : ∀ σ, 0 < ρ σ) (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    {q : ℝ} (hq : 10000 ≤ q) (hdq : (finrank ℚ K:ℝ) ≤ q) (a b : γ → K)
    (ha : ∀ j, a j ≠ 0 ∧ τ (a j) = (a j)⁻¹)
    (hlog : ∀ j, ∀ σ : K →ₐ[ℚ] ℂ, |log ‖σ (a j)‖| ≤ 2*q^3) :
    letI : ∀ f, RCLike (boxScalar f) := boxRCLike
    ∃ r : ℕ, ∃ hr : 0 < r, (r:ℝ) ≤ q ∧
      ∃ (f : Fin r → Bool) (p : ∀ i, PointBlock (boxScalar (f i)) Y γ q),
      letI : NeZero r := ⟨hr.ne'⟩
      let k := fun n => boxScalar (f (blockIndex r n))
      let P := fun n => p (blockIndex r n)
      ∃ t : γ → TangentSum k r,
        finrank ℝ (TangentSum k r) = finrank ℚ K ∧
        (∀ y, ‖pointPrefix P r y‖ ≤ exp (q^12)) ∧
        (∀ i l, ∀ σ : K →ₐ[ℚ] ℂ,
          ‖σ (z i) - σ (z l)‖ ≤ ‖pointPrefix P r i - pointPrefix P r l‖ * ρ σ) ∧
        ∀ j i l, z l = a j * z i + b j →
          pointPrefix P r l = comparisonSlope P r j (pointPrefix P r i) + t j := by
  classical
  let : ∀ f, RCLike (boxScalar f) := boxRCLike
  let : Nonempty (K →ₐ[ℚ] ℂ) := ⟨ι⟩
  let c := fun σ : K →ₐ[ℚ] ℂ => (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp σ
  let u := fun σ : K →ₐ[ℚ] ℂ => σ.comp τ.toAlgHom
  have hc : Function.Involutive c := by
    intro σ
    ext v
    exact star_star (σ v)
  have hu : Function.Involutive u := by
    intro σ
    ext v
    change σ (τ (τ v)) = σ v
    apply congrArg σ
    apply (show Function.Injective ι from ι.injective)
    rw [hτ,hτ,star_star]
  have hcomm : Function.Commute c u := fun σ => by ext v; rfl
  have hfree (σ) : u σ ≠ σ := by
    obtain ⟨v,hv⟩ := hne
    intro e
    exact hv (σ.injective (DFunLike.congr_fun e v))
  obtain ⟨r,hr,hd,e,w,hw,hcover,htype⟩ := hcomm.exists_involution_partition hc hu hfree
  rw [AlgHom.card] at hd hw
  have hrq := (Nat.cast_le (α := ℝ)).mpr hd |>.trans hdq
  let : NeZero r := ⟨hr.ne'⟩
  let R (σ) := min (ρ σ) (ρ (c σ))
  have hR (σ) : 0 < R σ := lt_min (hρ _) (hρ _)
  let X (σ : K →ₐ[ℚ] ℂ) (y : Y) := σ (z y) / (R σ:ℂ)
  let B (σ : K →ₐ[ℚ] ℂ) (j : γ) := σ (b j) / (R σ:ℂ)
  have hXc (σ y) : star (X σ y) = X (c σ) y := by
    have hRc : R (c σ) = R σ := by unfold R; rw [hc σ,min_comm]
    unfold X
    rw [hRc,star_div₀,Complex.star_def,Complex.conj_ofReal]
    rfl
  have hX (σ y) : ‖X σ y‖ ≤ 1 := by
    unfold X
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR _),div_le_one (hR _)]
    refine le_min (hpt y σ) ?_
    have h := hpt y (c σ)
    change ‖star (σ (z y))‖ ≤ _ at h
    rwa [norm_star] at h
  have hmul (σ : K →ₐ[ℚ] ℂ) (j) : u σ (a j) = (σ (a j))⁻¹ := by
    change σ (τ (a j)) = _
    rw [(ha j).2,map_inv₀]
  have hunit (σ : K →ₐ[ℚ] ℂ) (hs : c σ = u σ) (j) : ‖σ (a j)‖ = 1 := by
    have h : star (σ (a j)) = (σ (a j))⁻¹ :=
      (DFunLike.congr_fun hs (a j)).trans (hmul σ j)
    have h₀ : σ (a j) ≠ 0 :=
      ((show Function.Injective σ from σ.injective).ne (ha j).1).trans_eq (map_zero σ)
    have hh := congrArg norm h
    rw [norm_star,norm_inv] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [sq,one_pow]
      exact (congrArg (fun x : ℝ => x * ‖σ (a j)‖) hh).trans (inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)))
  have htype' (i : Fin r) :
      ((∀ y, star (X (e i) y) = X (e i) y) ∧ (∀ y, star (X (u (e i)) y) = X (u (e i)) y) ∧
        (∀ j, star (e i (a j)) = e i (a j)) ∧ w i = 2) ∨
      ((∀ y, star (X (e i) y) = X (u (e i)) y) ∧
        (∀ j, ‖e i (a j)‖ = 1) ∧ w i = 2) ∨ w i = 4 := by
    rcases htype i with ⟨h,hi⟩ | ⟨h,hi⟩ | ⟨_,_,hi⟩
    · exact Or.inl ⟨fun y => by rw [hXc,h],fun y => by rw [hXc,hcomm (e i),h],
        fun j => DFunLike.congr_fun h (a j),hi⟩
    · exact Or.inr (Or.inl ⟨fun y => by rw [hXc,h],hunit _ h,hi⟩)
    · exact Or.inr (Or.inr hi)
  have hne' (σ : K →ₐ[ℚ] ℂ) (j) : σ (a j) ≠ 0 :=
    ((show Function.Injective σ from σ.injective).ne (ha j).1).trans_eq (map_zero σ)
  choose f p t hdim hp hdist hact using fun i =>
    exists_box_orbit_block hq (fun j => e i (a j)) (hne' (e i)) (fun j => hlog j (e i))
      (X (e i)) (X (u (e i))) (hX _) (hX _) (B (e i)) (B (u (e i))) (w i) (htype' i)
  obtain ⟨hdim',hpoint,hdom,T,hT⟩ := box_word_estimates
    (by linarith only [hq] : 4 ≤ q) hrq f p t hp
  let P := fun n => p (blockIndex r n)
  refine ⟨r,hr,hrq,f,p,T,hdim'.trans ((sum_congr rfl (fun i _ => hdim i)).trans hw),
    hpoint,?_,?_⟩
  · intro i l σ
    have hcX (ν) : ‖X (c ν) i - X (c ν) l‖ = ‖X ν i - X ν l‖ := by
      rw [← hXc,← hXc,← star_sub,norm_star]
    have huX : ‖X σ i - X σ l‖ ≤ ‖pointPrefix P r i - pointPrefix P r l‖ := by
      obtain ⟨v,hv⟩ := hcover σ
      refine le_trans ?_ (hdom v i l)
      rcases hv with h|h|h|h
      · rw [h]; exact (hdist v i l).1
      · rw [h,hcX]; exact (hdist v i l).1
      · rw [h]; exact (hdist v i l).2
      · rw [h,hcX]; exact (hdist v i l).2
    unfold X at huX
    rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR _),
      div_le_iff₀ (hR _)] at huX
    exact huX.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _))
  · intro j i l h
    apply hT
    intro v
    have he (σ : K →ₐ[ℚ] ℂ) : X σ l = σ (a j) * X σ i + B σ j := by
      unfold X B
      rw [h,map_add,map_mul,add_div,mul_div_assoc]
    apply hact v j i l (he (e v))
    rw [← hmul]
    exact he _

end PriceEntropy
