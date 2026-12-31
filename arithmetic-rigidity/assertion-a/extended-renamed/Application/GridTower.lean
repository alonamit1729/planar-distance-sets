module

public import Application.PairedCube
public import Application.StepLayout
public import Application.TangentCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# A grid tower built from the unscaled point map and affine laws
-/

@[expose] public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3000000

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {Q : ℝ} {Y γ : Type}
    {L : ℕ} (p : ∀ n, PointBlock (K n) Y γ Q)

variable {α : Type} [Fintype α] [DecidableEq Y] [Fintype γ] [DecidableEq γ]
  (t : α → γ) (z : α → (Y × Y) × (Y × Y))
  (M : γ → Finset (Y × Y)) (S : Finset Y) {V J : ℝ} {m : ℕ}
local notation "D" => Module.finrank ℝ (Past K L)
local notation "d" => Module.finrank ℝ (TangentSum K L)

/-- At step h the fine cell is magnified to have width exp (−J). -/
noncomputable def zoom (J : ℝ) (h : ℕ) : ℝ := exp ((2 * h + 1) * J)

/-- Point indices in an arbitrary translated grid, before magnification. -/
noncomputable def pointCell (L : ℕ) (e : TangentSum K L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (o : Fin d → ℝ)
    (J : ℝ) (h : ℕ) (x : Y) : Fin d → ℤ :=
  gridIndex o (exp (-(2 * (h : ℝ) * J))) (e (pointPrefix p L x))

/-- Derive all grid, frame, rounding, prediction and coding inputs
from affine laws on the retained matches. The only choices at input
are one system of point axes, one shift and the integer refinement. -/
theorem exists_lower_tower (e : TangentSum K L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (o : Fin d → ℝ) {T : ℝ} {steps : ℕ}
    (N E : γ → TangentSum K L →L[ℝ] TangentSum K L) (b : γ → TangentSum K L)
    (hJ : 1 ≤ J)
    (hm : exp J = m) (hT : 2 * steps * J ≤ T) (hV : 2 * T ≤ V)
    (hbd : ∀ x ∈ S, ‖pointPrefix p L x‖ ≤ exp T)
    (hmatch : ∀ i, (z i).1 ∈ M (t i) ∩ (S ×ˢ S))
    (hact : ∀ j, ∀ a ∈ M j ∩ (S ×ˢ S), pointPrefix p L a.2 =
      (comparisonSlope p L j + N j + E j) (pointPrefix p L a.1) + b j)
    (hN : ∀ j (i h : Fin L), i ≤ h → ∀ v, N j (PiLp.single 2 h v) i = 0)
    (hn : ∀ j, ‖N j‖ + ‖E j‖ ≤ exp (-3 * J))
    (he : ∀ j, ‖E j‖ * exp (2 * T) ≤ exp (-2 * J)) :
    ∃ (Λ : ℕ → Type) (_ : ∀ h, Fintype (Λ h)) (_ : ∀ h, DecidableEq (Λ h))
      (side : α → γ) (group : ∀ h, α → Λ h)
      (fine : ℕ → α → Fin D → Fin (m ^ 2)),
      log ((univ.image side).card : ℝ) ≤ 320 * L * J ∧
      (∀ h a b, let y n (i : α) :=
          (pointCell p L e o J n (z i).1.1,pointCell p L e o J n (z i).1.2)
        (group h a = group h b ↔ y h a = y h b ∧ side a = side b) ∧
        (group h a = group h b ∧ fine h a = fine h b ↔
          y (h+1) a = y (h+1) b ∧ side a = side b)) ∧
      ∀ h < steps, Nonempty (CubicalLayout (fun n => (p n).rescale (zoom J h))
        L J V 1 3 t z M S (group h) m (fine h)) := by
  classical
  have hj : 0 ≤ J := zero_le_one.trans hJ
  obtain ⟨side,hs,hr⟩ := exists_tangent_code p L hJ
  obtain ⟨cube,v,u,hv,hpair⟩ := exists_paired_cube p e o
  let w (h : ℕ) := exp (-(2 * (h : ℝ) * J))
  have hpos : 0 < m ^ 2 := pow_pos (by exact_mod_cast (hm ▸ exp_pos J : (0 : ℝ) < m)) _
  have hw (h : ℕ) : w h = w (h+1) * ↑(m^2) := by
    unfold w
    push_cast
    rw [← hm,sq,← exp_add,← exp_add]
    congr 1
    ring
  choose digit hd hcode using fun h => gridIndex_refinement u (exp_pos _) hpos (hw h)
  let ix h i := gridIndex u (w h) (v (z i).1)
  let both h i := (ix h i, side (t i))
  let Λ (h : ℕ) := ↥(Set.range (both h))
  let group h : α → Λ h := Set.rangeFactorization (both h)
  let fine h i := digit h (v (z i).1)
  have hg (h : ℕ) (a b : α) : group h a = group h b ↔
      ix h a = ix h b ∧ side (t a) = side (t b) := by
    rw [← Subtype.val_inj]
    exact Prod.mk.injEq .. |>.to_iff
  refine ⟨Λ,fun h => Set.fintypeRange (both h),fun h => inferInstanceAs
    (DecidableEq ↥(Set.range (both h))),side ∘ t,group,fine,?_,?_,?_⟩
  · by_cases h : (univ.image (side ∘ t)).Nonempty
    · refine le_trans (log_le_log (by exact_mod_cast card_pos.mpr h) ?_) hs
      exact_mod_cast card_le_card (show univ.image (side ∘ t) ⊆ univ.image side from
        image_subset_iff.mpr fun i _ => mem_image_of_mem side (mem_univ (t i)))
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,log_zero]
      positivity
  · intro h a b y
    have hi (n : ℕ) : ix n a = ix n b ↔ y n a = y n b := hpair (w n) _ _
    rw [hg,← hi,← hi]
    exact ⟨Iff.rfl, (and_right_comm.trans (and_congr_left' (hcode h _ _)))⟩
  · intro h hh
    let R := zoom J h
    have hR : 0 < R := exp_pos _
    have hRt : R ≤ exp T := by
      apply exp_le_exp.mpr
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hj) hT
      have hhs : (h : ℝ) + 1 ≤ steps := by exact_mod_cast hh
      linarith only [hhs]
    let q := fun n => (p n).rescale R
    have hbound (x) (hx : x ∈ S) : ‖pointPrefix q L x‖ ≤ exp (2 * T) := by
      unfold q
      rw [pointPrefix_rescale,norm_smul,Real.norm_of_nonneg hR.le,two_mul,exp_add]
      exact mul_le_mul hRt (hbd x hx) (norm_nonneg _) (exp_pos _).le
    let lower (a : Λ h) i := R * (u i + a.val.1 i * w h)
    refine CubicalLayout.of_lower q t z M S N E (fun j => R • b j) hJ
      (fun x hx => (hbound x hx).trans (exp_le_exp.mpr hV)) hmatch ?_ hN hn
      (fun j x hx => (mul_le_mul_of_nonneg_left (hbound x hx) (norm_nonneg _)).trans (he j))
      (group h) (fine h) cube lower hm ?_ Set.rangeFactorization_surjective
      (fun a b hab => hr _ _ ((hg h a b).mp hab).2)
    · intro j a ha
      unfold q
      rw [pointPrefix_rescale,pointPrefix_rescale,hact _ _ ha,smul_add,map_smul]
      rfl
    · intro a i
      have hw' : R * w (h+1) = exp (-J) := by
        unfold R zoom w
        rw [← exp_add]
        congr 1
        push_cast
        ring
      unfold q
      rw [hv,← hw']
      let c := u i + ix h a i * w h
      have hd' : c + (fine h a i).val * w (h+1) ≤ v (z a).1 i ∧
          v (z a).1 i < c + ((fine h a i).val + 1 : ℝ) * w (h+1) := hd h (v (z a).1) i
      change R * c + _ ≤ _ ∧ _ < R * c + _
      exact ⟨le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hd'.1 hR.le),
        lt_of_lt_of_eq (mul_lt_mul_of_pos_left hd'.2 hR) (by ring)⟩

end PriceEntropy
