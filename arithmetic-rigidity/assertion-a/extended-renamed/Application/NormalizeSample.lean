module

public import Application.UniformSegments
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From the normalized degree statement to Assertion A

Identify the plane with the complex numbers. The cardinality of the
positive distance set is invariant under every invertible direct
similarity. The input to the last theorem is the normalized statement
of §8 and its conclusion uses the original point set as in §1.
-/

public section

open Filter Real Finset
open scoped ComplexConjugate

namespace PriceEntropy

/-- Normalize any ordered pair of distinct indices to zero and one by
the same direct similarity on the whole sample. Every segment length
is multiplied by the same positive number, preserving the number of
distinct lengths exactly. -/
theorem normalize_sample {Y : Type*} [Fintype Y] {z : Y → ℂ} (hz : Function.Injective z)
    {i j : Y} (hij : i ≠ j) :
    ∃ a b : ℂ, a ≠ 0 ∧ a * z i + b = 0 ∧ a * z j + b = 1 ∧
      Function.Injective (fun x => a * z x + b) ∧
      (segmentLengths (fun x => a * z x + b)).card = (segmentLengths z).card := by
  have hd := sub_ne_zero.mpr (hz.ne hij.symm)
  let a := (z j - z i)⁻¹
  let b := -(a * z i)
  have ha : a ≠ 0 := inv_ne_zero hd
  refine ⟨a,b,ha,add_neg_cancel _,?_,?_,?_⟩
  · change a * z j - a * z i = 1
    rw [← mul_sub]
    exact inv_mul_cancel₀ hd
  · exact fun x y h => hz (mul_left_cancel₀ ha (add_right_cancel h))
  · have he (p : Y × Y) :
        segmentLength (fun x => a * z x + b) p = ‖a‖ * segmentLength z p := by
      rw [segmentLength, segmentLength, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
    rw [segmentLengths, segmentLengths, show segmentLength (fun x => a * z x + b) =
      (fun r => ‖a‖ * r) ∘ segmentLength z from funext he, ← image_image]
    exact card_image_of_injective _ (mul_right_injective₀ (norm_ne_zero_iff.mpr ha))

private theorem segmentLengths_coe (P : Finset ℂ) :
    segmentLengths (fun x : ↥P => (x:ℂ)) = P.offDiag.image (fun s => dist s.1 s.2) := by
  ext d
  rw [mem_segmentLengths,mem_image]
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨(y,x),mem_offDiag.mpr ⟨y.property,x.property,fun he => h (Subtype.ext he.symm)⟩,
      dist_eq_norm _ _⟩
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
    exact ⟨⟨y,hy⟩,⟨x,hx⟩,fun he => hxy (congrArg Subtype.val he.symm),
      (dist_eq_norm x y).symm⟩

/-- The normalized degree statement of §8 suffices for Assertion A on
arbitrary finite planar point sets. The set in the hypothesis counts
ordinary distances between distinct points with both orders identified by
taking the image. The witnesses `a,b` give the direct similarity
`z ↦ a * z + b` and the degree is over the rationals. -/
theorem assertion_A_of_normalized
    (hnorm : ∀ᶠ n : ℕ in atTop, ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Fintype.card Y = n → Function.Injective z → 0 ∈ Set.range z → 1 ∈ Set.range z →
      ((segmentLengths z).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) →
      let F := Subfield.closure (Set.range z)
      (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (Module.finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ((P.offDiag.image (fun s => dist s.1 s.2)).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) →
      ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
        (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (Module.finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  classical
  filter_upwards [hnorm,eventually_ge_atTop (2:ℕ)] with n h hn
  intro P hP hd
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < P.card by rw [hP]; exact hn)
  let z : ↥P → ℂ := Subtype.val
  have hne : (⟨x,hx⟩ : ↥P) ≠ ⟨y,hy⟩ := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨a,b,ha,h₀,h₁,hz,hcard⟩ :=
    normalize_sample (z := z) Subtype.val_injective hne
  let v : ↥P → ℂ := fun i => a * z i + b
  have hv : ((segmentLengths v).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) := by
    rw [show (segmentLengths v).card = _ from hcard, show segmentLengths z = _ from
      segmentLengths_coe P]
    exact hd
  refine ⟨a,b,Subfield.closure (Set.range v),ha,fun w hw =>
    Subfield.subset_closure (show a * w + b ∈ Set.range v from ⟨⟨w,hw⟩,rfl⟩),?_⟩
  exact h v ((Fintype.card_coe P).trans hP) hz ⟨⟨x,hx⟩,h₀⟩ ⟨⟨y,hy⟩,h₁⟩ hv

end PriceEntropy
