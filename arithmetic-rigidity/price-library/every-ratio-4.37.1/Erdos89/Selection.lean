module

public import Erdos89.ProjectionCount

@[expose] public section

/-!
# Selecting controlling rows without fixing a determinant

Use the largest coefficient in one column as pivot. We only need an
exponential bound in the number of columns, so elimination suffices.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {α : Type*}

theorem select_rows (A : Finset α) (f : α → ι → ℂ) (I : Finset ι)
    (hf : ∀ x ∈ A, f x ∈ rows I) :
    ∃ B ⊆ A, B.card ≤ I.card ∧
      ∀ (t : ι → ℂ) (r : ℝ), 0 ≤ r → (∀ x ∈ B, ‖f x ⬝ᵥ t‖ ≤ r) →
        ∀ x ∈ A, ‖f x ⬝ᵥ t‖ ≤ 3^I.card * r := by
  induction I using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨∅,empty_subset _,le_rfl,?_⟩
    intro t r hr _ x hx
    simp [rows_empty (hf x hx),hr]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    rcases eq_empty_or_nonempty A with he|hn
    · subst A;exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨p,hp,hm⟩ := A.exists_max_image (fun x => ‖f x i‖) hn
    let c := fun x => f x i / f p i
    have hb (x) (hx : x ∈ A) : ‖c x‖ ≤ 1 := by
      unfold c; rw [norm_div]
      exact div_le_one_of_le₀ (hm x hx) (norm_nonneg _)
    let g := fun x => f x - c x • f p
    have hg (x) (hx : x ∈ A) : g x ∈ rows I := by
      apply rows_reduce ((rows _).sub_mem (hf _ hx) ((rows _).smul_mem _ (hf _ hp)))
      by_cases he : f p i = 0
      · have h₀ : f x i = 0 := norm_le_zero_iff.mp (by simpa [he] using hm x hx)
        simp [he,h₀]
      simp [c,div_mul_cancel₀ _ he]
    obtain ⟨B,hB,hk,ht⟩ := ih g hg
    refine ⟨insert p B,insert_subset hp hB,(card_insert_le _ _).trans (by omega),?_⟩
    intro t r hr hs x hx
    have h₁ : ‖f p ⬝ᵥ t‖ ≤ r := hs p (mem_insert_self ..)
    have h₂ (y) (hy : y ∈ A) : ‖(c y • f p) ⬝ᵥ t‖ ≤ r := by
      rw [smul_dotProduct,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb y hy)).trans h₁
    have h₃ : ∀ y ∈ B, ‖g y ⬝ᵥ t‖ ≤ r+r := by
      intro y hy
      unfold g; rw [sub_dotProduct]
      exact norm_sub_le_of_le (hs y (mem_insert_of_mem hy)) (h₂ y (hB hy))
    have hu := ht t (r+r) (by positivity) h₃ x hx
    have he : f x ⬝ᵥ t = g x ⬝ᵥ t + (c x • f p) ⬝ᵥ t := by
      unfold g; rw [sub_dotProduct,sub_add_cancel]
    rw [he,pow_succ]
    exact (norm_add_le ..).trans (by
      linarith only [hu,h₂ _ hx,le_mul_of_one_le_left hr
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=I.card))])

theorem select_along (a : ι → Coordinate P) (A : Finset (ι → ℂ)) (I : Finset ι)
    (hf : ∀ x ∈ A, x ∈ rows I) :
    ∃ B ⊆ A, B.card ≤ I.card ∧
      ∀ (x y : ℂ) (r : ℝ), 0 ≤ r → (∀ f ∈ B, ‖along a f x - along a f y‖ ≤ r) →
        ∀ f ∈ A, ‖along a f x - along a f y‖ ≤ 3^I.card * r := by
  obtain ⟨B,hb,hc,ht⟩ := select_rows A id I hf
  refine ⟨B,hb,hc,?_⟩
  intro x y
  simp only [along,← dotProduct_sub]
  exact ht _


theorem union_bound {β : Type*} [DecidableEq β] (A : Finset α) (F : α → Finset β)
    {r : ℝ} (h : ∀ i ∈ A, ((F i).card:ℝ) ≤ r) :
    ((A.biUnion F).card:ℝ) ≤ A.card * r := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

def Nearly (a : ι → Coordinate P) (S : Finset ℂ) (δ u : ℝ) (f : ι → ℂ) :=
  ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ δ ∧ osc a U f ≤ u

theorem combine_finite (A : Finset (ι → ℂ)) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hA : ∀ f ∈ A, f ∈ rows I ∧ Nearly a S δ u f) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ I.card * δ ∧ ∀ f ∈ A, osc a U f ≤ 3^I.card * u := by
  obtain ⟨B,hb,hk,ht⟩ := select_along a A I (fun _ hf => (hA _ hf).1)
  choose! V hv hd' hu' using fun f hf => (show Nearly a S δ u f from (hA f (hb hf)).2)
  let U := S \ B.biUnion fun f => S \ V f
  have hs : U ⊆ S := sdiff_subset
  have hp (f) (hf : f ∈ B) : U ⊆ V f := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    exact by_contra fun he' => he (mem_biUnion.mpr ⟨f,hf,mem_sdiff.mpr ⟨hx,he'⟩⟩)
  refine ⟨U,hs,?_,?_⟩
  · have hh : S \ U ⊆ B.biUnion (fun f => S \ V f) := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      exact by_contra fun he' => he (mem_sdiff.mpr ⟨hx,he'⟩)
    exact (Nat.cast_le.mpr (card_le_card hh)).trans ((union_bound _ _ hd').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd))
  intro f hf
  apply osc_le (by positivity)
  intro x hx y hy
  exact ht x y u hu (fun b h => (le_osc _ _ (hp b h hx) (hp b h hy)).trans (hu' b h)) _ hf

theorem combine (A : (ι → ℂ) → Prop) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hA : ∀ f, A f → f ∈ rows I ∧ Nearly a S δ u f) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ I.card * δ ∧ ∀ f, A f → osc a U f ≤ 3^I.card * u := by
  let D := S.powerset.filter fun U => ((S \ U).card:ℝ) ≤ I.card * δ
  by_contra! h
  have he (U) (hU : U ∈ D) : ∃ f, A f ∧ 3^I.card * u < osc a U f := by
    obtain ⟨hs,hk⟩ := mem_filter.mp hU
    exact h U (mem_powerset.mp hs) hk
  choose! f hf hh using he
  have hb (b) (hb : b ∈ D.image f) : A b := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hb
    exact hf U hU
  obtain ⟨U,hU,h₁,h₂⟩ := combine_finite _ hd hu (fun b h => hA _ (hb b h))
  have ht : U ∈ D := mem_filter.mpr ⟨mem_powerset.mpr hU,h₁⟩
  exact (hh U ht).not_ge (h₂ _ (mem_image_of_mem f ht))

end Erdos89.Scale
