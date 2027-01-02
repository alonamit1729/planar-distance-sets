module

public import Erdos89.LinearRows

@[expose] public section

/-!
# Minimum width with a prescribed last coefficient

The image of the old row space on any finite set of differences is closed.
A best approximation exists even if these differences have deficient rank.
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

def TopRow (I : Finset ι) (i : ι) (f : ι → ℂ) : Prop :=
  f ∈ rows (insert i I) ∧ f i = 1

theorem narrowest (a : ι → Coordinate P) (S : Finset ℂ) (hi : i ∉ I) :
    ∃ f, TopRow I i f ∧ ∀ b ∈ rows (insert i I), ‖b i‖ * osc a S f ≤ osc a S b := by
  let t : ι → ℂ := Pi.single i (1:ℂ)
  have ht : TopRow I i t := by
    refine ⟨fun j hj => ?_,Pi.single_eq_same ..⟩
    exact Pi.single_eq_of_ne (show j ≠ i by intro h;rw [h] at hj;exact hj (mem_insert_self ..)) _
  let R := (rows I).map (onPairs a S)
  obtain ⟨x,hx,he⟩ := R.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,R.zero_mem⟩ (onPairs a S t)
  obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hx
  have hu : rows I ≤ rows (insert i I) := rows_mono (subset_insert ..)
  refine ⟨t-r,⟨(rows _).sub_mem ht.1 (hu hr),by rw [Pi.sub_apply,ht.2,hr i hi,sub_zero]⟩,?_⟩
  intro b hb
  by_cases h : b i = 0
  · simpa only [h,norm_zero,zero_mul] using osc_nonneg a S b
  let c := (b i)⁻¹
  have hh : t-c • b ∈ rows I := by
    apply rows_reduce ((rows _).sub_mem ht.1 ((rows _).smul_mem _ hb))
    simp [ht.2,c,h]
  have hh' : onPairs a S (t-c • b) ∈ R := Submodule.mem_map.mpr ⟨_,hh,rfl⟩
  have hs := (le_of_eq he.symm).trans (Metric.infDist_le_dist_of_mem hh')
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,sub_sub_cancel] at hs
  change osc a S (t-r) ≤ osc a S (c • b) at hs
  rw [osc_smul,show c = (b i)⁻¹ by rfl,norm_inv] at hs
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hs

theorem narrowest_large (a : ι → Coordinate P) (hi : i ∉ I) (hs : u ≤ S.card) :
    ∃ T ⊆ S, u ≤ T.card ∧ ∃ f, TopRow I i f ∧
      ∀ U ⊆ S, u ≤ U.card → ∀ b ∈ rows (insert i I), ‖b i‖ * osc a T f ≤ osc a U b := by
  choose f hf hm using fun T => narrowest a T hi
  let D := S.powerset.filter fun T => u ≤ T.card
  have hn : D.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩⟩
  obtain ⟨T,hT,ht⟩ := exists_min_image D (fun T => osc a T (f T)) hn
  obtain ⟨hs,hu⟩ := mem_filter.mp hT
  refine ⟨T,mem_powerset.mp hs,hu,f T,hf _,?_⟩
  intro U hU hh b hb
  exact (mul_le_mul_of_nonneg_left (ht U (mem_filter.mpr ⟨mem_powerset.mpr hU,hh⟩))
    (norm_nonneg _)).trans (hm U b hb)

end Erdos89.Scale
