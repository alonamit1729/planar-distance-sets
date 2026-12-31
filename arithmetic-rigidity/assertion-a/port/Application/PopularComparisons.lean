module

public import Application.RichMotionEnergy
public import Application.PopularCost
public import Reusable.Combinatorics.PopularPairs
import Application.MultiEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Popular sums of source labels for admissible planar comparisons

Price v1 §5.3, estimate (5.6). Use the product measure of the swapped
incidence relation at its original population. The only incidence theorem
assumed is the rich-motion tail on finite subsets, starting at two matches.
-/
public section
open Finset Real MatchMass
namespace PriceEntropy

variable {Y γ τ I J : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ]
  [Fintype τ] [AddCommGroup I] [DecidableEq I] [DecidableEq J]
  {z : Y → ℂ} {u v : γ → ℂ} {C K₀ b B T : ℝ}

local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

omit [DecidableEq Y] in
private theorem label_sum_le {A : Type*} [DecidableEq A] (S : Finset Y) (f : Y → A)
    (hn : 0 < n) : ∑ i ∈ S.image f, ((S.filter fun x => f x = i).card : ℝ) / n ≤ 1 := by
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise
    (show Set.MapsTo f ↑S ↑(S.image f) from fun _ h => mem_image_of_mem _ h)]
  exact (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_univ S))

omit [DecidableEq Y] in
private theorem label_pos {A : Type*} [DecidableEq A] (S : Finset Y) (f : Y → A)
    (hn : 0 < n) {i : A} (hi : i ∈ S.image f) :
    0 < ((S.filter fun x => f x = i).card : ℝ) / n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩)) hn

/-- The explicit comparison bound for (5.6). All motion counts in the
richness test use the full configuration. Cell populations and incidences
use only `S`. Both orders must share the designated target system,
and ambiguity must hold for every swapped incidence. -/
theorem popular_comparisons (S : Finset Y) (Q : Finset Pairs)
    (a a' : Pairs → γ) (f : Y → I) (g : τ → Y → J) (sys : γ → τ)
    (hz : Function.Injective z) (hn : 2 ≤ n) (hL : 1 ≤ L) (hc : 3*C ≤ L)
    (hC : 0 ≤ C) (hGK : RichMotionBound z C) (hK : 2 ≤ K₀)
    (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective fun j => (u j,v j))
    (hk : ∀ j, K₀ ≤ ((directMatches z (u j) (v j)).card : ℝ))
    (hB : 1 ≤ B) (hsysCount : (Fintype.card τ : ℝ) ≤ B)
    (hb : 1 ≤ b) (hsize : b * (S.image f).card ≤ K₀)
    (hT : (10*L*B*b)^100 ≤ T) (hsys : ∀ q ∈ Q, sys (a' q) = sys (a q)) :
    let D := fun j => directMatches z (u j) (v j) ∩ (S ×ˢ S)
    let U := fun j => (D j).image fun p => (f p.1, g (sys j) p.2)
    let μ := fun i => ((S.filter fun y => f y = i).card : ℝ) / n
    (∀ q ∈ Q, q.1 ∈ D (a q) ∧ q.2 ∈ D (a q)) →
    (∀ q ∈ Q, (q.1.1,q.2.2) ∈ D (a' q) ∧ (q.2.1,q.1.2) ∈ D (a' q)) →
    (∀ j i, (((U j).filter fun p => p.1 = i).card : ℝ) ≤ b) →
    (∀ j i, (((U j).filter fun p => p.2 = i).card : ℝ) ≤ b) →
    (∀ j, ∀ p ∈ S.image f ×ˢ S.image (g (sys j)), (((Q.filter fun q => a q = j ∧
      p ∈ U (a' q)).image fun q => f q.1.1 + f q.2.1).card : ℝ) ≤ b) →
    ((Q.filter fun q => ¬ Popular (S.image f) μ T (f q.1.1) (f q.2.1)).card : ℝ) ≤
      (8*C+1)*n^3 := by
  intro D U μ hD hD' hI hJ hamb
  have hn' : 0 < n := by linarith
  have hK' : 0 < K₀ := by linarith
  have hL' := zero_lt_one.trans_le hL
  have hb' := zero_lt_one.trans_le hb
  have hB' := zero_lt_one.trans_le hB
  have hT' : 0 < T := lt_of_lt_of_le (by positivity) hT
  let t := √√T
  have ht : 0 < t := by unfold t; positivity
  have htt : t^4 = T := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul]
    exact (congrArg (fun x : ℝ => x^2) (sq_sqrt (sqrt_nonneg T))).trans (sq_sqrt hT'.le)
  have htb : (10*L*B*b)^25 ≤ t := by
    have h := sqrt_le_sqrt (sqrt_le_sqrt hT)
    rw [show (100:ℕ) = (25*2)*2 by decide, pow_mul, sqrt_sq (by positivity),
      pow_mul, sqrt_sq (by positivity)] at h
    exact h
  let K := C * (1 + 2 * log (n/2))
  have hlog := log_nonneg ((one_le_div (by norm_num : (0:ℝ)<2)).mpr hn)
  have hK₁ : 0 ≤ K := by unfold K; positivity
  have hK₂ : K ≤ L^2 := by
    have hlog' : log (n/2) ≤ L := log_le_log (by positivity) (by linarith)
    calc
      _ ≤ C * (3*L) := mul_le_mul_of_nonneg_left (by linarith only [hlog',hL]) hC
      _ = 3*C*L := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hc hL'.le
  have he := hGK.segment_energy hz hn hC
  have hs : (S.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  let k j := ((directMatches z (u j) (v j)).card : ℝ)
  have hsq : ∑ j, k j ^ 2 ≤ 2*K*n^3 := by
    have hk₂ (j) : 2 ≤ (directMatches z (u j) (v j) ∩ (univ ×ˢ univ)).card := by
      rw [univ_product_univ,inter_univ]
      exact_mod_cast hK.trans (hk j)
    simpa only [univ_product_univ, inter_univ] using
      sum_sq_directMatches_le univ (Nat.cast_le.mpr (card_le_univ _)) hK₁ hz hu hinj he hk₂
  let Z s := S.image (g s)
  let ν s i := ((S.filter fun x => g s x = i).card : ℝ) / n
  have hsub (j) : U j ⊆ S.image f ×ˢ Z (sys j) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_inter.mp hq).2
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  have hpos (j) (p) (hp : p ∈ U j) : 0 < μ p.1 ∧ 0 < ν (sys j) p.2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (hsub j hp)
    exact ⟨label_pos S f hn' hx, label_pos S (g (sys j)) hn' hy⟩
  have hag := (sum_multi_cell_energy_le S f g sys hn' hs hK₁ hz hu hinj he).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsysCount
      (by positivity)) (by positivity))
  obtain hh := card_not_popular_le Q a a' D f g sys (S.image f) Z μ ν k ht hb'.le le_rfl
    (fun _ => div_nonneg (Nat.cast_nonneg _) hn'.le)
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) hn'.le)
    (label_sum_le S f hn') (fun s => label_sum_le S (g s) hn')
    hD hD' hsys (fun _ => Nat.cast_le.mpr (card_le_card inter_subset_left))
    (hGK.sum_rich_le hu hinj hK hk) hsq hsub hpos hI hJ hamb hag
  have hfinal := hh.trans (popular_comparison_cost hn' hC hK₁ hL hK₂ hK' hb
    (Nat.cast_nonneg _) hB hsize htb)
  rw [htt] at hfinal
  exact hfinal

end PriceEntropy
