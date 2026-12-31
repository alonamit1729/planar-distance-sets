module

public import Application.RichMotionEnergy
public import Reusable.Combinatorics.HeavyMatches
import Application.MultiEnergy
import Application.PopularCost

/-!
# The heavy-endpoint test at one level of a grid

Price §6.2 needs to compare source weights before any useful bound
on the number of cells is available. The cutoff for a single motion
is lowered by one factor of the allowed ratio. This uses the same
target system for both orders of each comparison, without imposing
a bound on the ambiguity of source sums.
-/

public section

open Finset Real MatchMass
namespace PriceEntropy

variable {Y γ τ I J : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ]
  [Fintype τ] [DecidableEq I] [DecidableEq J] {z : Y → ℂ} {u w : γ → ℂ}
  {C K₀ b B t v : ℝ}

local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

omit [DecidableEq Y] in
private theorem label_masses {G : Type*} [DecidableEq G] (f : Y → G) (hn : 0 < n) :
    let μ := fun i => ((univ.filter fun y => f y = i).card : ℝ) / n
    (∑ i ∈ univ.image f, μ i ≤ 1) ∧ ∀ i ∈ univ.image f, 0 < μ i := by
  intro μ
  constructor
  · unfold μ
    rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise
      (show Set.MapsTo f ↑(univ : Finset Y) ↑(univ.image f) from fun _ h => mem_image_of_mem _ h),
      card_univ, div_self hn.ne']
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,rfl⟩⟩)) hn

/-- For any source partition, the number of admissible comparisons whose
source weights differ by more than `t⁸` and have maximum at least `v` is
at most `(8C+1)n³`. This holds at a single prescribed level. The condition
on `K₀` involves only the cutoff and the degree, even for singleton cells. -/
theorem heavy_comparisons (Q : Finset Pairs) (a a' : Pairs → γ)
    (f : Y → I) (g : τ → Y → J) (sys : γ → τ)
    (hz : Function.Injective z) (hn : 2 ≤ n) (hL : 1 ≤ L) (hc : 3*C ≤ L)
    (hC : 0 ≤ C) (hGK : RichMotionBound z C) (hK : 2 ≤ K₀)
    (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective fun j => (u j,w j))
    (hk : ∀ j, K₀ ≤ ((directMatches z (u j) (w j)).card : ℝ))
    (hB : 1 ≤ B) (hsysCount : (Fintype.card τ : ℝ) ≤ B)
    (hb : 1 ≤ b) (hv : 0 < v) (ht : (10*L*B*b)^25 ≤ t)
    (hsize : b * (2*t^4/v) ≤ K₀) (hsys : ∀ q ∈ Q, sys (a' q) = sys (a q)) :
    let D := fun j => directMatches z (u j) (w j)
    let U := fun j => (D j).image fun p => (f p.1, g (sys j) p.2)
    let μ := fun i => ((univ.filter fun y => f y = i).card : ℝ) / n
    (∀ q ∈ Q, q.1 ∈ D (a q) ∧ q.2 ∈ D (a q)) →
    (∀ q ∈ Q, (q.1.1,q.2.2) ∈ D (a' q) ∧ (q.2.1,q.1.2) ∈ D (a' q)) →
    (∀ j i, (((U j).filter fun p => p.1 = i).card : ℝ) ≤ b) →
    (∀ j i, (((U j).filter fun p => p.2 = i).card : ℝ) ≤ b) →
    ((Q.filter fun q => HeavyMismatch (t^8) v (μ (f q.1.1)) (μ (f q.2.1))).card : ℝ)
      ≤ (8*C+1)*n^3 := by
  intro D U μ hD hD' hI hJ
  have hn' := zero_lt_two.trans_le hn
  have hK' := zero_lt_two.trans_le hK
  have hL' := zero_lt_one.trans_le hL
  have hb' := zero_lt_one.trans_le hb
  have hB' := zero_lt_one.trans_le hB
  have ht₁ : 1 ≤ t := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (show (1 : ℝ) ≤ 10 by norm_num) hL) hB) hb)).trans ht
  have ht' := zero_lt_one.trans_le ht₁
  let K := C * (1 + 2 * log (n/2))
  have hlog := log_nonneg ((one_le_div (by norm_num : (0:ℝ)<2)).mpr hn)
  have hK₁ : 0 ≤ K := by unfold K; positivity
  have hK₂ : K ≤ L^2 := by
    have he : 1 + 2 * log (n/2) ≤ 3*L := by
      linarith only [hL,log_le_log (by positivity : 0 < n/2) (show n/2 ≤ 2*n by linarith)]
    rw [sq]
    exact (mul_le_mul_of_nonneg_left he hC).trans
      ((show C * (3*L) = 3*C*L by ring).trans_le (mul_le_mul_of_nonneg_right hc hL'.le))
  have he := hGK.segment_energy hz hn hC
  let k j := ((D j).card : ℝ)
  have hsq : ∑ j, k j ^ 2 ≤ 2*K*n^3 := by
    have hk₂ (j) : 2 ≤ (directMatches z (u j) (w j) ∩ (univ ×ˢ univ)).card := by
      rw [univ_product_univ,inter_univ]
      exact_mod_cast hK.trans (hk j)
    simpa only [univ_product_univ, inter_univ] using
      sum_sq_directMatches_le univ (Nat.cast_le.mpr (card_le_univ _)) hK₁ hz hu hinj he hk₂
  let Z s := univ.image (g s)
  let ν s i := ((univ.filter fun x => g s x = i).card : ℝ) / n
  have hsub (j) : U j ⊆ univ.image f ×ˢ Z (sys j) := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  have hpos (j) (p) (hp : p ∈ U j) : 0 < μ p.1 ∧ 0 < ν (sys j) p.2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (hsub j hp)
    exact ⟨(label_masses f hn').2 _ hx, (label_masses (g (sys j)) hn').2 _ hy⟩
  have hag := (sum_multi_cell_energy_le univ f g sys hn' (Nat.cast_le.mpr (card_le_univ _))
      hK₁ hz hu hinj he).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsysCount (by positivity)) (by positivity))
  simp only [univ_product_univ,inter_univ] at hag
  have h := card_heavy_pairs_le Q a a' D f g sys (univ.image f) Z μ ν k ht₁
    (show 0 < v/t^4 by positivity) hb'.le
    (fun _ => div_nonneg (Nat.cast_nonneg _) hn'.le)
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) hn'.le)
    (label_masses f hn').1 (fun s => (label_masses (g s) hn').1)
    hD hD' hsys (fun _ => le_rfl) (hGK.sum_rich_le hu hinj hK hk) hsq hsub hpos hI hJ hag
  rw [mul_div_cancel₀ _ (pow_pos ht' 4).ne', ← pow_mul, show 4*2 = 8 by decide] at h
  refine h.trans (le_trans ?_ (popular_comparison_cost hn' hC hK₁ hL hK₂ hK'
    hb (by positivity) hB hsize ht))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [show 2*b/(v/t^4) = b*(2*t^4/v) by rw [div_div_eq_mul_div]; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one))
      ht'.le) (by positivity))) (by norm_num)

end PriceEntropy
