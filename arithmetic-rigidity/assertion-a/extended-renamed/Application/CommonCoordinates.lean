module

public import Application.SingleCoordinate
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Common coordinate normalization before the projection induction

Each affine change is fixed before the intersection. No doubling datum
is transferred to that intersection.
-/
public section
open Finset Real Filter
namespace PriceEntropy

/-- Data on the initial set in §7.1. The affine action still holds on
all matches. The two concentration conclusions hold on every further
subset, relative to the original cardinality. -/
structure CommonCoordinates {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
    (z : Y → ℂ) (L : ℝ) (J : Finset (ℂ × ℂ)) (V : ι → Y → ℂ) (u : ι → ↥J → ℂ)
    (P : Finset Y) : Prop where
  loss : (Fintype.card Y:ℝ) - P.card ≤ Fintype.card ι *
    ((Fintype.card Y:ℝ)/L^(3/50:ℝ))
  injective : ∀ i, Function.Injective (V i)
  action : ∀ i j, ∃ t : ℂ, ∀ p ∈ directMatches z j.val.1 j.val.2, V i p.2 = u i j*V i p.1+t
  bound : ∀ i, ∀ x ∈ P, ‖V i x‖ ≤ exp (1035*(log L)^3)
  disks : ∀ i, ∀ S ⊆ P, ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
    ∀ c : ℂ, ((S.filter fun x => ‖V i x-c‖ ≤ exp (-1035*H)).card:ℝ)
      < (Fintype.card Y:ℝ)*exp (-H)
  slopes : ∀ i, ∀ S ⊆ P, ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
    ∀ c : ℂ, c ≠ 0 →
      (∑ j : ↥J with ‖u i j/c-1‖ ≤ exp (-1035*H),
        ((directMatches z j.val.1 j.val.2 ∩ (S ×ˢ S)).card:ℝ)^2) ≤
          (Fintype.card Y:ℝ)^3*exp (-100*H)

/-- Normalize any finite family of affine coordinates simultaneously.
The threshold precedes the family. The dependence on its size is explicit. -/
theorem eventually_common_coordinates {B D : ℝ} (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι]
      (z : Y → ℂ) (Z : ι → Y → ℂ),
      let n := (Fintype.card Y : ℝ)
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      ∀ u w : ι → ↥J → ℂ,
      L = log (2*n) → 2 ≤ n → Function.Injective z → (∀ i, Function.Injective (Z i)) →
      ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      (∀ i j, ∀ p ∈ directMatches z j.val.1 j.val.2, Z i p.2 = u i j * Z i p.1 + w i j) →
      ∃ (b : ι → ℂ) (R : ι → ℝ) (P : Finset Y), (∀ i, 0 < R i) ∧
        CommonCoordinates z L J (fun i x => (Z i x-b i)/(R i:ℂ)) u P := by
  filter_upwards [eventually_single_coordinate hB hSS hTwo] with L hs
  intro Y ι _ _ _ z Z n J u w hL hn hz hZ hd ha
  choose b R E hR hE hout htest using
    fun i => hs z (Z i) (u i) (w i) hL hn hz (hZ i) hd (ha i)
  let W := univ.biUnion fun i => univ \ E i
  let P := univ \ W
  have he (i : ι) : P ⊆ E i := by
    intro x hx
    by_contra h
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩)
  refine ⟨b,R,P,hR,?_,?_,?_,fun i x hx => hout i x (he i hx),?_,?_⟩
  · have hw : (W.card:ℝ) ≤ Fintype.card ι * (n/L^(3/50:ℝ)) := by
      refine (Nat.cast_le.mpr (card_biUnion_le (s := univ) (t := fun i => univ \ E i))).trans ?_
      rw [Nat.cast_sum]
      refine (sum_le_sum (g := fun _ => n/L^(3/50:ℝ)) fun i _ => ?_).trans_eq
        (by rw [sum_const,nsmul_eq_mul,card_univ])
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
      exact hE i
    have heq : n - P.card = W.card := by
      unfold P n
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _),
        sub_sub_cancel]
    exact heq.trans_le hw
  · intro i x y h
    have hr : (R i:ℂ) ≠ 0 := by exact_mod_cast (hR i).ne'
    exact hZ i (sub_left_inj.mp ((div_left_inj₀ hr).mp h))
  · intro i j
    refine ⟨(w i j+u i j*b i-b i)/(R i:ℂ),?_⟩
    intro p hp
    rw [ha i j p hp]
    ring
  · intro i S hS H hH hH' c
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (hS.trans (he i))))) ((htest i H hH hH').1 c)
  · intro i S hS H hH hH'
    exact (htest i H hH hH').2 S (hS.trans (he i))

end PriceEntropy
