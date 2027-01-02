module

public import Erdos89.Broad

@[expose] public section

/-!
# A difference bound for the retained source labels

Every retained difference has many representations by differences
of popular sums. Count common neighbors first with multiplicities and
then with just their source labels.
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {d}

theorem common_labels (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.width P T ≤ 4*T^24 * (((d.neighbors P T x ∩ d.neighbors P T y).image d.X).card:ℝ) := by
  let V := d.neighbors P T x ∩ d.neighbors P T y
  have hv : (P.card:ℝ) ≤ 4 * V.card := by
    have hc := common_card hx hy
    exact_mod_cast (show P.card ≤ 4 * V.card by unfold V; omega)
  have h₁ : (V.card:ℝ) * d.width P T ≤ ((V.image d.X).card : ℝ) * (T^24 * P.card) := by
    rw [← freq_sum (show ∀ z ∈ V, d.X z ∈ V.image d.X from fun _ hz => mem_image_of_mem _ hz),
      sum_mul,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hh := (mem_filter.mp (mem_inter.mp hz).1).2.2.1
    have hs : freq V d.X (d.X z) ≤ d.sizeX (d.X z) := by
      apply Nat.cast_le.mpr
      exact card_le_card (filter_subset_filter _ (inter_subset_left.trans (filter_subset _ _)))
    calc
      _ ≤ T^8 * d.sizeX (d.X x) * d.width P T :=
        mul_le_mul_of_nonneg_right (hs.trans hh) (d.width_nonneg _ _)
      _ = T^8 * (d.width P T * d.sizeX (d.X x)) := by ring
      _ ≤ T^8 * (T^16 * P.card) := mul_le_mul_of_nonneg_left (retained_upper hd hx) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card by positivity)
  change _ ≤ _ * (_ * ((V.image d.X).card:ℝ))
  linarith [mul_le_mul_of_nonneg_right hv (d.width_nonneg P T)]

theorem difference_reps (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    (hn : P.card ≤ 4*(d.retain P T).card)
    {a : ι} (ha : a ∈ d.broad P T - d.broad P T) :
    d.width P T ≤ 4*T^24 *
      freq (d.largeSums P T ×ˢ d.largeSums P T) (fun z => z.1-z.2) a := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  apply (common_labels hd hu hp hx hy).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun k => (d.X x + k,d.X y + k))
  · intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨largeSums_mem hn hx h₁,largeSums_mem hn hy h₂⟩,
      add_sub_add_right_eq_sub _ _ _⟩
  intro a _ b _ e
  exact add_left_cancel (congrArg Prod.fst e)

theorem small_doubling (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    (hn : P.card ≤ 4*(d.retain P T).card) :
    ((d.broad P T - d.broad P T).card:ℝ) ≤ 64*T^80*d.width P T := by
  let S := d.largeSums P T
  let X := d.broad P T
  let f := fun z : ι × ι => z.1-z.2
  have hs : (∑ a ∈ X-X, freq (S ×ˢ S) f a) ≤ (S.card:ℝ)^2 := by
    have hf : ∀ x ∈ S ×ˢ S, f x ∈ (X-X) ∪ (S ×ˢ S).image f :=
      fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)
    apply (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => freq_nonneg ..)).trans
    rw [freq_sum hf,card_product,Nat.cast_mul,sq]
  have hw : 0 < d.width P T := by
    have hc := card_pos.mp (show 0 < (d.retain P T).card by omega)
    exact Nat.cast_pos.mpr (card_pos.mpr (hc.image _))
  apply le_of_mul_le_mul_right _ hw
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun a ha => difference_reps hd hu hp hn ha).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs.trans (pow_le_pow_left₀ (by positivity)
    (largeSums_card hd hp) 2)) (by positivity : 0 ≤ 4*T^24)).trans_eq
  ring

end Cells
end Erdos89
