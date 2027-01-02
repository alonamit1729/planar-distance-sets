module

public import Erdos89.MotionCosts
public import Erdos89.Asymptotics

@[expose] public section

/-!
# Two populations in the comparison estimate

A pair of matches in a rectangle gives a comparison between segments
internal to its two sides. Cauchy–Schwarz on the length classes therefore
allows unequal populations.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {A B P : Finset ℂ} {G : Finset Motion} {C : ℝ}

/-- Comparisons whose two segments are drawn from different sets. -/
def cross (A B : Finset ℂ) : Finset Comparison :=
  (A.offDiag ×ˢ B.offDiag).filter fun z => lengthOf z.1 = lengthOf z.2

theorem mem_cross {z : Comparison} :
    z ∈ cross A B ↔ z.1 ∈ A.offDiag ∧ z.2 ∈ B.offDiag ∧ lengthOf z.1 = lengthOf z.2 := by
  simp [cross,and_assoc]

theorem cross_cs (A B : Finset ℂ) :
    (cross A B).card ^ 2 ≤ energy A * energy B := by
  let S := distanceSet A ∪ distanceSet B
  have ha : ∀ p ∈ A.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have hb : ∀ p ∈ B.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  let f := fun z : Comparison => lengthOf z.1
  have hf : Set.MapsTo f ↑(cross A B) (↑S : Set ℝ) := fun _ h => ha _ (mem_cross.mp h).1
  have he (d : ℝ) : ((cross A B).filter (fun z => f z = d)) =
      (A.offDiag.filter (fun p => lengthOf p = d)) ×ˢ
        B.offDiag.filter (fun p => lengthOf p = d) := by
    ext z
    simp only [mem_filter,mem_cross,mem_product,f]
    grind
  unfold energy
  rw [comparisons_card ha,comparisons_card hb,card_eq_sum_card_fiberwise hf]
  simp_rw [he,card_product]
  exact sum_mul_sq_le_sq_mul_sq S _ _

theorem matches_cross (A B : Finset ℂ) (g : Motion) (hg : ‖g.u‖ = 1) :
    (matchesOf (A ×ˢ B) g).offDiag.card ≤
      ((cross A B).filter fun z => ofPair z = g).card := by
  apply card_le_card_of_injOn (fun z => (left z,right z))
  · rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz
    obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hz
    obtain ⟨h₁,e₁⟩ := mem_matchesOf.mp h₁
    obtain ⟨h₂,e₂⟩ := mem_matchesOf.mp h₂
    change g.act x = u at e₁
    change g.act y = v at e₂
    subst u v
    have hx : x ≠ y := fun h => hne (by simp [h])
    have hxy : (x,y) ∈ A.offDiag :=
      mem_offDiag.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1,hx⟩
    apply mem_filter.mpr
    refine ⟨mem_cross.mpr ⟨hxy,mem_offDiag.mpr ⟨(mem_product.mp h₁).2,
      (mem_product.mp h₂).2,(isometry hg).injective.ne hx⟩,(isometry hg).dist_eq x y |>.symm⟩,?_⟩
    apply eq_of_agree hx
    · exact first ((x,y),(g.act x,g.act y))
    · exact second (z:=((x,y),(g.act x,g.act y))) (vec_ne_zero hxy)
  · intro z _ w _ h
    exact congrArg (fun z => (left z,right z)) h

theorem cross_moment (A B : Finset ℂ) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) ≤
      2 * ((cross A B).card:ℝ) := by
  have ht := card_eq_sum_card_fiberwise (s := cross A B) (f := ofPair)
    (t:= G ∪ (cross A B).image ofPair) (fun z h => mem_union_right _ (mem_image_of_mem _ h))
  rw [ht,Nat.cast_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := (cross A B).image ofPair))
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro g h
  have h' := matches_cross A B g (hu g h)
  rw [offDiag_card] at h'
  unfold pop
  split
  · rename_i hj
    have hj' : 2 ≤ (matchesOf (A ×ˢ B) g).card := by exact_mod_cast hj
    exact_mod_cast (show (matchesOf (A ×ˢ B) g).card ^ 2 ≤
      2 * ((cross A B).filter fun z => ofPair z = g).card by
        rw [sq]
        have hm := Nat.mul_le_mul_left (matchesOf (A ×ˢ B) g).card hj'
        omega)
  positivity


/-- Uniform logarithm on the subconfigurations of the original set. -/
theorem SparseCount.energy_sub (hC : SparseCount C) (hc : 0 ≤ C) (ha : A ⊆ P) :
    (energy A:ℝ) ≤ 16*C*A.card^3*L P.card := by
  apply (hC.energy_le hc A).trans
  by_cases h : 1 ≤ A.card
  · exact mul_le_mul_of_nonneg_left (L_mono h (card_le_card ha)) (by positivity)
  have h' : A.card = 0 := by omega
  simp [h']

theorem SparseCount.cross_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (ha : A ⊆ P) (hb : B ⊆ P) :
    ((cross A B).card:ℝ) ≤
      16*C*L P.card * ((A.card:ℝ)*B.card) * Real.sqrt ((A.card:ℝ)*B.card) := by
  have hl := log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply le_trans (b := (energy A:ℝ) * energy B)
  · exact_mod_cast cross_cs A B
  apply (mul_le_mul (hC.energy_sub hc ha) (hC.energy_sub hc hb) (by positivity) (by positivity)).trans_eq
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  ring

/-- Only the cells with at least two matches are charged. -/
def charge (A B : Finset ℂ) (g : Motion) : ℝ :=
  (if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) /
    Real.sqrt ((A.card:ℝ)*B.card)

theorem charge_nonneg (A B : Finset ℂ) (g : Motion) : 0 ≤ charge A B g := by
  unfold charge
  split <;> positivity

theorem SparseCount.charge_le (hC : SparseCount C) (hc : 0 ≤ C)
    (ha : A ⊆ P) (hb : B ⊆ P) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, charge A B g) ≤ 32*C*L P.card * ((A.card:ℝ)*B.card) := by
  unfold charge
  rw [← sum_div]
  have hl := log_scale_nonneg P.card
  by_cases h : (A.card:ℝ) * B.card = 0
  · simp [h]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h)))]
  linarith [cross_moment A B hu,hC.cross_bound hc ha hb]

end Erdos89.Motion
