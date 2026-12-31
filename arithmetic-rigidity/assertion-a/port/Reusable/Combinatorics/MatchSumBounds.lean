module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Counting weighted pairs through two levels of labels

The ambiguity estimate charges a label to a set of witnesses. A separate
estimate bounds the weight of pairs of fine labels by convolution of their
coarse labels. Together with a weighted fiber estimate this controls the
number of original pairs, even when the fibers have very different sizes.
-/

public section
namespace Finset

variable {α β γ K : Type*}

/-- Bound the cost of the distinct labels by charging each observation to
a set of witnesses. Only the number of distinct labels using a witness
matters, even if many observations with one label use it. -/
theorem sum_image_le_of_bounded_ambiguity [DecidableEq β] [DecidableEq γ]
    [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (B : Finset α) (f : α → β) (W : α → Finset γ) (Z : Finset γ)
    (g : β → K) (w : γ → K) {b : K}
    (hw : ∀ j ∈ Z, 0 ≤ w j) (hW : ∀ q ∈ B, W q ⊆ Z)
    (hg : ∀ q ∈ B, g (f q) ≤ ∑ j ∈ W q, w j)
    (hamb : ∀ j ∈ Z, (((B.filter fun q => j ∈ W q).image f).card : K) ≤ b) :
    ∑ s ∈ B.image f, g s ≤ b * ∑ j ∈ Z, w j := by
  let A (j : γ) := (B.filter fun q => j ∈ W q).image f
  calc
    _ ≤ ∑ s ∈ B.image f, ∑ j ∈ Z with s ∈ A j, w j := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
      refine (hg q hq).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
      · exact fun j hj => mem_filter.mpr ⟨hW q hq hj, mem_image_of_mem _
          (mem_filter.mpr ⟨hq,hj⟩)⟩
      · exact fun j hj _ => hw j (mem_filter.mp hj).1
    _ ≤ _ := by
      simp_rw [sum_filter]
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hw j hj)
      exact (Nat.mono_cast (card_le_card (show ((B.image f).filter fun s => s ∈ A j) ⊆
        A j from fun _ hs => (mem_filter.mp hs).2))).trans (hamb j hj)


/-- The total coarse weight on pairs of fine labels with sums in `S` is
at most the convolution mass on `S` times the square of the maximum
fiber size. The weights need not sum to one. -/
theorem sum_mul_le_convolution_of_bounded_fibers {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (U : Finset β) (f : β → G) (X S : Finset G) (μ : G → K) (P : Finset (β × β))
    {b : K} (hμ : ∀ i, 0 ≤ μ i) (hX : ∀ u ∈ U, f u ∈ X)
    (hdeg : ∀ i, ((U.filter fun u => f u = i).card : K) ≤ b)
    (hP : ∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U ∧ f p.1 + f p.2 ∈ S) :
    ∑ p ∈ P, μ (f p.1) * μ (f p.2) ≤
      b^2 * ∑ s ∈ S, ∑ i ∈ X, μ i * μ (s-i) := by
  let g (p : β × β) := f p.1 + f p.2
  have hg (p) (hp : p ∈ P) : g p ∈ S := (hP p hp).2.2
  rw [← sum_fiberwise_of_maps_to hg, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hi (p) (hp : p ∈ P.filter fun p => g p = s) : f p.1 ∈ X :=
    hX _ (hP _ (mem_filter.mp hp).1).1
  rw [← sum_fiberwise_of_maps_to (g := fun p => f p.1) hi, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let R := (P.filter fun p => g p = s).filter fun p => f p.1 = i
  have he (p) (hp : p ∈ R) : f p.1 = i ∧ f p.2 = s-i := by
    obtain ⟨h,h₁⟩ := mem_filter.mp hp
    exact ⟨h₁, eq_sub_iff_add_eq.mpr (by rw [← h₁, add_comm]; exact (mem_filter.mp h).2)⟩
  have hr : R ⊆ (U.filter fun u => f u = i) ×ˢ (U.filter fun u => f u = s-i) := by
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := hP p (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,(he p hp).1⟩, mem_filter.mpr ⟨h₂,(he p hp).2⟩⟩
  calc
    _ = ∑ _ ∈ R, μ i * μ (s-i) := sum_congr rfl fun p hp => by rw [(he p hp).1,(he p hp).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hμ _) (hμ _))
      refine (Nat.mono_cast (card_le_card hr)).trans ?_
      rw [card_product, Nat.cast_mul, sq]
      exact mul_le_mul (hdeg i) (hdeg (s-i)) (Nat.cast_nonneg _)
        ((Nat.cast_nonneg _).trans (hdeg i))

/-- Weighted Cauchy--Schwarz for pairs of observations. The cost of a
label is the square of its full fiber size divided by its weight. The
remaining factor charges each observed label pair only once. -/
theorem card_sq_le_weighted_fiber_product [DecidableEq β]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : Finset α) (c : α → β) (U : Finset β) (w : β → K) (B : Finset (α × α))
    (hB : ∀ q ∈ B, q.1 ∈ D ∧ q.2 ∈ D ∧ c q.1 ∈ U ∧ c q.2 ∈ U)
    (hw : ∀ u ∈ U, 0 < w u) :
    (B.card : K)^2 ≤ (∑ u ∈ U, ((D.filter fun x => c x = u).card : K)^2 / w u)^2 *
      ∑ p ∈ B.image (fun q => (c q.1,c q.2)), w p.1 * w p.2 := by
  let g (q : α × α) := (c q.1,c q.2)
  let P := B.image g
  let l (u : β) := ((D.filter fun x => c x = u).card : K)
  let a (p : β × β) := l p.1 * l p.2
  let v (p : β × β) := w p.1 * w p.2
  have hP : P ⊆ U ×ˢ U := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (hB q hq).2.2
  have hv (p) (hp : p ∈ U ×ˢ U) : 0 < v p :=
    mul_pos (hw _ (mem_product.mp hp).1) (hw _ (mem_product.mp hp).2)
  have hc : (B.card : K) ≤ ∑ p ∈ P, a p := by
    rw [card_eq_sum_card_image g B, Nat.cast_sum]
    refine sum_le_sum fun p _ => ?_
    unfold a l
    rw [← Nat.cast_mul, ← card_product]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro q hmem
    obtain ⟨hq,rfl⟩ := mem_filter.mp hmem
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(hB q hq).1,rfl⟩,
      mem_filter.mpr ⟨(hB q hq).2.1,rfl⟩⟩
  have hv' (p) (hp : p ∈ P) := hv p (hP hp)
  calc
    _ ≤ (∑ p ∈ P, a p)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    _ ≤ (∑ p ∈ P, (a p)^2 / v p) * ∑ p ∈ P, v p := by
      rcases P.eq_empty_or_nonempty with he|hp
      · simp [he]
      exact (div_le_iff₀ (sum_pos hv' hp)).mp (sq_sum_div_le_sum_sq_div P a hv')
    _ ≤ (∑ p ∈ U ×ˢ U, (a p)^2 / v p) * ∑ p ∈ P, v p :=
      mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hP
        (fun p hp _ => div_nonneg (sq_nonneg _) (hv p hp).le))
        (sum_nonneg fun p hp => (hv' p hp).le)
    _ = _ := by
      refine congrArg (· * ∑ p ∈ P, v p) ?_
      rw [sum_product, sq (∑ u ∈ U, _), sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [a,v,l,mul_pow,div_mul_div_comm]

end Finset
