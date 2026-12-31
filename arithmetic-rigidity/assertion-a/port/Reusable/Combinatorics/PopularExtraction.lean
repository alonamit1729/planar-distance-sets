module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From popular sums to small difference sets with nonuniform labels

The input relation is directed. Comparability of the two populations goes
both ways, but popularity is only required relative to the first population.
No symmetry of the exceptional set or exclusion of loops is needed.

Instead of counting shifts into a popular superlevel set, weight the pair
of sums by the product of their multiplicities. Their total weight is the
fourth power of the sample size. Every retained difference contributes at
least a controlled fraction of this total by its common neighbors.
-/

public section

open scoped Pointwise
namespace Finset

/-- Count pairs with a prescribed sum of labels by convolving the fiber sizes.
Only the image of the first map needs to be summed over. -/
theorem card_filter_sum_labels_eq_sum_mul {α β G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : Finset α) (Q : Finset β) (f : α → G) (g : β → G) (s : G) :
    ((P ×ˢ Q).filter fun z => f z.1 + g z.2 = s).card =
      ∑ i ∈ P.image f, (P.filter fun x => f x = i).card * (Q.filter fun y => g y = s-i).card := by
  let A := (P ×ˢ Q).filter fun z => f z.1 + g z.2 = s
  have hh : Set.MapsTo (fun p : α × β => f p.1) A (P.image f) :=
    fun _ h => mem_image_of_mem f (mem_product.mp (mem_filter.mp h).1).1
  rw [card_eq_sum_card_fiberwise hh]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨x,y⟩
  simp only [A, mem_filter, mem_product, eq_sub_iff_add_eq]
  constructor
  · rintro ⟨⟨⟨hx,hy⟩,hs⟩,rfl⟩
    exact ⟨⟨hx,rfl⟩,⟨hy,(add_comm _ _).trans hs⟩⟩
  · rintro ⟨⟨hx,rfl⟩,⟨hy,hs⟩⟩
    exact ⟨⟨⟨hx,hy⟩,(add_comm _ _).trans hs⟩,rfl⟩

variable {α G : Type*} [DecidableEq α] [DecidableEq G]

/-- Prune labels of out-degree below three quarters of the population,
keeping all points of every surviving label. The missing pairs need
only be covered by a given exceptional set. -/
theorem exists_whole_fibers_common_neighbors (P : Finset α) (f : α → G)
    (R : G → G → Prop) (B : Finset (α × α))
    (hb : ∀ x ∈ P, ∀ y ∈ P, (x, y) ∉ B → R (f x) (f y)) :
    ∃ E ⊆ P, (P.card - E.card) * P.card ≤ 4 * B.card ∧
      (∀ x ∈ P, f x ∈ E.image f → x ∈ E) ∧
      ∀ i ∈ E.image f, ∀ j ∈ E.image f, ∃ W ⊆ P, P.card ≤ 2 * W.card ∧
        ∀ z ∈ W, R i (f z) ∧ R j (f z) := by
  classical
  let N (i : G) := P.filter fun y => R i (f y)
  let E := P.filter fun x => 3 * P.card ≤ 4 * (N (f x)).card
  have hEP : E ⊆ P := filter_subset _ _
  have hdeg (i) (hi : i ∈ E.image f) : 3 * P.card ≤ 4 * (N i).card := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  refine ⟨E, hEP, ?_, fun x hx hi => mem_filter.mpr ⟨hx, hdeg _ hi⟩, ?_⟩
  · have hbad (x) (hx : x ∈ P \ E) :
        P.card ≤ 4 * (B.filter fun t => t.1 = x).card := by
      obtain ⟨hxp,hxe⟩ := mem_sdiff.mp hx
      have hlt : ¬ 3 * P.card ≤ 4 * (N (f x)).card :=
        fun h => hxe (mem_filter.mpr ⟨hxp,h⟩)
      have hc : (P \ N (f x)).card ≤ (B.filter fun t => t.1 = x).card := by
        refine card_le_card_of_injOn (fun y => (x,y)) ?_ ?_
        · intro y hy
          obtain ⟨hyp, hyn⟩ := mem_sdiff.mp hy
          exact mem_filter.mpr ⟨by_contra fun h =>
            hyn (mem_filter.mpr ⟨hyp,hb x hxp y hyp h⟩), rfl⟩
        · exact fun _ _ _ _ h => congrArg Prod.snd h
      have hsum := card_sdiff_add_card_eq_card (show N (f x) ⊆ P from filter_subset _ _)
      omega
    rw [← card_sdiff_of_subset hEP]
    calc
      _ = ∑ _ ∈ P \ E, P.card := by simp
      _ ≤ ∑ x ∈ P \ E, 4 * (B.filter fun t => t.1 = x).card := sum_le_sum hbad
      _ = 4 * (B.filter fun z => z.1 ∈ P \ E).card := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter B (P \ E) Prod.fst]
      _ ≤ _ := Nat.mul_le_mul_left 4 (card_filter_le _ _)
  intro i hi j hj
  have hu : (N i ∪ N j).card ≤ P.card := card_le_card (union_subset
    (filter_subset _ _) (filter_subset _ _))
  refine ⟨N i ∩ N j, (inter_subset_left).trans (filter_subset _ _), ?_, ?_⟩
  · have h1 := hdeg i hi
    have h2 := hdeg j hj
    have h3 := card_inter_add_card_union (N i) (N j)
    omega
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  exact ⟨(mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩

variable [AddGroup G] {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A weighted common-shift bound. Multiple shifts realizing the same
difference are counted with their actual weights. -/
theorem card_sub_mul_le_of_weighted_shifts (X S : Finset G) (w : G → 𝕜)
    {D L : 𝕜} (hD : 0 ≤ D) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i ∈ X, ∀ j ∈ X, ∃ W : Finset G,
      (∀ z ∈ W, i + z ∈ S ∧ j + z ∈ S) ∧
      L ≤ D * ∑ z ∈ W, w (i+z) * w (j+z)) :
    ((X-X).card : 𝕜) * L ≤ D * (∑ s ∈ S, w s)^2 := by
  let g (p : G × G) := p.1 - p.2
  let q (p : G × G) := w p.1 * w p.2
  have hq (p) : 0 ≤ q p := mul_nonneg (hw _) (hw _)
  have hcount (t) (ht : t ∈ X-X) :
      L ≤ D * ∑ p ∈ (S ×ˢ S) with g p = t, q p := by
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_sub.mp ht
    obtain ⟨W,hs,hw'⟩ := h i hi j hj
    refine hw'.trans (mul_le_mul_of_nonneg_left ?_ hD)
    refine sum_le_sum_of_injOn (fun z => (i+z,j+z)) ?_ ?_ (fun _ _ => le_rfl)
      (fun p _ _ => hq p)
    · exact fun _ _ _ _ h' => add_left_cancel (congrArg Prod.fst h')
    · intro p hp
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr (hs z hz), add_sub_add_right_eq_sub i j z⟩
  calc
    _ = ∑ _ ∈ X-X, L := by simp
    _ ≤ ∑ t ∈ X-X, D * ∑ p ∈ (S ×ˢ S) with g p = t, q p := sum_le_sum hcount
    _ = D * ∑ p ∈ (S ×ˢ S) with g p ∈ X-X, q p := by
      rw [← mul_sum, sum_fiberwise_eq_sum_filter]
    _ ≤ D * ∑ p ∈ (S ×ˢ S), q p := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hq p)) hD
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

omit [DecidableEq α] [AddGroup G] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem sum_card_of_whole_fibers (P E : Finset α) (f : α → G)
    (he : E ⊆ P) (hf : ∀ x ∈ P, f x ∈ E.image f → x ∈ E) :
    ∑ i ∈ E.image f, ((P.filter fun x => f x = i).card : 𝕜) = E.card := by
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  congr 2
  ext x
  exact ⟨fun h => hf x (mem_filter.mp h).1 (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨he h, mem_image_of_mem _ h⟩⟩

/-- Popular sums extraction for nonuniform fibers, using raw counts. The
exception set may contain pairs outside the sample. The returned subset is a
union of fibers, so the populations in the conclusion need no recomputation. -/
theorem exists_small_sub_of_popular_sums (P : Finset α) (f : α → G)
    (B : Finset (α × α)) (hP : P.Nonempty) (hsize : 8 * B.card ≤ P.card^2)
    {K C : 𝕜} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hgood :
      let m (i : G) : 𝕜 := (P.filter fun x => f x = i).card
      let w (s : G) : 𝕜 := ((P ×ˢ P).filter fun z => f z.1 + f z.2 = s).card
      ∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ B → m (f x) ≤ K * m (f y) ∧
        m (f y) ≤ K * m (f x) ∧ m (f x) * P.card ≤ C * w (f x + f y)) :
    ∃ E ⊆ P, (P.card - E.card) * P.card ≤ 4 * B.card ∧ P.card ≤ 2 * E.card ∧
      (∀ x ∈ P, f x ∈ E.image f → x ∈ E) ∧
      let X := E.image f
      let m (i : G) : 𝕜 := (P.filter fun x => f x = i).card
      ((X-X).card : 𝕜) ≤ 4 * K^3 * C^2 * X.card ∧
        ∀ i ∈ X, (P.card : 𝕜) ≤ 2 * K^2 * X.card * m i ∧
          (X.card : 𝕜) * m i ≤ K^2 * P.card := by
  let m (i : G) : 𝕜 := (P.filter fun x => f x = i).card
  let g (p : α × α) := f p.1 + f p.2
  let w (s : G) : 𝕜 := ((P ×ˢ P).filter fun z => g z = s).card
  let R (i j : G) := m i ≤ K * m j ∧ m j ≤ K * m i ∧ m i * P.card ≤ C * w (i+j)
  obtain ⟨E,he,hloss,hf,hn⟩ := exists_whole_fibers_common_neighbors P f R B hgood
  have hp : 0 < P.card := card_pos.mpr hP
  have hhalf : P.card ≤ 2 * E.card := by
    have hcard := card_le_card he
    have htotal : (P.card - E.card) * P.card + E.card * P.card = P.card * P.card := by
      rw [← add_mul, Nat.sub_add_cancel hcard]
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    rw [sq] at hsize
    omega
  refine ⟨E,he,hloss,hhalf,hf,?_⟩
  let X := E.image f
  have hmr (i) : 0 ≤ m i := Nat.cast_nonneg _
  have hwr (i) : 0 ≤ w i := Nat.cast_nonneg _
  have hpr : 0 < (P.card : 𝕜) := Nat.cast_pos.mpr hp
  have hm (i) (hi : i ∈ X) (j) (hj : j ∈ X) : m i ≤ K^2 * m j := by
    obtain ⟨W,_,hc,h⟩ := hn i hi j hj
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨hz₁,hz₂⟩ := h z hz
    rw [sq,mul_assoc]
    exact hz₁.1.trans (mul_le_mul_of_nonneg_left hz₂.2.1 hK)
  have hsum : ∑ i ∈ X, m i = E.card := sum_card_of_whole_fibers P E f he hf
  have havg (i) (hi : i ∈ X) :
      (P.card : 𝕜) ≤ 2 * K^2 * X.card * m i ∧ (X.card : 𝕜) * m i ≤ K^2 * P.card := by
    constructor
    · calc
        _ ≤ 2 * (E.card : 𝕜) := by exact_mod_cast hhalf
        _ = 2 * ∑ j ∈ X, m j := by rw [hsum]
        _ ≤ 2 * ∑ _ ∈ X, K^2 * m i := by
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => hm j hj i hi) (by norm_num)
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    · calc
        _ = ∑ _ ∈ X, m i := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ X, K^2 * m j := sum_le_sum (hm i hi)
        _ = K^2 * E.card := by rw [← mul_sum, hsum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card he)) (sq_nonneg _)
  refine ⟨?_,havg⟩
  let S := (P ×ˢ P).image g
  have htot : ∑ s ∈ S, w s = (P.card : 𝕜)^2 := by
    unfold w S
    rw [← Nat.cast_sum, ← card_eq_sum_card_image, card_product, Nat.cast_mul, sq]
  apply le_of_mul_le_mul_right _ (pow_pos hpr 4)
  rw [show (P.card : 𝕜)^4 = (P.card^2 : 𝕜)^2 by ring, ← htot]
  refine card_sub_mul_le_of_weighted_shifts X S w (by positivity) hwr ?_
  intro i hi j hj
  rw [htot]
  obtain ⟨W,hW,hc,hw⟩ := hn i hi j hj
  refine ⟨W.image f,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact ⟨mem_image.mpr ⟨(x,t),mem_product.mpr ⟨he hx,hW ht⟩,rfl⟩,
      mem_image.mpr ⟨(y,t),mem_product.mpr ⟨he hy,hW ht⟩,rfl⟩⟩
  have hmass : (P.card : 𝕜) ≤ 2 * ∑ z ∈ W.image f, m z := by
    refine (show (P.card : 𝕜) ≤ 2 * W.card by exact_mod_cast hc).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [card_eq_sum_card_image f W, Nat.cast_sum]
    exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hW))
  have hterm (z) (hz : z ∈ W.image f) :
      m z * (P.card : 𝕜)^3 ≤ 2 * K^3 * C^2 * X.card * (w (i+z) * w (j+z)) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := hw t ht
    calc
      _ = m (f t) * (P.card : 𝕜) * (P.card : 𝕜)^2 := by ring
      _ ≤ (K * m i) * (2 * K^2 * X.card * m j) * (P.card : 𝕜)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h₁.2.1 (havg j hj).1 hpr.le (mul_nonneg hK (hmr i))) (sq_nonneg _)
      _ = 2 * K^3 * X.card * ((m i * P.card) * (m j * P.card)) := by ring
      _ ≤ 2 * K^3 * X.card * ((C * w (i+f t)) * (C * w (j+f t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁.2.2 h₂.2.2 (mul_nonneg (hmr j) hpr.le)
          (mul_nonneg hC (hwr _))) (by positivity)
      _ = _ := by ring
  calc
    _ = (P.card : 𝕜) * (P.card : 𝕜)^3 := by ring
    _ ≤ (2 * ∑ z ∈ W.image f, m z) * (P.card : 𝕜)^3 :=
      mul_le_mul_of_nonneg_right hmass (pow_nonneg hpr.le _)
    _ = 2 * ∑ z ∈ W.image f, m z * (P.card : 𝕜)^3 := by
      rw [← sum_mul]; ring
    _ ≤ 2 * ∑ z ∈ W.image f, 2 * K^3 * C^2 * X.card * (w (i+z) * w (j+z)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)
    _ = _ := by rw [← mul_sum]; ring

end Finset
