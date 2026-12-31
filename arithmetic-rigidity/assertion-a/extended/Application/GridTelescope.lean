module

public import Application.AdaptiveGrid
public import Application.EndpointCells
public import Reusable.InformationTheory.RefiningEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing a grid step by entropy in §§8 and 29

Use the very same conditional deficit as in the finite affine estimate.
The fine label records both a finer grid location and a direction code.
The group records the preceding grid location and the same direction code.
They may be reindexed independently at every step.
-/

public section

open Real Finset InformationTheory

namespace PriceEntropy.NestedGrid

variable {A : Type*} {s : Finset A} {p : A → ℝ}

/-- The grid deficit is nonnegative under the fibre count of a nested
grid. Unused cells and whole groups of zero mass are allowed. -/
theorem deficit_nonneg {ι G : Type*} [DecidableEq ι] [DecidableEq G]
    {D : ℕ} {J : ℝ} {cells : Finset ι} {group : ι → G} {fine : A → ι}
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp₁ : ∑ a ∈ s, p a = 1)
    (hf : ∀ a ∈ s, 0 < p a → fine a ∈ cells)
    (hc : ∀ j, ((cells.filter fun i => group i = j).card : ℝ) = (exp J ^ D) ^ 2) :
    0 ≤ deficit D J cells group s p fine := by
  let r i := ∑ a ∈ s with fine a = i, p a
  let m j := ∑ i ∈ cells with group i = j, r i
  let N := (exp J ^ D) ^ 2
  let q i := m (group i) / N
  have hN : 0 < N := by unfold N; positivity
  have hr i (_ : i ∈ cells) : 0 ≤ r i := sum_nonneg fun a ha => hp a (mem_filter.mp ha).1
  have hr₁ : ∑ i ∈ cells, r i = 1 := by
    simpa only [mul_one, hp₁, r] using sum_label_mass_mul hp hf (fun _ => 1)
  obtain ⟨hm,he⟩ := uniform_fiber_cost group (fun _ => N) hr hc
  have hq₁ : ∑ i ∈ cells, q i = 1 := by
    have hg i (hi : i ∈ cells) : group i ∈ cells.image group := mem_image_of_mem _ hi
    rw [← sum_fiberwise_of_maps_to hg q, ← hr₁, ← sum_fiberwise_of_maps_to hg r]
    exact sum_congr rfl fun j _ => hm j
  have hq i (_ : i ∈ cells) : 0 ≤ q i :=
    div_nonneg (sum_nonneg fun j hj => hr j (mem_filter.mp hj).1) hN.le
  have hac i (hi : i ∈ cells) (hi' : 0 < r i) : 0 < q i :=
    div_pos (hi'.trans_le (single_le_sum (fun j hj => hr j (mem_filter.mp hj).1)
      (mem_filter.mpr ⟨hi,rfl⟩))) hN
  have hlog : log N = 2 * D * J := by
    unfold N
    rw [log_pow, log_pow, log_exp, Nat.cast_ofNat, mul_assoc]
  simp only [← sum_mul, hr₁, one_mul, hlog] at he
  exact (sum_mul_log_div_nonneg hr hr₁ hq hq₁.le hac).trans_eq he

variable {L I G : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (I n)]
  [∀ n, DecidableEq (G n)] {V : Type*} [DecidableEq V]

/-- The deficits telescope exactly for the joint grid and direction
labels. Removing the direction from both endpoint entropies costs at
most its entropy once. A minimizing step satisfies the resulting average
bound. Here `D` is the paired real dimension, so the step budget is
`4 * d * J` when `D = 2 * d`.

Only equality of codes on positive atoms is used. This accommodates
restricting the group type to occupied groups and filling in their empty
fine cells, as required by the geometric estimate. -/
theorem deficit_telescope {m : ℕ} (D : ℕ) (J : ℝ) (hp : ∀ a ∈ s, 0 ≤ p a)
    (hp₁ : ∑ a ∈ s, p a = 1) (level : ∀ n, A → L n) (side : A → V)
    (cells : ∀ n, Finset (I n)) (fine : ∀ n, A → I n) (group : ∀ n, I n → G n)
    (hf : ∀ n < m, ∀ a ∈ s, 0 < p a → fine n a ∈ cells n)
    (hcode : ∀ n < m, ∀ a ∈ s, 0 < p a → ∀ b ∈ s, 0 < p b →
      (fine n a = fine n b ↔ level (n+1) a = level (n+1) b ∧ side a = side b) ∧
      (group n (fine n a) = group n (fine n b) ↔ level n a = level n b ∧ side a = side b)) :
    let Δ n := deficit D J (cells n) (group n) s p (fine n)
    let H n := finsetLabelEntropy s p (fun a => (level n a, side a))
    let B := m * (2 * D * J) + finsetLabelEntropy s p (level 0) +
      finsetLabelEntropy s p side - finsetLabelEntropy s p (level m)
    (∑ n ∈ range m, Δ n) = m * (2 * D * J) + H 0 - H m ∧
      (∑ n ∈ range m, Δ n) ≤ B ∧
      (0 < m → ∃ n < m, (∀ k < m, Δ n ≤ Δ k) ∧ Δ n ≤ B / m) := by
  intro Δ H B
  obtain ⟨he,hl⟩ := sum_conditional_label_entropy hp hp₁ level side cells fine group hf hcode
  have he' : (∑ n ∈ range m, Δ n) = m * (2 * D * J) + H 0 - H m := by
    unfold Δ deficit
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, he]
    exact sub_sub_eq_add_sub _ _ _
  have hb : (∑ n ∈ range m, Δ n) ≤ B := by
    unfold Δ deficit B
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith only [hl]
  refine ⟨he', hb, ?_⟩
  intro hm
  obtain ⟨n,hn,hmin⟩ := exists_min_image (range m) Δ ⟨0,mem_range.mpr hm⟩
  refine ⟨n,mem_range.mp hn, fun k hk => hmin k (mem_range.mpr hk), ?_⟩
  have h := (sum_le_sum hmin).trans hb
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm] at h
  exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr h

end PriceEntropy.NestedGrid

namespace PriceEntropy.NestedGrid

variable {X Y : Type*} [Fintype X] [DecidableEq Y]

private theorem mass_le_of_cover {Z : Type*} [DecidableEq Z] (f : X → Y) (g : X → Z)
    {M R : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ j, ((univ.filter fun x => g x = j).card : ℝ) / Fintype.card X ≤ M)
    (hcover : ∀ i, (((univ.filter fun x => f x = i).image g).card : ℝ) ≤ R) (i : Y) :
    ((univ.filter fun x => f x = i).card : ℝ) / Fintype.card X ≤ R * M := by
  let t := univ.filter fun x => f x = i
  have h j (_ : j ∈ t.image g) :
      ((t.filter fun x => g x = j).card : ℝ) / Fintype.card X ≤ M := by
    apply le_trans _ (hmax j)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (subset_univ t)))) (Nat.cast_nonneg _)
  rw [card_eq_sum_card_image g, Nat.cast_sum, sum_div]
  exact (sum_le_card_nsmul _ _ _ h).trans (by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcover i) hM)

variable [DecidableEq X] {z : X → ℂ}
  {L I G : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (I n)]
  [∀ n, DecidableEq (G n)] [∀ n, Fintype (I n)] [∀ n, Fintype (G n)]
  {V : Type*} [DecidableEq V]

local notation "Pairs" => ((X × X) × (X × X))

/-- A finite grid step estimate for the box argument in §29. The single
point reference cell mass is bounded by `exp (-d*T + E)`. Each last
grid cell meets at most `exp B` of these reference cells on the point
set. This allows the incomplete last scale and unrelated grid shifts.
The first ordered match supplies the two point coordinates.

The comparison law may have zero weights. At each step the coarse code
records the grid pair and the direction class. The additional fine index
enumerates the children of such a code, including empty children. -/
theorem planar_grid_step {s : Finset Pairs} {K C A T J E B : ℝ} {P : ↥s → ℝ}
    {m d : ℕ} (hm : 0 < m) (ht : 2 * m * J ≤ T)
    (hz : Function.Injective z) (hn : (2 : ℝ) ≤ Fintype.card X)
    (hc : ∀ q ∈ s, IsComparison z q)
    (hK : 8 * C ≤ K) (hC : 1 ≤ C)
    (hr : ∀ q ∈ s, let g := directMotion z q
                    let k := ((directMatches z g.1 g.2).card : ℝ)
                    K ≤ k ∧ k ≤ Fintype.card X / K)
    (hSS : SpatialBound C)
    (hp : ∀ i, 0 ≤ P i) (hp₁ : ∑ i, P i = 1)
    (hsq : ∑ i, P i ^ 2 ≤ exp A / ((Fintype.card X : ℝ) ^ 3 * log (2 * (Fintype.card X : ℝ))))
    (ha : 1 ≤ A) (hA : A ≤ log K / 6)
    (hL : 12 * log (2 * log (2 * (Fintype.card X : ℝ))) ≤ log K)
    (cell : X → Y) (level : ∀ n, X → L n)
    (hmax : ∀ j, ((univ.filter fun x => cell x = j).card : ℝ) / Fintype.card X ≤
      exp (-(d : ℝ) * T + E))
    (hcover : ∀ i, (((univ.filter fun x => level m x = i).image cell).card : ℝ) ≤ exp B)
    (side : ↥s → V) (coarse : ∀ n, ↥s → G n) (fine : ∀ n, ↥s → I n)
    (hcount : ∀ n < m, (Fintype.card (I n) : ℝ) = (exp J ^ (2*d)) ^ 2)
    (hcode : ∀ n < m, ∀ a b, 0 < P a → 0 < P b →
      let y k (i : ↥s) := (level k i.val.1.1, level k i.val.1.2)
      (coarse n a = coarse n b ↔ y n a = y n b ∧ side a = side b) ∧
      (coarse n a = coarse n b ∧ fine n a = fine n b ↔
        y (n+1) a = y (n+1) b ∧ side a = side b)) :
    let D := (8 * C) ^ 2
    let c := 4 + 2 * log (40 * D ^ 2) + √(40 * D ^ 2)
    let U := 2 * log ((univ.image (level 0)).card : ℝ) + log ((univ.image side).card : ℝ) +
      2 * E + 2 * B + c * A
    let Δ n := deficit (2*d) J univ Prod.fst univ P (fun i => (coarse n i, fine n i))
    (∑ n ∈ range m, Δ n) ≤ U ∧ ∃ n < m, 0 ≤ Δ n ∧ Δ n ≤ U / m := by
  intro D c U Δ
  have hlast := planar_endpoint_cell_entropy hz hn hc hK hC hr hSS hp hp₁ hsq ha hA hL
    (level m) (mass_le_of_cover (level m) cell (exp_pos _).le hmax hcover)
  let y n (i : ↥s) := (level n i.val.1.1, level n i.val.1.2)
  let H n := finsetLabelEntropy univ P (y n)
  let S := finsetLabelEntropy univ P side
  have hw : ∀ i ∈ univ, 0 ≤ P i := fun i _ => hp i
  have h₀ : H 0 ≤ 2 * log ((univ.image (level 0)).card : ℝ) := by
    rw [two_mul]
    apply (finsetLabelEntropy_pair_le hw hp₁ (fun i => level 0 i.val.1.1)
      (fun i => level 0 i.val.1.2)).trans
    exact add_le_add
      (finsetLabelEntropy_le_log_card hw hp₁ fun i _ _ => mem_image_of_mem _ (mem_univ _))
      (finsetLabelEntropy_le_log_card hw hp₁ fun i _ _ => mem_image_of_mem _ (mem_univ _))
  have hs : S ≤ log ((univ.image side).card : ℝ) :=
    finsetLabelEntropy_le_log_card hw hp₁ (fun i hi _ => mem_image_of_mem _ hi)
  have hbudget : m * (2 * ((2*d : ℕ) : ℝ) * J) + H 0 + S - H m ≤ U := by
    change (-2) * log (exp B * exp (-(d : ℝ) * T + E)) - c * A ≤ H m at hlast
    rw [← exp_add, log_exp] at hlast
    unfold U
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h₀, hs, hlast, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
  have htel := deficit_telescope (m := m) (2*d) J hw hp₁ y side
    (fun n => (univ : Finset (G n × I n))) (fun n i => (coarse n i, fine n i))
    (fun _ => Prod.fst) (fun _ _ _ _ _ => mem_univ _) (by
      intro n h a _ pa b _ pb
      obtain ⟨hc', hf'⟩ := hcode n h a b pa pb
      rw [Prod.mk.injEq]
      exact ⟨hf',hc'⟩)
  obtain ⟨n, hn', _, hd⟩ := htel.2.2 hm
  refine ⟨htel.2.1.trans hbudget, n, hn', ?_, hd.trans
    (div_le_div_of_nonneg_right hbudget (Nat.cast_nonneg _))⟩
  apply deficit_nonneg hw hp₁ (fun _ _ _ => mem_univ _)
  intro j
  rw [← hcount n hn']
  have he : (univ.filter fun i : G n × I n => i.1 = j) = {j} ×ˢ univ := by
    ext ⟨a,b⟩
    simp [eq_comm]
  rw [he, card_product, card_singleton, one_mul, card_univ]

end PriceEntropy.NestedGrid
