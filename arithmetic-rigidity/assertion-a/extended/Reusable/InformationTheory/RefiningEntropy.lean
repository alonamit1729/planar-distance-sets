module

public import Reusable.InformationTheory.FiniteMutualInfo
import Mathlib.Tactic.Linarith

/-!
# Entropy of successively refined finite observations

Labels live in arbitrary types. Only the induced partition on the positive
atoms matters. In a sequence of refinements conditioned on a common side
observation, the side entropy is paid only at the initial level.
-/

@[expose] public section

open Finset Real

namespace InformationTheory

variable {α ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Entropy in nats of the label `f` under the weights `p` on `s`, written
as an expectation on atoms. For probability weights it is the Shannon
entropy of the pushforward. No ambient enumeration of labels is needed. -/
noncomputable def finsetLabelEntropy (s : Finset α) (p : α → ℝ) (f : α → ι) : ℝ :=
  -(∑ a ∈ s, p a * log (∑ b ∈ s with f b = f a, p b))

variable {s : Finset α} {p : α → ℝ} {f : α → ι} {g : α → κ} {cells : Finset ι}

/-- Group the weighted expectation of a label function. One can omit any
null labels from the sum or add unoccupied labels. -/
theorem sum_label_mass_mul (hp : ∀ a ∈ s, 0 ≤ p a)
    (hf : ∀ a ∈ s, 0 < p a → f a ∈ cells) (u : ι → ℝ) :
    (∑ i ∈ cells, (∑ b ∈ s with f b = i, p b) * u i) = ∑ a ∈ s, p a * u (f a) := by
  refine Eq.trans ?_ ((sum_fiberwise_eq_sum_filter s cells f (fun a => p a * u (f a))).trans
    (sum_filter_of_ne fun a ha hn => hf a ha ((hp a ha).lt_of_ne fun he =>
      hn (by rw [← he, zero_mul]))))
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

/-- Compute label entropy by summing over any finite set carrying the
pushforward. In particular, zero-probability labels may be omitted. -/
theorem finsetLabelEntropy_eq_sum (hp : ∀ a ∈ s, 0 ≤ p a)
    (hf : ∀ a ∈ s, 0 < p a → f a ∈ cells) :
    finsetLabelEntropy s p f =
      -(∑ i ∈ cells, (∑ b ∈ s with f b = i, p b) * log (∑ b ∈ s with f b = i, p b)) :=
  congrArg Neg.neg (sum_label_mass_mul hp hf (fun i => log (∑ b ∈ s with f b = i, p b))).symm

/-- Coarsening the label after summing atom weights gives the same law as
coarsening on the atoms themselves. -/
theorem sum_label_mass_filter (hp : ∀ a ∈ s, 0 ≤ p a)
    (hf : ∀ a ∈ s, 0 < p a → f a ∈ cells) (u : ι → κ) (j : κ) :
    (∑ i ∈ cells with u i = j, ∑ a ∈ s with f a = i, p a) =
      ∑ a ∈ s with u (f a) = j, p a := by
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using
    sum_label_mass_mul hp hf (fun i => if u i = j then 1 else 0)

private theorem label_mass_pos (hp : ∀ a ∈ s, 0 ≤ p a) (f : α → ι)
    {a : α} (ha : a ∈ s) (ha' : 0 < p a) :
    0 < ∑ b ∈ s with f b = f a, p b :=
  ha'.trans_le (single_le_sum (fun b hb => hp b (mem_filter.mp hb).1)
    (mem_filter.mpr ⟨ha,rfl⟩))

/-- Refining a partition increases entropy. The implication between
equality tests is required only on the positive support. -/
theorem finsetLabelEntropy_mono (hp : ∀ a ∈ s, 0 ≤ p a)
    (h : ∀ a ∈ s, 0 < p a → ∀ b ∈ s, 0 < p b → g a = g b → f a = f b) :
    finsetLabelEntropy s p f ≤ finsetLabelEntropy s p g := by
  apply neg_le_neg
  refine sum_le_sum fun a ha => ?_
  rcases (hp a ha).eq_or_lt with hz | ha'
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ ha'.le
  apply log_le_log (label_mass_pos hp g ha ha')
  rw [← sum_filter_of_ne (s := s.filter fun b => g b = g a) (f := p)
    (p := fun b => 0 < p b) (fun b hb hb' => (hp b (mem_filter.mp hb).1).lt_of_ne hb'.symm)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun b hb _ => hp b (mem_filter.mp hb).1)
  intro b hb
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb, h b hb hb' a ha ha' he⟩

/-- Recoding a label without changing its partition on positive atoms
leaves its entropy unchanged. No globally defined inverse is necessary. -/
theorem finsetLabelEntropy_congr (hp : ∀ a ∈ s, 0 ≤ p a)
    (h : ∀ a ∈ s, 0 < p a → ∀ b ∈ s, 0 < p b → (f a = f b ↔ g a = g b)) :
    finsetLabelEntropy s p f = finsetLabelEntropy s p g :=
  le_antisymm
    (finsetLabelEntropy_mono hp fun a ha pa b hb pb => (h a ha pa b hb pb).mpr)
    (finsetLabelEntropy_mono hp fun a ha pa b hb pb => (h a ha pa b hb pb).mp)

/-- Conditional entropy of a fine label given its coarsening, computed
over an arbitrary list of fine labels carrying the law. Null coarse
groups and null cells do not affect the identity. -/
theorem conditional_label_entropy_eq_sub (hp : ∀ a ∈ s, 0 ≤ p a)
    (hf : ∀ a ∈ s, 0 < p a → f a ∈ cells) (u : ι → κ) :
    let r i := ∑ a ∈ s with f a = i, p a
    let m j := ∑ i ∈ cells with u i = j, r i
    (-(∑ i ∈ cells, r i * log (r i / m (u i)))) =
      finsetLabelEntropy s p f - finsetLabelEntropy s p (u ∘ f) := by
  intro r m
  have hm (j) : m j = ∑ a ∈ s with (u ∘ f) a = j, p a := sum_label_mass_filter hp hf u j
  rw [sum_label_mass_mul hp hf (fun i => log (r i / m (u i))),
    finsetLabelEntropy, finsetLabelEntropy, neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
  refine congrArg Neg.neg (sum_congr rfl fun a ha => ?_)
  rcases (hp a ha).eq_or_lt with hz | ha'
  · simp [← hz]
  rw [hm, ← mul_sub, ← log_div (label_mass_pos hp f ha ha').ne'
    (label_mass_pos hp (u ∘ f) ha ha').ne']
  rfl

/-- Subadditivity for labels of the same finite probability space. -/
theorem finsetLabelEntropy_pair_le (hp : ∀ a ∈ s, 0 ≤ p a)
    (hp₁ : ∑ a ∈ s, p a = 1) (f : α → ι) (g : α → κ) :
    finsetLabelEntropy s p (fun a => (f a, g a)) ≤
      finsetLabelEntropy s p f + finsetLabelEntropy s p g := by
  let z a := (f a, g a)
  let t := s.image f ×ˢ s.image g
  let u i := ∑ b ∈ s with f b = i, p b
  let v j := ∑ b ∈ s with g b = j, p b
  let r i := ∑ b ∈ s with z b = i, p b
  have hz a (ha : a ∈ s) : z a ∈ t :=
    mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ ha⟩
  have hu : ∑ i ∈ s.image f, u i = 1 :=
    (sum_fiberwise_of_maps_to (fun _ ha => mem_image_of_mem f ha) p).trans hp₁
  have hv : ∑ j ∈ s.image g, v j = 1 :=
    (sum_fiberwise_of_maps_to (fun _ ha => mem_image_of_mem g ha) p).trans hp₁
  have hs : (∑ i ∈ t, u i.1 * v i.2) ≤ 1 := by
    rw [sum_product, ← sum_mul_sum, hu, hv, one_mul]
  have hac i (_ : i ∈ t) (hi : 0 < r i) : 0 < u i.1 * v i.2 := by
    apply mul_pos
    · refine hi.trans_le (sum_le_sum_of_subset_of_nonneg ?_
        (fun b hb _ => hp b (mem_filter.mp hb).1))
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1, congrArg Prod.fst (mem_filter.mp hb).2⟩
    · refine hi.trans_le (sum_le_sum_of_subset_of_nonneg ?_
        (fun b hb _ => hp b (mem_filter.mp hb).1))
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1, congrArg Prod.snd (mem_filter.mp hb).2⟩
  have h := sum_mul_log_div_nonneg (p := r) (q := fun i => u i.1 * v i.2)
    (fun _ _ => sum_nonneg fun a ha => hp a (mem_filter.mp ha).1)
    ((sum_fiberwise_of_maps_to hz p).trans hp₁)
    (fun _ _ => mul_nonneg (sum_nonneg fun a ha => hp a (mem_filter.mp ha).1)
      (sum_nonneg fun a ha => hp a (mem_filter.mp ha).1)) hs hac
  have h' : 0 ≤ ∑ a ∈ s, p a * log (r (z a) / (u (f a) * v (g a))) :=
    h.trans_eq (sum_label_mass_mul hp (fun a ha _ => hz a ha)
      (fun i => log (r i / (u i.1 * v i.2))))
  have he : (∑ a ∈ s, p a * log (r (z a) / (u (f a) * v (g a)))) =
      ∑ a ∈ s, p a * (log (r (z a)) - (log (u (f a)) + log (v (g a)))) := by
    refine sum_congr rfl fun a ha => ?_
    rcases (hp a ha).eq_or_lt with hz' | ha'
    · simp [← hz']
    have hu' : 0 < u (f a) := label_mass_pos hp f ha ha'
    have hv' : 0 < v (g a) := label_mass_pos hp g ha ha'
    have hr' : 0 < r (z a) := label_mass_pos hp z ha ha'
    rw [log_div hr'.ne' (mul_pos hu' hv').ne', log_mul hu'.ne' hv'.ne']
  rw [he] at h'
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h'
  change -(∑ a ∈ s, p a * log (r (z a))) ≤
    -(∑ a ∈ s, p a * log (u (f a))) + -(∑ a ∈ s, p a * log (v (g a)))
  linarith only [h']

variable {L I G : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (I n)]
  [∀ n, DecidableEq (G n)]

/-- Exact entropy telescope for successive refinements with a fixed side
observation. At step `n`, equality of fine codes represents equality of
the next level together with the side label. Applying the group map
represents equality at the current level with that same side label.
This implies refinement on each side fibre. No constraints are imposed
on how the two codes are related across steps or on null atoms.

The lower bound for the sum pays for the side label only once and does
not assume that it is determined by the terminal level. -/
theorem sum_conditional_label_entropy {m : ℕ} (hp : ∀ a ∈ s, 0 ≤ p a)
    (hp₁ : ∑ a ∈ s, p a = 1) (level : ∀ n, α → L n) (side : α → ι)
    (cells : ∀ n, Finset (I n)) (fine : ∀ n, α → I n) (group : ∀ n, I n → G n)
    (hf : ∀ n < m, ∀ a ∈ s, 0 < p a → fine n a ∈ cells n)
    (hcode : ∀ n < m, ∀ a ∈ s, 0 < p a → ∀ b ∈ s, 0 < p b →
      (fine n a = fine n b ↔ level (n+1) a = level (n+1) b ∧ side a = side b) ∧
      (group n (fine n a) = group n (fine n b) ↔ level n a = level n b ∧ side a = side b)) :
    let r n i := ∑ a ∈ s with fine n a = i, p a
    let w n j := ∑ i ∈ cells n with group n i = j, r n i
    let H n := finsetLabelEntropy s p (fun a => (level n a, side a))
    let E n := -(∑ i ∈ cells n, r n i * log (r n i / w n (group n i)))
    (∑ n ∈ range m, E n) = H m - H 0 ∧
      finsetLabelEntropy s p (level m) - finsetLabelEntropy s p (level 0) -
        finsetLabelEntropy s p side ≤ ∑ n ∈ range m, E n := by
  intro r w H E
  have he n (hn : n < m) : E n = H (n+1) - H n := by
    refine (conditional_label_entropy_eq_sub hp (hf n hn) (group n)).trans
      (congrArg₂ (· - ·) ?_ ?_)
    · refine finsetLabelEntropy_congr hp fun a ha pa b hb pb => ?_
      rw [Prod.mk.injEq]
      exact (hcode n hn a ha pa b hb pb).1
    · refine finsetLabelEntropy_congr hp fun a ha pa b hb pb => ?_
      rw [Prod.mk.injEq]
      exact (hcode n hn a ha pa b hb pb).2
  have ht : (∑ n ∈ range m, E n) = H m - H 0 :=
    (sum_congr rfl (fun n hn => he n (mem_range.mp hn))).trans (sum_range_sub H m)
  refine ⟨ht, ?_⟩
  have h₀ : H 0 ≤ finsetLabelEntropy s p (level 0) + finsetLabelEntropy s p side :=
    finsetLabelEntropy_pair_le hp hp₁ (level 0) side
  have hm : finsetLabelEntropy s p (level m) ≤ H m :=
    finsetLabelEntropy_mono hp fun _ _ _ _ _ _ e => congrArg Prod.fst e
  linarith only [ht, h₀, hm]

/-- The logarithm of the size of any set carrying the label law bounds
the entropy. Only positive atoms have to map into that set. -/
theorem finsetLabelEntropy_le_log_card (hp : ∀ a ∈ s, 0 ≤ p a)
    (hp₁ : ∑ a ∈ s, p a = 1) (hf : ∀ a ∈ s, 0 < p a → f a ∈ cells) :
    finsetLabelEntropy s p f ≤ log (cells.card : ℝ) := by
  let r i := ∑ a ∈ s with f a = i, p a
  have hr i (_ : i ∈ cells) : 0 ≤ r i := sum_nonneg fun a ha => hp a (mem_filter.mp ha).1
  have hr₁ : ∑ i ∈ cells, r i = 1 := by
    simpa only [mul_one, hp₁, r] using sum_label_mass_mul hp hf (fun _ => 1)
  have hc : 0 < (cells.card : ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), sum_empty] at hr₁
    exact zero_ne_one hr₁
  have h := sum_mul_log_div_nonneg (q := fun _ => (cells.card : ℝ)⁻¹) hr hr₁
    (fun _ _ => (inv_pos.mpr hc).le)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun _ _ _ => inv_pos.mpr hc)
  have he : (∑ i ∈ cells, r i * log (r i / (cells.card : ℝ)⁻¹)) =
      (∑ i ∈ cells, r i * log (r i)) + log (cells.card : ℝ) := by
    conv_rhs => rhs; rw [← one_mul (log _), ← hr₁, sum_mul]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rcases (hr i hi).eq_or_lt with hz | hi'
    · simp [← hz]
    rw [div_inv_eq_mul, log_mul hi'.ne' hc.ne', mul_add]
  rw [finsetLabelEntropy_eq_sum hp hf]
  exact neg_le_iff_add_nonneg.mpr (h.trans_eq (he.trans (add_comm _ _)))

end InformationTheory
