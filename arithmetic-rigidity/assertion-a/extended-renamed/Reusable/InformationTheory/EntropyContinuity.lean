module

public import Reusable.InformationTheory.RefiningEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of finite entropy for total variation

The variation distance is half the sum of the absolute differences.
Separate out the common part of the laws, before applying any statistic.
The residual mass is the variation distance. Its entropy is bounded using
the uniform law on the finite label set. This allows a small label set
even when the original sample space is very large.
-/

public section

open Finset Real

namespace InformationTheory

variable {α β : Type*} {s : Finset α} {p q r : α → ℝ}

/-- Log-sum inequality with zeros permitted off the positive support.
Neither weight function needs to be normalized. -/
theorem mul_log_div_le_sum_mul_log_div
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    let P := ∑ i ∈ s, p i
    let Q := ∑ i ∈ s, q i
    P * log (P / Q) ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  intro P Q
  have hP : 0 ≤ P := sum_nonneg hp
  have hQ : 0 ≤ Q := sum_nonneg hq
  have hpos (i) (hi : i ∈ s) (h : 0 < p i) : 0 < P / Q :=
    div_pos (h.trans_le (single_le_sum hp hi)) ((hac i hi h).trans_le (single_le_sum hq hi))
  have hsum : P / Q * Q = P := by
    rcases hQ.eq_or_lt with h | h
    · rw [← h, mul_zero]
      refine (sum_eq_zero fun i hi => ?_).symm
      exact Eq.symm <| (hp i hi).eq_or_lt.resolve_right fun hx =>
        ((hac i hi hx).trans_le (single_le_sum hq hi)).ne h
    exact div_mul_cancel₀ _ h.ne'
  have h := sum_le_sum (s := s) (f := fun i => p i * log (P / Q) + p i - P / Q * q i)
    (g := fun i => p i * log (p i / q i)) (fun i hi => by
      rcases (hp i hi).eq_or_lt with he | he
      · simpa only [← he, zero_mul, add_zero, zero_sub, neg_nonpos] using
          mul_nonneg (div_nonneg hP hQ) (hq i hi)
      have hq' := hac i hi he
      have ht := mul_le_mul_of_nonneg_left
        (one_sub_inv_le_log_of_pos (div_pos he (mul_pos (hpos i hi he) hq'))) he.le
      rw [mul_sub, mul_one, inv_div, mul_div_cancel₀ _ he.ne',
        log_div he.ne' (mul_pos (hpos i hi he) hq').ne', log_mul (hpos i hi he).ne' hq'.ne'] at ht
      rw [log_div he.ne' hq'.ne']
      linarith only [ht])
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hsum, add_sub_cancel_right] at h
  exact h

private theorem log_sum_normalized (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq₁ : ∑ i ∈ s, q i = 1)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    let P := ∑ i ∈ s, p i
    P * log P ≤ (∑ i ∈ s, p i * log (p i)) - ∑ i ∈ s, p i * log (q i) := by
  intro P
  have h := mul_log_div_le_sum_mul_log_div hp hq hac
  dsimp only at h
  rw [hq₁, div_one] at h
  rw [← sum_sub_distrib]
  refine h.trans_eq (sum_congr rfl fun i hi => ?_)
  rcases (hp i hi).eq_or_lt with hz | hi'
  · simp [← hz]
  rw [log_div hi'.ne' (hac i hi hi').ne', mul_sub]

private theorem entropy_diff_le {t : ℝ}
    (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq₁ : ∑ i ∈ s, q i = 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hrp : ∀ i ∈ s, r i ≤ p i)
    (hrq : ∀ i ∈ s, r i ≤ q i) (hr₁ : ∑ i ∈ s, r i = 1 - t) :
    (∑ i ∈ s, q i * log (q i)) - (∑ i ∈ s, p i * log (p i)) ≤
      -(t * log t) - (1-t) * log (1-t) + t * log s.card := by
  let d i := p i - r i
  have hd (i) (hi : i ∈ s) : 0 ≤ d i := sub_nonneg.mpr (hrp i hi)
  have hd₁ : ∑ i ∈ s, d i = t := by
    simp only [d, sum_sub_distrib, hp₁, hr₁, sub_sub_cancel]
  have hn : 0 < (s.card : ℝ) := by
    refine Nat.cast_pos.mpr (card_pos.mpr ?_)
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he] at hp₁
  have ha := log_sum_normalized hr hq hq₁ (fun i hi h => h.trans_le (hrq i hi))
  have hb := log_sum_normalized hd (q := fun _ => (s.card : ℝ)⁻¹)
    (fun _ _ => (inv_pos.mpr hn).le)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hn.ne'])
    (fun _ _ _ => inv_pos.mpr hn)
  dsimp only at ha hb
  rw [hr₁] at ha
  rw [← sum_mul, hd₁, log_inv] at hb
  have hc : (∑ i ∈ s, q i * log (q i)) ≤ ∑ i ∈ s, r i * log (q i) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonpos_right (hrq i hi)
      (log_nonpos (hq i hi) ((single_le_sum hq hi).trans_eq hq₁))
  have he {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : x * log x ≤ x * log y := by
    rcases hx.eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (log_le_log h hy) h.le
  have hf : (∑ i ∈ s, r i * log (r i)) + (∑ i ∈ s, d i * log (d i)) ≤
      ∑ i ∈ s, p i * log (p i) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    refine (add_le_add (he (hr i hi) (hrp i hi))
      (he (hd i hi) (sub_le_self _ (hr i hi)))).trans_eq ?_
    rw [← add_mul, show r i + d i = p i from add_sub_cancel _ _]
  linarith only [ha,hb,hc,hf]

private theorem sum_min_eq (hp₁ : ∑ i ∈ s, p i = 1) (hq₁ : ∑ i ∈ s, q i = 1) :
    (∑ i ∈ s, min (p i) (q i)) = 1 - (∑ i ∈ s, |p i - q i|) / 2 := by
  have he (i) : |p i - q i| = p i + q i - 2 * min (p i) (q i) := by
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp₁, hq₁]
  ring

private theorem abs_entropy_diff_le {t : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq₁ : ∑ i ∈ s, q i = 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hrp : ∀ i ∈ s, r i ≤ p i)
    (hrq : ∀ i ∈ s, r i ≤ q i) (hr₁ : ∑ i ∈ s, r i = 1 - t) :
    |(∑ i ∈ s, p i * log (p i)) - (∑ i ∈ s, q i * log (q i))| ≤
      -(t * log t) - (1-t) * log (1-t) + t * log s.card := by
  rw [abs_sub_le_iff]
  exact ⟨entropy_diff_le hq₁ hp hp₁ hr hrq hrp hr₁, entropy_diff_le hp₁ hq hq₁ hr hrp hrq hr₁⟩

/-- Entropies in nats of two probability vectors differ by at most the
binary entropy of their total variation distance `t` plus `t log |s|`.
The convention is `t = (∑ |p - q|) / 2`, including when `t = 0` or `1`. -/
theorem abs_sum_mul_log_sub_le_tv
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq₁ : ∑ i ∈ s, q i = 1) :
    let t := (∑ i ∈ s, |p i - q i|) / 2
    |(∑ i ∈ s, p i * log (p i)) - (∑ i ∈ s, q i * log (q i))| ≤
      -(t * log t) - (1-t) * log (1-t) + t * log s.card :=
  abs_entropy_diff_le hp hp₁ hq hq₁ (r := fun i => min (p i) (q i))
    (fun i hi => le_min (hp i hi) (hq i hi)) (fun _ _ => min_le_left _ _)
    (fun _ _ => min_le_right _ _) (sum_min_eq hp₁ hq₁)

/-- Entropy continuity for a finite statistic. The total variation distance
is computed on the original laws, while the logarithmic factor counts only
the possible labels. The label set may include cells of zero probability. -/
theorem abs_finsetLabelEntropy_sub_le_tv [DecidableEq β] {cells : Finset β}
    (f : α → β) (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq₁ : ∑ i ∈ s, q i = 1)
    (hf : ∀ i ∈ s, 0 < p i ∨ 0 < q i → f i ∈ cells) :
    let t := (∑ i ∈ s, |p i - q i|) / 2
    |finsetLabelEntropy s p f - finsetLabelEntropy s q f| ≤
      -(t * log t) - (1-t) * log (1-t) + t * log cells.card := by
  intro t
  let m (w : α → ℝ) b := ∑ i ∈ s with f i = b, w i
  let u i := min (p i) (q i)
  have hu (i) (hi : i ∈ s) := le_min (hp i hi) (hq i hi)
  have hn {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (b) (_ : b ∈ cells) : 0 ≤ m w b :=
    sum_nonneg fun i hi => hw i (mem_filter.mp hi).1
  have hm {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
      (hg : ∀ i ∈ s, 0 < w i → f i ∈ cells) : ∑ b ∈ cells, m w b = ∑ i ∈ s, w i := by
    simpa only [mul_one, m] using sum_label_mass_mul hw hg (fun _ => 1)
  have hf₁ (i) (hi : i ∈ s) (h : 0 < p i) := hf i hi (Or.inl h)
  have hf₂ (i) (hi : i ∈ s) (h : 0 < q i) := hf i hi (Or.inr h)
  have hu₁ : ∑ b ∈ cells, m u b = 1 - t :=
    (hm hu (fun i hi h => hf₁ i hi (h.trans_le (min_le_left _ _)))).trans (sum_min_eq hp₁ hq₁)
  rw [finsetLabelEntropy_eq_sum hp hf₁, finsetLabelEntropy_eq_sum hq hf₂, neg_sub_neg, abs_sub_comm]
  exact abs_entropy_diff_le (hn hp) ((hm hp hf₁).trans hp₁) (hn hq) ((hm hq hf₂).trans hq₁)
    (hn hu) (fun _ _ => sum_le_sum fun _ _ => min_le_left _ _)
    (fun _ _ => sum_le_sum fun _ _ => min_le_right _ _) hu₁

/-- Relative entropy contracts upon observing a statistic. The left side
is written on the original space, so the codomain need not be finite. -/
theorem sum_mul_log_div_fiber_le [DecidableEq β] (f : α → β)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    let P := fun b => ∑ i ∈ s with f i = b, p i
    let Q := fun b => ∑ i ∈ s with f i = b, q i
    ∑ i ∈ s, p i * log (P (f i) / Q (f i)) ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  intro P Q
  have hf (i) (hi : i ∈ s) : f i ∈ s.image f := mem_image_of_mem _ hi
  rw [← sum_label_mass_mul hp (fun i hi _ => hf i hi) (fun b => log (P b / Q b)),
    ← sum_fiberwise_of_maps_to hf (fun i => p i * log (p i / q i))]
  exact sum_le_sum fun b _ => mul_log_div_le_sum_mul_log_div
    (s := s.filter fun i => f i = b) (fun i hi => hp i (mem_filter.mp hi).1)
    (fun i hi => hq i (mem_filter.mp hi).1) (fun i hi => hac i (mem_filter.mp hi).1)

/-- Taking a statistic of each coordinate cannot increase mutual information.
The entropy of the statistic pair therefore loses at most the original
mutual information compared to the sum of the two separate entropies. -/
theorem finsetLabelEntropy_add_le_pair_add_finsetMutualInfo
    {ι κ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [DecidableEq κ] {w : α × β → ℝ} (hw : ∀ z, 0 ≤ w z)
    (f : α → ι) (g : β → κ) :
    let a := fun x => ∑ z with z.1 = x, w z
    let b := fun y => ∑ z with z.2 = y, w z
    finsetLabelEntropy univ a f + finsetLabelEntropy univ b g ≤
      finsetLabelEntropy univ w (fun z => (f z.1,g z.2)) + finsetMutualInfo univ w := by
  intro a b
  let c := fun z : α × β => (f z.1,g z.2)
  let v := fun z : α × β => a z.1 * b z.2
  let m := fun u => ∑ z with c z = u, w z
  let l := fun i => ∑ x with f x = i, a x
  let r := fun j => ∑ y with g y = j, b y
  have hp (z) (_ : z ∈ univ) := hw z
  have ha (z : α × β) : w z ≤ a z.1 :=
    single_le_sum (fun x _ => hw x) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hb (z : α × β) : w z ≤ b z.2 :=
    single_le_sum (fun x _ => hw x) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hv (z) (_ : z ∈ univ) : 0 ≤ v z :=
    mul_nonneg ((hw z).trans (ha z)) ((hw z).trans (hb z))
  have hac (z) (_ : z ∈ univ) (h : 0 < w z) : 0 < v z :=
    mul_pos (h.trans_le (ha z)) (h.trans_le (hb z))
  have hrect (u : ι × κ) : (∑ z with c z = u, v z) = l u.1 * r u.2 := by
    have hset : (univ.filter fun z => c z = u) =
        (univ.filter fun x => f x = u.1) ×ˢ (univ.filter fun y => g y = u.2) := by
      ext z
      cases u
      simp [c]
    rw [hset, sum_product]
    exact (sum_mul_sum _ _ _ _).symm
  have h := sum_mul_log_div_fiber_le c hp hv hac
  change ∑ z, w z * log (m (c z) / (∑ x with c x = c z, v x)) ≤ finsetMutualInfo univ w at h
  simp_rw [hrect] at h
  have he (z : α × β) :
      w z * log (m (c z) / (l (c z).1 * r (c z).2)) =
        w z * log (m (c z)) - (w z * log (l (f z.1)) + w z * log (r (g z.2))) := by
    rcases (hw z).eq_or_lt with hz | hz
    · simp [← hz]
    have hm : 0 < m (c z) := hz.trans_le
      (single_le_sum (fun i _ => hw i) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
    have hl : 0 < l (c z).1 := (hz.trans_le (ha z)).trans_le
      (single_le_sum (f := a) (fun _ _ => sum_nonneg fun i _ => hw i) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
    have hr : 0 < r (c z).2 := (hz.trans_le (hb z)).trans_le
      (single_le_sum (f := b) (fun _ _ => sum_nonneg fun i _ => hw i) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
    rw [log_div hm.ne' (mul_pos hl hr).ne', log_mul hl.ne' hr.ne', mul_sub, mul_add]
  simp_rw [he, sum_sub_distrib, sum_add_distrib] at h
  change -(∑ x, a x * log (l (f x))) + -(∑ y, b y * log (r (g y))) ≤
    -(∑ z, w z * log (m (c z))) + finsetMutualInfo univ w
  have h₁ : (∑ x, a x * log (l (f x))) = ∑ z, w z * log (l (f z.1)) :=
    sum_label_mass_mul hp (f := Prod.fst) (fun _ _ _ => mem_univ _) (fun x => log (l (f x)))
  have h₂ : (∑ y, b y * log (r (g y))) = ∑ z, w z * log (r (g z.2)) :=
    sum_label_mass_mul hp (f := Prod.snd) (fun _ _ _ => mem_univ _) (fun y => log (r (g y)))
  rw [h₁,h₂]
  linarith only [h]

end InformationTheory
