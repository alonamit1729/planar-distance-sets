module

public import Erdos89.Thickening
public import Erdos89.Bessel

@[expose] public section

/-!
# A large sieve inequality for residue kernels in a balanced box

The cost of the off-diagonal Gram errors is absorbed by the small
boundary of the averaging set. No uniformity in the field is needed.
-/

noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

def level (e : Place K → ℕ) (B : Finset (Place K)) (Q : ℝ) :=
  short B (fun p => Real.log (normQ e p)) (Real.log Q)

def test (e : Place K → ℕ) := term (kernel (residue e))

theorem square_large_sieve (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ}, 0 < n → ∀ {Q : ℝ}, 1 ≤ Q →
      Q^6 ≤ scale (Module.finrank ℚ K) n → ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      ∀ B (A : Finset (𝓞 K)), A ⊆ box K (C * scale (Module.finrank ℚ K) n) →
      ∑ S ∈ level e B Q, |∑ p ∈ A ×ˢ A, test e S p| ≤ D * n * A.card := by
  obtain ⟨a,b,-,hb,hcount⟩ := ideal_bounds K
  have hb' := one_le_pow₀ (n:=2) hb
  have hO := one_le_outerConstant K hc
  let c := 2*b^2*outerConstant K C
  have hO' : outerConstant K C ≤ c := le_mul_of_one_le_left (one_pos.le.trans hO) (by linarith)
  refine ⟨2*c,by linarith,?_⟩
  intro n hn Q hq hs e he B A ha
  have hq' := one_pos.trans_le hq
  obtain ⟨U,V,hu,huv,hv,hU,hthin⟩ := averaging_set K hc hq hn hs
  let I := level e B Q
  have hI : (I.card : ℝ) ≤ b*Q :=
    (Nat.cast_le.mpr (card_short he B hq')).trans (hcount Q hq).2
  let τ := 2*((V.card:ℝ)-U.card)*Q^2
  have hτ : 0 ≤ τ := mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card huv)))) (sq_nonneg _)
  have he' : (I.card:ℝ)^2*τ ≤ c * n := by
    calc
      _ ≤ (b*Q)^2*τ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hI _) hτ
      _ = 2*b^2*(Q^4*((V.card:ℝ)-U.card)) := by unfold τ; ring
      _ ≤ 2*b^2*(outerConstant K C*n) :=
        mul_le_mul_of_nonneg_left hthin (by positivity)
      _ = c * n := by unfold c; ring
  have hM := hU.trans (mul_le_mul_of_nonneg_right hO' (Nat.cast_nonneg _))
  rw [mul_assoc 2 c (n : ℝ)]
  apply bessel_kernels (test e) (ha.trans hu) _ hM he'
  intro S hS T hT x y
  choose r hr hr' using exists_short_rep e (S ∪ T)
  have hr'' (j) : r j ∈ box K (width K * Q^2) := by
    apply box_mono _ (hr j)
    rw [← sizeI_code]
    exact mul_le_mul_of_nonneg_left (sizeI_pair_small hq' hS hT) (width_nonneg K)
  have hprod (s) (h : s ∈ I) : ∏ p ∈ s, (Fintype.card (Res e p):ℝ) ≤ Q := by
    simp_rw [card_res,← sizeI_code]
    exact short_size hq' h
  exact gram_bound (residue e) (residue_add e) r hr' huv
    (fun j => hv _ (hr'' j)) (hprod S hS) (hprod T hT) x y

theorem test_symm (e : Place K → ℕ) (S : Finset (Place K)) (x y : 𝓞 K) :
    test e S (x,y) = test e S (y,x) := by
  apply prod_congr rfl
  exact fun p _ => center_symm _ _

theorem polarize {α : Type} (f : α × α → ℝ) (hf : ∀ x y, f (x,y) = f (y,x))
    {A T : Finset α} (h : Disjoint A T) :
    2 * |∑ p ∈ A ×ˢ T, f p| ≤
      |∑ p ∈ (A ∪ T) ×ˢ (A ∪ T), f p| + |∑ p ∈ A ×ˢ A, f p| + |∑ p ∈ T ×ˢ T, f p| := by
  have hs : (∑ p ∈ T ×ˢ A, f p) = ∑ p ∈ A ×ˢ T, f p := by
    rw [sum_product_right,sum_product]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => hf y x
  have he : 2 * (∑ p ∈ A ×ˢ T, f p) =
      (∑ p ∈ (A ∪ T) ×ˢ (A ∪ T), f p) - (∑ p ∈ A ×ˢ A, f p) - (∑ p ∈ T ×ˢ T, f p) := by
    rw [two_mul,← hs]
    conv_lhs => lhs; rw [hs]
    simp only [sum_product,sum_union h,sum_add_distrib]
    ring
  rw [← abs_of_pos (show 0 < (2:ℝ) by norm_num), ← abs_mul,he]
  exact (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)

theorem large_sieve (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ}, 0 < n → ∀ {Q : ℝ}, 1 ≤ Q →
      Q^6 ≤ scale (Module.finrank ℚ K) n → ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      ∀ B (A T : Finset (𝓞 K)), Disjoint A T → (A ∪ T).card ≤ n →
      A ∪ T ⊆ box K (C * scale (Module.finrank ℚ K) n) →
      ∑ S ∈ level e B Q, |∑ p ∈ A ×ˢ T, test e S p| ≤ D * n^2 := by
  obtain ⟨D,hD,h⟩ := square_large_sieve K hc
  refine ⟨D,hD,?_⟩
  intro n hn Q hq hs e he B A T hat hn' hsub
  specialize h hn hq hs e he B
  have h1 := h _ hsub
  have h2 := h _ (subset_union_left.trans hsub)
  have h3 := h _ (subset_union_right.trans hsub)
  have hp := sum_le_sum (s := level e B Q) (fun S _ => polarize (test e S) (test_symm e S) hat)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at hp
  have hn'' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn')
    (mul_nonneg (one_pos.le.trans hD) (Nat.cast_nonneg n))
  rw [card_union_of_disjoint hat,Nat.cast_add] at h1 hn''
  linarith only [hp,h1,h2,h3,hn'']

end Erdos89.Lattice
