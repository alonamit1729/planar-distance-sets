module

public import Erdos89.IdealCount

@[expose] public section

/-!
# An averaging set with small boundary

We thicken the integral box by increments sufficient to translate by
a simultaneous residue representative. Among ⌈Q⁴⌉ increments there is
one with a small boundary. The bound Q⁶ ≤ R keeps all these sets inside
a box of constant enlargement.
-/

noncomputable section
open Finset NumberField
open scoped Classical

namespace Erdos89.Lattice

theorem thin_increment (f : ℕ → ℝ) (h : 0 ≤ f 0) {m : ℕ} (hm : 0 < m) :
    ∃ i < m, (m : ℝ) * (f (i+1) - f i) ≤ f m := by
  have hsum : (∑ i ∈ range m, (m:ℝ) * (f (i+1)-f i)) ≤
      ∑ _i ∈ range m, f m := by
    rw [← mul_sum,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ h) (Nat.cast_nonneg _)
  obtain ⟨i,hi,he⟩ := exists_le_of_sum_le ⟨0,mem_range.mpr hm⟩ hsum
  exact ⟨i,mem_range.mp hi,he⟩

variable {K : Type} [Field K] [NumberField K]

def outerConstant (K : Type) [Field K] [NumberField K] (C : ℝ) :=
  (2 * (C + 2 * width K) + 1) ^ Module.finrank ℚ K

theorem one_le_outerConstant (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    1 ≤ outerConstant K C :=
  one_le_pow₀ (by linarith [width_nonneg K])

theorem averaging_set (K : Type) [Field K] [NumberField K] {C Q : ℝ} (hc : 0 ≤ C)
    (hq : 1 ≤ Q) {n : ℕ} (hn : 0 < n) (hs : Q^6 ≤ scale (Module.finrank ℚ K) n) :
    ∃ U V : Finset (𝓞 K),
      box K (C * scale (Module.finrank ℚ K) n) ⊆ U ∧ U ⊆ V ∧
      (∀ y ∈ box K (width K * Q^2), ∀ x ∈ U, x+y ∈ V) ∧
      (U.card : ℝ) ≤ outerConstant K C * n ∧
      Q^4 * ((V.card : ℝ) - U.card) ≤ outerConstant K C * n := by
  let R := scale (Module.finrank ℚ K) n
  let W := width K * Q^2
  let m := ⌈Q^4⌉₊
  have hq' : 0 < Q := one_pos.trans_le hq
  have hw := width_nonneg K
  have hw' : 0 ≤ W := mul_nonneg hw (sq_nonneg _)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hcost : (m : ℝ) * W ≤ (2*width K) * R := by
    have hh : (m : ℝ) ≤ 2 * Q^4 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ Q^4)).le.trans (by linarith [one_le_pow₀ (n:=4) hq])
    calc
      _ ≤ 2 * Q^4 * W := mul_le_mul_of_nonneg_right hh hw'
      _ = (2 * width K) * Q^6 := by unfold W; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  let F (i : ℕ) := box K (C*R + i*W)
  have hmono : Monotone F := by
    intro i j hij
    apply box_mono
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hw')
  have hmax : ((F m).card : ℝ) ≤ outerConstant K C * n := by
    have hsub : F m ⊆ box K ((C+2*width K)*R) := by
      apply box_mono
      rw [add_mul]
      exact add_le_add le_rfl hcost
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_scaled_box K (show 0 ≤ C+2*width K by positivity) hn)
  obtain ⟨i,hi,hthin⟩ := thin_increment (fun j => ((F j).card : ℝ)) (Nat.cast_nonneg _) hm
  have huv := hmono (show i ≤ i+1 by omega)
  refine ⟨F i,F (i+1),?_,huv,?_,(Nat.cast_le.mpr (card_le_card (hmono hi.le))).trans hmax,?_⟩
  · apply box_mono
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hw')
  · intro y hy x hx
    have he : C*R + (i:ℝ)*W + width K * Q^2 = C*R + ((i+1:ℕ):ℝ)*W := by
      push_cast
      unfold W
      ring
    exact box_mono he.le (add_box hx hy)
  · exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
      (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card huv)))).trans (hthin.trans hmax)

theorem sizeI_code_union (e : Place K → ℕ) (S T : Finset (Place K)) :
    sizeI (code e (S ∪ T)) ≤ sizeI (code e S) * sizeI (code e T) := by
  apply le_trans (le_mul_of_one_le_right (sizeI_pos _).le (one_le_sizeI (code e (S ∩ T))))
  simp only [sizeI_code]
  exact (prod_union_inter (f := normQ e)).le

theorem sizeI_pair_small {Q : ℝ} (hq : 0 < Q) {e : Place K → ℕ} {B S T : Finset (Place K)}
    (hs : S ∈ Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q))
    (ht : T ∈ Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q)) :
    sizeI (code e (S ∪ T)) ≤ Q^2 := by
  rw [sq]
  exact (sizeI_code_union e S T).trans (mul_le_mul (short_size hq hs) (short_size hq ht)
    (sizeI_pos _).le hq.le)

end Erdos89.Lattice
