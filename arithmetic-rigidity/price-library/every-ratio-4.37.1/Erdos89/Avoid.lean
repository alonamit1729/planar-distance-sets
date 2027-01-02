module

public import Mathlib

@[expose] public section

/-!
# Simultaneous avoidance of integer multiples

A separate independently chosen coefficient is used at each nonzero
difference. Once the other coefficients are fixed, at most one choice
can be bad. This gives a finite proof with no size assumptions on the
coordinates being encoded.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}

theorem avoid_one_choice {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hm : Fintype.card ι < m)
    (P : ι → (ι → Fin m) → Prop)
    (h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i) :
    ∃ w, ∀ i, ¬P i w := by
  have hm' : 0 < m := by omega
  have : NeZero m := ⟨hm'.ne'⟩
  let W := (univ : Finset (ι → Fin m))
  let E := fun i => W.filter (P i)
  have he (i) : (E i).card * m ≤ W.card := by
    have hh : (E i).card * (univ : Finset (Fin m)).card ≤ W.card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun p => Function.update p.1 i p.2)
      · exact fun _ _ => mem_univ _
      rintro ⟨v,a⟩ hv ⟨w,b⟩ hw e
      have hx : ∀ j, j ≠ i → v j = w j := by
        intro j hj
        simpa only [Function.update_of_ne hj] using congrFun e j
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hj : j = i
        · subst j
          exact h i v w (mem_filter.mp (mem_product.mp hv).1).2
            (mem_filter.mp (mem_product.mp hw).1).2 hx
        exact hx j hj
      simpa using congrFun e i
    simpa using hh
  by_contra! hh
  have hS : W ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨i,hi⟩ := hh w
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
  have h₁ := Nat.mul_le_mul_right m ((card_le_card hS).trans card_biUnion_le)
  rw [sum_mul] at h₁
  have h₂ := h₁.trans (sum_le_sum (fun i _ => he i))
  rw [sum_const,smul_eq_mul,card_univ,mul_comm] at h₂
  exact (Nat.mul_lt_mul_of_pos_right hm (card_pos.mpr (show W.Nonempty from univ_nonempty))).not_ge h₂

theorem avoid_scalar {x : ℝ} {i j : Fin m} {a b : ℤ} (hm : 3*m ≤ M)
    (ha : |x + (i.val:ℝ)*3 - (M:ℝ)*a| ≤ 1)
    (hb : |x + (j.val:ℝ)*3 - (M:ℝ)*b| ≤ 1) : i = j := by
  have h₁ : (i.val:ℤ)*3 - j.val*3 - (M:ℤ)*(a-b) ≤ 2 := by
    suffices (i.val:ℝ)*3 - j.val*3 - (M:ℝ)*((a:ℝ)-(b:ℝ)) ≤ 2 by exact_mod_cast this
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
  have h₂ : (j.val:ℤ)*3 - i.val*3 + (M:ℤ)*(a-b) ≤ 2 := by
    suffices (j.val:ℝ)*3 - i.val*3 + (M:ℝ)*((a:ℝ)-(b:ℝ)) ≤ 2 by exact_mod_cast this
    linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
  apply Fin.ext
  rcases lt_trichotomy a b with h|rfl|h
  · have h' := mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega) (Int.ofNat_nonneg M)
    omega
  · simp only [sub_self,mul_zero] at h₁ h₂
    omega
  · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega) (Int.ofNat_nonneg M)
    omega

/-- Normalized separation at each nonzero point, with no simultaneous
injective map required. -/
def Detects (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, x ≠ 0 → ∃ f : G →+ ℝ, f x = 3

omit [DecidableEq G] in
theorem Detects.avoid (hg : Detects G) (D : Finset G)
    (hm : 3*(D.card+1) ≤ M) :
    ∃ u : G →+ ℝ, ∀ x ∈ D, x ≠ 0 → ∀ a : ℤ, 1 < |u x - M * (a:ℝ)| := by
  choose! F hF using hg
  let U := fun w : D → Fin (D.card+1) => fun x => ∑ i : D, ((w i).val:ℝ) * F i x
  let P := fun i : D => fun w => (i:G) ≠ 0 ∧ ∃ a : ℤ, |U w i - M * (a:ℝ)| ≤ 1
  have h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i := by
    intro i v w hv hw he
    obtain ⟨hn,a,ha⟩ := hv
    obtain ⟨_,b,hb⟩ := hw
    unfold U at ha hb
    rw [← sum_erase_add _ _ (mem_univ i), hF _ hn] at ha hb
    have hs : (∑ j ∈ univ.erase i, ((v j).val:ℝ) * F j i) =
        ∑ j ∈ univ.erase i, ((w j).val:ℝ) * F j i :=
      sum_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
    rw [hs] at ha
    exact avoid_scalar hm ha hb
  obtain ⟨w,hw⟩ := avoid_one_choice (by simp : Fintype.card D < D.card+1) P h
  have hadd : ∀ a b, U w (a+b) = U w a + U w b := by
    intro a b
    simp only [U,map_add,mul_add,sum_add_distrib]
  refine ⟨AddMonoidHom.mk' _ hadd,?_⟩
  intro x hx hn a
  exact lt_of_not_ge fun h => hw ⟨x,hx⟩ ⟨hn,a,h⟩

end Erdos89.Additive
