module

public import Erdos89.LongCount

@[expose] public section

/-!
# Passing from few long segments to a small diameter
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

variable {m : ℕ}

variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}

theorem loss_trans {V : Finset ℂ} (hu : U ⊆ S) (hv : V ⊆ U)
    (h : ((S \ U).card:ℝ) ≤ u) (h' : ((U \ V).card:ℝ) ≤ v) :
    ((S \ V).card:ℝ) ≤ u+v := by
  have he : (S \ V).card = (S \ U).card + (U \ V).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hv
    have := card_sdiff_add_card_eq_card (hv.trans hu)
    omega
  rw [he,Nat.cast_add];exact add_le_add h h'

theorem crop (hd : 0 ≤ D) (hu : 0 ≤ u)
    (he : ((longEdges S (along a f) D).card:ℝ) ≤ u^2) :
    Nearly a S u (2*D) f := by
  by_cases hh : (S.card:ℝ) ≤ u
  · exact ⟨∅,empty_subset _,by simpa using hh,osc_le (by positivity) (by simp)⟩
  let E := longEdges S (along a f) D
  have hn : S.Nonempty := card_pos.mp (Nat.cast_pos.mp (hu.trans_lt (lt_of_not_ge hh)))
  have hm : ∀ t ∈ E, t.1 ∈ S :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  have hs : (E.card:ℝ) ≤ S.card * u :=
    he.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_not_ge hh) hu)
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=E) (t:=S) hm,Nat.cast_sum,← nsmul_eq_mul,← sum_const] at hs
  obtain ⟨x,hx,ht⟩ := exists_le_of_sum_le hn hs
  let U := S.filter fun y => ‖along a f x - along a f y‖ < D
  refine ⟨U,filter_subset _ _,?_,osc_le (by positivity) ?_⟩
  · apply le_trans _ ht
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy,he⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,le_of_not_gt
        (fun h => he (mem_filter.mpr ⟨hy,h⟩))⟩,rfl⟩
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  intro y hy z hz
  have hy' := (mem_filter.mp hy).2.le
  have hz' := (mem_filter.mp hz).2.le
  rw [two_mul,show along a f y - along a f z =
    (along a f x - along a f z) - (along a f x - along a f y) by abel]
  exact norm_sub_le_of_le hz' hy'

theorem cropCost (q : ℝ) (P : Finset ℂ) (h : 0 ≤ q) :
    exp (-11*q)*(P.card:ℝ)^2 ≤ (exp (-5*q)*P.card)^2 := by
  rw [mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  push_cast
  linarith

end Erdos89.Scale
