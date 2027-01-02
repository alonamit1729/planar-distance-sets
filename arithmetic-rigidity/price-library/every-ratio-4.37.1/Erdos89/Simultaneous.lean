module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.Flag

@[expose] public section

/-!
# Simultaneous affine coordinates, in intrinsic diameter form

An arbitrary small list of distinct embeddings can be retained. There are
two kinds of test subsets in the conclusion, large subsets of points and
the domains of sufficiently large subfamilies of matches. The estimate is
uniform in the coefficient row, including rows chosen after the motion.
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

theorem State.action (hs : State a I q S G v) (h : Large N q C) :
    Action a S I G (actionBound q) := by
  intro g hg f hf i
  have hu := hs.detect _ (filter_subset _ _)
    ((hs.visible g hg).domain_probe hg Subset.rfl) _ (rows_residual (a:=a) (g:=g)
      (rows_mono (subset_insert i I) hf))
  apply (hu.trans (mul_le_mul_of_nonneg_left
    (osc_residual hs.family.sub _ _ _) (exp_pos _).le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  have ht : Cap ‖(a i).slope g‖ (level q 1) :=
    ⟨norm_nonneg _,((hs.family.band _ hg i).relax h).1⟩
  unfold actionBound detection
  cap_bound
  rw [max_eq_right (level_pos ..).le]
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.level_mono (show (1:ℝ) ≤ 14 by norm_num),h.step (show (14:ℝ)+1 ≤ 16 by norm_num)]

theorem Regime.over (h : Regime P q C) : Over P (coord P (middle q)) := by
  have he : √(L P.card) = exp (50*q) := by
    rw [h.log,← Real.exp_half,show 100*q/2 = 50*q by ring]
  have he' : √(L P.card) / exp q = exp (49*q) := by
    rw [he, ← Real.exp_sub]; ring_nf
  apply over_coord' h.four (exp_pos q) h.ratio_le h.incidences h.const.nonneg h.middle_ge
  · have := h.const
    rw [he',middle,Real.log_exp];cap_bound;linarith [h.size]
  rw [he'];cap_bound;linarith [h.size]

structure Simultaneous (P : Finset ℂ) (q : ℝ) {K : Subfield ℂ}
    (A : Finset (K →+* ℂ)) (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop) : Prop where
  mul : ∀ i : A, (a i).slope = multiplier i.val
  size : Size q A
  loss : ((P \ S).card:ℝ) ≤ exp (-q)*P.card
  state : State a univ q S G (totalCost P q A.card)

theorem Regime.simultaneous (h : Regime P q C)
    (A : Finset (coord P (middle q) →+* ℂ)) (hd : Size q A) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      Simultaneous P q A a S G := by
  have hh : Cap A.card q := by
    unfold Size at hd
    rw [Fintype.card_coe] at hd
    exact hd.mono (by linarith [h.ge])
  have he (E) (hE : E ∈ conflicts A) : ¬Over P E := by
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp hE
    exact not_over_equalizer σ τ (mem_offDiag.mp hm).2.2
  obtain ⟨a,S,G,hm,hf,hl,hs⟩ := h.family h.ratio_le h.incidences h.over A hh he
  obtain ⟨U,_,hu,H,_,ht⟩ := h.flag hd hf hl hs univ
  rw [card_univ,Fintype.card_coe] at ht
  exact ⟨a,U,H,hm,hd,hu.trans (mul_le_mul_of_nonneg_right
    (h.point_loss hd univ) (Nat.cast_nonneg _)),ht⟩

theorem Large.dim (h : Large N q C) {β : Type*} [Fintype β]
    (he : (Fintype.card β:ℝ) ≤ W N ^ 10) : Size q β := by
  have h₁ : W N = 100*q := by rw [W,h.log,Real.log_exp]
  refine ⟨Nat.cast_nonneg _,he.trans ?_⟩
  have := h.very_small
  rw [h₁];cap_bound;linarith [h.size]

end Erdos89.Scale
