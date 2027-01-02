module

public import Erdos89.Pruning

@[expose] public section

/-!
# Grid extraction for a common system of motions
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

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}

def regularSet (S : Finset ℂ) (G : Motion → Prop) :=
  (all S).filter fun z => G (ofPair z) ∧ G (ofPair (opposite z))

theorem Supply.cover (h : Supply d.U G u v)
    (he : d.Qualified P b T (regularSet d.U G)) :
    ∃ A : Finset Segment, (A.card:ℝ) ≤ 2*u ∧ d.Cover P b T A 1 (2*v) := by
  obtain ⟨A,F,ha,hf,hr⟩ := h.both
  refine ⟨A,ha,⟨{d.Y},fun _ => regularSet d.U G,F,by simp,hf,?_,?_⟩⟩
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact he
  intro z hz
  by_cases ht : z ∈ F
  · exact mem_union_left _ ht
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨d.Y,mem_singleton_self _,mem_filter.mpr ⟨comparisons_mono sdiff_subset _ hz,hr z hz ht⟩⟩)

structure Uniform (P S : Finset ℂ) (X : ℂ → α) (T : ℝ) : Prop where
  flat : ∀ i ∈ S.image X, ((S.image X).card:ℝ) * (S.filter fun x => X x = i).card
    ≤ T^16 * P.card
  growth : (((S.image X)-(S.image X)).card:ℝ) ≤ 64*T^80 * (S.image X).card

omit [DecidableEq β] in
theorem uniform_of_retain (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card)
    (hp : 0 < P.card) (hn : P.card ≤ 4*(d.retain P T).card) :
    Uniform P (d.retain P T) d.X T := by
  refine ⟨?_,Cells.small_doubling hd hu hp hn⟩
  intro i hi
  rw [d.retain_fiber _ _ _ hi]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Cells.retained_upper hd hx

def Covers (P S : Finset ℂ) (X : ℂ → α) (q T : ℝ) (g : Motion) :=
  ∀ Y ⊆ S, mass P g ≤ factor q * pop (Y ×ˢ S) g →
    ((S.image X).card:ℝ) ≤ T^22 * (Y.image X).card

theorem covers_of_retain (ht : 2 ≤ T) (hb : b ≤ T) (hm : factor q ≤ T)
    (hd : d.U ⊆ P) (hn : 0 < P.card)
    (hg : 0 < mass P g) (hv : d.Valence b g)
    (he : 2*factor q*(d.rejects P T g).card ≤ mass P g) :
    Covers P (d.retain P T) d.X q T g := by
  intro Y hy hmass
  have ht' : 0 < T := by linarith
  have hl := d.retain_sub P T
  have hs := Cells.seen (by linarith : 1 ≤ T) hg hv (hy.trans hl)
    (show 0 < factor q from exp_pos _) he
    (filter_subset_filter _ (product_subset_product (hy.trans hl) hl)) hmass
    (fun _ hr => (mem_product.mp (mem_matchesOf.mp hr).1).1)
  have hu : d.width P T * (d.neighborhood Y).card ≤ (Y.image d.X).card * (T^16*P.card) := by
    rw [Cells.neighborhood_size,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact Cells.retained_upper hd (hy hx)
  have ha : (P.card:ℝ) ≤ T^6 * (d.neighborhood Y).card := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 2*factor q*T^3*T := mul_le_mul_of_nonneg_left hb (by unfold factor; positivity)
      _ ≤ T*T*T^3*T := by gcongr; unfold factor; positivity
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
  change d.width P T * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left ha (d.width_nonneg P T),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ T^6 by positivity)]

end Erdos89.Scale
