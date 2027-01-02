module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.WitnessCells

@[expose] public section

/-!
# Removing motions that are sparse on a specified set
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

structure Regime (P : Finset ℂ) (q C : ℝ) : Prop extends Large P.card q C where
  ratio_le : ratio P ≤ exp q
  incidences : SparseCount C

def factor (q : ℝ) := exp (300*q)

def Visible (P S : Finset ℂ) (q : ℝ) (g : Motion) :=
  mass P g ≤ factor q * mass S g

theorem Regime.rare (h : Regime P q C) (hr : R ⊆ all P)
    (hh : ∀ z ∈ R, right z ∈ S ×ˢ S ∧ ¬Visible P S q (ofPair z)) :
    (R.card:ℝ) ≤ (P.card:ℝ)^3 := by
  have hx := image_scale hr
  have hb := h.incidences.second h.const.nonneg (fun g hg => (hx g hg).1)
    (fun g hg => (hx g hg).2)
  have hf : 0 < factor q := exp_pos _
  have he := motion_fibers hr (G:=R.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => S ×ˢ S)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hr hz))).1) (fun _ hz => (hh _ hz).1)
  simp_rw [pop_full] at he
  apply le_of_mul_le_mul_left _ hf
  apply (mul_le_mul_of_nonneg_left he hf.le).trans
  rw [mul_sum]
  apply le_trans _ (hb.trans ?_)
  · apply sum_le_sum
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    rw [sq,mul_left_comm]
    have hj : factor q * mass S (ofPair z) ≤ mass P (ofPair z) :=
      le_of_not_ge (hh _ hz).2
    exact mul_le_mul_of_nonneg_left hj (by unfold mass; positivity)
  rw [mul_right_comm,h.log]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold factor
  have hc := h.const
  cap_bound;linarith [h.size]

theorem Supply.visible (h : Supply S G u v) (hr : Regime P q C) (hs : S ⊆ P) :
    Supply S (fun g => G g ∧ Visible P S q g) u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  apply hr.rare (hR.trans (comparisons_mono (offDiag_mono hs) _))
  exact fun z hz => ⟨(mem_matchesOf.mp (right_mem (hR hz))).1,
    fun t => (hh z hz).2 ⟨(hh z hz).1,t⟩⟩

theorem Supply.screen {α β : Type*} [DecidableEq α] [DecidableEq β]
    {d : Cells α β} (h : Supply S G u v) (hr : Regime P q C)
    (hs : S ⊆ d.U) (hd : d.U ⊆ P) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hm : 0 < M) (he : 2*M*(96*b*C*L P.card) ≤ T)
    (hrd : ∀ z ∈ all S, G (ofPair z) → d.Ready P b T (ofPair z)) :
    Supply S (fun g => G g ∧ 2*M*(d.rejects P T g).card ≤ mass P g)
       u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  have hR' := hR.trans (comparisons_mono (offDiag_mono (hs.trans hd)) _)
  have hg (g) (hg : g ∈ R.image ofPair) : ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ d.Ready P b T g := by
    have he := image_scale hR' g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ⟨he.1,he.2,hrd _ (hR hz) (hh z hz).1⟩
  have h₁ := Cells.reject_cost hr.incidences hr.const.nonneg ht hb hr.pos hd hg
  have ht' : 0 < T := by linarith
  apply (count_motions hR').trans
  apply le_of_mul_le_mul_right _ ht'
  rw [sum_mul]
  apply le_trans (b := 2*M*(∑ g ∈ R.image ofPair,
    ((d.rejects P T g).card:ℝ)*mass P g*T))
  · rw [mul_sum]
    apply sum_le_sum
    intro g hg'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg'
    have hh' : mass P (ofPair z) ≤ 2*M*(d.rejects P T (ofPair z)).card :=
      le_of_not_ge (fun h => (hh z hz).2 ⟨(hh z hz).1,h⟩)
    rw [sq,← mul_assoc,← mul_assoc]
    gcongr
    · unfold mass; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
    mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (P.card:ℝ)^3 by positivity)]


def Occurs (S : Finset ℂ) (g : Motion) := ∃ z ∈ all S, ofPair z = g

theorem Supply.occurs (h : Supply S G u v) :
    Supply S (fun g => G g ∧ Occurs S g) u v := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,?_⟩
  intro R hR hb
  exact hr R hR fun z hz hg => hb z hz
    ⟨hg,z,comparisons_mono sdiff_subset _ (hR hz),rfl⟩

end Erdos89.Scale
