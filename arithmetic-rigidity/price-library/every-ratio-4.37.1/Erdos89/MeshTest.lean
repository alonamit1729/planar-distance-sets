module

public import Erdos89.FrameSize

@[expose] public section

/-!
# Transporting estimates to an adapted grid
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

def labelsOf (a : ι → Coordinate P) (w : ι → ι → ℂ) :=
  (complexAxes ι).cell ∘ samples a w

theorem Frame.uniform (hf : Frame a S I G (actionBound q) (mesh q) w)
    (h : Regime P q C) (hs : Size q ι) (ha : Family P q a S G)
    (hu : P.card ≤ 2*S.card) (hv : Limit P q v) (hg : Supply S G (expense q P) v) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E (labelsOf a w) (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  let d := (complexAxes ι).data S (samples a w) (samples a w)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount (ι × Bool) m
  let J := exp (level q 1)
  have hb : Cap b (level q 3) :=
    (hs.grid_count h.toLarge (show (1:ℝ) ≤ 3/2 by norm_num)).mono
      (h.level_mono (by norm_num))
  have he := hf.count h.toLarge hs
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    change Cap (d.rows.card:ℝ) (level q (24+3/2)) at he
    cap_bound
    have h₁ : level q (24+3/2) * 100 ≤ exp (8*q) := by
      unfold level
      cap_bound;linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 24+3/2 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 24+3/2 by norm_num),level_pos q 3]
  have hh (g) (hg : G g) (i) : ‖(a i).slope g‖ ≤ J ∧ 1 ≤ ‖(a i).slope g‖ * J := by
    have hj : exp (1000*firstLevel q) ≤ J := by
      apply exp_le_exp.mpr
      linarith [h.first_small,large_level h.size (le_refl (firstLevel q)),h.ge]
    exact ⟨(ha.band _ hg i).1.trans hj,(ha.band _ hg i).2.trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _))⟩
  have hj : 1 ≤ J := one_le_exp_iff.mpr (level_pos ..).le
  obtain ⟨F,hF⟩ := hf.actions ha.sub (exp_pos _) hj hh (h.frame_error hs _)
  have hm : 2*(2*J)+4 ≤ m := h.frame_radius.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (z) (hz : z ∈ all S) (hgz : G (ofPair z)) :
      d.Ready P b (growth q) (ofPair z) :=
    ⟨(hF z hz hgz).1.valence (m:=m) (complexAxes ι) (by linarith only [hm]),h₀ _ hgz⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=samples a w) (w:=samples a w)
      (filter_subset _ _) F
      (fun z hz => hF z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1) (complexAxes ι) hm ?_
    intro z hz g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  exact hg.uniform (d:=d) h ha.sub hv hb (gridCount_one _ _) hq hu hr

end Erdos89.Scale
