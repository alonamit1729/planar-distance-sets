module

public import Erdos89.OuterRatio

@[expose] public section

/-!
# Adjoining one embedding

The exterior estimate holds for every old row plus an arbitrary multiple
of the new coordinate. Applying row selection directly to this family
gives the needed diameter comparison on large subsets.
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

theorem State.adjoin_row (hs : State a I q S G v) (h : Regime P q C) (hv : Limit P q v)
    (hf : f ∈ rows (insert i I)) (hu : U ⊆ S) (hh : P.card ≤ 2*U.card)
    (he : osc a U f ≤ 1) : Nearly a S (cutoff q P.card) (2*exp (4*level q 14)) f := by
  have hU := h.cutoff_small hh
  have ht : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hU)
  by_cases hz : osc a U f = 0
  · have hf' := hs.independent h hv hu hU i f hf hz
    exact ⟨S,Subset.rfl,by simp [show 0 ≤ cutoff q P.card from zero_le_one.trans h.cutoff_gt.le],
      by simp [hf',osc];positivity⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hp : 0 < osc a U f := lt_of_le_of_ne (osc_nonneg ..) (Ne.symm hz)
  let E := exterior a f S q x (osc a U f)
  refine ⟨S \ E,sdiff_subset,?_,osc_le (by positivity) ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self (show E ⊆ S from filter_subset _ _)]
    exact (hs.exterior_small h hv hf hu hU hx hp).le
  have hr (y) (hy : y ∈ S \ E) : ‖along a f y - along a f x‖ ≤ exp (4*level q 14) := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact (le_of_not_ge (fun he => hn (mem_filter.mpr ⟨hy,he⟩))).trans
      (mul_le_of_le_one_right (exp_pos _).le he)
  intro y hy z hz
  rw [two_mul,← sub_sub_sub_cancel_right (along a f y) (along a f z) (along a f x)]
  exact norm_sub_le_of_le (hr y hy) (hr z hz)

theorem State.adjoin_broad (hs : State a I q S G v) (h : Regime P q C)
    (hd : Size q ι) (hv : Limit P q v) (i : ι) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-3*q)*P.card ∧ Broad a (insert i I) q E := by
  let J := insert i I
  let A := fun f => f ∈ rows J ∧ ∃ U ⊆ S, P.card ≤ 2*U.card ∧ osc a U f ≤ 1
  have hA : ∀ f, A f → f ∈ rows J ∧ Nearly a S (cutoff q P.card)
      (2*exp (4*level q 14)) f := by
    rintro f ⟨hf,U,hU,hh,hu⟩
    exact ⟨hf,hs.adjoin_row h hv hf hU hh hu⟩
  obtain ⟨E,he,hl,hm⟩ := combine A (zero_le_one.trans h.cutoff_gt.le) (by positivity) hA
  refine ⟨E,he,?_,?_⟩
  · apply hl.trans
    rw [cutoff,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := hd.sub J
    cap_bound;linarith [h.ge]
  intro U hu hh f hf
  by_cases hz : osc a U f = 0
  · have ht := hs.independent h hv (hu.trans he) (h.cutoff_small hh) i f hf hz
    simp [ht,osc]
  have hp := lt_of_le_of_ne (osc_nonneg a U f) (Ne.symm hz)
  let c := (osc a U f:ℂ)⁻¹
  have hc (V : Finset ℂ) : osc a V (c • f) = (osc a U f)⁻¹ * osc a V f := by
    rw [osc_smul];simp [c,abs_of_pos hp]
  have h₁ := hm (c • f) ⟨(rows _).smul_mem _ hf,U,hu.trans he,hh,
    by rw [hc,inv_mul_cancel₀ hp.ne']⟩
  rw [hc,inv_mul_le_iff₀ hp,mul_comm] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  have ht := hd.pow h.toLarge J (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold actionBound
  cap_bound
  linarith [h.level_mono (show (2:ℝ) ≤ 14 by norm_num),
    h.level_ge (show (1:ℝ) ≤ 2 by norm_num),h.size,
    h.step (show (14:ℝ)+1 ≤ 16 by norm_num)]


theorem State.adjoin_action (hs : State a I q S G v) (h : Large N q C)
    (he : E ⊆ S) (i : ι) :
    Action a E (insert i I) (fun g => G g ∧ Visible P E q g) (actionBound q) := by
  rintro g ⟨hg,hv⟩ f hf j
  have hu := (osc_mono he).trans (hs.observe h hg he hv hf)
  have ht (k) := ((hs.family.band _ hg k).relax h).1
  have hm : osc a E (residual a g j f) ≤ osc a E (residual a g i f) +
      ‖(a j).slope g - (a i).slope g‖ * osc a E f := by
    rw [← osc_smul]
    have heq : residual a g j f =
        residual a g i f - ((a j).slope g - (a i).slope g) • f := by
      rw [residual,residual,sub_smul];abel
    rw [heq]
    exact osc_sub ..
  apply (hm.trans (add_le_add hu (mul_le_mul_of_nonneg_right
    (norm_sub_le_of_le (ht j) (ht i)) (osc_nonneg ..)))).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  unfold actionBound
  cap_bound
  rw [max_self,max_def]
  split <;> linarith [h.step (show (14:ℝ)+1 ≤ 16 by norm_num),h.size,
    h.level_ge (show (1:ℝ) ≤ 1 by norm_num),h.level_mono (show (1:ℝ) ≤ 14 by norm_num)]

end Erdos89.Scale
