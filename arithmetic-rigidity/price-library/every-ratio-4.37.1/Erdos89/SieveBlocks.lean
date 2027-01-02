module

public import Erdos89.Block

@[expose] public section

/-!
# A sieve of bounded logarithmic support

We split off the coordinates with cost above half the current maximum
and increment the cutoff on the remaining coordinates. Thus costs decrease
geometrically up to a linear factor and the total error is summable.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*} {B D : Finset ι} {z : ι → X → ℝ} {t w : ι → ℝ}
    {C H L L' r r' : ℝ} {k : ℕ}

/-- The true product lies between u and u-e, with u nonnegative and
constant coefficient at least one. -/
def Sieved (z : ι → X → ℝ) (w : ι → ℝ) (B : Finset ι) (L r : ℝ) : Prop :=
  ∃ (u e : X → ℝ) (a b : ℝ), 1 ≤ a ∧
    Poly z w B L (Real.exp r) a u ∧ Poly z w B L (2*r*Real.exp r) b e ∧
    ∀ x, 0 ≤ pass B z x ∧ pass B z x ≤ u x ∧ u x - pass B z x ≤ e x

theorem Sieved.increase (h : Sieved z w B L r) (hl : L ≤ L') :
    Sieved z w B L' r := by
  obtain ⟨u,e,a,b,ha,hu,he,h⟩ := h
  exact ⟨u,e,a,b,ha,hu.mono hl le_rfl,he.mono hl le_rfl,h⟩

theorem Sieved.empty (z : ι → X → ℝ) (w : ι → ℝ) (hl : 0 ≤ L) (hr : 0 ≤ r) :
    Sieved z w ∅ L r := by
  refine ⟨_,_,1,0,le_rfl,(Poly.empty z w 1).mono hl ?_,
    (Poly.empty z w 0).mono hl ?_,fun x => ?_⟩
  · simpa using Real.one_le_exp hr
  · rw [abs_zero]
    positivity
  · simp [pass]

theorem Sieved.union [DecidableEq ι] (hB : Sieved z w B L r)
    (hD : Sieved z w D L' r') (hd : Disjoint B D) :
    Sieved z w (B ∪ D) (L+L') (r+r') := by
  obtain ⟨u,e,a,b,ha,hu,he,h⟩ := hB
  obtain ⟨v,f,c,d,hc,hv,hf,h'⟩ := hD
  have h₁ := hu.mul hv hd
  have h₂ := ((he.mul hv hd).add (hu.mul hf hd))
  rw [← Real.exp_add] at h₁
  rw [show 2 * r * Real.exp r * Real.exp r' + Real.exp r * (2 * r' * Real.exp r') =
    2 * (r+r') * Real.exp (r+r') by rw [Real.exp_add]; ring] at h₂
  refine ⟨_,_,_,_,one_le_mul_of_one_le_of_one_le ha hc,h₁,h₂,fun x => ?_⟩
  obtain ⟨hb,hbu,hbe⟩ := h x
  obtain ⟨hd',hdv,hdf⟩ := h' x
  have hp : pass (B ∪ D) z x = pass B z x * pass D z x := prod_union hd
  rw [hp]
  refine ⟨mul_nonneg hb hd',mul_le_mul hbu hdv hd' (hb.trans hbu),?_⟩
  calc
    _ = (u x - pass B z x) * v x + pass B z x * (v x - pass D z x) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hbe (hd'.trans hdv))
      (mul_le_mul hbu hdf (sub_nonneg.mpr hdv) (hb.trans hbu))

theorem sieve_block [DecidableEq ι] (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : ∑ i ∈ B, t i ≤ C) (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H)
    (hk : 0 < k) :
    Sieved z w B (k*H) (Real.exp (5*C) * (1/2)^k) := by
  let δ := Real.exp (5*C) * (1/2)^k
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨c,hc,he⟩ := excess_poly (z := z) ht hs hh hw k
  have hu := (partialPass_poly hh hw hk).add he
  have h₂ := he.const_mul 2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
  refine ⟨_,_,_,_,le_add_of_nonneg_right hc,
    hu.mono le_rfl (by rw [add_comm]; exact Real.add_one_le_exp _),
    h₂.mono le_rfl (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hδ)),?_⟩
  intro x
  have err := abs_le.mp (block_error ht hz hs k x)
  refine ⟨?_,by linarith only [err.2],by linarith only [err.1]⟩
  apply prod_nonneg
  intro i hi
  rcases hz i hi x with e|e <;> rw [e] <;> linarith [ht i]

/-- A local bound on the sum of the odds within each block of costs. -/
def MassBound (w t : ι → ℝ) (B : Finset ι) (C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ S ⊆ B, (∀ i ∈ S, h/2 < w i ∧ w i ≤ h) →
    ∑ i ∈ S, t i ≤ C

theorem sieve_blocks (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : MassBound w t B C) (hh : 0 ≤ H) (hw : ∀ i ∈ B, 0 < w i ∧ w i ≤ H)
    (hk : 0 < k) :
    Sieved z w B (2*(k+1 : ℝ)*H) (2 * (Real.exp (5*C) * (1/2)^k)) := by
  classical
  induction B using Finset.strongInductionOn generalizing H k with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · exact Sieved.empty z w (by positivity) (by positivity)
    obtain ⟨i,hi,hmax⟩ := B.exists_max_image w hb
    let T := B.filter fun j => w i / 2 < w j
    let S := B.filter fun j => ¬ w i / 2 < w j
    have hp := (hw i hi).1
    have hT : T ⊆ B := filter_subset .. 
    have hS : S ⊆ B := filter_subset ..
    have hdis : Disjoint T S := disjoint_left.mpr fun j hj hj' =>
      (mem_filter.mp hj').2 (mem_filter.mp hj).2
    have he : T ∪ S = B := filter_union_filter_not_eq _ _
    have hlt : S ⊂ B := filter_ssubset.mpr ⟨i,hi,not_not.mpr (half_lt_self hp)⟩
    have h₁ := sieve_block ht (fun j hj => hz j (hT hj))
      (hs (w i) hp T hT (fun j hj => ⟨(mem_filter.mp hj).2,hmax j (hT hj)⟩))
      hp.le (fun j hj => hmax j (hT hj)) hk
    have h₂ := ih S hlt (H := w i / 2) (k := k+1) (fun j hj => hz j (hS hj))
      (fun h hpos U hu => hs h hpos U (hu.trans hS))
      (by positivity) (fun j hj => ⟨(hw j (hS hj)).1,le_of_not_gt (mem_filter.mp hj).2⟩)
      (by omega)
    have both := h₁.union h₂ hdis
    rw [he, pow_succ, show Real.exp (5*C) * ((1:ℝ)/2)^k +
        2 * (Real.exp (5*C) * (((1:ℝ)/2)^k * (1/2))) =
          2 * (Real.exp (5*C) * (1/2)^k) by ring] at both
    apply both.increase
    push_cast
    calc
      _ = 2 * (k + 1 : ℝ) * w i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw i hi).2 (by positivity)

end Erdos89.Sieve
