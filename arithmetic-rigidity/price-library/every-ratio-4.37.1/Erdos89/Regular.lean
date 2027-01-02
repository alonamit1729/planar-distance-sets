module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio) for every ratio bound (2027-01-01).

public import Erdos89.Supply

@[expose] public section

/-!
# Simultaneous removal of coincidences between multipliers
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

theorem Large.four (h : Large N q C) : 4 ≤ N := by
  have h₁ : (4:ℝ) ≤ N := by
    rw [h.card];cap_bound;linarith [h.ge,h.big]
  exact_mod_cast h₁

theorem Large.outside (h : Large P.card q C) (hC : SparseCount C) :
    Supply P (Middle P (middle q)) 0 (exp (10*q)*P.card^3) := by
  refine ⟨∅,by simp,?_⟩
  intro R hr hbad
  rw [sdiff_empty] at hr
  apply (hC.outside h.const.nonneg h.middle_ge hr hbad).trans
  rw [middle,Real.log_exp]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  have := h.num
  have := h.const
  cap_bound
  linarith [h.size]

theorem Large.field_set (h : Large P.card q C) (hp : ratio P ≤ exp q)
    (F : Finset (Subfield ℂ)) (hf : ∀ E ∈ F, Stable E ∧ ¬Over P E)
    (hs : Cap F.card (2*q)) : Supply P (fun g => ∀ E ∈ F, g.u ∉ E)
      (exp (-17*q)*P.card^2) (exp (23*q)*P.card^3) := by
  let t := ⌈exp (20*q)⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (exp_pos _)
  have ht' : Cap (t:ℝ) (20*q+1) := (Cap.unit _).ceil (by linarith [h.ge])
  have hn : Cap (P.card:ℝ) (Real.log P.card) := h.num
  obtain ⟨T,hT,h₁,h₂⟩ := simultaneously (by linarith [h.four] : 2 ≤ P.card) F hf ht
  refine ⟨P.offDiag \ T,?_,?_⟩
  · rw [card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)]
    apply (sub_le_iff_le_add'.mpr h₁).trans
    have hd := h.distances hp
    have hh : Cap (192 * (P.card:ℝ)^2 / t) (100+2*Real.log P.card-20*q) := by
      refine ⟨by positivity,(div_le_div_of_nonneg_left (by positivity)
        (exp_pos (20*q)) (Nat.le_ceil _)).trans ?_⟩
      cap_bound
      linarith
    conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
    cap_bound
    rw [max_def]
    split <;> linarith [h.size]
  intro R hr hbad
  rw [Finset.sdiff_sdiff_eq_self hT] at hr
  have ha := h₂ R (hr.trans (comparisons_mono hT _))
    (fun _ hz => (mem_comparisons.mp (hr hz)).2.1) (fun z hz => by
      have hb := hbad z hz
      push Not at hb
      exact hb)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hh
  apply hh.trans
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  cap_bound
  linarith [h.size]


theorem Large.separation (h : Large P.card q C) (hp : ratio P ≤ exp q) (hC : SparseCount C)
    {K : Subfield ℂ} (ho : Over P K)
    (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    Supply P (fun g => Middle P (middle q) g ∧ separates A g.u)
      (exp (-17*q)*P.card^2) (exp (24*q)*P.card^3) := by
  have hc : Cap (conflicts A).card (2*q) := by
    refine ⟨by positivity,(Nat.cast_le.mpr (conflicts_card A)).trans ?_⟩
    rw [Nat.cast_pow];cap_bound;exact le_rfl
  have hf : ∀ E ∈ conflicts A, Stable E ∧ ¬Over P E := by
    intro E hE
    refine ⟨?_,he E hE⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hE
    exact stable_equalizer _ _
  have ht := (h.outside hC).inter (h.field_set hp (conflicts A) hf hc)
  rw [zero_add] at ht
  obtain ⟨E,hE,hR⟩ := ht
  refine ⟨E,hE,?_⟩
  intro R hr hb
  have hu : R ⊆ all P := hr.trans (comparisons_mono sdiff_subset _)
  apply (hR R hr ?_).trans
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cap_bound
    rw [max_def];split <;> linarith [h.size]
  intro z hz hh
  exact hb z hz ⟨hh.1,separates_of_avoids _ (multiplier_mem ho (hu hz)) (unit (hu hz)) hh.2⟩

end Erdos89.Scale
