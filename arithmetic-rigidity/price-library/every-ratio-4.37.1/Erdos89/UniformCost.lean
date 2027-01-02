module

public import Erdos89.Heights

@[expose] public section

/-!
# Summation of the costs of a simultaneous grid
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

theorem Large.prune_cost (h : Large N q C) (hb : Cap b (level q 3)) :
    2*factor q*(96*b*C*L N) ≤ growth q := by
  have hc := h.const
  rw [h.log,growth,factor]
  cap_bound
  linarith [h.ge,h.size,h.level_ge (show (1:ℝ) ≤ 3 by norm_num),
    h.step (show (3:ℝ)+1 ≤ 5 by norm_num)]

theorem Large.uniform_cost (h : Large P.card q C) (hb : Cap b (level q 3)) :
    Limit P q (1*(304*b^3*C*L P.card*P.card^3)/growth q) := by
  have hn := h.num
  have hc := h.const
  rw [h.log,Limit,toll,growth]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  cap_bound
  linarith [h.ge,h.size,h.level_ge (show (1:ℝ) ≤ 3 by norm_num),
    h.step (show (3:ℝ)+1 ≤ 5 by norm_num)]

theorem Supply.poor (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G)) :
    ((d.poor P (growth q)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  obtain ⟨A,ha,hcov⟩ := h.cover he
  apply (hcov.poor_le hr.incidences hr.const.nonneg
    (by linarith [hr.two_factor,hr.growth_ge]) hb' hr.pos hd).trans
  exact (add_le_add (add_le_add le_rfl ha) le_rfl).trans
    (hr.supply_small hr.ratio_le hv (hr.uniform_cost hb))

theorem Supply.retain (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hu : P.card ≤ 2*d.U.card) :
    ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card ∧
    Uniform P (d.retain P (growth q)) d.X (growth q) := by
  have hp := h.poor hr hd hv hb hb' he
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (d.retention_loss P (growth q))
  push_cast at hl
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hr.pos
  have hu' : (P.card:ℝ) ≤ 2*d.U.card := by exact_mod_cast hu
  have ht : ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card := by
    have hh : 8*exp (-11*q) ≤ exp (-10*q) := by cap_bound;linarith [hr.size]
    apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_left hu'
      (Nat.cast_nonneg (d.U \ d.retain P (growth q)).card : (0:ℝ) ≤ _),
      hl,hp,mul_le_mul_of_nonneg_right hh (sq_nonneg (P.card:ℝ))]
  refine ⟨ht,uniform_of_retain hd hu hr.pos ?_⟩
  have hh : 4*exp (-10*q) ≤ 1 := by
    rw [← exp_zero];cap_bound;linarith [hr.size]
  rw [card_sdiff_of_subset (d.retain_sub _ _),
    Nat.cast_sub (card_le_card (d.retain_sub _ _))] at ht
  have ht' : (P.card:ℝ) ≤ 4*(d.retain P (growth q)).card := by
    linarith [mul_le_mul_of_nonneg_right hh hn.le]
  exact_mod_cast ht'


theorem Supply.uniform (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hu : P.card ≤ 2*d.U.card)
    (hready : ∀ z ∈ all d.U, G (ofPair z) → d.Ready P b (growth q) (ofPair z)) :
    ∃ E ⊆ d.U, ((d.U \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E d.X (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E d.X q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  obtain ⟨hl,hm⟩ := h.retain hr hd hv hb hb' he hu
  have ht : 2 ≤ growth q := hr.two_factor.trans hr.growth_ge
  have hm' : b ≤ growth q := hb.out (hr.level_mono (by norm_num))
  have hx := ((h.screen hr Subset.rfl hd (by linarith) hb' (exp_pos _)
    (hr.prune_cost hb) hready).occurs.mono (d.retain_sub P (growth q)) (fun _ hg => hg)
      le_rfl le_rfl).visible hr ((d.retain_sub _ _).trans hd)
  rw [show v+P.card^3+P.card^3 = v+2*toll P by unfold toll;ring] at hx
  refine ⟨_,d.retain_sub P (growth q),hl,hm,_,?_,hx⟩
  rintro g ⟨⟨⟨hg,he⟩,z,hz,rfl⟩,hh⟩
  have hk := k_ge_two (comparisons_mono (offDiag_mono hd) _ hz)
  exact ⟨hg,covers_of_retain ht hm' hr.growth_ge hd hr.pos (Nat.cast_pos.mpr (by omega))
    (hready z hz hg).1 he,hh⟩

end Erdos89.Scale
