module

public import Erdos89.Adjoin

@[expose] public section

/-!
# Simultaneous induction on the set of embeddings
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

def pointLoss (q : ℝ) (m : ℕ) := exp (-5*q)+2*m*exp (-2*q)
def totalCost (P : Finset ℂ) (q : ℝ) (m : ℕ) :=
  exp (24*q)*toll P + toll P + 4*m*toll P

theorem Large.point_loss (h : Large N q C) (hd : Size q ι) (I : Finset ι) :
    pointLoss q I.card ≤ exp (-q) := by
  have ht := hd.sub I
  unfold pointLoss
  cap_bound
  rw [max_def]
  split <;> linarith [h.size]

theorem Large.total_cost (h : Large P.card q C) (hd : Size q ι) (I : Finset ι) :
    Limit P q (totalCost P q I.card+3*toll P) := by
  have ht := hd.sub I
  have hn := h.num
  unfold Limit totalCost toll
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  cap_bound
  simp only [max_def]
  split_ifs <;> linarith [h.size]

theorem Large.retained (h : Large P.card q C) (hu : S ⊆ P)
    (he : ((P \ S).card:ℝ) ≤ exp (-q)*P.card) : 15*P.card ≤ 16*S.card := by
  have ht : 16*exp (-q) ≤ 1 := by rw [← exp_zero];cap_bound;linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at he
  have hh : 15*(P.card:ℝ) ≤ 16*S.card := by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  exact_mod_cast hh

theorem Large.remaining (h : Large P.card q C) (hu : U ⊆ S)
    (he : ((S \ U).card:ℝ) ≤ exp (-3*q)*P.card) (hs : 15*P.card ≤ 16*S.card) :
    7*P.card ≤ 8*U.card := by
  have ht : 16*exp (-3*q) ≤ 1 := by rw [← exp_zero];cap_bound;linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at he
  have hh : 7*(P.card:ℝ) ≤ 8*U.card := by
    have hs' : 15*(P.card:ℝ) ≤ 16*S.card := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  exact_mod_cast hh

theorem State.extend (h : Regime P q C) (hd : Size q ι)
    (hs : State a I q S G (totalCost P q I.card))
    (hl : ((P \ S).card:ℝ) ≤ pointLoss q I.card*P.card) (hi : i ∉ I) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q (insert i I).card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a (insert i I) q U G' (totalCost P q (insert i I).card) := by
  have hn := h.retained hs.family.sub (hl.trans
    (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)))
  have hp := h.total_cost hd I
  have ht : 0 ≤ toll P := by unfold toll;positivity
  have hv : Limit P q (totalCost P q I.card) := le_trans (le_add_of_nonneg_right
    (show 0 ≤ 3*toll P by positivity)) hp
  obtain ⟨E,he,hE,hb⟩ := hs.adjoin_broad h hd hv i
  have he' := h.remaining he hE hn
  have hf := hs.independent h hv he (h.cutoff_small (by omega)) i
  let H := fun g => G g ∧ Visible P E q g
  have hx : Family P q a E H := hs.family.mono he (fun _ h => h.1)
  have hh : Supply E H (expense q P) (totalCost P q I.card+toll P) :=
    (hs.supply.mono he (fun _ hh => hh) le_rfl le_rfl).visible h hx.sub
  have hu : Limit P q ((totalCost P q I.card+toll P)+2*toll P) := by
    rw [add_assoc,show toll P+2*toll P = 3*toll P by ring]
    exact hp
  obtain ⟨U,hU,hl',G',hg,hr⟩ := recondition h hd hx hh hf hb
    (hs.adjoin_action h.toLarge he i) he' hu
  refine ⟨U,hU.trans he,?_,G',fun _ h' => (hg _ h').1,?_⟩
  · apply (loss_trans hs.family.sub (hU.trans he) hl (loss_trans he hU hE hl')).trans
    rw [card_insert_of_notMem hi,pointLoss,pointLoss,Nat.cast_add,Nat.cast_one]
    have hm := exp_le_exp.mpr (show -3*q ≤ -2*q by linarith [h.ge])
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  rw [card_insert_of_notMem hi,show totalCost P q (I.card+1) =
      totalCost P q I.card+toll P+3*toll P by unfold totalCost; push_cast; ring]
  exact hr


theorem Regime.flag (h : Regime P q C) (hd : Size q ι)
    (ha : Family P q a S G)
    (hl : ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card)
    (hh : Supply S G (expense q P) (exp (24*q)*toll P)) (I : Finset ι) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q I.card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a I q U G' (totalCost P q I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    let H := fun g => G g ∧ Visible P S q g
    have he : ∀ g, H g → G g := fun _ h => h.1
    refine ⟨S,Subset.rfl,by simpa [pointLoss] using hl,H,he,ha.mono Subset.rfl he,
      ?_,fun _ hf _ => rows_empty hf,?_,fun _ h => h.2⟩
    · simp only [totalCost,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero]
      exact hh.visible h ha.sub
    intro Y _ _ f hf
    simp [rows_empty hf,osc]
  | @insert i I hi ih =>
    obtain ⟨V,hv,hV,H,hh,ht⟩ := ih
    obtain ⟨U,hu,hU,H',h',ht'⟩ := ht.extend h hd hV hi
    exact ⟨U,hu.trans hv,hU,H',fun _ hh' => hh _ (h' _ hh'),ht'⟩

end Erdos89.Scale
