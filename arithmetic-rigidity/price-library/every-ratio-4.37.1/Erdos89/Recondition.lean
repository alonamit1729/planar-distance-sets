module

public import Erdos89.Detection

@[expose] public section

/-!
# Restoring the projection estimates after adjoining a coordinate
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

structure State (a : ι → Coordinate P) (I : Finset ι) (q : ℝ)
    (S : Finset ℂ) (G : Motion → Prop) (v : ℝ) : Prop where
  family : Family P q a S G
  supply : Supply S G (expense q P) v
  faithful : Faithful a S I
  detect : Detect a I q S G
  visible : ∀ g, G g → Visible P S q g

theorem Large.shrink (h : Large N q C) {U : Finset ℂ} (hu : U ⊆ S)
    (hs : 7*N ≤ 8*S.card) (hl : ((S \ U).card:ℝ) ≤ exp (-10*q)*N) :
    3*N ≤ 4*U.card := by
  have hs' : 7*(N:ℝ) ≤ 8*S.card := by exact_mod_cast hs
  have hk : 8*exp (-10*q) ≤ 1 := by rw [← exp_zero];cap_bound;linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at hl
  have hu' : 3*(N:ℝ) ≤ 4*U.card := by
    linarith only [hl,hs',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg N : (0:ℝ) ≤ _)]
  exact_mod_cast hu'

theorem Large.probe_half (h : Large P.card q C) (hU : P.card ≤ 2*U.card) :
    Probe P S G q U := by
  left
  apply le_trans (show (P.card:ℝ) ≤ 2*U.card by exact_mod_cast hU)
  have h₂ := h.two_factor.trans h.growth_ge
  exact mul_le_mul_of_nonneg_right (h₂.trans (le_self_pow₀ (by linarith)
    (by norm_num : (6:ℕ) ≠ 0))) (Nat.cast_nonneg _)

theorem Faithful.shrink (hf : Faithful a S I) (hb : Broad a I q S)
    (hu : U ⊆ S) (hh : P.card ≤ 2*U.card) : Faithful a U I := by
  intro f h hl
  have he := hb U hu hh f h
  rw [hl,mul_zero] at he
  exact hf f h (he.antisymm (osc_nonneg ..))

theorem recondition (h : Regime P q C) (hs : Size q ι)
    (ha : Family P q a S G) (hg : Supply S G (expense q P) v)
    (hf : Faithful a S I) (hb : Broad a I q S) (hc : Action a S I G (actionBound q))
    (hu : 7*P.card ≤ 8*S.card) (hv : Limit P q (v+2*toll P)) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧ State a I q U G' (v+3*toll P) := by
  have hl : 0 ≤ toll P := by unfold toll;positivity
  have hv' : Limit P q v := le_trans (by linarith : v ≤ v+2*toll P) hv
  obtain ⟨w,hw⟩ := has_frame hf (one_le_exp_iff.mpr (level_pos ..).le)
    (exp_pos _).le hc
  obtain ⟨E,he,hE,hd,H,hh,ht⟩ := hw.uniform h hs ha (by omega) hv' hg
  have h₁ := h.shrink he hu hE
  have hn := h.pos
  have hcal : Calibrated a I q C S E G (fun g => H g ∧ Occurs E g)
      (v+2*toll P) w :=
    ⟨h,hs,ha,hw,hc,he,card_pos.mp (by omega),hd,fun g h => hh g h.1,
      fun _ h => h.2,ht.occurs,hv⟩
  obtain ⟨U,hU,h₂,h₃⟩ := hcal.common hb h₁
  have h₄ : ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card := by
    apply (loss_trans he hU hE h₂).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cap_bound;rw [max_def];split <;> linarith [h.size]
  have h₅ : P.card ≤ 2*U.card := by
    have hs' : 7*(P.card:ℝ) ≤ 8*S.card := by exact_mod_cast hu
    have hk : 8*exp (-2*q) ≤ 1 := by rw [← exp_zero];cap_bound;linarith [h.size]
    rw [card_sdiff_of_subset (hU.trans he),Nat.cast_sub (card_le_card (hU.trans he))] at h₄
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hsub := hU.trans he
  let K := fun g => (H g ∧ Occurs E g) ∧ Visible P U q g
  have hk : ∀ g, K g → G g := fun g h => (hh g h.1.1).1
  refine ⟨U,hsub,h₄,K,hk,ha.mono hsub hk,?_,hf.shrink hb hsub h₅,
    h₃.mono Subset.rfl (fun _ h => h.1),fun _ h => h.2⟩
  rw [show v+3*toll P = v+2*toll P+P.card^3 by unfold toll;ring]
  exact (hcal.supply.mono hU (fun _ hg => hg) le_rfl le_rfl).visible h (hsub.trans ha.sub)

end Erdos89.Scale
