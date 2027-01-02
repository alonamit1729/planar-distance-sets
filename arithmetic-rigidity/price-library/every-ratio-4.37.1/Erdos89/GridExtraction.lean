module

public import Erdos89.RichCells
public import Erdos89.LongSide

@[expose] public section

/-!
# A large set of uniformly populated labels with small doubling
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open scoped Pointwise
variable {R T s v : ℝ}

structure Extraction (P : Finset ℂ) (z : ℂ → ℂ) (ρ R T s : ℝ) (E : Finset ℂ) : Prop where
  pos : 0 < s
  sub : E ⊆ P
  loss : ((P \ E).card:ℝ)*P.card ≤ 12*R
  upper : ((E.image (coarse z s)).card:ℝ)*ρ ≤ 2048*T^8
  lower : 1 ≤ 8 * ((E.image (coarse z s)).card:ℝ) * ρ
  diff : let X := E.image (coarse z s)
         ((X-X).card:ℝ) ≤ 64*T^80*X.card
  size : ∀ x ∈ E, ((E.image (coarse z s)).card:ℝ)*freq E (coarse z s) (coarse z s x) ≤
    T^16 * P.card

theorem loss_card {E : Finset ℂ} (h : E ⊆ P) :
    ((P \ E).card:ℝ) + E.card = P.card := by exact_mod_cast card_sdiff_add_card_eq_card h

theorem small_loss {E : Finset ℂ} {k : ℝ} (h : E ⊆ P) (hn : (0:ℝ) < P.card)
    (he : ((P \ E).card:ℝ)*P.card ≤ k) (hk : k ≤ (P.card:ℝ)^2/4) :
    3 * P.card ≤ 4 * E.card := by
  have hh : ((P \ E).card:ℝ) ≤ P.card/4 := by
    apply le_of_mul_le_mul_right _ hn
    linarith
  have ha : 3 * (P.card:ℝ) ≤ 4 * E.card := by linarith [loss_card h]
  exact_mod_cast ha

theorem Budget.extract (h : Budget P z H T R) (hi : Set.InjOn z (P : Set ℂ))
    (hn : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2) :
    ∃ s E, Extraction P z ρ R T s E := by
  obtain ⟨s,hs,ha,hb⟩ := median hi hn hr hr' hv
  let v := ρ*P.card/2048
  let U := high P z s (v/T^8)
  let d := planeCells U z s
  let E := d.retain P T
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have ht' : 0 < T := by linarith
  have hu : U ⊆ P := high_sub
  have hcut : ((P \ U).card:ℝ) * P.card ≤ 4*R := by
    apply h.cut ht _ ha
    have h₁ : T^5 ≤ T^9 := pow_le_pow_right₀ ht (by decide)
    linarith [mul_le_mul_of_nonneg_right hd hp.le,mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_nonneg hp.le (pow_nonneg ht'.le 9)]
  have hr₀ : 0 ≤ R := (Nat.cast_nonneg _).trans (h.unequal s)
  have hul := small_loss hu hp hcut (by linarith)
  have h₁ : P.card ≤ 2 * U.card := by omega
  have h₂ : (d.rows.card:ℝ)*ρ ≤ 2048*T^8 := by
    have hc : (d.rows.card:ℝ) * (ρ*P.card/2048/T^8) ≤ P.card := high_count
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
    apply le_of_mul_le_mul_right _ hp
    linarith
  have h₃ : 625 * (d.rows.card:ℝ)*T ≤ H^2 := by
    apply le_of_mul_le_mul_right _ hr
    linarith [mul_le_mul_of_nonneg_right h₂ ht'.le,pow_nonneg ht'.le 9]
  have h₄ := h.poor s _ hu h₃
  have h₅ : ((U \ E).card:ℝ) * U.card ≤ 4*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 4))
    exact_mod_cast d.retention_loss P T
  have h₆ : E ⊆ U := d.retain_sub P T
  have h₇ : E ⊆ P := h₆.trans hu
  have h₈ : ((P \ E).card:ℝ)*P.card ≤ 12*R := by
    have h₉ : ((P \ E).card:ℝ) = ((P \ U).card:ℝ) + (U \ E).card := by
      linarith [loss_card hu,loss_card h₆,loss_card h₇]
    rw [h₉,add_mul]
    have h₁' : (P.card:ℝ) ≤ 2 * U.card := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_left h₁' (Nat.cast_nonneg (U \ E).card)]
  have h₉ := small_loss h₇ hp h₈ (by linarith)
  refine ⟨s,E,hs,h₇,h₈,?_,?_,Cells.small_doubling (d:=d) hu h₁ hn (show P.card ≤ 4*E.card by omega),?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (image_mono (coarse z s) h₆))) hr.le) h₂
  · let D := low P z s (2*ρ*P.card)
    have hc : (P.card:ℝ) ≤ 4 * (D ∩ E).card := by
      have hu' : D ∪ E ⊆ P := union_subset low_sub h₇
      have ht₁ := card_inter_add_card_union D E
      have ht₂ := card_le_card hu'
      have ht₃ : P.card ≤ 2 * D.card := by
        have ht₄ : (P.card:ℝ) ≤ 2 * D.card := by unfold D; linarith
        exact_mod_cast ht₄
      exact_mod_cast (show P.card ≤ 4 * (D ∩ E).card by omega)
    apply le_of_mul_le_mul_right _ hp
    linarith [low_count (z:=z) (s:=s) (v:=2*ρ*P.card) (by positivity) h₇]
  intro x hx
  have hh := Cells.retained_upper (d:=d) hu hx
  have hh' := d.retain_fiber P T _ (mem_image_of_mem d.X hx)
  change d.width P T * ((E.filter fun y => d.X y = d.X x).card:ℝ) ≤ _
  unfold E
  rw [hh']
  exact hh

end Erdos89.Scale
