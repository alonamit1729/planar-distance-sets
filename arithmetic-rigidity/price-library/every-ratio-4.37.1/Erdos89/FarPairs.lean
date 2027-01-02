module

public import Erdos89.Anchor
public import Erdos89.Compatible

@[expose] public section

/-!
# Comparing segments away from the diagonal

A coarse label of each endpoint localizes the relative slope, provided
both segments are long in the normalized coordinate.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {t w η : ℝ}

def far (E : Finset ℂ) (z : ℂ → ℂ) :=
  E.offDiag.filter fun p => 1 ≤ length z p

theorem Centered.far_size (h : Centered P E z w)
    (he : 3*P.card ≤ 4*E.card) (hw : w ≤ 1/4) :
    (P.card:ℝ)^2/4 ≤ (far E z).card := by
  have hp : (3:ℝ)*P.card ≤ 4*E.card := by exact_mod_cast he
  have hs : ∀ p ∈ far E z, p.1 ∈ E := fun _ hx => (mem_offDiag.mp (mem_filter.mp hx).1).1
  have h₁ : (E.card:ℝ)*(P.card/2) ≤ (far E z).card := by
    rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    let U := E.filter fun y => ¬ dist (z x) (z y) < 1
    have hu := card_filter_add_card_filter_not (s:=E) (fun y => dist (z x) (z y) < 1)
    have hu' : ((E.filter fun y => dist (z x) (z y) < 1).card:ℝ) + U.card = E.card :=
      by exact_mod_cast hu
    apply le_trans (b:=(U.card:ℝ))
    · linarith [h x hx,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) P.card)]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy',hl⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy',?_⟩,le_of_not_gt hl⟩,rfl⟩
      intro he
      change x = y at he
      exact hl (by rw [he,dist_self]; norm_num)
    exact fun _ _ _ _ e => congrArg Prod.snd e
  nlinarith [Nat.cast_nonneg (α:=ℝ) P.card]

theorem rounding {p q : Segment} (ht : 0 < t)
    (h₁ : coarse z t p.1 = coarse z t q.1)
    (h₂ : coarse z t p.2 = coarse z t q.2) :
    t*‖z p.1-z p.2 - (z q.1-z q.2)‖ ≤ 4 :=
  diff_error z ht (by rw [h₁,h₂])

theorem relative_slope {x y X Y α β : ℂ} (hn : 1 ≤ n)
    (ht : 512*n ≤ t) (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hX : 1 ≤ ‖X‖)
    (hd : t*‖x-X‖ ≤ 4) (hd' : t*‖y-Y‖ ≤ 4)
    (h : y = α*x) (h' : Y = β*X) :
    32*(n:ℝ)*‖β/α-1‖ ≤ 1 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' : 0 < t := by linarith
  have hx' := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
  have hy' := norm_pos_iff.mp (by linarith : 0 < ‖y‖)
  have hX' := norm_pos_iff.mp (by linarith : 0 < ‖X‖)
  have h₁ : ‖x‖ ≤ 2*‖X‖ := by
    have hq : ‖x-X‖ ≤ 1 := le_of_mul_le_mul_left (by linarith) ht'
    linarith [norm_le_norm_sub_add x X]
  have h₂ : β/α-1 = ((Y-y)*x + y*(x-X))/(y*X) := by
    rw [show β = Y/X from (eq_div_iff hX').mpr h'.symm,
      show α = y/x from (eq_div_iff hx').mpr h.symm]
    field_simp
    ring
  rw [h₂,norm_div,norm_mul y X,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ 32*(n:ℝ))).trans
  rw [norm_mul,norm_mul,norm_sub_rev Y y]
  have h₃ : 32*(n:ℝ)*‖x-X‖ ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (x-X))]
  have h₄ : 32*(n:ℝ)*‖y-Y‖ ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (y-Y))]
  have h₅ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg y)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg x)
  linarith [le_mul_of_one_le_left (norm_nonneg X) hy,le_mul_of_one_le_right (norm_nonneg y) hX]

def four (z : ℂ → ℂ) (t : ℝ) (x : Comparison) :=
  ((coarse z t x.1.1,coarse z t x.1.2),(coarse z t x.2.1,coarse z t x.2.2))

theorem Coordinate.same_four {x y : Comparison} (a : Coordinate P)
    (he : E ⊆ P) (hn : 1 ≤ n) (ht : 512*n ≤ t)
    (hx : x ∈ comparisons (far E a.val) lengthOf)
    (hy : y ∈ comparisons (far E a.val) lengthOf)
    (hf : four a.val t y = four a.val t x) :
    Close a (a.slope (ofPair x)) n (ofPair y) := by
  have h₁ := comparisons_mono (show far E a.val ⊆ P.offDiag from (filter_subset _ _).trans (offDiag_mono he)) lengthOf
  have ht' : 0 < t := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := (Prod.mk.inj hf.symm).imp Prod.mk.inj Prod.mk.inj
  obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp hx
  obtain ⟨hy₁,_,_⟩ := mem_comparisons.mp hy
  have hl {p} (hp : p ∈ far E a.val) : 1 ≤ ‖a.val p.1 - a.val p.2‖ := by
    rw [← dist_eq_norm]
    exact (mem_filter.mp hp).2
  exact relative_slope hn ht (hl hx₁) (hl hx₂) (hl hy₁)
    (rounding (p:=x.1) (q:=y.1) ht' ha hb) (rounding (p:=x.2) (q:=y.2) ht' hc hd)
    (a.eq (h₁ hx)) (a.eq (h₁ hy))

end Erdos89.Scale
