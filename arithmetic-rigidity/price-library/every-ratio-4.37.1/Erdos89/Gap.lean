module

public import Erdos89.Relative

@[expose] public section

/-!
# An exclusion estimate for large radial gaps
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}


theorem approx_div {z w x y t : ℂ} {r : ℝ} (hr : 0 < r) (hn : 1 ≤ n)
    (hz : 4096*n*r ≤ ‖z‖) (hw : 4096*n*r ≤ ‖w‖) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (he : w-y = t*(z-x)) : Approx n (w/z) t := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hz' := norm_pos_iff.mp ((show 0 < 4096*(n:ℝ)*r by positivity).trans_le hz)
  have hw' := norm_pos_iff.mp ((show 0 < 4096*(n:ℝ)*r by positivity).trans_le hw)
  refine ⟨div_ne_zero hw' hz',?_⟩
  have h₁ : t-w/z = (t*x-y)/z := by
    apply (eq_div_iff hz').mpr
    rw [sub_mul,div_mul_cancel₀ _ hz']
    linear_combination -he
  have h₂ : ‖t*x-y‖ ≤ ‖t‖*r+r := by
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hy
  have h₃ : 4095*n*r ≤ ‖z-x‖ := by
    linarith [(abs_le.mp (abs_norm_sub_norm_le z x)).2,le_mul_of_one_le_left hr.le hn']
  have h₄ := norm_sub_le w y
  rw [he,norm_mul] at h₄
  rw [h₁,norm_div,norm_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1024*(n:ℝ))).trans
  linarith [mul_le_mul_of_nonneg_left h₃ (norm_nonneg t),le_mul_of_one_le_left hr.le hn']

def gapCost (N : ℕ) (C H δ η : ℝ) :=
  64*C*Real.log H + 2299*(32*δ*C*L N) + 1/δ^4*η

theorem SlopeBound.approx_count {η : ℝ} {S : Finset Comparison}
    (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hs : S ⊆ all E) (w : Segment → ℂ)
    (hw : ∀ x ∈ S, Approx n (w (left x)) (a.slope (ofPair x)))
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η) :
    (S.card:ℝ) ≤ gapCost P.card C H δ η * P.card^3 := by
  let F := fun x => Middle P H (ofPair x)
  let A := S.filter F
  let B := S.filter fun x => ¬F x
  have ha : A ⊆ S := filter_subset _ _
  have hh : A.card + B.card = S.card := card_filter_add_card_filter_not _
  have hb : B ⊆ all P := (show B ⊆ S from filter_subset _ _).trans
    (hs.trans (comparisons_mono (offDiag_mono he) _))
  have h₁ := hC.outside hc hH hb (fun _ hx => (mem_filter.mp hx).2)
  have h₂ : (A.card:ℝ) ≤ 2299*(32*δ*C*P.card^3*L P.card) + 1/δ^4*(η*P.card^3) := by
    apply h.first (m:=2299) hC hc hH hp he (ha.trans hs) (fun _ hx => (mem_filter.mp hx).2)
      (chart n ∘ w) _ _ hd hd' hη
    · intro g
      apply chart_count (t:=a.slope g) hn
      intro c h'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
      obtain ⟨hx',rfl⟩ := mem_filter.mp hx
      exact ⟨_,hw _ (ha hx'),rfl⟩
    intro x hx
    exact ⟨_,(hw x (ha hx)).1,fun y hy heq =>
      (hw y (ha hy)).close (hw x (ha hx)).1 heq⟩
  rw [← hh,Nat.cast_add]
  unfold gapCost
  linarith

theorem SlopeBound.gap {η r w : ℝ} {c : ℂ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hr : 0 < r) (hw : 0 < w)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : (distinctDistances P:ℝ) * gapCost P.card C H δ η < w^4 * P.card)
    (hin : w*P.card ≤ ((E.filter fun x => ‖a.val x-c‖ ≤ r).card:ℝ)) :
    ((E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖).card:ℝ) < w*P.card := by
  let A := E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖
  let B := E.filter fun x => ‖a.val x-c‖ ≤ r
  let T := A ×ˢ B
  by_contra! hout
  have h₁ : T ⊆ E.offDiag := by
    intro p ht
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    refine mem_offDiag.mpr ⟨hx',hy',?_⟩
    intro eq
    rw [eq] at hx''
    linarith [le_mul_of_one_le_left hr.le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)]
  have h₂ : ((Erdos89.comparisons T lengthOf).card:ℝ) ≤ gapCost P.card C H δ η * P.card^3 := by
    apply h.approx_count hn hC hc hH hp he (comparisons_mono h₁ _)
      (fun p => (a.val p.2-c)/(a.val p.1-c)) _ hd hd' hη
    intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp hx
    obtain ⟨hx',hy'⟩ := mem_product.mp hx₁
    obtain ⟨hx'',hy''⟩ := mem_product.mp hx₂
    apply approx_div hr hn (mem_filter.mp hx').2 (mem_filter.mp hx'').2
      (mem_filter.mp hy').2 (mem_filter.mp hy'').2
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact a.eq (comparisons_mono (offDiag_mono he) _ (comparisons_mono h₁ _ hx))
  have h₃ := (poor_via_CS (h₁.trans (offDiag_mono he))).trans
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have h₄ : (w*P.card)*(w*P.card) ≤ (T.card:ℝ) := by
    unfold T
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hout hin (by positivity) (by positivity)
  linarith [pow_le_pow_left₀ (by positivity) h₄ 2,
    mul_lt_mul_of_pos_right hcost (by positivity : 0 < (P.card:ℝ)^3)]

end Erdos89.Scale
