module

public import Erdos89.FarPairs

@[expose] public section

/-!
# Small disks in the normalized coordinate
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}

variable {w η t K ε r T R s : ℝ} {c : ℂ}

theorem card_four {S : Finset Comparison} (hs : S ⊆ all E)
    (hk : ((E.image (coarse z t)).card:ℝ) ≤ K) :
    ((S.image (four z t)).card:ℝ) ≤ K^4 := by
  let X := E.image (coarse z t)
  have h₁ {p : Segment} (hp : p ∈ E.offDiag) :
      (coarse z t p.1,coarse z t p.2) ∈ X ×ˢ X := mem_product.mpr
    ⟨mem_image_of_mem _ (mem_offDiag.mp hp).1,mem_image_of_mem _ (mem_offDiag.mp hp).2.1⟩
  have h₂ : S.image (four z t) ⊆ (X ×ˢ X) ×ˢ (X ×ˢ X) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp (hs hx)
    exact mem_product.mpr ⟨h₁ hx₁,h₁ hx₂⟩
  apply (Nat.cast_le.mpr (card_le_card h₂)).trans
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hk 4)
  unfold X
  exact le_of_eq (by ring)

theorem Centered.many_cells (h : Centered P E a.val w) (hw : w ≤ 1/4)
    (hp : 0 < P.card) (he : E ⊆ P) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (distinctDistances P:ℝ)*(64*C*Real.log H + K^4*η) < P.card/16) :
    K < ((E.image (coarse a.val t)).card:ℝ) := by
  by_contra! hk
  let S := comparisons (far E a.val) lengthOf
  let A := S.filter fun x => Middle P H (ofPair x)
  let B := S.filter fun x => ¬Middle P H (ofPair x)
  have hf : far E a.val ⊆ E.offDiag := filter_subset _ _
  have hs : S ⊆ all E := comparisons_mono hf _
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono he) _)
  have ha : A ⊆ S := filter_subset _ _
  have hA : (A.card:ℝ) ≤ K^4 * (η*P.card^3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_four (ha.trans hs) hk) (by positivity))
    apply hb.classes (ha.trans hs) (fun _ hx => (mem_filter.mp hx).2)
    intro x hx
    exact ⟨_,norm_pos_iff.mp (a.nonzero (hs' (ha hx))),
      fun _ hy hxy => a.same_four he hn ht (ha hx) (ha hy) hxy⟩
  have hB := hC.outside hc hH ((show B ⊆ S from filter_subset _ _).trans hs')
    (fun _ hx => (mem_filter.mp hx).2)
  have hS : (S.card:ℝ) ≤ (64*C*Real.log H + K^4*η)*P.card^3 := by
    rw [← (show A.card+B.card = S.card from card_filter_add_card_filter_not _),Nat.cast_add]
    linarith
  have h₁ := (poor_via_CS (hf.trans (offDiag_mono he))).trans
    (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
  have h₂ := pow_le_pow_left₀ (by positivity) (h.far_size hl hw) 2
  linarith [mul_lt_mul_of_pos_right hd (by positivity : 0 < (P.card:ℝ)^3)]

theorem Extraction.disk (h : Extraction P z ρ R T s E)
    (hw : ∀ x, a.val x = (z x-c)/(r:ℂ)) (hr : 0 < r)
    (ha : Centered P E a.val w) (hw' : w ≤ 1/4)
    (hp : 0 < P.card) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (distinctDistances P:ℝ)*(64*C*Real.log H + (7744*T^96/ε)^4*η) < P.card/16)
    (h₁ : 1000*ρ*T^16 < ε) (hρ : 0 < ρ) (x : ℂ) :
    ((E.filter fun y => t * ‖a.val y-x‖ ≤ 1).card:ℝ) < ε*P.card := by
  by_contra! hm
  have ht' : 0 < t := by linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]
  have he := ha.many_cells hw' hp h.sub hl hC hc hH hb hn ht hη hd
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) h₁
  apply he.not_ge
  rw [le_div_iff₀ hε]
  apply h.cluster (filter_subset _ _) hw hr ht' _ hp hm h₁ hρ
  intro u hu v hv
  have hh := dist_triangle_right (a.val u) (a.val v) x
  rw [dist_eq_norm (a.val u) x,dist_eq_norm (a.val v) x] at hh
  linarith [mul_le_mul_of_nonneg_left hh ht'.le,(mem_filter.mp hu).2,(mem_filter.mp hv).2]

end Erdos89.Scale
