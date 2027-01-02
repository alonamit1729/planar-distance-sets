module

public import Erdos89.LongRows

@[expose] public section

/-!
# Few comparisons between long projected differences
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

variable {α : Type*} [DecidableEq α] {F : ℂ → α} {R : Finset Comparison}

def code (F : ℂ → α) (z : Comparison) :=
  ((F z.1.1,F z.1.2),(F z.2.1,F z.2.2))

theorem code_count (hr : R ⊆ all S) (F : ℂ → α) :
    (R.image (code F)).card ≤ (S.image F).card ^ 4 := by
  let T := S.image F ×ˢ S.image F
  have hm (p) (hp : p ∈ S.offDiag) : (F p.1,F p.2) ∈ T :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_offDiag.mp hp).1,
      mem_image_of_mem _ (mem_offDiag.mp hp).2.1⟩
  have hh : R.image (code F) ⊆ T ×ˢ T := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hr hz)
    exact mem_product.mpr ⟨hm _ h₁,hm _ h₂⟩
  apply (card_le_card hh).trans
  unfold T;rw [card_product,card_product];exact le_of_eq (by ring)

def delta (z : ℂ → ℂ) (p : Segment) := z p.1 - z p.2

omit [DecidableEq α] in
theorem delta_close {r s : Segment}
    (h : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 10))
    (hr : r ∈ S.offDiag) (hs : s ∈ S.offDiag)
    (he : (F r.1,F r.2) = (F s.1,F s.2)) :
    ‖delta z r - delta z s‖ ≤ 2*exp (level q 10) := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hr
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hs
  rw [delta,delta,sub_sub_sub_comm,two_mul]
  exact norm_sub_le_of_le (h _ hx _ hu (Prod.mk.inj he).1)
    (h _ hy _ hv (Prod.mk.inj he).2)

omit [Fintype ι] in
theorem Family.long_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 10))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, gapFactor q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 10
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    cap_bound
    unfold y;linarith [h.level_mono (show (9:ℝ) ≤ 10 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),long_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (delta_close ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (delta_close ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]


omit [Fintype ι] in
theorem Family.mono (ha : Family P q a S G) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Family P q a U G' where
  sub := hs.trans ha.sub
  bounded := fun i _ hx => ha.bounded i _ (hs hx)
  disk := fun i y hy c => lt_of_le_of_lt (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hs))) (ha.disk i y hy c)
  slopes := fun i y hy => (ha.slopes i y hy).mono hs le_rfl
  mid := fun g h => ha.mid g (hg g h)
  sep := fun g h => ha.sep g (hg g h)
  band := fun g h => ha.band g (hg g h)

def longEdges (S : Finset ℂ) (z : ℂ → ℂ) (r : ℝ) :=
  (S ×ˢ S).filter fun p => r ≤ ‖delta z p‖

theorem Family.long_edges (ha : Family P q a S G) (h : Regime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 10))
    (hu : U ⊆ S) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (gapFactor q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  apply hs.small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.long_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)

end Erdos89.Scale
