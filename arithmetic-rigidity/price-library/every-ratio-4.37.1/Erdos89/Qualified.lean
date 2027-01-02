module

public import Erdos89.Uncommon

@[expose] public section

/-!
# Eligible comparisons for a pair of labeling systems
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

structure Qualified (P : Finset ℂ) (b T : ℝ) (S : Finset Comparison) : Prop where
  subset : S ⊆ all d.U
  ready : ∀ z ∈ S, d.Ready P b T (ofPair z)
  rev : ∀ z ∈ S, d.Ready P b T (ofPair (opposite z))
  lists : ∀ g, d.Lists b (S.filter fun z => ofPair z = g)

def Frequent (P : Finset ℂ) (T : ℝ) (p : Segment) : Prop :=
  d.sizeX (d.X p.1) ≤ T^8 * d.sizeX (d.X p.2) ∧
  d.sizeX (d.X p.2) ≤ T^8 * d.sizeX (d.X p.1) ∧ d.Popular P T p

variable {d} {S : Finset Comparison}

theorem Qualified.mono {A : Finset Comparison} (h : d.Qualified P b T S)
    (ha : A ⊆ S) : d.Qualified P b T A :=
  ⟨ha.trans h.subset, fun _ hz => h.ready _ (ha hz),fun _ hz => h.rev _ (ha hz),
    fun g => (h.lists g).mono (filter_subset_filter _ ha)⟩

omit [Add ι] in
theorem Good.population (ht : 1 ≤ T) (hd : d.U ⊆ P)
    {z : Comparison} (hz : z ∈ all d.U) (h : d.Good P T z) :
    d.sizeX (d.X z.1.1) ≤ T^4 * d.sizeY (d.Y z.2.1) ∧
    d.sizeY (d.Y z.2.1) ≤ T^4 * d.sizeX (d.X z.1.1) := by
  have hk := k_ge_two (comparisons_mono (offDiag_mono hd) _ hz)
  have hg : 0 < mass P (ofPair z) := Nat.cast_pos.mpr (by omega)
  have he := h.compare hg ht (mem_image_of_mem _ (left_mem hz))
  exact ⟨he.1,he.2.1⟩

theorem frequent_of_regular (ht : 1 ≤ T) (hd : d.U ⊆ P)
    {z : Comparison} (hz : z ∈ all d.U)
    (hy : d.Good P T (backwards z)) (ho : d.Good P T (opposite z))
    (hp : d.Popular P T z.1) : d.Frequent P T z.1 := by
  have h₁ := hy.population ht hd (backwards_mem hz)
  have h₂ := ho.population ht hd (opposite_mem hz)
  simp only [backwards,opposite,Prod.fst_swap] at h₁ h₂
  have ht' : 0 < T := by linarith
  refine ⟨?_,?_,hp⟩
  · exact h₂.1.trans ((mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring))
  exact h₁.1.trans ((mul_le_mul_of_nonneg_left h₂.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring))

theorem uncommon_all (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : d.Qualified P b T S) (hx : ∀ z ∈ S, d.Good P T z)
    (hy : ∀ z ∈ S, d.Good P T (backwards z))
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Frequent P T z.1) :
    (S.card:ℝ)*T ≤ 16 * b^3 * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have h := image_scale (hs.subset.trans (comparisons_mono (offDiag_mono hd) _))
  have hb' : 0 < b := by linarith
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g hg => (h g hg).1
  apply le_trans (b := (S.card:ℝ)*T^2)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  apply le_trans (b := b^3 * (∑ g ∈ G, mass P g ^ 2))
  · have hG : Set.MapsTo ofPair (↑S : Set Comparison) (↑G : Set Motion) :=
      fun _ hz => mem_image_of_mem _ hz
    rw [card_eq_sum_card_fiberwise hG,Nat.cast_sum,sum_mul,mul_sum]
    apply sum_le_sum
    intro g hg
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (h g hg).2
    have hv : d.Valence b g := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact (hs.ready z hz).1
    refine uncommon_one ht hb hn hd ((filter_subset _ _).trans hs.subset) hk hv
      (fun _ hz => (mem_filter.mp hz).2) (hs.lists g)
      (fun _ hz => hx _ (mem_filter.mp hz).1) (fun _ hz => hy _ (mem_filter.mp hz).1)
      (fun _ hz => hopp _ (mem_filter.mp hz).1) ?_
    intro z hz hp
    have hz' := (mem_filter.mp hz).1
    exact hbad _ hz' (frequent_of_regular ht hd (hs.subset hz') (hy _ hz') (hopp _ hz') hp)
  exact (mul_le_mul_of_nonneg_left (hC.second hc hu (fun _ hg => (h _ hg).2))
    (by positivity : 0 ≤ b^3)).trans_eq (by ring)


theorem comparison_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : d.Qualified P b T S) (hbad : ∀ z ∈ S, ¬d.Frequent P T z.1) :
    (S.card:ℝ)*T ≤ 304 * b^3 * C * L P.card * P.card^3 := by
  let A := S.filter fun z => ¬d.Good P T z
  let B := S.filter fun z => ¬d.Good P T (backwards z)
  let D := S.filter fun z => ¬d.Good P T (opposite z)
  let E := S.filter fun z => d.Good P T z ∧ d.Good P T (backwards z) ∧ d.Good P T (opposite z)
  have hE := uncommon_all hC hc ht hb hn hd (hs.mono (show E ⊆ S from filter_subset _ _))
    (fun _ hz => (mem_filter.mp hz).2.1) (fun _ hz => (mem_filter.mp hz).2.2.1)
    (fun _ hz => (mem_filter.mp hz).2.2.2) (fun _ hz => hbad _ (mem_filter.mp hz).1)
  let R := 96 * b * C * L P.card * P.card^3
  have hA : (A.card:ℝ)*T ≤ R :=
    rejected hC hc ht hb hn hd ((filter_subset _ _).trans hs.subset)
      (fun _ hz => hs.ready _ (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have hB : (B.card:ℝ)*T ≤ R := by
    rw [← card_image_of_injective B backwards_injective]
    apply rejected hC hc ht hb hn hd
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact backwards_mem (hs.subset (mem_filter.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have h := (mem_filter.mp hw).1
      rw [backwards_motion (hs.subset h)]
      exact hs.ready _ h
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
  have hD : (D.card:ℝ)*T ≤ R := by
    rw [← card_image_of_injective D opposite_injective]
    apply rejected hC hc ht hb hn hd
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact opposite_mem (hs.subset (mem_filter.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact hs.rev _ (mem_filter.mp hw).1
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
  have hcov : S ⊆ (A ∪ B) ∪ (D ∪ E) := by
    intro z hz
    simp only [A,B,D,E,mem_union,mem_filter,hz,true_and]
    tauto
  have hc' := ((card_le_card hcov).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le D E))
  have ht' : 0 < T := by linarith
  have hl := log_scale_nonneg P.card
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc') ht'.le
  push_cast at hh
  have hq : b ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n:=2)) (by linarith : 0 ≤ b)]
  unfold R at hA hB hD
  linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ C*L P.card*P.card^3 by positivity)]

end Cells
end Erdos89
