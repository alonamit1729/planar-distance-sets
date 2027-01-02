module

public import Erdos89.CrossEnergy

@[expose] public section

/-!
# Cells for a system of source and target labels

The two labeling functions may have different codomains. Populations are
unnormalized counts, including the weights of pairs of cells.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

/-- A common subset and two labelings on it. -/
structure Cells (ι κ : Type*) where
  U : Finset ℂ
  X : ℂ → ι
  Y : ℂ → κ

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

def src (i : ι) := d.U.filter fun x => d.X x = i
def tgt (j : κ) := d.U.filter fun x => d.Y x = j
def rows := d.U.image d.X
def cols := d.U.image d.Y
def labels (a : Segment) := (d.X a.1, d.Y a.2)
def rect (c : ι × κ) := d.src c.1 ×ˢ d.tgt c.2
def sizeX (i : ι) := ((d.src i).card:ℝ)
def sizeY (j : κ) := ((d.tgt j).card:ℝ)
def area (c : ι × κ) := d.sizeX c.1 * d.sizeY c.2
def hits (g : Motion) := matchesOf (d.U ×ˢ d.U) g
def edges (g : Motion) := (d.hits g).image d.labels
def count (g : Motion) (c : ι × κ) := pop (d.rect c) g
def volume (g : Motion) := ∑ c ∈ d.edges g, d.area c
def cost (g : Motion) := ∑ c ∈ d.edges g, charge (d.src c.1) (d.tgt c.2) g

omit [DecidableEq κ] in
theorem sum_sizeX : ∑ i ∈ d.rows, d.sizeX i = (d.U.card : ℝ) := by
  unfold sizeX src rows
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

omit [DecidableEq ι] in
theorem sum_sizeY : ∑ j ∈ d.cols, d.sizeY j = (d.U.card : ℝ) := by
  unfold sizeY tgt cols
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

theorem sum_area : ∑ c ∈ d.rows ×ˢ d.cols, d.area c = (d.U.card : ℝ)^2 := by
  rw [sum_product]
  simp only [area, ← mul_sum, d.sum_sizeY, ← sum_mul, d.sum_sizeX,sq]

omit [DecidableEq κ] in
theorem sizeX_pos {i : ι} (hi : i ∈ d.rows) : 0 < d.sizeX i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

omit [DecidableEq ι] in
theorem sizeY_pos {j : κ} (hj : j ∈ d.cols) : 0 < d.sizeY j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)

theorem area_nonneg (c) : 0 ≤ d.area c := by unfold area sizeX sizeY; positivity
theorem volume_nonneg (g) : 0 ≤ d.volume g := sum_nonneg (fun c _ => d.area_nonneg c)
theorem cost_nonneg (g) : 0 ≤ d.cost g := sum_nonneg (fun _ _ => charge_nonneg ..)
theorem count_nonneg (g c) : 0 ≤ d.count g c := by unfold count pop; positivity

theorem edges_sub (g : Motion) : d.edges g ⊆ d.rows ×ˢ d.cols := by
  intro c h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_matchesOf.mp ha).1
  exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩

theorem pos_of_edge (hc : c ∈ d.edges g) : 0 < d.sizeX c.1 ∧ 0 < d.sizeY c.2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp (d.edges_sub g hc)
  exact ⟨d.sizeX_pos hx,d.sizeY_pos hy⟩

theorem mem_rect {a : Segment} : a ∈ d.rect c ↔ a ∈ d.U ×ˢ d.U ∧ d.labels a = c := by
  simp [rect,src,tgt,labels,Prod.ext_iff,and_assoc,and_left_comm]

theorem hits_fiber (g c) :
    (d.hits g).filter (fun a => d.labels a = c) = matchesOf (d.rect c) g := by
  ext a
  simp only [hits,mem_filter,mem_matchesOf,mem_rect]
  tauto

theorem count_pos (h : c ∈ d.edges g) : 0 < d.count g c := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  unfold count pop
  rw [← hits_fiber]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)

theorem sum_count (g : Motion) : ∑ c ∈ d.edges g, d.count g c = ((d.hits g).card:ℝ) := by
  simp only [count,pop,← hits_fiber,edges]
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]

theorem cost_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (hd : d.U ⊆ P) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, d.cost g) ≤ 32 * C * L P.card * (P.card:ℝ)^2 := by
  apply le_trans (b := ∑ g ∈ G, ∑ c ∈ d.rows ×ˢ d.cols, charge (d.src c.1) (d.tgt c.2) g)
  · exact sum_le_sum fun g _ => sum_le_sum_of_subset_of_nonneg
      (d.edges_sub g) (fun _ _ _ => charge_nonneg ..)
  rw [sum_comm]
  have hl := log_scale_nonneg P.card
  apply le_trans (b := 32 * C * L P.card * (d.U.card:ℝ)^2)
  · rw [← sum_area, mul_sum]
    exact sum_le_sum fun c _ => hC.charge_le hc
      ((filter_subset _ _).trans hd) ((filter_subset _ _).trans hd) hu
  gcongr

end Cells
end Erdos89
