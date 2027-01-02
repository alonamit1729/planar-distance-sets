module

public import Erdos89.Qualified

@[expose] public section

/-!
# Extracting entire source cells

Keep points good with at least three quarters of the population. Every
two retained points have many common neighbors, including when they
belong to the same cell.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

def poor (P : Finset ℂ) (T : ℝ) :=
  (d.U ×ˢ d.U).filter fun p => ¬ d.Frequent P T p

def neighbors (P : Finset ℂ) (T : ℝ) (x : ℂ) :=
  d.U.filter fun y => d.Frequent P T (x,y)

def retain (P : Finset ℂ) (T : ℝ) :=
  d.U.filter fun x => 3 * d.U.card ≤ 4 * (d.neighbors P T x).card

theorem retain_sub (P : Finset ℂ) (T : ℝ) : d.retain P T ⊆ d.U := filter_subset _ _

theorem poor_sum (P : Finset ℂ) (T : ℝ) :
    (d.poor P T).card = ∑ x ∈ d.U, (d.U.card - (d.neighbors P T x).card) := by
  have hf : Set.MapsTo (@Prod.fst ℂ ℂ) (↑(d.poor P T) : Set Segment) (↑d.U : Set ℂ) := by
    intro p hp
    have hp' : p ∈ d.poor P T := hp
    exact (mem_product.mp (mem_filter.mp hp').1).1
  rw [card_eq_sum_card_fiberwise hf]
  apply sum_congr rfl
  intro x hx
  have he : (d.poor P T).filter (fun a => a.1 = x) =
      ({x} : Finset ℂ) ×ˢ d.U.filter (fun y => ¬ d.Frequent P T (x,y)) := by
    ext ⟨u,v⟩
    simp only [mem_filter,poor,mem_product,mem_singleton]
    grind
  rw [he,card_product,card_singleton,one_mul]
  unfold neighbors
  have h := card_filter_add_card_filter_not (s:=d.U) (fun y => d.Frequent P T (x,y))
  omega

theorem retention_loss (P : Finset ℂ) (T : ℝ) :
    (d.U \ d.retain P T).card * d.U.card ≤ 4 * (d.poor P T).card := by
  rw [poor_sum,mul_sum,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show d.U \ d.retain P T ⊆ d.U from sdiff_subset) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro x hx
  obtain ⟨hu,hh⟩ := mem_sdiff.mp hx
  have hn : ¬ 3 * d.U.card ≤ 4 * (d.neighbors P T x).card :=
    fun h => hh (mem_filter.mpr ⟨hu,h⟩)
  omega

theorem retain_fiber (P : Finset ℂ) (T : ℝ) (i : ι)
    (hi : i ∈ (d.retain P T).image d.X) :
    (d.retain P T).filter (fun x => d.X x = i) = d.src i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  ext y
  constructor
  · intro h
    exact mem_filter.mpr ⟨d.retain_sub P T (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  intro h
  obtain ⟨hy,hxy⟩ := mem_filter.mp h
  have he : d.neighbors P T y = d.neighbors P T x := by
    ext z
    rw [neighbors,neighbors,mem_filter,mem_filter]
    simp only [Frequent,Popular,total,hxy]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,he.symm ▸ (mem_filter.mp hx).2⟩, hxy⟩

theorem retain_sum (P : Finset ℂ) (T : ℝ) :
    ∑ i ∈ (d.retain P T).image d.X, d.sizeX i = ((d.retain P T).card:ℝ) := by
  apply Eq.trans _ (freq_sum (f:=d.X) (fun _ h => mem_image_of_mem _ h))
  apply sum_congr rfl
  intro i hi
  rw [freq,retain_fiber _ _ _ _ hi]
  rfl

variable {d}

theorem common_card {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.U.card ≤ 2 * (d.neighbors P T x ∩ d.neighbors P T y).card := by
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have h := card_inter_add_card_union (d.neighbors P T x) (d.neighbors P T y)
  have he : d.neighbors P T x ∪ d.neighbors P T y ⊆ d.U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hu := card_le_card he
  omega

theorem retained_ratio {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.sizeX (d.X x) ≤ T^16 * d.sizeX (d.X y) := by
  have hn := card_pos.mpr (show d.U.Nonempty from ⟨x,d.retain_sub _ _ hx⟩)
  have hc := common_card hx hy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (d.neighbors P T x ∩ d.neighbors P T y).card by omega)
  obtain ⟨hxw,hyw⟩ := mem_inter.mp hw
  have h₁ := (mem_filter.mp hxw).2.1
  have h₂ := (mem_filter.mp hyw).2.2.1
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T^8)).trans_eq (by ring))

end Cells
end Erdos89
