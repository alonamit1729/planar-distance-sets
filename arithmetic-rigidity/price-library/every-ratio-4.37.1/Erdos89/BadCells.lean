module

public import Erdos89.Irregular

@[expose] public section

/-!
# Counting the matches in irregular cells
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

def rejects (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => ¬d.Regular P T g (d.labels a)

theorem rejects_size (P : Finset ℂ) (T : ℝ) (g : Motion) :
    ((d.rejects P T g).card:ℝ) =
      ∑ c ∈ d.edges g with ¬d.Regular P T g c, d.count g c := by
  let S := (d.edges g).filter fun c => ¬d.Regular P T g c
  have h : Set.MapsTo d.labels ↑(d.rejects P T g) (↑S : Set (ι × κ)) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,hy⟩
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
  apply sum_congr rfl
  intro c hc
  unfold count pop
  rw [← hits_fiber]
  have hn := (mem_filter.mp hc).2
  congr 2
  ext z
  simp only [rejects,mem_filter]
  grind

variable {d}

theorem sum_irregular (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g) :
    ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      (mass P g)^2/P.card * ((∑ c ∈ d.edges g, d.sizeX c.1) + ∑ c ∈ d.edges g, d.sizeY c.2) +
        (((d.edges g).card:ℝ) * (mass P g * T) + P.card * d.cost g) +
        (mass P g)^2 * (d.volume g / d.volume g) := by
  rw [rejects_size,← sum_add_distrib,mul_sum,cost,mul_sum]
  conv_rhs =>
    arg 1
    arg 2
    arg 1
    rw [← nsmul_eq_mul,← sum_const]
  conv_rhs =>
    arg 2
    arg 2
    arg 1
    unfold volume
  rw [sum_div,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
    sum_mul,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun c => ¬d.Regular P T g c) _) ?_)
  · apply sum_le_sum
    intro c h
    obtain ⟨hc,hb⟩ := mem_filter.mp h
    exact irregular_one ht hn hk hc hb
  · intro c h _
    have ht' : 0 < T := by linarith
    have hv := d.volume_nonneg g
    have ha := d.area_nonneg c
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    obtain ⟨hx,hy⟩ := d.pos_of_edge h
    positivity

theorem rejects_le (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hk : 0 < mass P g) (h : d.Valence b g) (hr : b*d.rows.card*T ≤ mass P g) :
    ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      4*b*(mass P g)^2 + P.card * d.cost g := by
  have h₀ : 0 < T := by linarith
  have h₁ : 0 < b := by linarith
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hs : b*d.U.card ≤ b*P.card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hd)) h₁.le
  have hx := h.sizeX.trans hs
  have hy := h.sizeY.trans hs
  have hi : (mass P g)^2/P.card * ((∑ c ∈ d.edges g, d.sizeX c.1) +
      ∑ c ∈ d.edges g, d.sizeY c.2) ≤ 2*b*(mass P g)^2 := by
    apply (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity : 0 ≤ mass P g ^ 2 / P.card)).trans_eq
    field_simp
    ring
  have hj : ((d.edges g).card:ℝ) * (mass P g * T) ≤ (mass P g)^2 := by
    have h' := (mul_le_mul_of_nonneg_right h.card h₀.le).trans hr
    linarith [mul_le_mul_of_nonneg_left h' hk.le]
  have hq : d.volume g / d.volume g ≤ 1 := div_self_le_one _
  apply (sum_irregular ht hn hk).trans
  linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (mass P g)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (mass P g))]

end Cells
end Erdos89
