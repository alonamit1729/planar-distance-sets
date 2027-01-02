module

public import Erdos89.Valence

@[expose] public section

/-!
# Controlling exceptional matches

Two estimates for a cell follow from its multiplicity, by comparing it
with the geometric mean and with each individual population. A third
estimate uses its share of the total covered area.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {d}

theorem high_cost (ht : 1 ≤ T)
    (hi : mass P g*T*Real.sqrt (d.area c) < d.count g c*P.card)
    (he : 0 < d.area c) :
    d.count g c * mass P g * T ≤
      mass P g * T + P.card * charge (d.src c.1) (d.tgt c.2) g := by
  have h₀ := d.count_nonneg g c
  have hk : 0 ≤ mass P g := by unfold mass; positivity
  have hp : 0 < T := by linarith
  by_cases hj : 2 ≤ d.count g c
  · apply le_add_of_nonneg_of_le (by positivity)
    change _ ≤ (P.card:ℝ) * ((if 2 ≤ d.count g c then d.count g c ^ 2 else 0) / Real.sqrt (d.area c))
    rw [if_pos hj,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr he)]
    linarith [mul_le_mul_of_nonneg_left hi.le h₀]
  · have hj' : d.count g c ≤ 1 := by
      unfold count pop at hj ⊢
      push Not at hj
      have h : (matchesOf (d.rect c) g).card < 2 := by exact_mod_cast hj
      exact_mod_cast (show (matchesOf (d.rect c) g).card ≤ 1 by omega)
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj' hk) hp.le
    rw [one_mul] at hx
    exact le_add_of_le_of_nonneg hx (by positivity)

theorem bad_coverage (ht : 1 ≤ T) (he : c ∈ d.edges g)
    (hv : T^4*d.volume g < P.card * d.sizeX c.1)
    (hi : d.count g c * P.card ≤ mass P g * T^3*d.sizeY c.2) :
    d.count g c * mass P g * T ≤ (mass P g)^2 * (d.area c / d.volume g) := by
  have ha : 0 < d.area c := mul_pos (d.pos_of_edge he).1 (d.pos_of_edge he).2
  have hv' : 0 < d.volume g :=
    ha.trans_le (single_le_sum (fun z _ => d.area_nonneg z) he)
  have hp : 0 < T := by linarith
  have hk : 0 ≤ mass P g := by unfold mass; positivity
  have hl := d.count_nonneg g c
  have hx := (d.pos_of_edge he).1
  rw [← mul_div_assoc,le_div_iff₀ hv']
  apply le_of_mul_le_mul_left _ (show 0 < T^3 by positivity)
  unfold area
  calc
    _ = d.count g c * mass P g * (T^4*d.volume g) := by ring
    _ ≤ d.count g c * mass P g * (P.card * d.sizeX c.1) :=
        mul_le_mul_of_nonneg_left hv.le (by positivity)
    _ = (d.count g c * P.card) * (mass P g * d.sizeX c.1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ mass P g * d.sizeX c.1)).trans_eq
      (by ring)

theorem irregular_one (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g)
    (he : c ∈ d.edges g) (h : ¬d.Regular P T g c) :
    d.count g c * mass P g * T ≤
      (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        (mass P g * T + P.card * charge (d.src c.1) (d.tgt c.2) g) +
        (mass P g)^2 * (d.area c / d.volume g) := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hp : 0 < T := by linarith
  obtain ⟨hx,hy⟩ := d.pos_of_edge he
  have ha : 0 < d.area c := mul_pos hx hy
  have hv := d.volume_nonneg g
  have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
  by_cases hi : d.count g c*P.card ≤ mass P g*T*Real.sqrt (d.area c)
  · by_cases hxy : mass P g * d.sizeX c.1 ≤ d.count g c*P.card*T ∧
        mass P g * d.sizeY c.2 ≤ d.count g c*P.card*T
    · have hs := Regular.compare_of_bounds hk hx hy ht hxy.1 hxy.2 hi
      exact le_add_of_nonneg_of_le (by positivity)
        (bad_coverage ht he (lt_of_not_ge fun hv => h ⟨hxy.1,hxy.2,hi,hv⟩) hs.2.2.2)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have hw : d.count g c * P.card * T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2) := by
        by_contra! hgt
        exact hxy ⟨by nlinarith,by nlinarith⟩
      rw [div_mul_eq_mul_div,le_div_iff₀ hn']
      linarith [mul_le_mul_of_nonneg_left hw hk.le]
  · exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (by positivity) (high_cost ht (lt_of_not_ge hi) ha)) (by positivity)

end Cells
end Erdos89
