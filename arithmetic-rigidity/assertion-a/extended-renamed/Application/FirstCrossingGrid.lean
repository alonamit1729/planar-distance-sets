module

public import Application.FirstCrossing
public import Reusable.Analysis.ComplexGrid
import Reusable.Order.GridRefinement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First crossing for an arbitrary finite planar coordinate

Start with a translated square containing the finite image, refine it
dyadically, and stop when the first crossing gives the mass band.
The initial scale is chosen in the original coordinate.
-/

public section
open Finset MatchMass Filter Real
open Complex (planeCoords)
namespace PriceEntropy

variable {Y : Type*} [Fintype Y]
local notation "n" => (Fintype.card Y : ℝ)

private theorem four_children [Nonempty Y] (Z : Y → ℂ) (a : Fin 2 → ℝ) {d : ℝ}
    (hd : 0 < d) (i : Fin 2 → ℤ) :
    ((univ.filter fun x => gridIndex a (d*2) (planeCoords (Z x)) = i).image
      fun x => gridIndex a d (planeCoords (Z x))).card ≤ 4 := by
  classical
  obtain ⟨digit,_,he⟩ := gridIndex_refinement a hd (by decide : 0 < 2)
    (by norm_num : d*2 = d * ↑(2 : ℕ))
  let S := univ.filter fun x => gridIndex a (d*2) (planeCoords (Z x)) = i
  let f (x : Y) := gridIndex a d (planeCoords (Z x))
  choose! g hg hf using (fun u (hu : u ∈ S.image f) => mem_image.mp hu)
  refine le_trans (card_le_card_of_injOn (fun u => digit (planeCoords (Z (g u))))
    (fun _ _ => mem_univ _) ?_) (by norm_num [Fintype.card_fun])
  intro u hu v hv h
  have hdigit := (he (planeCoords (Z (g u))) (planeCoords (Z (g v)))).mp
    ⟨(mem_filter.mp (hg u hu)).2.trans (mem_filter.mp (hg v hv)).2.symm,h⟩
  exact (hf u hu).symm.trans (hdigit.trans (hf v hv))

/-- Select a positive square mesh with the §6.2 mass band from the
heavy-pair estimate on each prescribed grid. Injectivity of the planar
coordinate ensures eventual separation. The conclusion uses its original
units and gives a common grid for all surviving points. -/
theorem exists_planar_mass_band {Z : Y → ℂ} (hZ : Function.Injective Z)
    {v T ε : ℝ} (hn : 0 < n) (hv : 1/n < v) (hv' : v ≤ 1) (hT : 1 ≤ T)
    (hbad : ∀ (a : Fin 2 → ℝ) (δ : ℝ), 0 < δ →
      let f := fun x => gridIndex a δ (planeCoords (Z x))
      let μ i := ((univ.filter fun x => f x = i).card : ℝ) / n
      ((univ.filter fun p : Y × Y =>
        HeavyMismatch T (v/100) (μ (f p.1)) (μ (f p.2))).card : ℝ) ≤ ε * n^2) :
    ∃ (a : Fin 2 → ℝ) (δ : ℝ), 0 < δ ∧
      let f := fun x => gridIndex a δ (planeCoords (Z x))
      ∃ E : Finset Y, n - E.card ≤ 4*ε*n ∧ (∀ y, f y ∈ E.image f → y ∈ E) ∧
        (∀ i ∈ E.image f,
          let m := ((E.filter fun y => f y = i).card : ℝ) / n
          v/(100*T) ≤ m ∧ m ≤ v*T) ∧
        ((E.image f).card : ℝ) ≤ 100*T/v := by
  let : Nonempty Y := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn)
  let R : ℝ := (∑ y, ‖Z y‖) + 1
  let a : Fin 2 → ℝ := fun _ => -R
  let d (j : ℕ) := 2*R * (1/2:ℝ)^j
  let f (j : ℕ) (x : Y) := gridIndex a (d j) (planeCoords (Z x))
  have hR : 0 < R := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => norm_nonneg _) zero_lt_one
  have hd (j) : 0 < d j := by unfold d; positivity
  have h₀ (x : Y) : f 0 x = 0 := by
    refine (gridIndex_eq_iff (hd 0)).mpr fun i => ?_
    have hz : ‖Z x‖ < R := lt_add_of_le_of_pos
      (single_le_sum (f := fun y => ‖Z y‖) (fun _ _ => norm_nonneg _) (mem_univ x))
      zero_lt_one
    have hh : |planeCoords (Z x) i| ≤ ‖Z x‖ := by
      unfold planeCoords
      split
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_im_le_norm _
    simp only [a,d,Pi.zero_apply,Int.cast_zero,zero_add,one_mul,pow_zero,mul_one]
    constructor <;> linarith only [abs_le.mp hh,hz]
  have he : ∀ᶠ j in atTop, Function.Injective (f j) := by
    have ht : Tendsto (fun j => 2 * d j) atTop (nhds 0) := by
      simpa only [mul_zero,d] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*R)).const_mul 2
    unfold Function.Injective
    simp only [eventually_all]
    intro x y
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ _ => hxy
    filter_upwards [ht.eventually_lt_const (norm_sub_pos_iff.mpr (hZ.ne hxy))] with j hj
    exact fun h => False.elim (not_lt.mpr (Complex.norm_sub_le_of_gridIndex_eq (hd j) h) hj)
  obtain ⟨h,hh⟩ := he.exists
  have hc (j : ℕ) (_ : j < h) (i) (_ : i ∈ univ.image (f j)) :
      ((univ.filter fun x => f j x = i).image (f (j+1))).card ≤ 4 := by
    have hstep : d j = d (j+1)*2 := by unfold d; rw [pow_succ]; ring
    unfold f
    rw [hstep]
    exact four_children Z a (hd _) i
  obtain ⟨J,_,hE⟩ := first_crossing_band f hn hv hv' hT
    (fun x y => (h₀ x).trans (h₀ y).symm) hh hc (fun j _ => hbad a (d j) (hd j))
  exact ⟨a,d J,hd J,hE⟩

end PriceEntropy
