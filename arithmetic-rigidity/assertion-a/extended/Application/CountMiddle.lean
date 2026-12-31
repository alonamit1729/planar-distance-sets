module

public import Application.CountCover
public import Application.CountRich
public import Application.MiddleSpatialTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The middle range of the spatial rich-point estimate

Use `d = ⌈√M/j⌉₊`. The cap for the open cells is then at most
`C j²` and their total line count is at most `3 M √M / j`.
The lines assigned to planes occur at most once.
-/

public section

open Finset Real
namespace PriceEntropy.RichCellCover

private theorem count_scale {C K M s j d : ℝ} (hc : 1 ≤ C) (hk : 0 ≤ K)
    (hs : 1 ≤ s) (hj : 0 < j) (hjM : j ≤ √M) (hd : √M / j ≤ d)
    (hd' : d ≤ √M / j + 1) :
    6*d*M/j + (K * (C*M/d^2) / (j/2)^3 + K / (j/2)) * ((d+1)*M) +
      (K*s / (j/2)^3 + K / (j/2)) * M ≤
    (12 + (24*C+16)*K) * (M ^ (3 / 2 : ℝ) / j^2 + M * s / j^3 + M / j) := by
  have hr := hj.trans_le hjM
  have hM := sqrt_pos.mp hr
  have hrj := (one_le_div hj).mpr hjM
  have hd0 := zero_lt_one.trans_le (hrj.trans hd)
  have hc0 := zero_lt_one.trans_le hc
  have hs0 := zero_lt_one.trans_le hs
  have hd2 : d ≤ 2 * (√M / j) := by linarith only [hd', hrj]
  have hd3 : d+1 ≤ 3 * (√M / j) := by linarith only [hd', hrj]
  have hcap : C*M / d^2 ≤ C*j^2 := by
    rw [div_le_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ hr.le ((div_le_iff₀ hj).mp hd) 2
    rw [sq_sqrt hM.le, mul_pow] at h
    calc
      _ ≤ C * (d^2 * j^2) := mul_le_mul_of_nonneg_left h hc0.le
      _ = _ := by ring
  have hm : M ^ (3 / 2 : ℝ) = √M * M := by
    rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, rpow_add hM, rpow_one, sqrt_eq_rpow]
  rw [hm]
  let X := √M * M / j^2
  let Y := M * s / j^3
  let Z := M / j
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hz : 0 ≤ Z := by unfold Z; positivity
  calc
    _ ≤ 6*(2*(√M/j))*M/j + (K * (C*j^2) / (j/2)^3 + K / (j/2)) *
          ((3*(√M/j))*M) + (K*s / (j/2)^3 + K / (j/2)) * M := by
      gcongr
    _ = (12 + (24*C+6)*K) * X + 8*K*Y + 2*K*Z := by
      unfold X Y Z
      field_simp
      ring
    _ ≤ (12 + (24*C+16)*K) * X + (12 + (24*C+16)*K) * Y +
        (12 + (24*C+16)*K) * Z := by
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hx)
          (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hc0.le hk]) hy)
      · exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hc0.le hk]) hz
    _ = _ := by unfold X Y Z; ring


/-- The cell decomposition gives the spatial tail at all integer levels
`12 ≤ j ≤ √M` with a constant independent of the plane cap. -/
theorem middle {B C : ℝ} {m : ℕ} (cover : RichCellCover C m) (hm : 1 ≤ m) (hb : 1 ≤ B)
    (g : ComplexGraphIncidence B) (hc : 1 ≤ C) :
    let D : ℝ := m * (12 + (24*C+16)*(4*B)^3)
    1 ≤ D ∧ SpatialMiddleRich D := by
  have hb0 := zero_lt_one.trans_le hb
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (le_add_of_le_of_nonneg (by norm_num) (by positivity))
  intro L P s j M hs hplane hj hjM hrich
  have hj12 : (12:ℝ) ≤ j := by exact_mod_cast hj
  have hj' : 2 ≤ (j:ℝ)/2 := by linarith
  have hj0 : (0:ℝ) < j := by linarith
  have hM : 0 < M := sqrt_pos.mp (hj0.trans_le hjM)
  let d := ⌈√M / (j:ℝ)⌉₊
  have hd₀ : 0 < d := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨U,V,E,Q,_,hQ,hu,ht,hv,hw,he,hp⟩ := cover L P s j d hs hplane hj hrich hd₀
  let S := fun (A : Finset (ℂ × ℂ)) => Q.filter fun p => (j:ℝ)/2 ≤ (through A p : ℝ)
  have hsub : Q ⊆ (E ∪ U.biUnion S) ∪ V.biUnion S := by
    intro p h
    rcases hp p h with he' | ⟨A, ha, hr⟩
    · exact mem_union_left _ (mem_union_left _ he')
    have hm : p ∈ S A := by
      have hr' : (j:ℝ) ≤ 2 * (through A p : ℝ) := by exact_mod_cast hr
      exact mem_filter.mpr ⟨h,by linarith only [hr']⟩
    rcases mem_union.mp ha with h₁|h₂
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨A,h₁,hm⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨A,h₂,hm⟩)
  have htotal : Q.card ≤ E.card + (U.biUnion S).card + (V.biUnion S).card :=
    (card_le_card hsub).trans (card_union_le _ _ |>.trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hE : (E.card:ℝ) ≤ 6*d*M/j := by
    rw [le_div_iff₀ hj0]
    unfold M
    exact_mod_cast he
  have ht' : ∑ A ∈ U, (A.card:ℝ) ≤ ((d:ℝ)+1)*M := by
    unfold M
    exact_mod_cast ht
  have hw' : ∑ A ∈ V, (A.card:ℝ) ≤ M := by unfold M; exact_mod_cast hw
  refine le_trans (show (P.card:ℝ) ≤ m * (Q.card:ℝ) from by exact_mod_cast hQ) ?_
  rw [mul_assoc (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  calc
    _ ≤ (E.card:ℝ) + ((U.biUnion S).card:ℝ) + ((V.biUnion S).card:ℝ) := by
      exact_mod_cast htotal
    _ ≤ _ := (add_le_add (add_le_add hE
      (g.rich_cover hb hj' (by positivity) Q U hu ht'))
      (g.rich_cover hb hj' (zero_le_one.trans hs) Q V hv hw')).trans
        (count_scale hc (by positivity) hs hj0 hjM (Nat.le_ceil _)
          (Nat.ceil_lt_add_one (by positivity)).le)

end PriceEntropy.RichCellCover
