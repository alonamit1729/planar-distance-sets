module

public import Application.RestrictedTail
import Application.PartitionBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Reusable.Combinatorics.TruncatedFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-! # Partition estimates for marked subsets of the matches -/
public section
open Real Finset Filter
namespace PriceEntropy.MiddleGeometry
variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C H R r : ℝ}
set_option maxHeartbeats 2000000

/-- A weighted second moment for arbitrarily marked matches. The weight
budget is imposed only on the labels hit by the marked subset at each
motion. Large fibers are charged to all matches on the relevant lines
and small fibers to the full multiplicity of the motion. -/
theorem partition_estimate_marked {ι : Type*} [DecidableEq ι] (h : MiddleGeometry M T n K C)
    (E : Finset Y) (U : Finset G) (N : G → Finset Y) (f : Y → ι) (w : ι → ℝ) (hH : 8*C ≤ H)
    (hK : H ≤ K) (hk : K^2 ≤ n) (hR : 0 < R) (_hr : 0 ≤ r) (hw : ∀ i, n/R ≤ w i)
    (hs : ∀ i, √((E.filter fun p => f p = i).card : ℝ) ≤ √r * w i)
    (hN : ∀ g ∈ U, N g ⊆ M g ∩ E)
    (hsum : ∀ g ∈ U, ∑ i ∈ ((N g).image f), w i ≤ 20000*n) :
    ∑ g ∈ U, ((N g).card : ℝ)^2 ≤
      20000*n*(12*log (2*n)*(8*C)^3*(√r + R/H)*n^2 + R*H/n*(80*C^2*(n^3*log (2*n)))/K) := by
  have hn : 0 < n := by linarith only [h.size]
  have hc := h.constant
  have hp : 0 < H := by linarith only [hH,hc]
  have hkp := hp.trans_le hK
  have hL := zero_lt_one.trans_le (one_le_log_twice h.size)
  let a := 12 * log (2*n) * (8*C)^3
  have ha : 0 ≤ a := by unfold a; positivity
  let B (i) := E.filter fun p => f p = i
  let l (g) (i) := ((M g ∩ B i).card:ℝ)
  let v (g) (i) := if H ≤ l g i then (l g i)^2 else 0
  have hwp (i) := (div_pos hn hR).trans_le (hw i)
  have hlarge (i : ι) :
      ∑ g ∈ U, v g i / w i ≤ a * (√r + R/H) * (B i).card := by
    rw [← sum_div,div_le_iff₀ (hwp i)]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun g _ _ => by
      unfold v; split <;> positivity)).trans
    apply (h.restricted_second_moment (B i) hH hK hk).trans
    have hb : n ≤ R * w i := by simpa only [mul_comm (w i)] using (div_le_iff₀ hR).mp (hw i)
    calc
      _ ≤ a * (((B i).card:ℝ) * (√r * w i) + (R * w i) * (B i).card / H) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hs i) (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) hp.le)) ha
      _ = _ := by ring
  have htotal : ∑ i ∈ E.image f, ((B i).card:ℝ) ≤ n^2 := by
    unfold B
    rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (show Set.MapsTo f (↑E : Set Y)
      (E.image f) from fun _ he => mem_image_of_mem _ he),← h.area]
    exact Nat.cast_le.mpr (card_le_univ _)
  have hsmall : (∑ g ∈ U, ((M g).card:ℝ)) ≤ 80*C^2*(n^3*log (2*n))/K := by
    rw [le_div_iff₀ hkp,sum_mul]
    apply le_trans _ (h.sum_sq_le (S:=M) (fun _ => Subset.refl _))
    refine (sum_le_sum fun g _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ U) (fun g _ _ => sq_nonneg ((M g).card:ℝ)))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (h.lower g) (Nat.cast_nonneg _)
  have hstep (g) (hg : g ∈ U) : ((N g).card : ℝ)^2 ≤
      20000*n * ((∑ i ∈ E.image f, v g i / w i) + R*H/n * (M g).card) := by
    have hsub : N g ⊆ M g := (hN g hg).trans inter_subset_left
    have he : N g ∩ E = N g := inter_eq_left.mpr ((hN g hg).trans inter_subset_right)
    have hloc := card_sq_le_truncated_fibers (N g) E f w hn hR hw
      (show ∑ i ∈ ((N g ∩ E).image f), w i ≤ 20000*n by rw [he]; exact hsum g hg) hp.le
    rw [he] at hloc
    refine hloc.trans (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum ?_)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)))
      (by positivity))
    intro i _
    refine div_le_div_of_nonneg_right ?_ (hwp i).le
    have hl : ((N g ∩ B i).card : ℝ) ≤ l g i :=
      Nat.cast_le.mpr (card_le_card (inter_subset_inter hsub (Subset.refl _)))
    unfold v
    split
    · rename_i hhigh
      rw [ite_eq_left (hhigh.trans hl)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
    · split <;> positivity
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_comm,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · apply (sum_le_sum fun i _ => hlarge i).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left htotal (show 0 ≤ a * (√r + R/H) by positivity)
  · rw [mul_div_assoc (R*H/n)]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)

/-- For a partition with fibers of size at most `n²/L^40`, mark at most
twenty thousand labels at each motion. The marked matches may be arbitrary
subsets of those labels and may depend on the motion. The mixed moment
uses the full multiplicity as the second factor. The threshold in `L`
depends only on the incidence constant. -/
theorem eventually_marked_mixed_moment (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {G Y ι : Type*} [Fintype G] [DecidableEq G]
      [Fintype Y] [DecidableEq Y] [DecidableEq ι]
      (n : ℝ) (M N : G → Finset Y) (T : Finset G) (E : Finset Y) (f : Y → ι),
      L = log (2*n) → MiddleGeometry M T n (exp (L^(3/20:ℝ))) C →
      (∀ g, N g ⊆ M g ∩ E) →
      (∀ i, ((E.filter fun p => f p = i).card : ℝ) ≤ n^2 / L^40) →
      (∀ g, ((N g).image f).card ≤ 20000) →
      ∑ g, ((N g).card : ℝ) * ((M g).card : ℝ) ≤ 10^6 * C^3 * n^3 / L^9 := by
  have ho := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)
  filter_upwards [partition_budget C hC, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).eventually
      (eventually_ge_atTop (16*C)),
    ho.bound (by norm_num : (0 : ℝ) < 1/76)] with L cost hl hb hlog
  intro G Y ι _ _ _ _ _ n M N T E f hL h hN hf hc
  have hn : 0 < n := by linarith only [h.size]
  have hl₀ := zero_lt_one.trans_le hl
  have hCp := zero_lt_one.trans_le hC
  rcases isEmpty_or_nonempty G with hem | hne
  · rw [univ_eq_empty,sum_empty]
    positivity
  obtain ⟨g₀⟩ := hne
  let X := L^(3/20:ℝ)
  let H := exp (X/2)
  let r := (1 / L^20)^2
  have hx : 0 < X := by unfold X; positivity
  have hk : exp X ^ 2 ≤ n := by
    rw [sq]
    exact (le_div_iff₀ (exp_pos _)).mp ((h.lower g₀).trans (h.upper g₀))
  have h₁ : 8*C ≤ H := by
    change 16*C ≤ X at hb
    unfold H
    linarith only [hb,add_one_le_exp (X/2)]
  have h₂ : H ≤ exp X := exp_le_exp.mpr (by linarith only [hx])
  have he : exp (-X/4) ≤ 1/L^19 := by
    change ‖log L‖ ≤ 1/76 * ‖X‖ at hlog
    rw [norm_of_nonneg (log_nonneg hl),norm_of_nonneg hx.le] at hlog
    rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
      log_div one_ne_zero (by positivity), log_one, log_pow]
    norm_num
    linarith only [hlog]
  have hr : 0 ≤ r := sq_nonneg _
  have hr' : √r = 1/L^20 := sqrt_sq (by positivity)
  have hsize (i) : √((E.filter fun p => f p = i).card : ℝ) ≤ √r * n := by
    rw [hr', ← sq_le_sq₀ (by positivity) (by positivity), sq_sqrt (by positivity)]
    exact (hf i).trans_eq (by field_simp)
  have hsum (g) : ∑ _i ∈ (N g).image f, n ≤ 20000*n := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc g) hn.le
  have hp := h.partition_estimate_marked E univ N f (fun _ => n) h₁ h₂ hk
    zero_lt_one hr (fun _ => (div_one n).le) hsize (fun g _ => hN g) (fun g _ => hsum g)
  rw [← hL] at hp
  have hmarks : ∑ g, ((N g).card : ℝ)^2 ≤
      10^9*C^3*n^3*(L*√r + exp (-X/4)) := by
    refine hp.trans (le_trans ?_ (cost r n hr hn))
    have hR : 1 ≤ exp (X/10) := one_le_exp_iff.mpr (by positivity)
    have hH : 0 < H := exp_pos _
    gcongr
  have hm : ∑ g, ((N g).card : ℝ)^2 ≤ 10^9*C^3*n^3*(2/L^19) := by
    refine hmarks.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hr']
    exact (add_le_add le_rfl he).trans_eq (by field_simp; ring)
  have hfull := h.sum_sq_le (S := M) (fun _ => Subset.refl _)
  rw [← hL] at hfull
  rw [← sq_le_sq₀ (sum_nonneg (fun _ _ => by positivity)) (by positivity)]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun g => ((N g).card : ℝ))
    (fun g => ((M g).card : ℝ))).trans
      ((mul_le_mul hm hfull (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  calc
    _ = (160*10^9)*C^5*(n^3/L^9)^2 := by field_simp; ring
    _ ≤ (10^6)^2*C^6*(n^3/L^9)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
        (pow_le_pow_right₀ hC (by decide)) (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

end PriceEntropy.MiddleGeometry
