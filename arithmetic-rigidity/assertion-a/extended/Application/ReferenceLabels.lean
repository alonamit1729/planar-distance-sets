module

public import Application.ReferenceMass
public import Application.TwoRichQuadricBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The actual motion population at the end of §8

Concentrations are pulled back along the inclusion of *realized*
motion labels. For each such label we keep all the matches on the
chosen point set. In particular the observations need not exhaust
these matches or have uniform fibers.
-/

public section
open Finset Real Filter InformationTheory
namespace PriceEntropy

variable {Y I : Type*} [Fintype Y] [DecidableEq Y] [Fintype I]
  {z : Y → ℂ} {P S : Finset Y} {D : Finset (Y × Y)}
  {s U : Finset ((Y × Y) × (Y × Y))} {J : Finset (ℂ × ℂ)}
  {G : Finset ↥J} {L : ℝ} {V : I → Y → ℂ} {u : I → ↥J → ℂ}

omit [Fintype Y] [DecidableEq Y] in
/-- Recover the middle label of every realized motion, preserving its
actual pair of complex motion parameters and retained-family membership. -/
theorem exists_realized_labels
    (hcov : ∀ q ∈ s, ∃ j ∈ G, j.val = directMotion z q) :
    ∃ ψ : ↥(motionLabels z s) → ↥J, ∀ j, ψ j ∈ G ∧ (ψ j).val = j.val := by
  have h (j : ↥(motionLabels z s)) : ∃ g ∈ G, g.val = j.val := by
    obtain ⟨q,hq,he⟩ := mem_image.mp j.property
    rw [← he]
    exact hcov q hq
  exact Classical.axiomOfChoice (fun j => show ∃ g, g ∈ G ∧ g.val = j.val from h j)

/-- Transport (6.2) and the modulus bounds to arbitrary subevents of
the retained motion family, on all further subsets of the point set. -/
theorem CommonCoordinates.realized_slopes
    (a : CommonCoordinates z L J V u P) (hS : S ⊆ P)
    (hw : 2071 ≤ log L) (hlog : ∀ j ∈ G, ∀ i, u i j ≠ 0 ∧ |log ‖u i j‖| ≤ 2071*(log L)^3)
    (ψ : ↥(motionLabels z s) → ↥J) (hψ : ∀ j, ψ j ∈ G ∧ (ψ j).val = j.val) :
    let m := fun i j => u i (ψ j)
    (∀ i j, exp (-(log L ^ 4)) ≤ ‖m i j‖ ∧ ‖m i j‖ ≤ exp (log L ^ 4)) ∧
    (∀ i H, (log L)^3 ≤ H → H ≤ L^(1/100 : ℝ) → ∀ c : ℂ, c ≠ 0 →
      (∑ j with ‖m i j/c - 1‖ ≤ exp (-(1035 * H)), ((allMatches z j ∩ (S ×ˢ S)).card:ℝ)^2)
        ≤ (Fintype.card Y:ℝ)^3 * exp (-(100 * H))) := by
  classical
  intro m
  constructor
  · intro i j
    obtain ⟨he,hb⟩ := hlog _ (hψ j).1 i
    have h : 2071*(log L)^3 ≤ log L ^ 4 := by
      rw [pow_succ' (log L) 3]
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg (by linarith only [hw]) _)
    have hm : 0 < ‖m i j‖ := norm_pos_iff.mpr he
    rw [← le_log_iff_exp_le hm,← log_le_iff_le_exp hm]
    exact abs_le.mp (hb.trans h)
  intro i H hH hH' c hc
  let M := fun j : ↥J => ((directMatches z j.val.1 j.val.2 ∩ (S ×ˢ S)).card:ℝ)^2
  have hi : Function.Injective ψ := by
    intro j l he
    apply Subtype.ext
    rw [← (hψ j).2,← (hψ l).2,he]
  let A := univ.filter fun j => ‖m i j/c - 1‖ ≤ exp (-(1035 * H))
  have hsum : (∑ j ∈ A, ((allMatches z j ∩ (S ×ˢ S)).card:ℝ)^2) =
      ∑ j ∈ A.image ψ, M j := by
    rw [sum_image hi.injOn]
    apply sum_congr rfl
    intro j _
    unfold M allMatches
    rw [(hψ j).2]
  rw [hsum,← neg_mul]
  refine le_trans ?_ (a.slopes i S hS H hH hH' c hc)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  rintro j hj
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _,by rw [neg_mul]; exact (mem_filter.mp hl).2⟩

/-- A single threshold in the ambient size supplies the unweighted
length energy for every subset in the terminal argument. -/
theorem eventually_terminal_segment_energy {C D₀ : ℝ} (hC : 1 ≤ C)
    (hSS : SpatialBound C) (hTwo : SpatialTwoRichBound D₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (x : Y → ℂ),
      let n := (Fintype.card Y:ℝ)
      L = log (2*n) → 2 ≤ n → Function.Injective x → ∀ A : Finset Y,
      ((sameFiberPairs A.offDiag A.offDiag (segmentLength x)).card:ℝ) ≤ L^2 * A.card^3 := by
  let B := max (D₀+1) 1 * (8*C)^2
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (3*B)] with L hl hb
  intro Y _ _ x n hL hn hx A
  have hn₀ := zero_lt_two.trans_le hn
  have hlog : log (n/2) ≤ L := by
    rw [hL]
    exact log_le_log (by positivity) (by linarith only [hn])
  refine ((hTwo.richMotionBound hx hC hSS).segment_energy hx hn hB A).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sq L]
  exact (mul_le_mul_of_nonneg_left (show 1+2*log (n/2) ≤ 3*L by
    linarith only [hl,hlog]) hB).trans (by
      rw [← mul_assoc,mul_comm B]
      exact mul_le_mul_of_nonneg_right hb (zero_le_one.trans hl))

end PriceEntropy
