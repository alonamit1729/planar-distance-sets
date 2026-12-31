module
public import Application.OrientLogMoment
public import Application.RectangleSums
public import Application.WholeCauchy
import Application.RectangleCover
import Application.RectangleError
import Application.RectangleScale
import Application.IncidenceScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The whole square in the rectangle argument of §28 -/
@[expose] public noncomputable section
open Real Finset Filter
namespace PriceEntropy

variable {Y : Type*} [Fintype Y]

/-- Ordered comparison product for the same weight on both segments. -/
def pairWeight (x : Y → ℂ) (w : Y × Y → ℝ) (p : ↥(wholePairs x)) : ℝ :=
  w p.val.1 * w p.val.2

/-- Number of matches for the label of this comparison. -/
def pairCount (x : Y → ℂ) (b : Bool) (p : ↥(wholePairs x)) : ℝ :=
  orientCount x b (orientMotion x b p)

/-- The remaining local weight, exceptional moment and small-comparison
hypotheses. No assumption on the total number of comparisons is included. -/
structure WholeSieve (x : Y → ℂ) (C T μ : ℝ) (w : Y × Y → ℝ)
    (z e u : Bool → ℂ × ℂ → ℝ) : Prop where
  lower : log (log (2*(Fintype.card Y:ℝ))) - 1300*log T ≤ μ
  upper : μ ≤ log (log (2*(Fintype.card Y:ℝ))) + C
  pos : ∀ s, 0 ≤ w s
  mass : (Fintype.card Y:ℝ)^2 * exp (-μ/2) ≤ C * ∑ s ∈ orderedSegments Y, w s
  cutoff : ∀ s, w s ≤ exp (-(99/200)*log 2*μ)
  product : ∀ p, pairWeight x w p ≤
    z false (orientMotion x false p) * z true (orientMotion x true p)
  localBound : ∀ b : Bool, FiberSieve (orientMotion x b) (orientLoss x b)
    (z b) (e b) (u b) (fun p => z (!b) (orientMotion x (!b) p)) C
    ((Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ))) (exp (-3*μ/4)) (exp (-(T^4)))
  small : let n : ℝ := Fintype.card Y
          ((univ.filter fun p => pairCount x false p < n^(1/10:ℝ) ∧
             pairCount x true p < n^(1/10:ℝ) ∧ 0 < pairWeight x w p).card:ℝ) ≤
            C * n^3 * log (2*n)^(17/100:ℝ)

/-- Existence of data for the local estimates at a fixed uniform constant. -/
def HasWholeSieve (x : Y → ℂ) (C T : ℝ) : Prop :=
  ∃ μ w z e u, WholeSieve x C T μ w z e u

variable {x : Y → ℂ} {C D T μ δ : ℝ} {w : Y × Y → ℝ} {z e u : Bool → ℂ × ℂ → ℝ}

/-- Whole-square product bound when at least one specified orientation is rich.
The first application of the sieve always uses the opposite orientation. -/
theorem WholeSieve.rich (s : WholeSieve x C T μ w z e u) (hc : 1 ≤ C)
    (hn : 2 ≤ Fintype.card Y) (hd : 0 < δ)
    (hε : exp (-(T^4)) ≤ δ^5) (hε' : exp (-(T^4)) ≤ δ)
    (hcard : ((wholePairs x).card:ℝ) ≤
      (Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ)) * δ^5)
    (hm : ∀ b : Bool, ∑ p : ↥(wholePairs x), orientLoss x b (orientMotion x b p) ^ (5/4:ℝ)
      ≤ D * ((Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ)))) (b : Bool) :
    ∑ p with (Fintype.card Y:ℝ)^(1/10:ℝ) ≤ pairCount x b p, pairWeight x w p ≤
      largeCoeff C D * ((Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ))) *
        exp (-3*μ/4)^2 * δ := by
  have hC := zero_le_one.trans hc
  have hL := one_le_log_twice (n := (Fintype.card Y:ℝ)) (by exact_mod_cast hn)
  have hN : 0 ≤ (Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ)) :=
    mul_nonneg (by positivity) (zero_le_one.trans hL)
  have h := (s.localBound (!b)).single hC (exp_pos _).le hN hd hε
    (by simpa using hcard) (orientLoss_nonneg x (!b)) (hm (!b))
  simp only [Bool.not_not] at h
  refine (s.localBound b).large hC (exp_pos _).le hN hε' h
    (fun a => (orientCount x b a:ℝ)) _ (fun a => orientLoss_le x b a hn) _ ?_
  intro i
  cases b
  · exact s.product i
  · exact (s.product i).trans_eq (mul_comm _ _)


/-- Add the two rich cases and use the unweighted sparse count only where
both multiplicities are small and the comparison has positive weight. -/
theorem WholeSieve.collision (s : WholeSieve x C T μ w z e u) (hc : 1 ≤ C)
    (hD : 1 ≤ D)
    (hl : ∀ b, ∑ p with (Fintype.card Y:ℝ)^(1/10:ℝ) ≤ pairCount x b p, pairWeight x w p ≤
      largeCoeff C D * ((Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ))) *
        exp (-3*μ/4)^2 * δ)
    (hsm : let L := log (2*(Fintype.card Y:ℝ))
           L^(17/100:ℝ) * exp (-(99/100)*log 2*μ) ≤
            L * exp (-(3*μ/2)) * L^(-(15/1000):ℝ)) (hd : 0 < δ) (hL : 1 ≤ log (2*(Fintype.card Y:ℝ))) :
    ∑ p, pairWeight x w p ≤ (2*largeCoeff C D + C) *
      ((Fintype.card Y:ℝ)^3 * log (2*(Fintype.card Y:ℝ))) *
      exp (-3*μ/4)^2 * (δ + log (2*(Fintype.card Y:ℝ))^(-(15/1000):ℝ)) := by
  let n : ℝ := Fintype.card Y
  let L := log (2*n)
  have hC := zero_le_one.trans hc
  have hDn := zero_le_one.trans hD
  have hb : ∀ p, pairWeight x w p ≤ exp (-(99/100)*log 2*μ) := by
    intro p
    apply (mul_le_mul (s.cutoff p.val.1) (s.cutoff p.val.2) (s.pos _) (exp_pos _).le).trans_eq
    rw [← exp_add]; congr 1; ring
  have h := two_cover_sum (pairWeight x w) (pairCount x)
    (fun _ => mul_nonneg (s.pos _) (s.pos _)) hb (exp_pos _).le s.small hl
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have ht : 0 ≤ largeCoeff C D := by unfold largeCoeff; positivity
  have heq : exp (-(3*μ/2)) = exp (-3*μ/4)^2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have hs : C*n^3*L^(17/100:ℝ) * exp (-(99/100)*log 2*μ) ≤
      C*(n^3*L)*exp (-3*μ/4)^2 * L^(-(15/1000):ℝ) := by
    calc
      _ = C*n^3*(L^(17/100:ℝ)*exp (-(99/100)*log 2*μ)) := by ring
      _ ≤ C*n^3*(L*exp (-(3*μ/2))*L^(-(15/1000):ℝ)) :=
        mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = _ := by rw [heq]; ring
  apply h.trans
  apply (add_le_add_right hs _).trans
  change 2*(largeCoeff C D*(n^3*L)*exp (-3*μ/4)^2*δ) + _ ≤
    (2*largeCoeff C D + C) * (n^3*L) * exp (-3*μ/4)^2 * (δ + L^(-(15/1000):ℝ))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  linarith only [show 0 ≤ (C*δ + 2*largeCoeff C D*L^(-(15/1000):ℝ)) *
    (n^3*L)*exp (-3*μ/4)^2 by positivity]


/-- A strict whole-square lower bound from local sieve data. The threshold
depends only on C. The label maps and the rich-motion estimates are internal. -/
theorem whole_square_of_sieve (hc : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] (x : Y → ℂ),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    2 ≤ n → T^(100000000:ℕ) ≤ L^(1/1000:ℝ) → Function.Injective x →
    ((segmentLengths x).card:ℝ) ≤ n / √L → HasWholeSieve x C T →
    n^3*L*(T^(100000000:ℕ))^(-(3/5):ℝ) < ((wholePairs x).card:ℝ) := by
  obtain ⟨D,hD,moment⟩ := orient_log_moment
  have hc0 := zero_le_one.trans hc
  have hD0 := zero_le_one.trans hD
  have hh : 0 ≤ largeCoeff C D := by unfold largeCoeff; positivity
  let H := 2 * largeCoeff C D + C
  have hH : 0 ≤ H := by unfold H; positivity
  have hC : C ≤ C^2 * H := by
    calc
      C ≤ H := le_add_of_nonneg_left (by positivity)
      _ ≤ C^2 * H := le_mul_of_one_le_left hH (one_le_pow₀ hc)
  filter_upwards [eventually_ge_atTop (5:ℝ), eventually_rectangle_scale (hc.trans hC),
    eventually_small_multiplicity_loss hc] with T hT scale sm
  intro Y inst x n L hn hS hx hdist hs
  obtain ⟨μ,w,z,e,u,s⟩ := hs
  have hn0 := zero_lt_two.trans_le hn
  have hn' : 2 ≤ Fintype.card Y := by unfold n at hn; exact_mod_cast hn
  have hL : 1 ≤ L := one_le_log_twice hn
  have hL0 := zero_lt_one.trans_le hL
  let N := n^3 * L
  have hN : 0 < N := by unfold N; positivity
  let η := ((wholePairs x).card:ℝ) / N
  have hη : 0 ≤ η := by unfold η; positivity
  let δ := η^(1/5:ℝ) + exp (-(T^3))
  obtain ⟨hδ,hcard,hε,hε'⟩ := rectangle_error hN hη hT
  have hcount : ((wholePairs x).card:ℝ) ≤ N * δ^5 := by
    change η * N ≤ N * δ^5 at hcard
    rwa [show η * N = ((wholePairs x).card:ℝ) from div_mul_cancel₀ _ hN.ne'] at hcard
  have rich := s.rich hc hn' hδ hε hε' hcount (moment x hx hn')
  have upper := s.collision hc hD rich (sm L μ hL hS s.lower s.upper) hδ hL
  have hU : 0 ≤ ∑ a ∈ orderedSegments Y, w a := sum_nonneg fun _ _ => s.pos _
  have hV : 0 ≤ ∑ p, pairWeight x w p :=
    sum_nonneg fun _ _ => mul_nonneg (s.pos _) (s.pos _)
  have hX : 0 ≤ δ + L^(-(15/1000):ℝ) :=
    add_nonneg hδ.le (Real.rpow_nonneg hL0.le _)
  have low := rectangle_mass_normalize hn0 hL hc hH hX hU hV
    (Nat.cast_nonneg (segmentLengths x).card) s.mass (whole_cauchy x w) hdist upper
  have h := scale L μ η hL hS s.lower (s.upper.trans (add_le_add_right hC _)) hη low
  rw [mul_comm (n^3*L)]
  exact (lt_div_iff₀ hN).mp h

/-- Version for each fixed distance coefficient G ≥ 1, including 10. -/
theorem whole_square_of_sieve_fixed {G : ℝ} (hG : 1 ≤ G) (hc : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] (x : Y → ℂ),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    2 ≤ n → T^(100000000:ℕ) ≤ L^(1/1000:ℝ) → Function.Injective x →
    ((segmentLengths x).card:ℝ) ≤ G * n / √L → HasWholeSieve x C T →
    n^3*L*(T^(100000000:ℕ))^(-(3/5):ℝ) < ((wholePairs x).card:ℝ) := by
  obtain ⟨D,hD,moment⟩ := orient_log_moment
  have hc0 := zero_le_one.trans hc
  have hD0 := zero_le_one.trans hD
  have hh : 0 ≤ largeCoeff C D := by unfold largeCoeff; positivity
  let H := 2 * largeCoeff C D + C
  have hH : 0 ≤ H := by unfold H; positivity
  have hC : C ≤ C^2 * H := by
    calc
      C ≤ H := le_add_of_nonneg_left (by positivity)
      _ ≤ C^2 * H := le_mul_of_one_le_left hH (one_le_pow₀ hc)
  have hg := zero_le_one.trans hG
  have hCG : C ≤ C^2 * (G * H) :=
    hC.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hH hG) (sq_nonneg _))
  filter_upwards [eventually_ge_atTop (5:ℝ), eventually_rectangle_scale (hc.trans hCG),
    eventually_small_multiplicity_loss hc] with T hT scale sm
  intro Y inst x n L hn hS hx hdist hs
  obtain ⟨μ,w,z,e,u,s⟩ := hs
  have hn0 := zero_lt_two.trans_le hn
  have hn' : 2 ≤ Fintype.card Y := by unfold n at hn; exact_mod_cast hn
  have hL : 1 ≤ L := one_le_log_twice hn
  have hL0 := zero_lt_one.trans_le hL
  let N := n^3 * L
  have hN : 0 < N := by unfold N; positivity
  let η := ((wholePairs x).card:ℝ) / N
  have hη : 0 ≤ η := by unfold η; positivity
  let δ := η^(1/5:ℝ) + exp (-(T^3))
  obtain ⟨hδ,hcard,hε,hε'⟩ := rectangle_error hN hη hT
  have hcount : ((wholePairs x).card:ℝ) ≤ N * δ^5 := by
    change η * N ≤ N * δ^5 at hcard
    rwa [show η * N = ((wholePairs x).card:ℝ) from div_mul_cancel₀ _ hN.ne'] at hcard
  have rich := s.rich hc hn' hδ hε hε' hcount (moment x hx hn')
  have upper := s.collision hc hD rich (sm L μ hL hS s.lower s.upper) hδ hL
  have hU : 0 ≤ ∑ a ∈ orderedSegments Y, w a := sum_nonneg fun _ _ => s.pos _
  have hV : 0 ≤ ∑ p, pairWeight x w p :=
    sum_nonneg fun _ _ => mul_nonneg (s.pos _) (s.pos _)
  have hX : 0 ≤ δ + L^(-(15/1000):ℝ) :=
    add_nonneg hδ.le (Real.rpow_nonneg hL0.le _)
  let V := ∑ p, pairWeight x w p
  have hcs : (∑ a ∈ orderedSegments Y, w a)^2 ≤ n / √L * (G * V) := by
    apply (whole_cauchy x w).trans
    change ((segmentLengths x).card:ℝ) * V ≤ _
    exact (mul_le_mul_of_nonneg_right hdist hV).trans_eq (by ring)
  have hu : G * V ≤ G * H * (n^3*L) * exp (-3*μ/4)^2 *
      (δ + L^(-(15/1000):ℝ)) := by
    rw [mul_assoc G H, mul_assoc G, mul_assoc G]
    exact mul_le_mul_of_nonneg_left upper hg
  have low := rectangle_mass_normalize hn0 hL hc (mul_nonneg hg hH) hX hU
    (mul_nonneg hg hV) (by positivity : 0 ≤ n / √L) s.mass hcs le_rfl hu
  have h := scale L μ η hL hS s.lower (s.upper.trans (add_le_add_right hCG _)) hη low
  rw [mul_comm (n^3*L)]
  exact (lt_div_iff₀ hN).mp h

end PriceEntropy
