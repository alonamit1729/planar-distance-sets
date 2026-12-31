module

public import Application.CoarseGeometry
public import Reusable.Analysis.ComplexGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partitions for a prescribed slope in §6.3

After dividing the target coordinate by the center of the slope disk,
record the difference of the two fine labels. The labels, including
the part labels, are fixed before considering individual motions.
-/

@[expose] public section

open Real Finset Filter
open Complex (planeCoords)
open scoped Pointwise
namespace PriceEntropy

variable {α γ : Type*}
local notation "Label" => Fin 2 → ℤ

/-- Finite partition data for the within-parent incidence estimate (2.9)
with degree bound 100. The source and target point sets are both `A`.
The bounds are only required at the prescribed motions in `U`. -/
structure SlopePartition (A : Finset α) (M : γ → Finset (α × α)) (U : Finset γ)
    (R r : ℝ) where
  source : α → Label
  target : α → Label
  part : α × α → Label
  count : ((A.image source).card : ℝ) ≤ R
  small : ∀ i j k,
    let B := A.filter fun x => source x = i
    let D := A.filter fun y => target y = j
    (((B ×ˢ D).filter fun p => part p = k).card : ℝ) ≤ r * B.card * D.card
  forward : ∀ g ∈ U, ∀ i, let F := (M g).filter fun p => source p.1 = i
    ((F.image fun p => target p.2).card : ℝ) ≤ 100
  backward : ∀ g ∈ U, ∀ j, let F := (M g).filter fun p => target p.2 = j
    ((F.image fun p => source p.1).card : ℝ) ≤ 100
  occupied : ∀ g ∈ U, ∀ i j,
    ((((M g).filter fun p => source p.1 = i ∧ target p.2 = j).image part).card : ℝ) ≤ 100

/-- A uniform bound on the relative child populations supplies one
partition for every motion in a given disk. The affine action is
required only on the specified matches. -/
theorem exists_slope_partition (A : Finset α) (M : γ → Finset (α × α)) (U : Finset γ)
    (Z : α → ℂ) (a : Fin 2 → ℝ) (u : ℂ) {R r h s : ℝ}
    (hr : 0 ≤ r) (hh : 0 < h) (hs : h ≤ s / 2)
    (hw : ∀ g ∈ U, ∃ v t : ℂ, ‖v/u-1‖ * s ≤ h ∧
      ∀ p ∈ M g, Z p.2 = v * Z p.1 + t)
    (hR : ((A.image fun x => Real.gridIndex a s (planeCoords (Z x))).card : ℝ) ≤ R)
    (hchild : ∀ x ∈ A,
      ((A.filter fun y => Real.gridIndex a h (planeCoords (Z y)) =
        Real.gridIndex a h (planeCoords (Z x))).card : ℝ) ≤
        r * (A.filter fun y => Real.gridIndex a s (planeCoords (Z y)) =
          Real.gridIndex a s (planeCoords (Z x))).card) :
    Nonempty (SlopePartition A M U R r) := by
  let f := fun x => Real.gridIndex a s (planeCoords (Z x))
  let g := fun x => Real.gridIndex 0 s (planeCoords (Z x / u))
  let F := fun x => Real.gridIndex a h (planeCoords (Z x))
  let G := fun x => Real.gridIndex 0 h (planeCoords (Z x / u))
  let c := fun p : α × α => G p.2 - F p.1
  have hgrid (m) (hm : m ∈ U) :
      (∀ i, ((((M m).filter fun p => f p.1 = i).image fun p => g p.2).card : ℝ) ≤ 100 ∧
        ((((M m).filter fun p => f p.1 = i).image c).card : ℝ) ≤ 100) ∧
      ∀ j, ((((M m).filter fun p => g p.2 = j).image fun p => f p.1).card : ℝ) ≤ 100 := by
    obtain ⟨v,t,hv,ht⟩ := hw m hm
    refine card_gridIndex_of_affine (M m) (fun p => Z p.1) (fun p => Z p.2 / u)
      a 0 (t := t / u) hh hs hv ?_
    intro p hp
    rw [ht p hp,add_div,mul_div_right_comm]
  refine ⟨f,g,c,hR,?_,fun m hm i => ((hgrid m hm).1 i).1,
    fun m hm => (hgrid m hm).2,?_⟩
  · intro i j k B D
    refine card_filter_sub_label_le B D F G hr ?_ k
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans ?_
    change ((A.filter fun y => F y = F x).card : ℝ) ≤ r * (A.filter fun y => f y = i).card
    rw [← he]
    exact hchild x hx'
  · intro m hm i j
    refine le_trans (Nat.cast_le.mpr (card_le_card (image_mono _ ?_))) ((hgrid m hm).1 i).2
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩

private theorem slope_depth {L H : ℝ}
    (hl : 1 ≤ log L) (hL : 1 ≤ L) (ht : 1025 ≤ L ^ (9 / 1000 : ℝ))
    (hH : (log L)^3 ≤ H) (hu : H ≤ L^(1/100:ℝ)) :
    let m := ⌈1024*H⌉₊
    1 ≤ m ∧ (log L)^3 ≤ (m:ℝ) ∧ (m:ℝ) ≤ L^(19/1000:ℝ) ∧
    exp (-(m:ℝ)/4) ≤ exp (-256*H) ∧ exp (-1025*H) * 2^m ≤ 1 := by
  intro m
  have h₁ := (one_le_pow₀ hl).trans hH
  have h₂ : 1024*H ≤ (m:ℝ) := Nat.le_ceil _
  have h₃ : (m:ℝ) ≤ 1025 * H := by
    have h₄ : (m:ℝ) < 1024*H + 1 := Nat.ceil_lt_add_one (by linarith only [h₁])
    linarith only [h₁,h₄]
  refine ⟨?_,by linarith only [hH,h₁,h₂],?_,exp_le_exp.mpr (by linarith only [h₂]),?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [h₁,h₂])
  · refine h₃.trans ((mul_le_mul ht hu (by linarith only [h₁]) (by linarith only [ht])).trans_eq ?_)
    rw [← rpow_add (zero_lt_one.trans_le hL)]
    congr 1
    norm_num
  · rw [← log_le_log_iff (by positivity) one_pos,log_one,
      log_mul (by positivity) (by positivity),log_exp,log_pow]
    have hl₂ : log 2 ≤ 1 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₃,mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg m)]

private theorem slope_widths {δ H : ℝ} {m D : ℕ} (hδ : 0 < δ)
    (hm : 1 ≤ m) (hd : m ≤ D) (he : exp (-1025*H) * 2^m ≤ 1) :
    δ * (2:ℝ)^(D-m) ≤ δ * 2^D / 2 ∧
    exp (-1025*H) * (δ * 2^D) ≤ δ * 2^(D-m) := by
  have heq : δ * (2:ℝ)^D = δ * 2^(D-m) * 2^m := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hd]
  rw [heq]
  constructor
  · apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  · rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) he

/-- From the retuned (6.3) at exponent 0.08, obtain a common set for
all prescribed slopes and precisions. Every such choice admits a
partition satisfying all geometric requirements of (2.9). -/
theorem eventually_slope_partition (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {α γ : Type*} [DecidableEq α]
      (E : Finset α) (Z : α → ℂ) (a : Fin 2 → ℝ) (δ n : ℝ),
      let z := fun x => Real.gridIndex a δ (planeCoords (Z x))
      let X := E.image z
      E.Nonempty → 0 < δ → 0 ≤ n →
      |log X.card - L ^ (2/25 : ℝ)| ≤ C * log L →
      ((X-X).card : ℝ) ≤ L ^ C * X.card →
      (∀ u ∈ X, ((E.filter fun x => z x = u).card : ℝ) * X.card ≤ n * L^C) →
      ∃ A ⊆ E, ((E \ A).card : ℝ) ≤ n * exp (-(log L)^2) ∧
      ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
      ∀ u : ℂ, u ≠ 0 → ∀ (M : γ → Finset (α × α)) (U : Finset γ),
      (∀ g ∈ U, ∃ v t : ℂ, ‖v/u-1‖ ≤ exp (-1025*H) ∧
        ∀ p ∈ M g, Z p.2 = v * Z p.1 + t) →
      Nonempty (SlopePartition A M U (exp (L^(3/20:ℝ)/10)) (exp (-256*H))) := by
  filter_upwards [eventually_geometric_children C, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/1000)).eventually
      (eventually_ge_atTop (1025:ℝ))] with L h hL hl ht
  intro α γ _ E Z a δ n z X hE hδ hn hx hk hf
  obtain ⟨D,A,hA,he,hR,hstep⟩ := h E (fun x => planeCoords (Z x)) a δ n hE hn hx hk hf
  refine ⟨A,hA,he,?_⟩
  intro H hH hu u _ M U ha
  let m := ⌈1024*H⌉₊
  obtain ⟨hm,hlow,hhigh,hrate,hs⟩ := slope_depth hl hL ht hH hu
  obtain ⟨hd,hchild⟩ := hstep m hlow hhigh
  obtain ⟨hh,hv⟩ := slope_widths hδ hm hd hs
  refine exists_slope_partition A M U Z a u (exp_pos _).le (by positivity) hh ?_ ?_ ?_
  · intro g hg
    obtain ⟨v,t,hvt,hg'⟩ := ha g hg
    exact ⟨v,t,(mul_le_mul_of_nonneg_right hvt (by positivity)).trans hv,hg'⟩
  · exact (Nat.cast_le.mpr (card_le_card (image_mono _ hA))).trans hR
  · intro x hx'
    exact (hchild x hx').trans (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _))

end PriceEntropy
