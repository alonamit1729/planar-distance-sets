module

public import Reusable.Combinatorics.MatchMass
import Reusable.Combinatorics.BoundedLabels
import Reusable.Combinatorics.PairPresentations
import Mathlib.Algebra.BigOperators.Field

/-!
# Unbalanced matches with a heavy endpoint

A bound on the number of labels is unnecessary when at least one weight
exceeds a threshold. Each such singleton costs a fraction of the sum of
the two endpoint weights. Repeated cells are controlled by the quadratic
cost with the same sum of weights in Cauchy–Schwarz.
-/

public section

open Finset Real
namespace MatchMass

/-- One weight is at least `v` and the two weights differ by a factor
strictly larger than `T`. -/
@[expose] def HeavyMismatch (T v x y : ℝ) : Prop :=
  v ≤ max x y ∧ (T * y < x ∨ T * x < y)

noncomputable instance (T v x y : ℝ) : Decidable (HeavyMismatch T v x y) := by
  unfold HeavyMismatch
  infer_instance

variable {T v x y z b t : ℝ}

private theorem heavy_split (hT : 1 ≤ T) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (hw : T * v ≤ max x y) (he : T^2 * y < x) :
    HeavyMismatch T v x z ∨ HeavyMismatch T v y z := by
  have hp := zero_lt_one.trans_le hT
  rw [max_eq_left ((le_mul_of_one_le_left hy (one_le_pow₀ hT)).trans he.le)] at hw
  rcases lt_or_ge (T*z) x with h|h
  · exact Or.inl ⟨le_max_iff.mpr (Or.inl ((le_mul_of_one_le_left hv hT).trans hw)), Or.inl h⟩
  · rw [sq,mul_assoc] at he
    exact Or.inr ⟨le_max_iff.mpr (Or.inr ((mul_le_mul_iff_right₀ hp).mp (hw.trans h))),
      Or.inr (lt_of_mul_lt_mul_left (he.trans_le h) hp.le)⟩

/-- A mismatch at threshold `T²` forces one at threshold `T` to any common
intermediate weight. It suffices to lower the heaviness cutoff by `T`. -/
theorem HeavyMismatch.split (h : HeavyMismatch (T^2) (T*v) x y)
    (hT : 1 ≤ T) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (z : ℝ) :
    HeavyMismatch T v x z ∨ HeavyMismatch T v y z := by
  rcases h with ⟨hw,h|h⟩
  · exact heavy_split hT hv hy hw h
  · rw [max_comm] at hw
    exact (heavy_split hT hv hx hw h).symm

private theorem sqrt_mismatch (hx : 0 < x) (hy : 0 < y)
    (h : t^4 * y < x ∨ t^4 * x < y) : t^2 * √(x*y) ≤ x+y := by
  have he {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : t^4 * b < a) :
      t^2 * √(a*b) ≤ a := by
    rw [← sq_le_sq₀ (by positivity) ha.le, mul_pow, sq_sqrt (mul_pos ha hb).le]
    exact (show (t^2)^2 * (a*b) = a*(t^4*b) by ring).trans_le
      ((mul_le_mul_of_nonneg_left h.le ha.le).trans_eq (sq _).symm)
  rcases h with h|h
  · exact (he hx hy h).trans (le_add_of_nonneg_right hy.le)
  · rw [mul_comm x y]
    exact (he hy hx h).trans (le_add_of_nonneg_left hx.le)

private theorem cell_bound {m : ℕ} (ht : 0 < t) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (h : HeavyMismatch (t^4) v x y) :
    (m : ℝ) ≤ (x+y)/v + √(x+y) * √(if 2 ≤ m then (m : ℝ)^2 / √(x*y) else 0) / t := by
  split
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ ht, ← sqrt_mul (by positivity)]
    apply le_sqrt_of_sq_le
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_pow, mul_assoc, mul_comm (x+y)]
    exact mul_le_mul_of_nonneg_left (sqrt_mismatch hx hy h.2) (sq_nonneg _)
  · rename_i hm
    have h₁ : (m : ℝ) ≤ 1 := by
      rw [← Nat.cast_one (R := ℝ)]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ (lt_of_not_ge hm))
    refine h₁.trans (le_add_of_le_of_nonneg ((one_le_div hv).mpr ?_) (by positivity))
    exact h.1.trans (max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx.le))

variable {α I J : Type*} [DecidableEq I] [DecidableEq J] {D : Finset α}
  {c : α → I × J} {μ : I → ℝ} {ν : J → ℝ} {X : Finset I} {Z : Finset J}

/-- Heavy mismatches in a finite correspondence, without a restriction
on the number of occupied cells or a minimum mass on the other endpoint. -/
theorem card_heavy_mismatch_le (ht : 0 < t) (hv : 0 < v) (hb : 0 ≤ b)
    (hsub : D.image c ⊆ X ×ˢ Z)
    (hpos : ∀ p ∈ D.image c, 0 < μ p.1 ∧ 0 < ν p.2)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hμ₁ : ∑ i ∈ X, μ i ≤ 1) (hν₁ : ∑ j ∈ Z, ν j ≤ 1)
    (hI : ∀ i, (((D.image c).filter fun p => p.1 = i).card : ℝ) ≤ b)
    (hJ : ∀ j, (((D.image c).filter fun p => p.2 = j).card : ℝ) ≤ b) :
    ((D.filter fun a => HeavyMismatch (t^4) v (μ (c a).1) (ν (c a).2)).card : ℝ) ≤
      2*b/v + √(2*b) * √(energy D c μ ν) / t := by
  let A := D.filter fun a => HeavyMismatch (t^4) v (μ (c a).1) (ν (c a).2)
  let U := D.image c
  let w (p : I × J) := μ p.1 + ν p.2
  let e (p : I × J) := if 2 ≤ mult D c p then (mult D c p : ℝ)^2 / √(μ p.1 * ν p.2) else 0
  have hw (p) : 0 ≤ w p := add_nonneg (hμ _) (hν _)
  have he (p) : 0 ≤ e p := by unfold e; split <;> positivity
  have hx : Set.MapsTo Prod.fst (U : Set _) (X : Set I) :=
    fun _ hp => (mem_product.mp (hsub hp)).1
  have hz : Set.MapsTo Prod.snd (U : Set _) (Z : Set J) :=
    fun _ hp => (mem_product.mp (hsub hp)).2
  have hsum : ∑ p ∈ U, w p ≤ 2*b := by
    unfold w
    rw [sum_add_distrib,two_mul]
    refine add_le_add ?_ ?_
    · exact (sum_comp_le_mul_sum_of_card_filter_le hx (fun i _ => hI i) μ
        (fun i _ => hμ i)).trans ((mul_le_mul_of_nonneg_left hμ₁ hb).trans_eq (mul_one b))
    · exact (sum_comp_le_mul_sum_of_card_filter_le hz (fun j _ => hJ j) ν
        (fun j _ => hν j)).trans ((mul_le_mul_of_nonneg_left hν₁ hb).trans_eq (mul_one b))
  have hm : Set.MapsTo c (A : Set α) (U : Set _) :=
    fun _ ha => mem_image_of_mem _ (mem_filter.mp ha).1
  calc
    (A.card : ℝ) ≤ ∑ p ∈ U, (w p/v + √(w p) * √(e p) / t) := by
      rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
      refine sum_le_sum fun p hp => ?_
      rcases (A.filter fun a => c a = p).eq_empty_or_nonempty with he'|⟨a,ha⟩
      · rw [he',card_empty,Nat.cast_zero]
        have := hw p
        positivity
      obtain ⟨ha',rfl⟩ := mem_filter.mp ha
      refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
        (show A ⊆ D from filter_subset _ _)))) ?_
      exact cell_bound ht hv (hpos _ hp).1 (hpos _ hp).2 (mem_filter.mp ha').2
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_div, ← sum_div]
      refine add_le_add (div_le_div_of_nonneg_right hsum hv.le) (div_le_div_of_nonneg_right ?_ ht.le)
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt U (fun p => √(w p)) (fun p => √(e p))
      simp only [sq_sqrt (hw _), sq_sqrt (he _)] at hcs
      rw [energy,sum_filter]
      exact hcs.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hsum) (sqrt_nonneg _))

section Presentations

variable {β γ τ : Type*} [DecidableEq α] [DecidableEq β] [Fintype γ] [DecidableEq γ]

local notation "Pairs" => ((α × β) × (α × β))

/-- Two presentations with the same intermediate weights reduce heavy
source mismatches to three aggregate moments of the correspondences.
Neither an ambiguity hypothesis nor a source label count is needed. -/
theorem card_heavy_pairs_le (Q : Finset Pairs) (a a' : Pairs → γ)
    (D : γ → Finset (α × β)) (f : α → I) (g : τ → β → J) (sys : γ → τ)
    (X : Finset I) (Z : τ → Finset J) (μ : I → ℝ) (ν : τ → J → ℝ)
    (k : γ → ℝ) {H₁ H₂ H₃ : ℝ}
    (ht : 1 ≤ t) (hv : 0 < v) (hb : 0 ≤ b)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ s j, 0 ≤ ν s j)
    (hμ₁ : ∑ i ∈ X, μ i ≤ 1) (hν₁ : ∀ s, ∑ j ∈ Z s, ν s j ≤ 1)
    (hD : ∀ q ∈ Q, q.1 ∈ D (a q) ∧ q.2 ∈ D (a q))
    (hD' : ∀ q ∈ Q, (q.1.1,q.2.2) ∈ D (a' q) ∧ (q.2.1,q.1.2) ∈ D (a' q))
    (hsys : ∀ q ∈ Q, sys (a' q) = sys (a q))
    (hk : ∀ j, ((D j).card : ℝ) ≤ k j)
    (h₁ : ∑ j, k j ≤ H₁) (h₂ : ∑ j, k j ^ 2 ≤ H₂) :
    let c := fun j (p : α × β) => (f p.1, g (sys j) p.2)
    let U := fun j => (D j).image (c j)
    (∀ j, U j ⊆ X ×ˢ Z (sys j)) →
    (∀ j, ∀ p ∈ U j, 0 < μ p.1 ∧ 0 < ν (sys j) p.2) →
    (∀ j i, (((U j).filter fun p => p.1 = i).card : ℝ) ≤ b) →
    (∀ j i, (((U j).filter fun p => p.2 = i).card : ℝ) ≤ b) →
    (∑ j, energy (D j) (c j) μ (ν (sys j))) ≤ H₃ →
    ((Q.filter fun q => HeavyMismatch ((t^4)^2) (t^4*v)
      (μ (f q.1.1)) (μ (f q.2.1))).card : ℝ) ≤
      4 * (2*b/v * H₁ + √(2*b)/t * (√H₂ * √H₃)) := by
  intro c U hsub hpos hI hJ h₃
  let r j (p : α × β) := ¬ HeavyMismatch (t^4) v (μ (f p.1)) (ν (sys j) (g (sys j) p.2))
  let E j := energy (D j) (c j) μ (ν (sys j))
  have hE (j) : 0 ≤ E j := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sqrt_nonneg _)
  have ht' := zero_lt_one.trans_le ht
  have hr (j) : (((D j).filter fun z => ¬ r j z).card : ℝ) ≤ 2*b/v + √(2*b)/t * √(E j) := by
    have he : ((D j).filter fun z => ¬ r j z) =
        ((D j).filter fun z => HeavyMismatch (t^4) v (μ (c j z).1) (ν (sys j) (c j z).2)) := by
      ext p
      simp only [mem_filter, r, c, not_not]
    rw [he, ← mul_div_right_comm √(2*b) √(E j) t]
    exact card_heavy_mismatch_le (D := D j) (c := c j) (ν := ν (sys j))
      ht' hv hb (hsub j) (hpos j) hμ (hν _) hμ₁ (hν₁ _) (hI j) (hJ j)
  let rev (q : Pairs) : Pairs := ((q.1.1,q.2.2),(q.2.1,q.1.2))
  have hinj : Function.Injective rev := Function.LeftInverse.injective (g := rev) (fun _ => rfl)
  refine le_trans (card_le_of_two_pair_presentations _ a a' id rev D r k E
    (w := 0) (by positivity) (by positivity) le_rfl Function.injective_id hinj
    (fun q h => hD q (mem_filter.mp h).1) (fun q h => hD' q (mem_filter.mp h).1)
    hk hE hr h₁ h₂ h₃ ?_) (by rw [zero_mul,add_zero])
  intro j B hB hreg
  have he : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hQ,hbad⟩ := mem_filter.mp (hB hq)
    obtain ⟨ha,hx,_,_,hy⟩ := hreg q hq
    have hs := (hsys q hQ).trans (congrArg sys ha)
    have hy' : ¬ HeavyMismatch (t^4) v (μ (f q.2.1))
        (ν (sys (a' q)) (g (sys (a' q)) q.1.2)) := hy
    rw [hs] at hy'
    exact (hbad.split (one_le_pow₀ ht) hv.le (hμ _) (hμ _) (ν (sys j) (g (sys j) q.1.2))).elim hx hy'
  simp [he]

end Presentations

end MatchMass
