module

public import Application.AdaptiveGrid
import Reusable.Order.BoxSubdivision
import Mathlib.Tactic.Linarith

/-!
# Full cubical grids within the occupied groups

In each group, cut every side of the coarse cube into `m²` pieces,
where `m = exp J`. The result includes the empty fine cells. The lower
corner and the orthonormal coordinates determine the fine label on the
entire half-open coarse cube, including the internal dividing faces.
Different direction labels may use the same coarse cube.
-/

public section

open MeasureTheory Real Finset
open scoped Function

namespace PriceEntropy
namespace NestedGrid

variable {X Λ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [Fintype Λ] [DecidableEq Λ] {Q J : ℝ} {m : ℕ}

local notation "D" => Module.finrank ℝ X

/-- A nested grid in prescribed orthonormal coordinates. All `m^(2D)`
fine cells per group are present. The two membership formulas identify
the exact sides of the fine cells and characterize when a point has a
unique fine label in the given group. -/
theorem exists_cubical (e : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (lower : Λ → Fin D → ℝ) (hd : (D : ℝ) ≤ 80 * Q ^ 2) (hm : exp J = m) :
    ∃ g : NestedGrid X (univ : Finset (Λ × (Fin D → Fin (m ^ 2)))) Prod.fst Q J,
      g.coords = (fun x => (e x).ofLp) ∧ g.lower = lower ∧
      (∀ j k x, x ∈ g.region (j,k) ↔ ∀ r,
        lower j r + (k r).val * exp (-J) ≤ e x r ∧
        e x r < lower j r + ((k r).val + 1 : ℝ) * exp (-J)) ∧
      (∀ j x, (∀ r, lower j r ≤ e x r ∧ e x r < lower j r + exp J) ↔
        ∃! k, x ∈ g.region (j,k)) := by
  let c := fun x => (e x).ofLp
  let a := fun j r (n : ℕ) => lower j r + n * exp (-J)
  let s := fun j (k : Fin D → Fin (m ^ 2)) =>
    Set.univ.pi fun r => Set.Ico (a j r (k r).val) (a j r ((k r).val + 1))
  have hp : MeasurePreserving c volume volume :=
    (PiLp.volume_preserving_ofLp _).comp e.measurePreserving
  have hstep (j r n) : a j r (n+1) = a j r n + exp (-J) := by
    simp only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have hlast (j r) : a j r (m ^ 2) = lower j r + exp J := by
    unfold a
    rw [Nat.cast_pow, ← hm, exp_neg, sq, mul_assoc, mul_inv_cancel₀ (exp_pos _).ne', mul_one]
  have hpart (j) : Pairwise (Disjoint on s j) ∧
      (⋃ k, s j k) = Set.univ.pi fun r => Set.Ico (lower j r) (lower j r + exp J) := by
    have hmono (r) : Monotone (a j r) := fun _ _ h =>
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (exp_pos _).le) _
    have h := Set.pi_Ico_subdivision hmono (fun _ => m ^ 2)
    refine ⟨h.1,h.2.trans ?_⟩
    simp only [hlast, show ∀ r, a j r 0 = lower j r by simp [a]]
  have hs (j k) : MeasurableSet (s j k) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcoarse (j x) : (∀ r, lower j r ≤ e x r ∧ e x r < lower j r + exp J) ↔
      ∃ k, c x ∈ s j k := by
    rw [← Set.mem_iUnion, (hpart j).2, Set.mem_univ_pi]
    rfl
  refine ⟨{
    region := fun i => c ⁻¹' s i.1 i.2
    coords := c
    lower := lower
    count := ?_
    meas := fun i _ => (hs _ _).preimage hp.measurable
    vol := ?_
    disjoint := ?_
    diameter := ?_
    preserve := hp
    contract := ?_
    box := ?_
  }, rfl, rfl, ?_, ?_⟩
  · intro j
    rw [← univ_product_univ, filter_product_left (fun i => i = j)]
    simp only [filter_eq', mem_univ, ite_true, card_product, card_singleton, one_mul,
      card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hm]
    exact pow_right_comm _ _ _
  · intro ⟨j,k⟩ _
    refine (hp.measureReal_preimage (hs j k).nullMeasurableSet).trans ?_
    have hle : (fun r => a j r (k r).val) ≤ fun r => a j r ((k r).val + 1) :=
      fun r => (le_add_of_nonneg_right (exp_pos _).le).trans_eq (hstep _ _ _).symm
    unfold s
    rw [Measure.real, volume_pi_Ico_toReal hle]
    simp only [hstep, add_sub_cancel_left, prod_const, card_univ, Fintype.card_fin, exp_neg, inv_pow]
  · intro j
    rintro ⟨i,k⟩ hi ⟨l,q⟩ hl hne
    have hi' : i = j := (mem_filter.mp hi).2
    have hl' : l = j := (mem_filter.mp hl).2
    subst i l
    exact Set.disjoint_left.mpr fun _ hx hx' =>
      Set.disjoint_left.mp ((hpart j).1 (fun h => hne (Prod.ext rfl h))) hx hx'
  · intro ⟨j,k⟩ _ z hz x hx
    have hbound (r) : |e z r - e x r| ≤ exp (-J) := by
      have hz' : a j r (k r).val ≤ e z r ∧ e z r < a j r ((k r).val + 1) := hz r trivial
      have hx' : a j r (k r).val ≤ e x r ∧ e x r < a j r ((k r).val + 1) := hx r trivial
      rw [hstep] at hz' hx'
      exact abs_le.mpr ⟨by linarith only [hz',hx'], by linarith only [hz',hx']⟩
    have hsum : ∑ i, PiLp.single 2 i (e (z-x) i) = e (z-x) := by ext i; simp
    have hn : ‖z-x‖ ≤ ∑ i, |e z i - e x i| := by
      have h := norm_sum_le univ (fun i => PiLp.single 2 i (e (z-x) i))
      rw [hsum, e.norm_map] at h
      simpa only [PiLp.norm_single, map_sub, PiLp.sub_apply, Real.norm_eq_abs] using h
    refine (hn.trans (sum_le_sum (fun i _ => hbound i))).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (exp_pos _).le
  · intro x z i
    simpa only [c, map_sub, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (e (x-z)) i).trans_eq (e.norm_map (x-z))
  · intro ⟨j,k⟩ _ z hz r
    have h := (hcoarse j z).mpr ⟨k,hz⟩ r
    exact ⟨h.1,h.2.le⟩
  · intro j k x
    change c x ∈ s j k ↔ _
    simp only [s, Set.mem_univ_pi, Set.mem_Ico, a, c, Nat.cast_add, Nat.cast_one]
  · intro j x
    refine (hcoarse j x).trans ⟨?_,fun h => h.exists⟩
    rintro ⟨k,hk⟩
    refine ⟨k,hk,fun q hq => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp ((hpart j).1 hne) hq hk

/-- Assign the fine labels before choosing the atom weights. For positive
weights and occupied groups the group masses are positive. The full grid
deficit is exactly the defect in the conditional entropy of the local
fine index given the group, expressed using only sums over atoms. -/
theorem exists_cubical_labels {α : Type*} [Fintype α]
    (e : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (lower : Λ → Fin D → ℝ) (hd : (D : ℝ) ≤ 80 * Q ^ 2) (hm : exp J = m)
    (t : α → Λ) (Z : α → X) (ht : Function.Surjective t)
    (hz : ∀ i r, lower (t i) r ≤ e (Z i) r ∧ e (Z i) r < lower (t i) r + exp J) :
    ∃ (g : NestedGrid X (univ : Finset (Λ × (Fin D → Fin (m ^ 2)))) Prod.fst Q J)
      (k : α → Fin D → Fin (m ^ 2)),
      let f := fun i => (t i, k i)
      (∀ i, Z i ∈ g.region (f i)) ∧
      (∀ i r, lower (t i) r + (k i r).val * exp (-J) ≤ e (Z i) r ∧
        e (Z i) r < lower (t i) r + ((k i r).val + 1 : ℝ) * exp (-J)) ∧
      ∀ p : α → ℝ, (∀ i, 0 < p i) →
        (∀ j, 0 < ∑ a with a.1 = j, ∑ i with f i = a, p i) ∧
        deficit D J univ Prod.fst univ p f =
          2 * D * J - (-(∑ i, p i * log ((∑ l with t l = t i ∧ k l = k i, p l) /
            ∑ l with t l = t i, p l))) := by
  obtain ⟨g,-,-,hmem,hcover⟩ := exists_cubical e lower hd hm
  have h (i) := ((hcover (t i) (Z i)).mp (hz i)).exists
  let k i := (h i).choose
  have hk (i) : Z i ∈ g.region (t i,k i) := (h i).choose_spec
  refine ⟨g,k,?_⟩
  intro f
  refine ⟨hk,fun i => (hmem _ _ _).mp (hk i),?_⟩
  intro p hp
  have hmass (j : Λ) : (∑ a with a.1 = j, ∑ i with f i = a, p i) =
      ∑ i with t i = j, p i := by
    rw [sum_fiberwise_eq_sum_filter]
    simp only [mem_filter, mem_univ, true_and, f]
  constructor
  · intro j
    rw [hmass]
    obtain ⟨i,hi⟩ := ht j
    exact sum_pos (fun i _ => hp i) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · let r := fun a => ∑ i with f i = a, p i
    let L := fun a => log (r a / ∑ i with t i = a.1, p i)
    have hs : (∑ a, r a * L a) = ∑ i, p i * L (f i) := by
      refine Eq.trans ?_ (sum_fiberwise univ f (fun i => p i * L (f i)))
      refine sum_congr rfl fun a _ => ?_
      unfold r
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    simp only [deficit, hmass]
    rw [hs]
    simp only [L, r, f, Prod.mk.injEq]

end NestedGrid
end PriceEntropy
