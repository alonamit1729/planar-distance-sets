module

public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Small steps on a cone in the boundary of a cross-polytope

Joining a coordinate face to a new signed vertex preserves the sum of
absolute values because the supports are disjoint. Uniform steps in the
cone parameter suffice for the sup metric on the ambient space.
-/

public section
open Finset
namespace Antipodal

/-- The coordinate subsphere supported on a given set of indices. -/
@[expose] def OnFace {I : Type} [Fintype I] (S : Finset I) (x : I → ℝ) : Prop :=
  (∑ i, |x i|) = 1 ∧ ∀ i ∉ S, x i = 0

/-- A one-coordinate subsphere contains a vertex. -/
theorem onFace_singleton {I : Type} [Fintype I] (a : I) : ∃ x, OnFace {a} x := by
  classical
  refine ⟨fun i => if i = a then 1 else 0, ?_, ?_⟩
  · simp [apply_ite]
  · intro i hi
    exact ite_eq_right (by simpa using hi)

private theorem face_norm {I : Type} [Fintype I] {S : Finset I} {x : I → ℝ} (hx : OnFace S x) :
    ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← hx.1]
  exact single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i)

private theorem face_cone {I : Type} [Fintype I] [DecidableEq I] {S : Finset I} {a : I}
    (ha : a ∉ S) {x v : I → ℝ} (hx : OnFace S x) (hv : OnFace {a} v)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    OnFace (insert a S) ((1 - t) • x + t • v) := by
  constructor
  · have h (i : I) : |((1 - t) • x + t • v) i| =
        (1 - t) * |x i| + t * |v i| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = a
      · subst i
        simp [hx.2 a ha, abs_mul, abs_of_nonneg ht]
      · simp [hv.2 i (by simpa using hi), abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
    simp only [h, sum_add_distrib, ← mul_sum, hx.1, hv.1, mul_one, sub_add_cancel]
  · intro i hi
    simp only [mem_insert, not_or] at hi
    simp [hx.2 i hi.2, hv.2 i (by simpa using hi.1)]

private theorem cone_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v : E} {t u ε : ℝ} (hy : ‖y‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (htu : |t - u| < ε / 4) (hxy : dist x y < ε / 2) :
    dist ((1 - t) • x + t • v) ((1 - u) • y + u • v) < ε := by
  have h₁ : dist ((1 - t) • x + t • v) ((1 - t) • y + t • v) ≤ dist x y := by
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht'), dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht)
  have h₂ : dist ((1 - t) • y + t • v) ((1 - u) • y + u • v) < ε / 2 := by
    have he : ((1 - t) • y + t • v) - ((1 - u) • y + u • v) = (t - u) • (v - y) := by
      simp only [sub_smul, smul_sub, one_smul]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
    have hnv : ‖v - y‖ ≤ 2 := by linarith only [norm_sub_le v y, hy, hv]
    have h := mul_le_mul_of_nonneg_left hnv (abs_nonneg (t - u))
    linarith only [h, htu]
  apply lt_of_le_of_lt (dist_triangle _ ((1 - t) • y + t • v) _)
  linarith only [h₁, h₂, hxy]

private theorem mesh_step {i b c N : ℕ} (hN : 0 < (N : ℝ))
    (hb : b ∈ ({i, i+1} : Finset ℕ)) (hc : c ∈ ({i, i+1} : Finset ℕ)) :
    |(b : ℝ) / N - (c : ℝ) / N| ≤ 1 / (N : ℝ) := by
  rw [← sub_div, abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  simp only [mem_insert, mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-- Discretize a cone from a coordinate subsphere to a new vertex so that
points initially closer than half the specified tolerance stay within that
tolerance, including across successive time slices. -/
theorem exists_cone {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (a : I) (ha : a ∉ S) (ε : ℝ) (he : 0 < ε) :
    ∃ (N : ℕ) (f : ℕ → (I → ℝ) → (I → ℝ)) (v : I → ℝ),
      f 0 = id ∧ f N = (fun _ => v) ∧ ∀ i < N, ∀ x y, OnFace S x → OnFace S y →
        dist x y < ε / 2 → ∀ b ∈ ({i,i+1} : Finset ℕ), ∀ c ∈ ({i,i+1} : Finset ℕ),
          OnFace (insert a S) (f b x) ∧ dist (f b x) (f c y) < ε := by
  obtain ⟨v, hv⟩ := onFace_singleton a
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
  let N := n + 1
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hstep : 1 / (N : ℝ) < ε / 4 := by simpa [N] using hn
  let t (b : ℕ) := (b : ℝ) / N
  refine ⟨N, fun b x => (1 - t b) • x + t b • v, v, ?_, ?_, ?_⟩
  · funext x
    simp [t]
  · funext x
    simp [t, hN.ne']
  intro i hi x y hx hy hxy b hb c hc
  have ht : 0 ≤ t b := div_nonneg (Nat.cast_nonneg _) hN.le
  have ht' : t b ≤ 1 := by
    apply (div_le_one hN).mpr
    apply Nat.cast_le.mpr
    simp only [mem_insert, mem_singleton] at hb
    omega
  exact ⟨face_cone ha hx hv ht ht', cone_dist (face_norm hy) (face_norm hv) ht ht'
    ((mesh_step hN hb hc).trans_lt hstep) hxy⟩

end Antipodal
