module

public import Reusable.Analysis.SphereBalance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite regularization for balancing projective directions

Adding two opposite sphere points ensures coercivity and costs little in
the pair energy. This replaces a continuous uniform perturbation.
-/

public section

open Real EuclideanGeometry Finset
open scoped RealInnerProductSpace

namespace PriceEntropy

variable {ι : Type*} [Fintype ι]

private theorem sum_pair_bound {κ : Type*} [Fintype κ] {δ : ℝ}
    {c : ι ⊕ κ → ι ⊕ κ → ℝ} {p : ι ⊕ κ → ℝ}
    (hc : ∀ i j, c i j ≤ 1) (hp : ∀ i, 0 ≤ p i) (hm : ∑ a, p (.inr a) = δ) :
    (∑ i, ∑ j, c i j * p i * p j) ≤
      (∑ i, ∑ j, c (.inl i) (.inl j) * p (.inl i) * p (.inl j)) +
        2 * δ * (∑ i, p (.inl i)) + δ^2 := by
  have hb (i j) : c i j * p i * p j ≤ p i * p j :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hp i) (hc i j)) (hp j)
  have hl (i : ι) : (∑ j, c (.inl i) j * p (.inl i) * p j) ≤
      (∑ j, c (.inl i) (.inl j) * p (.inl i) * p (.inl j)) + p (.inl i) * δ := by
    rw [Fintype.sum_sum_type, ← hm, mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => hb _ _)
  have hr (a : κ) : (∑ j, c (.inr a) j * p (.inr a) * p j) ≤
      p (.inr a) * (∑ j, p j) := by
    rw [mul_sum]
    exact sum_le_sum fun _ _ => hb _ _
  rw [Fintype.sum_sum_type]
  refine (add_le_add (sum_le_sum (fun i _ => hl i)) (sum_le_sum (fun a _ => hr a))).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hm, Fintype.sum_sum_type p, hm]
  exact le_of_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {δ : ℝ} {β : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem antipodal_cost (hδ : 0 ≤ δ) (hβ : 1 ≤ β) (hβ' : β ≤ 2) (e x : E) :
    δ * √(1 + ‖x‖^2)^β ≤ δ/2 * sphereFactor x e ^ β + δ/2 * sphereFactor x (-e) ^ β := by
  rw [sphereFactor, sphereFactor, inner_neg_right]
  have hb : β = 1 ∨ β = 2 := by omega
  rcases hb with rfl | rfl
  · exact le_of_eq (by ring)
  · linarith only [mul_nonneg hδ (sq_nonneg ⟪x, e⟫)]

/-- Adding the same small weight to each end of a diameter yields a boost with
controlled norm and a quantitative energy bound for the original weights. -/
theorem exists_sphere_padding
    {w : ι → ℝ} {u : ι → E} {e : E}
    (hδ : 0 < δ) (hβ : 1 ≤ β) (hβ' : β ≤ 2) (hd : Module.finrank ℝ E = β + 1)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (he : ‖e‖ = 1) :
    ∃ x : E, √(1 + ‖x‖^2) ≤ ((∑ i, w i) + δ) / δ ∧
      (∑ i, w i * sphereFactor x (u i)^β)^2 / ((β : ℝ) + 1) ≤
        (∑ i, ∑ j, ((1 - ⟪u i, u j⟫) / 2)^β * w i * w j) +
          2 * δ * (∑ i, w i) + δ^2 := by
  let p : ι ⊕ Bool → ℝ := Sum.elim w (fun _ => δ/2)
  let v : ι ⊕ Bool → E := Sum.elim u (fun b => if b then e else -e)
  have hp (i) : 0 ≤ p i := by
    cases i with
    | inl i => exact hw i
    | inr i => exact half_pos hδ |>.le
  have hv (i) : ‖v i‖ = 1 := by
    cases i with
    | inl i => exact hu i
    | inr i => cases i <;> simp [v,he]
  have hm : ∑ b, p (.inr b) = δ := by rw [Fintype.sum_bool]; exact add_halves δ
  have hbase (x : E) : 0 ≤ ∑ i, w i * sphereFactor x (u i)^β :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (sphereFactor_pos x (hu i)).le β)
  have hl (x : E) : δ * √(1 + ‖x‖^2)^β ≤ ∑ i, p i * sphereFactor x (v i)^β := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    exact (antipodal_cost hδ.le hβ hβ' e x).trans (le_add_of_nonneg_left (hbase x))
  obtain ⟨x, hx, hene⟩ := sphere_balance hδ hβ hβ' hd hv hl
  rw [Fintype.sum_sum_type, hm] at hx
  refine ⟨x, hx, ?_⟩
  have hc (i j) : ((1 - ⟪v i,v j⟫) / 2)^β ≤ 1 := by
    have h := abs_real_inner_le_norm (v i) (v j)
    rw [hv i,hv j,one_mul] at h
    exact pow_le_one₀ (by linarith only [le_of_abs_le h]) (by linarith only [neg_le_of_abs_le h])
  have hat (i) : 0 ≤ p i * sphereFactor x (v i)^β :=
    mul_nonneg (hp i) (pow_nonneg (sphereFactor_pos x (hv i)).le β)
  have hx' : (∑ i, w i * sphereFactor x (u i)^β) ≤ ∑ i, p i * sphereFactor x (v i)^β := by
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hat (.inr i))
  have hsq := (sq_le_sq₀ (hbase x) ((hbase x).trans hx')).mpr hx'
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
    (hene.trans (sum_pair_bound hc hp hm))

end PriceEntropy
