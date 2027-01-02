module

public import Erdos89.Shrink

@[expose] public section

/-!
# Radial normalization with an exceptional hyperplane

For a finite list of vectors in dimension d, a linear change of
coordinates gives a frame bound O(n/d) for their directions off a
proper subspace. The proof minimizes a regularized logarithmic sum up
to an arbitrarily small error. The determinant is chosen large enough
before the minimization, so the short residual vectors cannot span.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace Erdos89.Beck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem bounded_in_span {S : Set V} {x : V} (h : x ∈ Submodule.span ℂ S) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → ‖A x‖ ≤ R := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,fun _ ha => ha x hx⟩
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,fun A hA => ?_⟩
    rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (ha _ hA) (hb _ hA))
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨‖c‖*a,fun A hA => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (ha A hA) (norm_nonneg _)

theorem det_bound (S : Set V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → Submodule.span ℂ S = ⊤ →
    ‖LinearMap.det A‖ ≤ R := by
  by_cases hs : Submodule.span ℂ S = ⊤
  · let b := stdOrthonormalBasis ℂ V
    have h (i) : b i ∈ Submodule.span ℂ S := by rw [hs]; exact Submodule.mem_top
    choose f hf using fun i => bounded_in_span (h i)
    obtain ⟨R,hR⟩ := Finite.exists_le f
    refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
      (Fin (Module.finrank ℂ V)),fun A ha _ => ?_⟩
    rw [← LinearMap.det_toMatrix b.toBasis]
    apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
    intro i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
    change ‖inner ℂ (b i) (A (b j))‖ ≤ R
    apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    rw [b.norm_eq_one,one_mul]
    exact (hf j A ha).trans (hR j)
  · exact ⟨0,fun _ _ h => (hs h).elim⟩

variable {ι : Type}

theorem exceptional_bound (P : Finset ι) (v : ι → V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, R < ‖LinearMap.det A‖ →
    Submodule.span ℂ (v '' (↑(P.filter fun i => ¬1 ≤ ‖A (v i)‖) : Set ι)) ≠ ⊤ := by
  choose f hf using (fun Q : ↥P.powerset => det_bound (v '' (Q.val : Set ι)))
  obtain ⟨R,hR⟩ := Finite.exists_le f
  refine ⟨R,?_⟩
  intro A ha hs
  let Q : ↥P.powerset := ⟨P.filter (fun i => ¬1 ≤ ‖A (v i)‖),mem_powerset.mpr (filter_subset ..)⟩
  apply ha.not_ge
  apply le_trans _ (hR Q)
  apply hf Q A _ hs
  rintro _ ⟨i,hi,rfl⟩
  exact le_of_not_ge (mem_filter.mp hi).2

theorem radial (P : Finset ι) (v : ι → V) (hd : 0 < Module.finrank ℂ V)
    (hp : P.Nonempty) :
    ∃ (A : V →ₗ[ℂ] V) (G : Finset ι), G ⊆ P ∧
      Submodule.span ℂ (v '' (↑(P \ G) : Set ι)) ≠ ⊤ ∧
      (∀ i ∈ G, ‖direction (A (v i))‖ = 1) ∧
      ∀ x : V, ‖x‖ = 1 → (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2) ≤
        12 * P.card / (Module.finrank ℂ V : ℝ) := by
  let d := Module.finrank ℂ V
  obtain ⟨R,hR⟩ := exceptional_bound P v
  let Φ (A : V →ₗ[ℂ] V) := ∑ i ∈ P, cost (A (v i))
  let S := Φ '' {A | R < ‖LinearMap.det A‖}
  have he : S.Nonempty := by
    let r := max R 1 + 1
    have hr : 1 ≤ r := by unfold r; linarith [le_max_right R 1]
    refine ⟨_,⟨(r:ℂ) • LinearMap.id,?_,rfl⟩⟩
    change R < ‖LinearMap.det ((r:ℂ) • LinearMap.id : V →ₗ[ℂ] V)‖
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hr)]
    have hr' : R < r := by unfold r; linarith [le_max_left R 1]
    exact hr'.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ Module.finrank ℂ V from hd))
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨A,_,rfl⟩
    exact sum_nonneg (fun i _ => cost_nonneg _)
  have hε : 0 < (P.card:ℝ) / d := div_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_pos.mpr hd)
  obtain ⟨_,⟨A,ha,rfl⟩,hA⟩ := exists_lt_of_csInf_lt he (lt_add_of_pos_right _ hε)
  let G := P.filter fun i => 1 ≤ ‖A (v i)‖
  refine ⟨A,G,filter_subset ..,?_,fun _ hi => norm_direction (mem_filter.mp hi).2,?_⟩
  · have h : P \ G = P.filter fun i => ¬1 ≤ ‖A (v i)‖ := by
      ext i
      simp [G]
      tauto
    rw [h]
    exact hR A ha
  intro x hx
  let B := (step x).comp A
  have hB : sInf S ≤ Φ B := by
    apply csInf_le hb
    refine ⟨B,?_,rfl⟩
    change R < ‖LinearMap.det ((step x).comp A)‖
    rw [LinearMap.det_comp,step_det hx hd,one_mul]
    exact ha
  have hh := sum_le_sum (s:=P) (fun i _ => step_cost hx (A (v i)))
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_filter] at hh
  change Φ B - Φ A ≤ (P.card:ℝ)*(2/d) -
    (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2)/4 at hh
  change _ ≤ 12 * P.card / (d:ℝ)
  simp only [div_eq_mul_inv] at hA hh ⊢
  linarith only [hh,hA,hB]

end Erdos89.Beck
