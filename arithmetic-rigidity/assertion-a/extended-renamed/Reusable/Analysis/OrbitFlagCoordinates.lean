module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Real coordinates for conjugate pairs

A separating list of complex coordinates on a real space can be reduced
to its independent entries when the real dimension attains the expected value.
-/

public section

open Module Complex
open scoped ComplexConjugate

namespace LinearMap

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] (t : E →ₗ[ℝ] (κ → ℂ)) (ht : Function.Injective t)
include ht

/-- Take real parts of two fixed coordinates per block. -/
theorem exists_real_pair_coordinates (b : ι × Fin 2 ≃ κ)
    (hd : finrank ℝ E = Fintype.card ι * 2)
    (hc : ∀ x j, conj (t x j) = t x j) :
    ∃ e : E ≃ₗ[ℝ] (ι → ℝ × ℝ), ∀ x i, e x i = ((t x (b (i,0))).re,(t x (b (i,1))).re) := by
  let m : E →ₗ[ℝ] (ι → ℝ × ℝ) := LinearMap.pi fun i =>
    (reLm.comp ((proj (b (i,0))).comp t)).prod (reLm.comp ((proj (b (i,1))).comp t))
  have hi : Function.Injective m := by
    intro x y h
    apply ht
    funext j
    obtain ⟨⟨i,a⟩,rfl⟩ := b.surjective j
    apply Complex.ext
    · fin_cases a
      · exact congrArg Prod.fst (congrFun h i)
      · exact congrArg Prod.snd (congrFun h i)
    · rw [conj_eq_iff_im.mp (hc x _), conj_eq_iff_im.mp (hc y _)]
  have hf : finrank ℝ E = finrank ℝ (ι → ℝ × ℝ) := by
    rw [hd, finrank_pi_fintype]
    simp [finrank_prod, finrank_self]
  exact ⟨LinearEquiv.ofBijective m ⟨hi,
    (injective_iff_surjective_of_finrank_eq_finrank hf).mp hi⟩, fun _ _ => rfl⟩

/-- Retain the first coordinate of each conjugate pair. -/
theorem exists_complex_coordinates (b : ι × Fin 2 ≃ κ)
    (hd : finrank ℝ E = Fintype.card ι * 2)
    (hc : ∀ x i, t x (b (i,1)) = conj (t x (b (i,0)))) :
    ∃ e : E ≃ₗ[ℝ] (ι → ℂ), ∀ x i, e x i = t x (b (i,0)) := by
  let m : E →ₗ[ℝ] (ι → ℂ) := LinearMap.pi fun i =>
    (proj (b (i,0))).comp t
  have hi : Function.Injective m := by
    intro x y h
    apply ht
    funext j
    obtain ⟨⟨i,a⟩,rfl⟩ := b.surjective j
    have hh : t x (b (i,0)) = t y (b (i,0)) := congrFun h i
    fin_cases a
    · exact hh
    · exact (hc x i).trans ((congrArg conj hh).trans (hc y i).symm)
  have hf : finrank ℝ E = finrank ℝ (ι → ℂ) := by
    rw [hd, finrank_pi_fintype]
    simp [finrank_real_complex]
  exact ⟨LinearEquiv.ofBijective m ⟨hi,
    (injective_iff_surjective_of_finrank_eq_finrank hf).mp hi⟩, fun _ _ => rfl⟩

/-- Retain the first and third coordinates of two conjugate pairs in each block. -/
theorem exists_complex_pair_coordinates (b : ι × Fin 4 ≃ κ)
    (hd : finrank ℝ E = Fintype.card ι * 4)
    (hc : ∀ x i, t x (b (i,1)) = conj (t x (b (i,0))) ∧
      t x (b (i,3)) = conj (t x (b (i,2)))) :
    ∃ e : E ≃ₗ[ℝ] (ι → ℂ × ℂ), ∀ x i, e x i = (t x (b (i,0)),t x (b (i,2))) := by
  let m : E →ₗ[ℝ] (ι → ℂ × ℂ) := LinearMap.pi fun i =>
    ((proj (b (i,0))).comp t).prod ((proj (b (i,2))).comp t)
  have hi : Function.Injective m := by
    intro x y h
    apply ht
    funext j
    obtain ⟨⟨i,a⟩,rfl⟩ := b.surjective j
    have h₀ : t x (b (i,0)) = t y (b (i,0)) := congrArg Prod.fst (congrFun h i)
    have h₂ : t x (b (i,2)) = t y (b (i,2)) := congrArg Prod.snd (congrFun h i)
    fin_cases a
    · exact h₀
    · exact (hc x i).1.trans ((congrArg conj h₀).trans (hc y i).1.symm)
    · exact h₂
    · exact (hc x i).2.trans ((congrArg conj h₂).trans (hc y i).2.symm)
  have hf : finrank ℝ E = finrank ℝ (ι → ℂ × ℂ) := by
    rw [hd, finrank_pi_fintype]
    simp [finrank_prod, finrank_real_complex]
  exact ⟨LinearEquiv.ofBijective m ⟨hi,
    (injective_iff_surjective_of_finrank_eq_finrank hf).mp hi⟩, fun _ _ => rfl⟩

end LinearMap
