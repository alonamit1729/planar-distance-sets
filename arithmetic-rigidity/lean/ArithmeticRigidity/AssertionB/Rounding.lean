/-
# Section 22.3 of Price's manuscript: rounding in the basis

The first paragraph of Section 22.3 of Price, *Distinct distances in the plane*
(Hexagon 2612.03581v1), ends:

> In `E_∞ = E ⊗_ℚ ℝ`, with conjugate values at conjugate embeddings, every element is within
> `e^{R³}` in each embedding of an element of `𝒪_E`, by rounding in this basis.

The basis is the rational basis `γ_j` of `E` of algebraic integers with bounded conjugates
(files `ModuleOverE.lean` and `Evaluations.lean`).

Here `E_∞` is Mathlib's mixed space of the number field `E`,
`NumberField.mixedEmbedding.mixedSpace E = ℝ^{r₁} × ℂ^{r₂}`, with one real coordinate for each
real place of `E` and one complex coordinate for each complex place; this is `E ⊗_ℚ ℝ` "with
conjugate values at conjugate embeddings". The field `E` embeds by `mixedEmbedding E`, and the
absolute value of an element of `E_∞` at the place `w` is `normAtPlace w`; for an element `x`
of `E` it is `|σ x|` for the embeddings `σ` of the place `w`.

* `mixedEmbedding_mem_span`, `span_mixedEmbedding_basis`: the images of a rational basis of
  `E` span `E_∞` over `ℝ`.
* `normAtPlace_mixedEmbedding_le`, `norm_le_of_normAtPlace_le`: a bound for all conjugates of
  `x ∈ E` is the same as a bound for `x` at every place.
* `exists_round`: for a basis `γ` of `E` over `ℚ` of algebraic integers with conjugates at
  most `G`, every element of `E_∞` is within `d G / 2` at every place of an element of `𝒪_E`,
  `d = [E : ℚ]`. The proof rounds the real coordinates in the basis to the nearest integers.
* `exists_round_of_heights`: with the basis of Section 22.3, for `E = ℚ(S)` of degree at most
  `d` with `S` a set of elements of height at most `R²`, and `8 d ≤ R`: within `e^{R³}`.
-/
import ArithmeticRigidity.AssertionB.Evaluations

open Finset Module NumberField NumberField.mixedEmbedding

namespace ArithmeticRigidity.AssertionB

section Rounding

variable {E : Type*} [Field E] [NumberField E] {J : Type*} [Fintype J]

omit [Fintype J] in
/-- The image of `E` in `E_∞` lies in the real span of the image of a rational basis of
`E`. -/
theorem mixedEmbedding_mem_span (γ : Basis J ℚ E) (x : E) :
    mixedEmbedding E x ∈ Submodule.span ℝ (Set.range fun j => mixedEmbedding E (γ j)) := by
  set S := Submodule.span ℝ (Set.range fun j => mixedEmbedding E (γ j)) with hS
  have h : ∀ y ∈ Submodule.span ℚ (Set.range γ), mixedEmbedding E y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero =>
      rw [map_zero]
      exact S.zero_mem
    | add y z _ _ hy hz =>
      rw [map_add]
      exact S.add_mem hy hz
    | smul q y _ hy =>
      rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
      exact S.smul_mem _ hy
  exact h x (by rw [γ.span_eq]; exact Submodule.mem_top)

omit [Fintype J] in
/-- The images of a rational basis of `E` span `E_∞` over `ℝ`. -/
theorem span_mixedEmbedding_basis (γ : Basis J ℚ E) :
    Submodule.span ℝ (Set.range fun j => mixedEmbedding E (γ j)) = ⊤ := by
  rw [eq_top_iff, ← (latticeBasis E).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [latticeBasis_apply]
  exact mixedEmbedding_mem_span γ _

omit [NumberField E] in
/-- A bound for all conjugates of an element of `E` bounds it at every place. -/
theorem normAtPlace_mixedEmbedding_le {x : E} {B : ℝ} (h : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ B)
    (w : InfinitePlace E) : normAtPlace w (mixedEmbedding E x) ≤ B := by
  rw [normAtPlace_apply, ← InfinitePlace.norm_embedding_eq]
  exact h _

omit [NumberField E] in
/-- A bound at every place bounds all conjugates. -/
theorem norm_le_of_normAtPlace_le {x : E} {B : ℝ}
    (h : ∀ w : InfinitePlace E, normAtPlace w (mixedEmbedding E x) ≤ B) (σ : E →+* ℂ) :
    ‖σ x‖ ≤ B := by
  have := h (InfinitePlace.mk σ)
  rwa [normAtPlace_apply, InfinitePlace.apply] at this

/-- **Section 22.3 of the manuscript, rounding in the basis.** Let `γ` be a basis of the
number field `E` over `ℚ` that consists of algebraic integers with conjugates at most `G`.
Every element `c` of `E_∞` is within `d G / 2` at every place of an element of `𝒪_E`, where
`d = [E : ℚ]`. -/
theorem exists_round (γ : Basis J ℚ E) (hint : ∀ j, IsIntegral ℤ (γ j)) {G : ℝ}
    (hG : ∀ j (σ : E →+* ℂ), ‖σ (γ j)‖ ≤ G) (c : mixedSpace E) :
    ∃ a : E, IsIntegral ℤ a ∧ ∀ w : InfinitePlace E,
      normAtPlace w (c - mixedEmbedding E a) ≤ Fintype.card J * G / 2 := by
  have hc : c ∈ Submodule.span ℝ (Set.range fun j => mixedEmbedding E (γ j)) := by
    rw [span_mixedEmbedding_basis γ]
    exact Submodule.mem_top
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hc
  refine ⟨∑ j, (round (t j) : E) * γ j,
    IsIntegral.sum _ fun j _ => (isIntegral_algebraMap (R := ℤ) (x := round (t j))).mul (hint j),
    fun w => ?_⟩
  have hdiff : c - mixedEmbedding E (∑ j, (round (t j) : E) * γ j) =
      ∑ j, (t j - round (t j)) • mixedEmbedding E (γ j) := by
    rw [← ht, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_intCast, sub_smul, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  rw [hdiff]
  have hG0 : 0 ≤ G := by
    obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
    by_cases hJ : IsEmpty J
    · exfalso
      have h0 : finrank ℚ E = 0 := by
        rw [Module.finrank_eq_card_basis γ]
        exact Fintype.card_eq_zero
      have := Module.finrank_pos (R := ℚ) (M := E)
      omega
    · obtain ⟨j⟩ := not_isEmpty_iff.1 hJ
      exact (norm_nonneg _).trans (hG j σ)
  calc normAtPlace w (∑ j, (t j - round (t j)) • mixedEmbedding E (γ j))
      ≤ ∑ j, normAtPlace w ((t j - round (t j)) • mixedEmbedding E (γ j)) :=
        Finset.le_sum_of_subadditive _ (map_zero _).le (normAtPlace_add_le w) _ _
    _ ≤ ∑ _j : J, 1 / 2 * G := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [normAtPlace_smul]
        exact mul_le_mul (abs_sub_round (t j)) (normAtPlace_mixedEmbedding_le (hG j) w)
          (normAtPlace_nonneg w _) (by norm_num)
    _ = Fintype.card J * G / 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Rounding

section Explicit

variable {K : Type*} [Field K] [NumberField K]

/-- **Section 22.3 of the manuscript, rounding, with its parameters.** Let `S` be a set of
elements of height at most `R²` of the number field `K` (the significant rotations), let
`E = ℚ(S)` have degree at most `d`, and let `8 d ≤ R`. Every element of `E_∞` is within
`e^{R³}` at every place of an element of `𝒪_E`. -/
theorem exists_round_of_heights {S : Set K} {R : ℝ} {d : ℕ}
    (hd : finrank ℚ (IntermediateField.adjoin ℚ S) ≤ d) (hR : 8 * (d : ℝ) ≤ R)
    (hS : ∀ u ∈ S, rotHeight K u ≤ R ^ 2)
    (c : mixedSpace (IntermediateField.adjoin ℚ S)) :
    ∃ a : IntermediateField.adjoin ℚ S, IsIntegral ℤ a ∧
      ∀ w : InfinitePlace (IntermediateField.adjoin ℚ S),
        normAtPlace w (c - mixedEmbedding (IntermediateField.adjoin ℚ S) a) ≤
          Real.exp (R ^ 3) := by
  classical
  have hn1 : 1 ≤ finrank ℚ (IntermediateField.adjoin ℚ S) :=
    Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := IntermediateField.adjoin ℚ S))
  have hd1 : 1 ≤ d := le_trans hn1 hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hR8 : (8 : ℝ) ≤ R := by linarith
  obtain ⟨vs, -, hmon, hli, hspan, hcard⟩ := exists_monomial_basis_adjoin (F := ℚ) S
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨γ, m, hint, hG, -, -⟩ := exists_integral_basis hS hmon hli hspan hcard
  obtain ⟨a, ha, hbound⟩ := exists_round γ hint hG c
  refine ⟨a, ha, fun w => (hbound w).trans ?_⟩
  -- `d e^{2(d-1)R²} / 2 ≤ e^{R³}`
  set n : ℕ := finrank ℚ (IntermediateField.adjoin ℚ S) with hn
  have hJ : Fintype.card vs = n := by
    rw [Fintype.card_coe]
    exact hcard
  have hnd : (n : ℝ) ≤ d := by exact_mod_cast hd
  set D1 : ℝ := ((n - 1 : ℕ) : ℝ) with hD1def
  have hD1 : D1 = (n : ℝ) - 1 := by
    rw [hD1def, Nat.cast_sub hn1, Nat.cast_one]
  have hD1d : D1 ≤ d := by linarith
  have hD10 : 0 ≤ D1 := Nat.cast_nonneg _
  have h1 : (n : ℝ) ≤ Real.exp d := by
    have := Real.add_one_le_exp (d : ℝ)
    linarith
  have h2 : Real.exp (2 * D1 * R ^ 2) ≤ Real.exp (2 * d * R ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg R])
  rw [hJ]
  calc (n : ℝ) * Real.exp (2 * D1 * R ^ 2) / 2
      ≤ (n : ℝ) * Real.exp (2 * D1 * R ^ 2) := by
        have : 0 ≤ (n : ℝ) * Real.exp (2 * D1 * R ^ 2) := by positivity
        linarith
    _ ≤ Real.exp d * Real.exp (2 * d * R ^ 2) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (d + 2 * d * R ^ 2) := by rw [Real.exp_add]
    _ ≤ Real.exp (R ^ 3) := by
        refine Real.exp_le_exp.2 ?_
        have hd' : (d : ℝ) ≤ R / 8 := by linarith
        have hR2 : (0 : ℝ) ≤ R ^ 2 := sq_nonneg R
        have h3 : 2 * (d : ℝ) * R ^ 2 ≤ 2 * (R / 8) * R ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hR2
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ R) hR2]

end Explicit

end ArithmeticRigidity.AssertionB
