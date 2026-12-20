/-
# Part IV, Lemma `cm:lem:lattice`(b) for ideal lattices: a reduced basis and its dual basis

Paper: `hexagon/part3.tex`, Lemma `cm:lem:lattice`(b) and the last step of the proof of Lemma
`cm:lem:onelattice`; `part4.tex`, proof of `nc:lem:R`, items 2 and 3. See `DichMain.lean` for the
main statement and the ISSUES block.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`):

* `eq_zero_of_pairing`, `eq_zero_of_pairing_ideal`: the pairing `⟨θ, z⟩` is nondegenerate, and an
  element of `K_ℝ` that pairs to `0` with a nonzero fractional ideal is `0`;
* **`reduced_basis`** (`cm:lem:lattice`(b) with the dual basis, in the form the proof of
  `cm:lem:onelattice` uses; no geometry of numbers): there is `C = C(K)` such that every
  fractional ideal `𝔟 ≠ 0`, `ℓ = (N𝔟)^{1/2g}`, has elements `b_i ∈ 𝔟` (`i ∈ ι`) with
  `|σ b_i| ≤ C ℓ` for all `σ`, and for all `φ ∈ K_ℝ`, integers `n_i` and `τ` with
  `|⟨φ, b_i⟩ - n_i| ≤ τ` for all `i` there is `s ∈ 𝔟*` with `|φ - s|_w ≤ C τ / ℓ` at every place.
  (`s = ∑ n_i b_i^♯`, and `φ - s = ∑ (⟨φ, b_i⟩ - n_i) b_i^♯`.) The basis is `β e_i`, where
  `𝔟 = β 𝔞'`, `𝔞'` is one of `h_K` fixed ideals with `ℤ`-basis `e_i`, and `β` is balanced by a
  unit (`LemR.exists_balanced_generator`); the dual basis is `β⁻¹ e_i^♯` for the trace form.
-/
import ArithmeticRigidity.PartIV.LemRMinor
import ArithmeticRigidity.PartIV.LimMuhat

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Dich

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## The pairing: linearity on the right, nondegeneracy -/

theorem pairing_smul_right (c : ℝ) (θ z : mixedSpace K.K) :
    pairing K θ (c • z) = c * pairing K θ z := by
  unfold pairing
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Finset.mul_sum, mul_add]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    ring
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, mul_comm (θ.2 w) (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
    ring

theorem pairing_neg_right (θ z : mixedSpace K.K) : pairing K θ (-z) = -pairing K θ z := by
  have := pairing_smul_right K (-1) θ z
  simpa using this

theorem pairing_sub_left (θ θ' z : mixedSpace K.K) :
    pairing K (θ - θ') z = pairing K θ z - pairing K θ' z := by
  have h := pairing_add_left K (θ - θ') θ' z
  rw [sub_add_cancel] at h
  linarith

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → mixedSpace K.K)
    (z : mixedSpace K.K) : pairing K (∑ i ∈ s, f i) z = ∑ i ∈ s, pairing K (f i) z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, pairing_add_left, ih]

theorem pairing_sum_right {ι : Type*} (s : Finset ι) (θ : mixedSpace K.K)
    (f : ι → mixedSpace K.K) : pairing K θ (∑ i ∈ s, f i) = ∑ i ∈ s, pairing K θ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, pairing_add_right, ih]

/-- The pairing is nondegenerate. -/
theorem eq_zero_of_pairing {ψ : mixedSpace K.K} (h : ∀ z, pairing K ψ z = 0) : ψ = 0 := by
  have h0 := h (ψ.1, fun w => starRingEnd ℂ (ψ.2 w))
  unfold pairing at h0
  simp only [Complex.mul_conj, Complex.ofReal_re] at h0
  have h1 : ∀ w ∈ Finset.univ, 0 ≤ ψ.1 w * ψ.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ Finset.univ, 0 ≤ 2 * Complex.normSq (ψ.2 w) := fun w _ =>
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have h3 := Finset.sum_nonneg h1
  have h4 := Finset.sum_nonneg h2
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith)
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.1 (h5 w (Finset.mem_univ w))
  · have := h6 w (Finset.mem_univ w)
    exact Complex.normSq_eq_zero.1 (by linarith)

/-- An element of `K_ℝ` that pairs to `0` with a nonzero fractional ideal is `0`. -/
theorem eq_zero_of_pairing_ideal {𝔟 : FI} (h𝔟 : 𝔟 ≠ 0) {ψ : mixedSpace K.K}
    (h : ∀ y ∈ 𝔟, pairing K ψ (mixedEmbedding K.K y) = 0) : ψ = 0 := by
  set I : FIˣ := Units.mk0 𝔟 h𝔟 with hI
  set v := fractionalIdealLatticeBasis K.K I with hv
  refine eq_zero_of_pairing K fun z => ?_
  rw [← v.sum_repr z, pairing_sum_right]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pairing_smul_right, hv, fractionalIdealLatticeBasis_apply]
  have hmem : basisOfFractionalIdeal K.K I i ∈ 𝔟 :=
    (mem_span_basisOfFractionalIdeal K.K (I := I)).1 (Submodule.subset_span ⟨i, rfl⟩)
  rw [h _ hmem, mul_zero]

theorem normAtPlace_sum_le {ι : Type*} (s : Finset ι) (w : InfinitePlace K.K)
    (f : ι → mixedSpace K.K) :
    normAtPlace w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, normAtPlace w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (normAtPlace_add_le w _ _).trans (add_le_add_right ih _)

/-! ## The reduced basis of `β 𝔞'` -/

variable {K} in
/-- Induction over `β 𝔞'` along the `ℤ`-basis `β e_i`. -/
theorem ideal_induction {𝔞' : FI} (h : 𝔞' ≠ 0) (β : K.K) (P : K.K → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hneg : ∀ x, P x → P (-x))
    (hgen : ∀ i, P (β * basisOfFractionalIdeal K.K (Units.mk0 𝔞' h) i)) :
    ∀ y ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞', P y := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hy
  have ha' : a ∈ Submodule.span ℤ (Set.range (basisOfFractionalIdeal K.K (Units.mk0 𝔞' h))) :=
    (mem_span_basisOfFractionalIdeal K.K (I := Units.mk0 𝔞' h)).2 ha
  have ha'' : a ∈ AddSubgroup.closure (Set.range (basisOfFractionalIdeal K.K (Units.mk0 𝔞' h))) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure]
    exact ha'
  refine AddSubgroup.closure_induction (p := fun a _ => P (β * a)) ?_ ?_ ?_ ?_ ha''
  · rintro x ⟨i, rfl⟩
    exact hgen i
  · rw [mul_zero]; exact h0
  · intro x y _ _ hx hy
    rw [mul_add]; exact hadd _ _ hx hy
  · intro x _ hx
    rw [mul_neg]; exact hneg _ hx

theorem exists_uniform {α : Type*} (S : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ a C C', C ≤ C' → P a C → P a C') (h : ∀ a ∈ S, ∃ C : ℝ, 0 < C ∧ P a C) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, P a C := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j s hj ih =>
    obtain ⟨C₁, hC₁, h1⟩ := ih fun a ha => h a (Finset.mem_insert_of_mem ha)
    obtain ⟨C₂, hC₂, h2⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hmono _ _ _ (le_max_right _ _) h2
    · exact hmono _ _ _ (le_max_left _ _) (h1 a ha)

theorem sum_mul_ite {ι R : Type*} [Fintype ι] [Semiring R] (c : ι → R) (j : ι)
    [∀ x, Decidable (j = x)] : ∑ x, c x * (if j = x then 1 else 0) = c j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx
    split_ifs with h
    · exact absurd h.symm hx
    · rw [mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

variable {K} in
/-- The basis `β e_i` of `β 𝔞'` and its dual basis `β⁻¹ e_i^♯`, for a fixed `𝔞'`. -/
theorem basis_fixed {𝔞' : FI} (h : 𝔞' ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ β : K.K, β ≠ 0 → ∀ lo hi : ℝ,
    0 < lo → (∀ σ : K.K →+* ℂ, lo ≤ ‖σ β‖ ∧ ‖σ β‖ ≤ hi) →
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → K.K),
      (∀ i, b i ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞') ∧
      (∀ i (σ : K.K →+* ℂ), ‖σ (b i)‖ ≤ C * hi) ∧
      ∀ (φ : mixedSpace K.K) (n : ι → ℤ) (τ : ℝ), 0 ≤ τ →
        (∀ i, |pairing K φ (mixedEmbedding K.K (b i)) - n i| ≤ τ) →
        ∃ s ∈ dualA K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞'),
          ∀ w : InfinitePlace K.K, normAtPlace w (φ - mixedEmbedding K.K s) ≤ C / lo * τ := by
  set e := basisOfFractionalIdeal K.K (Units.mk0 𝔞' h) with he
  set f := (Algebra.traceForm ℚ K.K).dualBasis (traceForm_nondegenerate ℚ K.K) e with hf
  have hfe : ∀ i j, Algebra.trace ℚ K.K (f i * e j) = if j = i then 1 else 0 := fun i j => by
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_dualBasis_left _ e i j
  set A : ℝ := ∑ i, ∑ σ : K.K →+* ℂ, ‖σ (e i)‖ + ∑ i, ∑ σ : K.K →+* ℂ, ‖σ (f i)‖ + 1 with hA
  have hA0 : 0 ≤ ∑ i, ∑ σ : K.K →+* ℂ, ‖σ (e i)‖ := by positivity
  have hA0' : 0 ≤ ∑ i, ∑ σ : K.K →+* ℂ, ‖σ (f i)‖ := by positivity
  have hA1 : ∀ i (σ : K.K →+* ℂ), ‖σ (e i)‖ ≤ A := fun i σ => by
    have h1 : ‖σ (e i)‖ ≤ ∑ σ : K.K →+* ℂ, ‖σ (e i)‖ :=
      Finset.single_le_sum (f := fun σ : K.K →+* ℂ => ‖σ (e i)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ σ)
    have h2 : ∑ σ : K.K →+* ℂ, ‖σ (e i)‖ ≤ ∑ i, ∑ σ : K.K →+* ℂ, ‖σ (e i)‖ :=
      Finset.single_le_sum (f := fun i => ∑ σ : K.K →+* ℂ, ‖σ (e i)‖)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  have hA2 : ∀ σ : K.K →+* ℂ, ∑ i, ‖σ (f i)‖ ≤ A := fun σ => by
    have h1 : ∑ i, ‖σ (f i)‖ ≤ ∑ i, ∑ σ : K.K →+* ℂ, ‖σ (f i)‖ :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun σ : K.K →+* ℂ => ‖σ (f i)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ σ)
    linarith
  have hApos : 0 < A := by positivity
  refine ⟨A, hApos, fun β hβ lo hi hlo hbal => ?_⟩
  have h𝔟0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞' ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hβ) h
  refine ⟨_, inferInstance, fun i => β * e i, fun i => ?_, fun i σ => ?_, fun φ n τ hτ0 hτ => ?_⟩
  · refine FractionalIdeal.mem_singleton_mul.2 ⟨e i, ?_, rfl⟩
    exact (mem_span_basisOfFractionalIdeal K.K (I := Units.mk0 𝔞' h)).1 (Submodule.subset_span ⟨i, rfl⟩)
  · rw [map_mul, norm_mul, mul_comm]
    exact mul_le_mul (hA1 i σ) (hbal σ).2 (norm_nonneg _) hApos.le
  set g : _ → K.K := fun i => β⁻¹ * f i with hg
  have hge : ∀ i j, Algebra.trace ℚ K.K (g i * (β * e j)) = if j = i then 1 else 0 := by
    intro i j
    have e1 : g i * (β * e j) = f i * e j := by
      rw [hg]; field_simp
    rw [e1]; exact hfe i j
  set s : K.K := ∑ i, n i • g i with hs
  have hs_tr : ∀ j, Algebra.trace ℚ K.K (s * (β * e j)) = n j := by
    intro j
    rw [hs, Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_zsmul, hge]
    simp only [zsmul_eq_mul]
    exact sum_mul_ite (R := ℚ) (fun x => (n x : ℚ)) j
  have hsmem : s ∈ dualA K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞') := by
    unfold dualA
    refine (FractionalIdeal.mem_dual h𝔟0).2 ?_
    refine ideal_induction h β
      (fun y => (Algebra.traceForm ℚ K.K) s y ∈ (algebraMap ℤ ℚ).range) ?_ ?_ ?_ ?_
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
    · intro x hx
      rw [map_neg]; exact neg_mem hx
    · intro j
      rw [Algebra.traceForm_apply, hs_tr]
      exact ⟨n j, by simp⟩
  refine ⟨s, hsmem, fun w => ?_⟩
  set p : _ → ℝ := fun i => pairing K φ (mixedEmbedding K.K (β * e i)) with hp
  have hzero : φ - mixedEmbedding K.K s - ∑ i, (p i - n i) • mixedEmbedding K.K (g i) = 0 := by
    refine eq_zero_of_pairing_ideal K h𝔟0 ?_
    refine ideal_induction h β (fun y => pairing K (φ - mixedEmbedding K.K s
      - ∑ i, (p i - n i) • mixedEmbedding K.K (g i)) (mixedEmbedding K.K y) = 0) ?_ ?_ ?_ ?_
    · rw [map_zero, pairing_zero_right]
    · intro x y hx hy
      rw [map_add, pairing_add_right, hx, hy, add_zero]
    · intro x hx
      rw [map_neg, pairing_neg_right, hx, neg_zero]
    · intro j
      rw [← he, pairing_sub_left, pairing_sub_left, pairing_sum_left]
      simp only [pairing_smul_left, Lim.pairing_mixedEmbedding, hs_tr, hge]
      simp only [Rat.cast_intCast, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]
      rw [sum_mul_ite, hp]; ring
  rw [sub_eq_zero.1 hzero]
  refine (normAtPlace_sum_le K _ w _).trans ?_
  have h1 : ∀ i ∈ Finset.univ, normAtPlace w ((p i - n i) • mixedEmbedding K.K (g i))
      ≤ τ * (lo⁻¹ * ‖w.embedding (f i)‖) := by
    intro i _
    rw [normAtPlace_smul, normAtPlace_apply, hg, map_mul, map_inv₀, ← norm_embedding_eq w β,
      ← norm_embedding_eq w (f i)]
    have h2 := (hbal w.embedding).1
    have h3 : ‖w.embedding β‖⁻¹ ≤ lo⁻¹ := inv_anti₀ hlo h2
    have h4 : 0 ≤ ‖w.embedding β‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    have h5 := hτ i
    have h6 : 0 ≤ |p i - n i| := abs_nonneg _
    exact mul_le_mul h5 (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      (mul_nonneg h4 (norm_nonneg _)) (h6.trans h5)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h7 := hA2 w.embedding
  have h8 : 0 ≤ lo⁻¹ := inv_nonneg.2 hlo.le
  calc τ * (lo⁻¹ * ∑ i, ‖w.embedding (f i)‖) ≤ τ * (lo⁻¹ * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 h8) hτ0
    _ = A / lo * τ := by rw [div_eq_mul_inv]; ring

/-- The conclusion of `reduced_basis` for one ideal and one constant. -/
def RBConcl (C : ℝ) (𝔟 : FI) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → K.K), (∀ i, b i ∈ 𝔟) ∧
    (∀ i (σ : K.K →+* ℂ), ‖σ (b i)‖ ≤ C * normR K 𝔟 ^ (1 / (K.degree : ℝ))) ∧
    ∀ (φ : mixedSpace K.K) (n : ι → ℤ) (τ : ℝ), 0 ≤ τ →
      (∀ i, |pairing K φ (mixedEmbedding K.K (b i)) - n i| ≤ τ) →
      ∃ s ∈ dualA K 𝔟, ∀ w : InfinitePlace K.K,
        normAtPlace w (φ - mixedEmbedding K.K s) ≤ C * τ / normR K 𝔟 ^ (1 / (K.degree : ℝ))

variable {K} in
theorem RBConcl.mono {C C' : ℝ} (hC : C ≤ C') {𝔟 : FI} (h𝔟 : 𝔟 ≠ 0) (h : RBConcl K C 𝔟) :
    RBConcl K C' 𝔟 := by
  obtain ⟨ι, hι, b, h1, h2, h3⟩ := h
  have hN : 0 < normR K 𝔟 ^ (1 / (K.degree : ℝ)) := Real.rpow_pos_of_pos (normR_pos h𝔟) _
  refine ⟨ι, hι, b, h1, fun i σ => (h2 i σ).trans (mul_le_mul_of_nonneg_right hC hN.le),
    fun φ n τ hτ0 hτ => ?_⟩
  obtain ⟨s, hs, hsw⟩ := h3 φ n τ hτ0 hτ
  exact ⟨s, hs, fun w => (hsw w).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hτ0) hN.le)⟩

/-- **A reduced basis of an ideal lattice and its dual basis** (`cm:lem:lattice`(b), in the form
used in the proof of `cm:lem:onelattice`), uniformly in the fractional ideal `𝔟 ≠ 0`. -/
theorem reduced_basis : ∃ C : ℝ, 0 < C ∧ ∀ 𝔟 : FI, 𝔟 ≠ 0 → RBConcl K C 𝔟 := by
  have hB := one_le_balConst K
  have hd : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  obtain ⟨C, hC, hall⟩ := exists_uniform (classReps K)
    (fun 𝔞' C => ∀ β : K.K, β ≠ 0 →
      (∀ σ : K.K →+* ℂ, (balConst K)⁻¹ * prodNorm K β ^ (1 / (K.degree : ℝ)) ≤ ‖σ β‖ ∧
        ‖σ β‖ ≤ balConst K * prodNorm K β ^ (1 / (K.degree : ℝ))) →
      RBConcl K C (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞'))
    (fun 𝔞' C C' hCC' h β hβ hbal => by
      by_cases h0 : 𝔞' = 0
      · obtain ⟨ι, hι, b, h1, h2, h3⟩ := h β hβ hbal
        subst h0
        have hN : normR K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 0) = 0 := by
          unfold normR; simp
        rw [hN] at h2 h3
        rw [Real.zero_rpow (by positivity)] at h2 h3
        refine ⟨ι, hι, b, h1, fun i σ => ?_, fun φ n τ hτ0 hτ => ?_⟩
        · rw [hN, Real.zero_rpow (by positivity)]
          simpa using h2 i σ
        · rw [hN, Real.zero_rpow (by positivity)]
          obtain ⟨s, hs, hsw⟩ := h3 φ n τ hτ0 hτ
          exact ⟨s, hs, fun w => by simpa using hsw w⟩
      · exact (h β hβ hbal).mono hCC'
          (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hβ) h0))
    (fun 𝔞' h𝔞' => by
      have h0 := classReps_ne_zero K h𝔞'
      obtain ⟨C₀, hC₀, hfix⟩ := basis_fixed h0
      set m := normR K 𝔞' ^ (1 / (K.degree : ℝ)) with hm
      have hm0 : 0 < m := Real.rpow_pos_of_pos (normR_pos h0) _
      refine ⟨C₀ * balConst K * (m + 1 / m), by positivity, fun β hβ hbal => ?_⟩
      set q := prodNorm K β ^ (1 / (K.degree : ℝ)) with hq
      have hq0 : 0 < q := Real.rpow_pos_of_pos (prodNorm_pos hβ) _
      have hlo : 0 < (balConst K)⁻¹ * q := by positivity
      obtain ⟨ι, hι, b, h1, h2, h3⟩ := hfix β hβ _ _ hlo hbal
      have hN : normR K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞')
          ^ (1 / (K.degree : ℝ)) = q * m := by
        rw [normR_scale, Real.mul_rpow (prodNorm_pos hβ).le (normR_pos h0).le]
      refine ⟨ι, hι, b, h1, fun i σ => ?_, fun φ n τ hτ0 hτ => ?_⟩
      · rw [hN]
        have e : C₀ * balConst K * (m + 1 / m) * (q * m)
            = C₀ * (balConst K * q) + C₀ * balConst K * q * m ^ 2 := by
          field_simp
          ring
        rw [e]
        have : 0 ≤ C₀ * balConst K * q * m ^ 2 := by positivity
        linarith [h2 i σ]
      · obtain ⟨s, hs, hsw⟩ := h3 φ n τ hτ0 hτ
        refine ⟨s, hs, fun w => (hsw w).trans ?_⟩
        rw [hN]
        have e : C₀ * balConst K * (m + 1 / m) * τ / (q * m)
            = C₀ / ((balConst K)⁻¹ * q) * τ + C₀ * balConst K * τ / (q * m ^ 2) := by
          field_simp
        rw [e]
        have : 0 ≤ C₀ * balConst K * τ / (q * m ^ 2) := by positivity
        linarith)
  refine ⟨C, hC, fun 𝔟 h𝔟 => ?_⟩
  obtain ⟨𝔞', h𝔞', β, hβ, h𝔟eq, hbal⟩ := exists_balanced_generator K 𝔟 h𝔟
  rw [h𝔟eq]
  exact hall 𝔞' h𝔞' β hβ hbal

end
end Dich
end PartIV
end ArithmeticRigidity
