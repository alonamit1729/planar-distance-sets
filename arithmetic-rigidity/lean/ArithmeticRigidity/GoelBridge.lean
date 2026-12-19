/-
Bridge to D. Goel's Lean development: Theorem 6.1 of his manuscript (our `GoelHypothesis`)
derived from smaller inputs, using his machine-checked theorems.

Goel's code (Apache-2.0) is the lake dependency `planar_distinct_distances`, pinned in
`lakefile.toml` to the commit of his release v3
(https://github.com/david44hello/paper_few-distinct-distances-rich-lines, folder `lean/`).
From it we use

* `thm_4_10_of_props`      : his Theorem 4.10 from his Propositions 3.9 and 4.5;
* `thm_5_2_field_of_thmA1` : the first assertion of his Theorem 5.2 (every point lies in `K`);
* `rem_6_2`                : his Remark 6.2 (Theorem 6.1 from the tail bounds of Theorem 5.6).

What is not formalized anywhere, and is stated here as two `Prop`s:

* `GoelInputA` : his Propositions 3.9 and 4.5 (Price's Assertions B and C, fixed constants);
* `GoelInputB` : what `rem_6_2` consumes of his Theorems 5.2 (denominators and heights) and 5.6
                 (tail bounds for the coordinate projections).

`goelHypothesis_of_inputs : GoelInputA → GoelInputB → GoelHypothesis` has no `sorry`.
-/
import ArithmeticRigidity.Inputs
import ArithmeticRigidity.Geometry
import PlanarDistinctDistances

open PlanarDistinctDistances (DistBound BoxPt simil ConjStable Nonreal ThmA1 Prop39 Prop45)

namespace ArithmeticRigidity

/-! ## Dictionary between our definitions and Goel's -/

theorem distSet_eq_goel (P : Finset ℂ) : distSet P = PlanarDistinctDistances.distSet P := by
  classical
  ext d
  simp [distSet, PlanarDistinctDistances.distSet, Finset.mem_offDiag, and_assoc]

theorem D_eq_goel (P : Finset ℂ) : D P = PlanarDistinctDistances.D P := by
  rw [D, PlanarDistinctDistances.D, distSet_eq_goel]

/-- Our `FewDistances` is Goel's `DistBound`. -/
theorem fewDistances_iff_distBound (C : ℝ) (P : Finset ℂ) : FewDistances C P ↔ DistBound C P := by
  rw [FewDistances, DistBound, D_eq_goel]

/-- Our `intBox` is Goel's `BoxPt`. -/
theorem mem_intBox_iff_boxPt (K : IntermediateField ℚ ℂ) (R : ℝ) (z : ℂ) :
    z ∈ intBox K R ↔ BoxPt K R z := by
  have key : ∀ h : z ∈ K, IsIntegral ℤ z ↔ IsIntegral ℤ (⟨z, h⟩ : K) := fun h =>
    isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ) (x := ⟨z, h⟩)
  constructor
  · rintro ⟨h, hi, hσ⟩
    exact ⟨h, (key h).1 hi, hσ⟩
  · rintro ⟨h, hi, hσ⟩
    exact ⟨h, (key h).2 hi, hσ⟩

/-- Goel's "nonreal conjugation-stable number field" as one of our `CField`s. -/
def CField.ofGoel (K : IntermediateField ℚ ℂ)
    (h : FiniteDimensional ℚ K ∧ ConjStable K ∧ Nonreal K) : CField :=
  ⟨K, h.1, h.2.1, h.2.2⟩

/-- Our `CField` is Goel's `FiniteDimensional ∧ ConjStable ∧ Nonreal`. -/
theorem CField.goel (K : CField) : FiniteDimensional ℚ K.K ∧ ConjStable K.K ∧ Nonreal K.K :=
  ⟨K.finite, K.conj_mem, K.not_real⟩

theorem exists_cfield_iff_goel (K : IntermediateField ℚ ℂ) :
    (∃ K' : CField, K'.K = K) ↔ FiniteDimensional ℚ K ∧ ConjStable K ∧ Nonreal K :=
  ⟨by rintro ⟨K', rfl⟩; exact K'.goel, fun h => ⟨CField.ofGoel K h, rfl⟩⟩

theorem boxPt_mono {K : IntermediateField ℚ ℂ} {R R' : ℝ} {z : ℂ} (h : R ≤ R')
    (hz : BoxPt K R z) : BoxPt K R' z := by
  obtain ⟨hm, hi, hσ⟩ := hz
  exact ⟨hm, hi, fun σ => (hσ σ).trans h⟩

/-! ## The inputs -/

/-- PRICE/GOEL: Propositions 3.9 and 4.5 of Goel, i.e. Price's Assertions B and C with fixed
constants, for every distance constant `C ≥ 1` (Goel's `Prop39`, `Prop45`). -/
def GoelInputA : Prop :=
  (∀ C : ℝ, 1 ≤ C → ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → Prop39 C δ) ∧ ∀ C : ℝ, 1 ≤ C → Prop45 C

/-- The hypotheses of Goel's `rem_6_2` for a placed set `P ⊂ K`: two real coordinates `s, t`
that determine the points of `P`, a weight `W` (in the paper `W(z) = Q(z) H(z)`, denominator
times height), for every point a positive integer `q ≤ W(z)` (in the paper `q = Q(z)`) with
`q z ∈ 𝒪_K` and all conjugates of `q z` at most `q B W(z) n^{1/d}`, and the tail bound
`|π {z ∈ P : X ≤ W(z) < 2X}| ≤ √n / X²` for both coordinates `π` and all `X ≥ X₀`. -/
def ProjectionData (K : IntermediateField ℚ ℂ) (B X₀ : ℝ) (P : Finset ℂ) : Prop :=
  ∃ s t W : ℂ → ℝ,
    Set.InjOn (fun z => (s z, t z)) (↑P : Set ℂ) ∧
    (∀ z ∈ P, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ W z ∧
      BoxPt K (q * B * W z * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (q * z)) ∧
    ∀ X : ℝ, X₀ ≤ X →
      (((P.filter (fun z => X ≤ W z ∧ W z < 2 * X)).image s).card : ℝ) ≤
        Real.sqrt P.card / X ^ 2 ∧
      (((P.filter (fun z => X ≤ W z ∧ W z < 2 * X)).image t).card : ℝ) ≤
        Real.sqrt P.card / X ^ 2

/-- GOEL: Theorems 5.2 and 5.6, not formalized. The setting is that of his Section 5: a
distance constant `C ≥ 1`, a nonreal conjugation-stable number field `K ⊂ ℂ`, and core
constants `c₁ > 0`, `M`. Then there are a positive integer `f₀` (the index of his Section 5.1;
the set is replaced by `f₀ P`), constants `B`, `X₀` and `n₁` such that every `P ⊂ K` with
`n ≥ n₁` points, `D(P) ≤ C n / √(log 2n)`, and a core of at least `c₁ n` points in `𝒪_K` with
all conjugates at most `M n^{1/d}`, has, after the homothety `z ↦ f₀ z`, the coordinates,
weight and tail bounds of `ProjectionData`.

That every point of `P` lies in `K` is the first assertion of Theorem 5.2, which is
formalized (`thm_5_2_field_of_thmA1`); here it is a hypothesis. -/
def GoelInputB : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → ConjStable K → Nonreal K →
    ∀ c₁ M : ℝ, 0 < c₁ → ∃ (f₀ : ℕ) (B X₀ : ℝ) (n₁ : ℕ), 0 < f₀ ∧ 0 ≤ B ∧
      ∀ P : Finset ℂ, n₁ ≤ P.card → DistBound C P →
        c₁ * P.card ≤ ({z | z ∈ P ∧
          BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) z} : Set ℂ).ncard →
        (∀ z ∈ P, z ∈ K) →
        ProjectionData K B X₀ (P.image fun z => (f₀ : ℂ) * z)

/-! ## The derivation -/

private theorem ncard_image_sep (f : ℂ → ℂ) (hf : Function.Injective f) (P : Finset ℂ)
    (Q : ℂ → Prop) :
    ({w | w ∈ P.image f ∧ Q w} : Set ℂ).ncard = ({z | z ∈ P ∧ Q (f z)} : Set ℂ).ncard := by
  have : ({w | w ∈ P.image f ∧ Q w} : Set ℂ) = f '' {z | z ∈ P ∧ Q (f z)} := by
    ext w
    simp only [Finset.mem_image, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hQ⟩
      exact ⟨z, ⟨hz, hQ⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hQ⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hQ⟩
  rw [this, Set.ncard_image_of_injective _ hf]

/-- A property that is monotone in a real parameter and holds, for each element of a finite
set, for some value of the parameter, holds for all elements with one value. -/
private theorem exists_uniform {α : Type*} (s : Finset α) (p : α → ℝ → Prop)
    (mono : ∀ a x y, x ≤ y → p a x → p a y) (h : ∀ a ∈ s, ∃ x, p a x) :
    ∃ x, ∀ a ∈ s, p a x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨x, hx⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨y, hy⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max x y, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact mono _ _ _ (le_max_right x y) hy
    · exact mono _ _ _ (le_max_left x y) (hx b hb)

private theorem mul_left_injective_of_ne {a : ℂ} (ha : a ≠ 0) :
    Function.Injective fun z : ℂ => a * z := fun _ _ h => mul_left_cancel₀ ha h

/-- Goel's Theorem 6.1 from his Propositions 3.9 and 4.5 and the consequences of his
Theorems 5.2 and 5.6 that his Remark 6.2 uses. -/
theorem goelHypothesis_of_inputs (ha : GoelInputA) (hb : GoelInputB) : GoelHypothesis := by
  classical
  intro C hC
  obtain ⟨c₁, M, hc₁, 𝒦, hA1, -⟩ :=
    PlanarDistinctDistances.thm_4_10_of_props C hC (ha.1 C hC) (ha.2 (10 * C) (by linarith))
  obtain ⟨n₁, h52⟩ := PlanarDistinctDistances.thm_5_2_field_of_thmA1 C c₁ M hc₁ 𝒦 hA1
  have hgood := hA1.1
  refine ⟨{K : CField | K.K ∈ 𝒦}, ?_, ?_⟩
  · -- finitely many fields
    have hinj : Set.InjOn (fun K : CField => K.K) {K : CField | K.K ∈ 𝒦} := by
      rintro ⟨K, _, _, _⟩ - ⟨K', _, _, _⟩ - h
      cases h
      rfl
    exact Set.Finite.of_finite_image
      (𝒦.finite_toSet.subset (by rintro _ ⟨K, hK, rfl⟩; exact hK)) hinj
  intro ε hε _
  -- `q K x`: the conclusion for the field `K`, for placed sets, with threshold and constant `x`.
  let q : IntermediateField ℚ ℂ → ℝ → Prop := fun K x =>
    ∀ P : Finset ℂ, x ≤ P.card → DistBound C P →
      c₁ * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) z} : Set ℂ).ncard →
      (∀ z ∈ P, z ∈ K) →
      ∃ a : ℂ, a ≠ 0 ∧ (1 - ε) * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (x * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (a * z)} : Set ℂ).ncard
  have hq : ∃ x, ∀ K ∈ 𝒦, q K x := by
    apply exists_uniform
    · intro K x y hxy h P hP hD hcore hK
      obtain ⟨a, ha0, hcount⟩ := h P (hxy.trans hP) hD hcore hK
      refine ⟨a, ha0, hcount.trans ?_⟩
      have hfin : ({z | z ∈ P ∧
          BoxPt K (y * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (a * z)} : Set ℂ).Finite :=
        P.finite_toSet.subset fun z hz => hz.1
      have hsub : ({z | z ∈ P ∧ BoxPt K (x * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))
          (a * z)} : Set ℂ) ⊆ {z | z ∈ P ∧
          BoxPt K (y * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (a * z)} :=
        fun z hz => ⟨hz.1, boxPt_mono
          (mul_le_mul_of_nonneg_right hxy (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hz.2⟩
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
    · intro K hK𝒦
      obtain ⟨hfd, hconj, hnr⟩ := hgood K hK𝒦
      obtain ⟨f₀, B, X₀, nK, hf₀, hB, hdata⟩ := hb C hC K hfd hconj hnr c₁ M hc₁
      obtain ⟨m, hm, M', hrem⟩ := PlanarDistinctDistances.rem_6_2 X₀ B ε hB hε
      refine ⟨max (nK : ℝ) M', fun P hP hD hcore hPK => ?_⟩
      have hf₀' : (f₀ : ℂ) ≠ 0 := by exact_mod_cast hf₀.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hinj := mul_left_injective_of_ne hf₀'
      have hcard : (P.image fun z => (f₀ : ℂ) * z).card = P.card :=
        Finset.card_image_of_injective _ hinj
      have hnP : nK ≤ P.card := by exact_mod_cast (le_max_left _ _).trans hP
      obtain ⟨s, t, W, hst, hW, htail⟩ := hdata P hnP hD hcore hPK
      have h := @hrem K hfd (P.image fun z => (f₀ : ℂ) * z) s t W hst hW htail
      rw [ncard_image_sep _ hinj, hcard] at h
      refine ⟨m * f₀, mul_ne_zero hm' hf₀', h.trans ?_⟩
      have hfin : ({z | z ∈ P ∧ BoxPt K (max (nK : ℝ) M' *
          (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (m * f₀ * z)} : Set ℂ).Finite :=
        P.finite_toSet.subset fun z hz => hz.1
      have hsub : ({z | z ∈ P ∧ BoxPt K (M' * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))
          (m * (f₀ * z))} : Set ℂ) ⊆ {z | z ∈ P ∧ BoxPt K (max (nK : ℝ) M' *
          (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (m * f₀ * z)} := by
        intro z hz
        have h2 := hz.2
        rw [← mul_assoc] at h2
        exact ⟨hz.1, boxPt_mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h2⟩
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
  obtain ⟨x, hx⟩ := hq
  refine ⟨max n₁ ⌈x⌉₊, x, fun P hP hFD => ?_⟩
  have hD : DistBound C P := (fewDistances_iff_distBound C P).1 hFD
  obtain ⟨K, hK𝒦, γ, β, hγ, hcore, hPK⟩ := h52 P ((le_max_left _ _).trans hP) hD
  have hsim : Function.Injective (simil γ β) := fun z w h => by
    simp only [simil] at h
    exact mul_left_cancel₀ hγ (add_right_cancel h)
  have hcard : (P.image (simil γ β)).card = P.card := Finset.card_image_of_injective _ hsim
  have hD' : DistBound C (P.image (simil γ β)) := by
    have h1 : D (P.image (simil γ β)) = D P := D_image_similarity P γ β hγ
    rw [DistBound, hcard, ← D_eq_goel, h1, D_eq_goel]
    exact hD
  have hxP : x ≤ ((P.image (simil γ β)).card : ℝ) := by
    rw [hcard]
    exact (Nat.le_ceil x).trans (by exact_mod_cast (le_max_right _ _).trans hP)
  obtain ⟨a, ha0, hcount⟩ := hx K hK𝒦 (P.image (simil γ β)) hxP hD'
    (by rw [ncard_image_sep _ hsim, hcard]; exact hcore)
    (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact hPK z hz)
  rw [ncard_image_sep _ hsim, hcard] at hcount
  refine ⟨CField.ofGoel K (hgood K hK𝒦), hK𝒦, a * γ, a * β, mul_ne_zero ha0 hγ,
    P.filter (fun z => BoxPt K (x * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))
      (a * simil γ β z)), Finset.filter_subset _ _, ?_, ?_⟩
  · have hset : ({z | z ∈ P ∧ BoxPt K (x * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))
        (a * simil γ β z)} : Set ℂ) = ↑(P.filter (fun z =>
          BoxPt K (x * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (a * simil γ β z))) := by
      ext z
      simp
    rw [hset, Set.ncard_coe_finset] at hcount
    exact hcount
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    rw [mem_intBox_iff_boxPt]
    have he : a * γ * z + a * β = a * simil γ β z := by simp only [simil]; ring
    rw [he]
    exact hz'

/-! ## The inputs as assumed theorems -/

/-- PRICE/GOEL: Propositions 3.9 and 4.5 of Goel, i.e. Price's Assertions B and C with fixed
constants. Not proved here. -/
theorem goel_inputs_a : GoelInputA := by
  sorry

/-- GOEL: Theorems 5.2 and 5.6, not formalized. -/
theorem goel_inputs_b : GoelInputB := by
  sorry

/-- Goel's Theorem 6.1, from `goel_inputs_a` and `goel_inputs_b`. Same statement as
`goel_structure_theorem` in `Inputs.lean`. -/
theorem goel_structure_theorem : GoelHypothesis :=
  goelHypothesis_of_inputs goel_inputs_a goel_inputs_b

end ArithmeticRigidity
