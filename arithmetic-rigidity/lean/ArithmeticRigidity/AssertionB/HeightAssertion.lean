/-
The height assertion of Section 21.2 of Price's manuscript (Hexagon 2612.03581v1), from the
elimination estimates (19.1) and (19.2).

"We claim that a similarity over `K` puts `1 − o(1)` of the points in `𝒪_K` with log absolute
values at every embedding at most `exp(L^ξ)`.
  Order the widths decreasingly and divide by `β₁`, so `β₁ = 1`. By counting the possible point
representations in (21.3) we have `r ≥ 1`, `log M₁ ≥ L^{0.9}` for large `L`." (Section 21.2)

"Take a base point with `1 − o(1)` of the points good partners. [...] Multiply all these
displacements by the product of their clearing integers. [...] Translation by the base point and
this scaling prove the height assertion under (21.3)." (Section 21.3)

* `card_le_of_cover`, `cover_bounds`: the sizes in a covering (21.3); the largest half-width is
  at least `e^{√L}` (the manuscript has `log M₁ ≥ L^{0.9}`; `√L` is enough here).
* `PairMultipliers`: the conclusion of `exists_pair_multipliers`, as a statement.
* `heights_normalized`: the height assertion when the generator of the largest width is
  `β_{j₁} = 1`.
* `heightsFromCover_of_estimates`: **the height assertion** (`HeightsFromCover` of
  `HeightCompression.lean`) from `SmallSolutions` ((19.2)) and `EliminationEstimate` ((19.1)),
  with the bound of Guth and Katz (a theorem of this library): divide by the generator of the
  largest width, and use that a similarity does not change the number of distances.
* `exists_compressed_of_estimates`: Proposition 21.1 with Section 21.5, on the theorem of
  Sanders, Proposition 18.1 (`SmallDifferenceSets`) and the two estimates.
-/
import ArithmeticRigidity.AssertionB.HeightsOfPairs
import ArithmeticRigidity.AssertionB.HeightConditions
import ArithmeticRigidity.AssertionB.HeightCompression
import ArithmeticRigidity.AssertionB.GuthKatzBound
import ArithmeticRigidity.Geometry

open Finset Module NumberField ComplexConjugate
open scoped Pointwise

namespace ArithmeticRigidity.AssertionB

open ArithmeticRigidity

section Cover

variable {K : Type*} [Field K] [DecidableEq K] {r : ℕ} {P A : Finset K} {β : Fin r → K}
  {M : Fin r → ℕ}

/-- The size of a covered set: `|P| ≤ |A| ∏ (2M_i + 1)`. -/
theorem card_le_of_cover (h : P ⊆ A + prog β M) :
    (#P : ℝ) ≤ #A * ∏ i, (2 * (M i : ℝ) + 1) := by
  have k1 : #P ≤ #A * #(prog β M) := (card_le_card h).trans card_add_le
  have k2 : #(prog β M) ≤ ∏ i, (2 * M i + 1) := card_image_le.trans (card_intBox M).le
  have k3 : #P ≤ #A * ∏ i, (2 * M i + 1) := k1.trans (Nat.mul_le_mul_left _ k2)
  exact_mod_cast k3

omit [Field K] [DecidableEq K] in
/-- `2|A| ≤ e^Y` from `log(2|A|) ≤ Y`. -/
theorem two_mul_card_le_exp {Y : ℝ} (h : Real.log (2 * #A) ≤ Y) : (2 * #A : ℝ) ≤ Real.exp Y := by
  rcases Nat.eq_zero_or_pos #A with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero]
    exact (Real.exp_pos _).le
  · have hpos : (0 : ℝ) < 2 * #A := by positivity
    calc (2 * #A : ℝ) = Real.exp (Real.log (2 * #A)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h

set_option maxHeartbeats 1000000 in
/-- **The sizes in a covering (21.3).** For `2n = e^L` and `μ ≥ 1` with `3L ≤ e^L` and
`μ(√L + 3) ≤ L`: `2|A| ≤ e^μ`, every `2M_j ≤ e^{2L}`, `2 + ∑ 2M_j ≤ e^{3L}`, the largest
half-width is at least `e^{√L}` ("By counting the possible point representations in (21.3) we
have r ≥ 1, log M1 ≥ L^0.9 for large L"), and the box `[−2M, 2M]` has at most `e^{2μ} n`
points. -/
theorem cover_bounds {μ L : ℝ} (hcov : CoverHyp P β M A μ) (hn : 2 * (#P : ℝ) = Real.exp L)
    (hμ1 : 1 ≤ μ) (hc5 : 3 * L ≤ Real.exp L) (hL : 3 ≤ L) (hc16 : μ * (√L + 3) ≤ L)
    {j₁ : Fin r} (hmax : ∀ j, M j ≤ M j₁) :
    (2 * #A : ℝ) ≤ Real.exp μ ∧ (∀ j, (2 * M j : ℝ) ≤ Real.exp (2 * L)) ∧
    2 + ∑ j, (2 * M j : ℝ) ≤ Real.exp (3 * L) ∧ Real.exp √L ≤ M j₁ ∧
    (#(intBox fun j => 2 * M j) : ℝ) ≤ Real.exp (2 * μ) * #P := by
  have hμL : μ ≤ L := by nlinarith [Real.sqrt_nonneg L]
  have hA2 : (2 * #A : ℝ) ≤ Real.exp μ := two_mul_card_le_exp hcov.offsets
  have hprod_pos : 0 < ∏ i, (2 * M i + 1) := Finset.prod_pos (fun i _ => by omega)
  have hsingle : ∀ j, (2 * (M j : ℝ) + 1) ≤ ∏ i, (2 * (M i : ℝ) + 1) := by
    intro j
    have := Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem (fun i => 2 * M i + 1) (mem_univ j))
    exact_mod_cast this
  have hnexp : (#P : ℝ) * Real.exp μ ≤ Real.exp (2 * L) / 2 := by
    have k1 : Real.exp μ ≤ Real.exp L := Real.exp_le_exp.2 hμL
    have e : Real.exp (2 * L) = Real.exp L * Real.exp L := by rw [← Real.exp_add]; ring_nf
    have hP : (#P : ℝ) = Real.exp L / 2 := by linarith
    rw [e, hP]
    have := Real.exp_pos L
    nlinarith
  have hMle : ∀ j, (2 * M j : ℝ) ≤ Real.exp (2 * L) := fun j => by
    have := (hsingle j).trans (hcov.widths.trans hnexp)
    have := Real.exp_pos (2 * L)
    linarith
  refine ⟨hA2, hMle, ?_, ?_, ?_⟩
  · have hS : ∑ j, (2 * M j : ℝ) ≤ r * Real.exp (2 * L) := by
      calc ∑ j, (2 * M j : ℝ) ≤ ∑ _j : Fin r, Real.exp (2 * L) :=
            Finset.sum_le_sum fun j _ => hMle j
        _ = r * Real.exp (2 * L) := by simp
    have hr : (r : ℝ) ≤ L := hcov.rank.trans hμL
    have e : Real.exp (3 * L) = Real.exp L * Real.exp (2 * L) := by
      rw [← Real.exp_add]; ring_nf
    have k : (r : ℝ) * Real.exp (2 * L) ≤ L * Real.exp (2 * L) :=
      mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    have k2 : 3 * L * Real.exp (2 * L) ≤ Real.exp L * Real.exp (2 * L) :=
      mul_le_mul_of_nonneg_right hc5 (Real.exp_pos _).le
    have k3 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
    have k4 : 2 ≤ L * Real.exp (2 * L) := by nlinarith
    rw [e]
    linarith
  · have hcard := card_le_of_cover hcov.cover
    have k3 : ∏ i, (2 * (M i : ℝ) + 1) ≤ (2 * (M j₁ : ℝ) + 1) ^ r := by
      calc ∏ i, (2 * (M i : ℝ) + 1) ≤ ∏ _i : Fin r, (2 * (M j₁ : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by
              have : (M i : ℝ) ≤ M j₁ := by exact_mod_cast hmax i
              linarith)
        _ = (2 * (M j₁ : ℝ) + 1) ^ r := by simp
    have hbase : 0 < 2 * (M j₁ : ℝ) + 1 := by positivity
    have hexp : Real.exp L ≤ Real.exp μ * (2 * (M j₁ : ℝ) + 1) ^ r := by
      rw [← hn]
      have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
      calc 2 * (#P : ℝ) ≤ 2 * (#A * (2 * (M j₁ : ℝ) + 1) ^ r) := by
            have := mul_le_mul_of_nonneg_left k3 hA0
            linarith
        _ = (2 * #A) * (2 * (M j₁ : ℝ) + 1) ^ r := by ring
        _ ≤ Real.exp μ * (2 * (M j₁ : ℝ) + 1) ^ r :=
            mul_le_mul_of_nonneg_right hA2 (by positivity)
    have hlog : L ≤ μ + r * Real.log (2 * M j₁ + 1) := by
      have := Real.log_le_log (Real.exp_pos L) hexp
      rwa [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_pow] at this
    have hlog1 : 0 ≤ Real.log (2 * (M j₁ : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ M j₁ := Nat.cast_nonneg _
      linarith)
    have hrμ : (r : ℝ) * Real.log (2 * M j₁ + 1) ≤ μ * Real.log (2 * M j₁ + 1) :=
      mul_le_mul_of_nonneg_right hcov.rank hlog1
    have k : √L + 2 ≤ Real.log (2 * (M j₁ : ℝ) + 1) := by
      by_contra hcon
      have hlt := not_le.1 hcon
      have : μ * Real.log (2 * M j₁ + 1) < μ * (√L + 2) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      linarith
    have k' : Real.exp (√L + 2) ≤ 2 * (M j₁ : ℝ) + 1 := by
      calc Real.exp (√L + 2) ≤ Real.exp (Real.log (2 * M j₁ + 1)) := Real.exp_le_exp.2 k
        _ = 2 * M j₁ + 1 := Real.exp_log hbase
    rw [Real.exp_add] at k'
    have e1 : 1 ≤ Real.exp √L := Real.one_le_exp (Real.sqrt_nonneg _)
    have k'' : 5 * Real.exp √L ≤ Real.exp √L * Real.exp 2 := by
      have := mul_le_mul_of_nonneg_left five_le_exp_two (Real.exp_pos √L).le
      linarith
    linarith
  · rw [card_intBox]
    push_cast
    have h2r : (2 : ℝ) ^ r ≤ Real.exp μ := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ r ≤ Real.exp 1 ^ r := pow_le_pow_left₀ (by norm_num) h2e r
        _ = Real.exp r := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ Real.exp μ := Real.exp_le_exp.2 hcov.rank
    calc ∏ i, (2 * (2 * (M i : ℝ)) + 1) ≤ ∏ i, (2 * (2 * (M i : ℝ) + 1)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by linarith)
      _ = 2 ^ r * ∏ i, (2 * (M i : ℝ) + 1) := by rw [Finset.prod_mul_distrib]; simp
      _ ≤ Real.exp μ * (#P * Real.exp μ) :=
          mul_le_mul h2r hcov.widths (by positivity) (by positivity)
      _ = Real.exp (2 * μ) * #P := by rw [show 2 * μ = μ + μ by ring, Real.exp_add]; ring

end Cover

/-- The conclusion of `exists_pair_multipliers` for the constants `Cz`, `Cm`, `L₀` and the
exponent `τ`. -/
def PairMultipliers (Cz Cm L₀ τ : ℝ) : Prop :=
  ∀ L ≥ L₀, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK : ConjStable K)
    (k : IntermediateField ℚ K) {hk : ℝ},
    (∀ z : K, IsIntegral ℤ z → (∀ ρ : K →+* ℂ, ‖ρ z‖ ≤ Real.exp hk) → z ∈ k) →
    (finrank ℚ k : ℝ) ≤ 200 * Real.log L ^ 2 →
    ∀ {J : Type} [Fintype J] [DecidableEq J] (ω : Basis J ℚ k), (∀ j, IsIntegral ℤ (ω j)) →
    ∀ {Gω : ℝ}, 1 ≤ Gω → (∀ j (σ : k →+* ℂ), ‖σ (ω j)‖ ≤ Gω) →
    ∀ {r : ℕ} (β : Fin r → K) (M : Fin r → ℕ) (Lg : Finset (Fin r)) (j₁ : Fin r) (s t : K)
      {hg h₀ G η Λmax : ℝ},
    β j₁ = 1 → j₁ ∈ Lg → (r : ℝ) ≤ L ^ (τ / 10) →
    (∀ j ∈ Lg, Real.exp (L ^ τ) ≤ 2 * M j) → (∀ j, (2 * M j : ℝ) ≤ Real.exp (2 * L)) →
    0 ≤ h₀ → 1 ≤ G →
    (∀ h : ℝ, h₀ ≤ h →
      h ≤ h₀ * G ^ (Fintype.card (CmpIdx r) + Fintype.card (CmpIdx r) ^ 2) →
      PairLevel Cz Cm L τ hk hg η (finrank ℚ k) (Fintype.card (CmpIdx r)) (Fintype.card J) Gω
        (∑ j, (2 * M j : ℝ)) (M j₁) h G) →
    2 * Fintype.card (CmpIdx r) * elimCount Cm (Fintype.card (CmpIdx r) * Fintype.card J) /
        Real.exp (L ^ τ) + Real.exp (-(L ^ (τ / 8)) / 2) ≤ η →
    2 * Fintype.card (CmpIdx r) * elimCount Cm (Fintype.card (CmpIdx r) * Fintype.card J) *
        (∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ)) ^ 2 * Real.exp (9 * L ^ τ) ≤ Λmax →
    ∃ Es Et : Finset (Fin r → ℤ),
      (#Es : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧ (#Et : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧
      ∃ Λ : Finset K, (#Λ : ℝ) ≤ Λmax ∧
        ∀ x ∈ intBox (fun j => 2 * M j), x ∉ Es → ∀ y ∈ intBox (fun j => 2 * M j), y ∉ Et →
          BadDisp β Lg hg s x → BadDisp β Lg hg t y →
          disp β s t false x * conjRing K hK (disp β s t false x) =
            disp β s t true y * conjRing K hK (disp β s t true y) →
          ∃ u ∈ Λ, disp β s t true y = u * disp β s t false x ∨
            disp β s t true y = u * conjRing K hK (disp β s t false x)

/-- The number of listed elements of one comparison: `|CmpIdx r| = 2(r + 2)`. -/
theorem card_cmpIdx (r : ℕ) : Fintype.card (CmpIdx r) = 2 * (r + 2) := by
  simp [CmpIdx, Fintype.card_prod, Fintype.card_sum]

set_option maxHeartbeats 4000000 in
/-- **The height assertion for a normalized covering**: `β_{j₁} = 1` for a largest half-width
`M_{j₁}`, at `L = log 2n` satisfying the conditions `HeightArith`. -/
theorem heights_normalized {Cz Cm CG C ξ ε L L₀ : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (hCm : 0 ≤ Cm)
    (hCG : 0 ≤ CG) (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG)
    (hpm : PairMultipliers Cz Cm L₀ (ξ / 4)) (hA : HeightArith Cz Cm CG C ξ ε L) (hL₀ : L₀ ≤ L)
    {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ConjStable K) {P A : Finset K} {r : ℕ}
    {β : Fin r → K} {M : Fin r → ℕ} (hn : 2 * (#P : ℝ) = Real.exp L)
    (hdeg : (finrank ℚ K : ℝ) ≤ 200 * Real.log L ^ 2)
    (hD : FewDistances C (P.image (algebraMap K ℂ)))
    (hcov : CoverHyp P β M A (L ^ (ξ / 10000))) (j₁ : Fin r) (hβ : β j₁ = 1)
    (hmax : ∀ j, M j ≤ M j₁) :
    ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ a b : K, a ≠ 0 ∧ ∀ z ∈ V, IsIntegral ℤ (a * z + b) ∧
      ∀ σ : K →+* ℂ, Real.posLog ‖σ (a * z + b)‖ ≤ Real.exp (L ^ ξ) := by
  have hL : 3 ≤ L := hA.hL
  have hL0 : 0 < L := by linarith
  have hμ1 : 1 ≤ L ^ (ξ / 10000) := hA.hμ
  obtain ⟨hA2, hMle, hSb, hM₁, hbox⟩ := cover_bounds hcov hn hμ1 hA.c5 hL hA.c16 hmax
  -- the number of listed elements
  set m := Fintype.card (CmpIdx r) with hm_def
  have hm : m = 2 * (r + 2) := card_cmpIdx r
  have hm1 : 1 ≤ m := by omega
  have hmμ : (m : ℝ) ≤ 6 * L ^ (ξ / 10000) := by
    rw [hm]
    push_cast
    linarith [hcov.rank]
  -- the coefficient field of Section 19.2
  have ha0 : 0 ≤ L ^ (ξ / 80) := Real.rpow_nonneg hL0.le _
  obtain ⟨j, hj, hcf⟩ := exists_coefficientField K (L ^ (ξ / 80)) ha0
  set x : ℝ := 2 ^ j with hx_def
  set H := Real.exp (x * L ^ (ξ / 80)) with hH_def
  have hH0 : 0 ≤ H := (Real.exp_pos _).le
  set k := smallField K H with hk_def
  obtain ⟨J, _, _, ω, hωint, hωG⟩ := exists_small_basis K hH0
  have hJ : Fintype.card J = finrank ℚ k := (Module.finrank_eq_card_basis ω).symm
  set d := finrank ℚ k with hd_def
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hdK : (d : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_subfield_le k
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hxd : x ≤ finrank ℚ K := by rw [hx_def]; exact_mod_cast hj
  have hclosed : ∀ z : K, IsIntegral ℤ z → (∀ ρ : K →+* ℂ, ‖ρ z‖ ≤ Real.exp (H ^ 2)) →
      z ∈ k := by
    intro z hz hρ
    apply hcf z
    refine ⟨1, le_rfl, ?_, ?_, ?_⟩
    · simp only [Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · simpa using hz
    · intro σ
      simpa using hρ σ
  -- the long indices
  set Lg : Finset (Fin r) := univ.filter (fun j => Real.exp (L ^ (ξ / 4)) ≤ 2 * M j) with hLg
  have hj₁ : j₁ ∈ Lg := by
    rw [hLg, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have := Real.exp_le_exp.2 hA.hτ
    have : (0 : ℝ) ≤ M j₁ := Nat.cast_nonneg _
    linarith
  have hshort : ∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ) ≤
      Real.exp (L ^ (ξ / 10000) * (2 + L ^ (ξ / 4))) := by
    have hle : ∀ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ) ≤
        Real.exp (2 + L ^ (ξ / 4)) := by
      intro j hj
      have hjL : j ∉ Lg := (mem_filter.1 hj).2
      have hlt : (2 * M j : ℝ) < Real.exp (L ^ (ξ / 4)) :=
        not_le.1 fun h => hjL (mem_filter.2 ⟨mem_univ _, h⟩)
      have h1 : 1 ≤ Real.exp (L ^ (ξ / 4)) := Real.one_le_exp (by positivity)
      have h5 := mul_le_mul_of_nonneg_right five_le_exp_two (Real.exp_pos (L ^ (ξ / 4))).le
      rw [Real.exp_add]
      linarith
    calc ∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ) ≤
          ∏ _j ∈ univ.filter (· ∉ Lg), Real.exp (2 + L ^ (ξ / 4)) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hle
      _ = Real.exp (2 + L ^ (ξ / 4)) ^ #(univ.filter (· ∉ Lg)) := Finset.prod_const _
      _ ≤ Real.exp (2 + L ^ (ξ / 4)) ^ r :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity))
            ((card_filter_le _ _).trans (by simp))
      _ = Real.exp (r * (2 + L ^ (ξ / 4))) := by rw [Real.exp_natCast_mul]
      _ ≤ Real.exp (L ^ (ξ / 10000) * (2 + L ^ (ξ / 4))) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcov.rank (by positivity))
  -- the level conditions
  obtain ⟨hlev, hel, hη⟩ := pairLevel_of_heightArith hA hCm (d := d) (m := m) (M₁ := M j₁)
    (dK := (finrank ℚ K : ℝ)) (x := x) (S := ∑ j, (2 * M j : ℝ)) hd1 hdK hdeg hm1 hmμ hx1 hxd
    (by positivity) hSb hM₁ (by linarith [hMle j₁])
  set hg := 3 * Real.exp (2 * L ^ (ξ / 160)) * (Real.exp (L ^ (ξ / 160)) * H *
    Real.exp (5 * L ^ (ξ / 160)) ^ (m + m ^ 2)) with hhg
  set η := Real.exp (-(L ^ (ξ / 4 / 8)) / 4) with hη_def
  set E := 2 * m * elimCount Cm (m * Fintype.card J) with hE_def
  set Λmax := E * (∏ j ∈ univ.filter (· ∉ Lg), (4 * M j + 1 : ℝ)) ^ 2 *
    Real.exp (9 * L ^ (ξ / 4)) with hΛ_def
  have hE0 : 0 ≤ E := by rw [hE_def]; unfold elimCount; positivity
  have hEφ : E ≤ Real.exp (L ^ (ξ / 160)) := by rw [hE_def, hJ]; exact hel
  have hΛ0 : 0 ≤ Λmax := by positivity
  have hΛ : Λmax ≤ Real.exp (L ^ (2 * (ξ / 4))) := by
    calc Λmax ≤ Real.exp (L ^ (ξ / 160)) *
          Real.exp (L ^ (ξ / 10000) * (2 + L ^ (ξ / 4))) ^ 2 * Real.exp (9 * L ^ (ξ / 4)) :=
          mul_le_mul (mul_le_mul hEφ (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
            hshort 2) (sq_nonneg _) (Real.exp_pos _).le) le_rfl (Real.exp_pos _).le
            (by positivity)
      _ = Real.exp (L ^ (ξ / 160) + (2 : ℕ) * (L ^ (ξ / 10000) * (2 + L ^ (ξ / 4))) +
          9 * L ^ (ξ / 4)) := exp_mul_pow_mul_exp _ _ _ _
      _ ≤ Real.exp (L ^ (2 * (ξ / 4))) := Real.exp_le_exp.2 (by push_cast; linarith [hA.c11])
  -- one comparison for every pair of offsets
  have hdk : (finrank ℚ k : ℝ) ≤ 200 * Real.log L ^ 2 := hdK.trans hdeg
  have hrτ : (r : ℝ) ≤ L ^ (ξ / 4 / 10) :=
    hcov.rank.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hlev' : ∀ h : ℝ, Real.exp (L ^ (ξ / 160)) * H ≤ h →
      h ≤ Real.exp (L ^ (ξ / 160)) * H * Real.exp (5 * L ^ (ξ / 160)) ^ (m + m ^ 2) →
      PairLevel Cz Cm L (ξ / 4) (H ^ 2) hg η (finrank ℚ k) m (Fintype.card J)
        (Real.exp (2 * finrank ℚ K * H)) (∑ j, (2 * M j : ℝ)) (M j₁) h
        (Real.exp (5 * L ^ (ξ / 160))) := by
    intro h h1 h2
    rw [hJ]
    exact hlev h h1 h2
  have hη' : 2 * m * elimCount Cm (m * Fintype.card J) / Real.exp (L ^ (ξ / 4)) +
      Real.exp (-(L ^ (ξ / 4 / 8)) / 2) ≤ η := by
    rw [hJ]
    exact hη
  have hpairs : ∀ s t : K, ∃ Es Et : Finset (Fin r → ℤ),
      (#Es : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧ (#Et : ℝ) ≤ η * #(intBox fun j => 2 * M j) ∧
      ∃ Λ : Finset K, (#Λ : ℝ) ≤ Λmax ∧
        ∀ x ∈ intBox (fun j => 2 * M j), x ∉ Es → ∀ y ∈ intBox (fun j => 2 * M j), y ∉ Et →
          BadDisp β Lg hg s x → BadDisp β Lg hg t y →
          disp β s t false x * conjRing K hK (disp β s t false x) =
            disp β s t true y * conjRing K hK (disp β s t true y) →
          ∃ u ∈ Λ, disp β s t true y = u * disp β s t false x ∨
            disp β s t true y = u * conjRing K hK (disp β s t false x) := fun s t =>
    hpm L hL₀ K hK k hclosed hdk ω hωint (Real.one_le_exp (by positivity)) hωG β M Lg j₁ s t hβ
      hj₁ hrτ (fun j hj => (mem_filter.1 hj).2) hMle (by positivity)
      (Real.one_le_exp (by positivity)) hlev' hη' le_rfl
  -- the bad segments
  have hP' : (#P : ℝ) = Real.exp L / 2 := by linarith
  have hP : P.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #P := by rw [hP']; positivity
    exact_mod_cast this
  set T : ℝ := (#P : ℝ) * Real.exp (-(L ^ (3 * (ξ / 4)))) with hT_def
  have hT : 2 ≤ T := by
    have e : Real.exp L / 2 * Real.exp (-(L ^ (3 * (ξ / 4)))) =
        Real.exp (L + -(L ^ (3 * (ξ / 4)))) / 2 := by rw [Real.exp_add]; ring
    rw [hT_def, hP', e]
    have : Real.exp 2 ≤ Real.exp (L + -(L ^ (3 * (ξ / 4)))) :=
      Real.exp_le_exp.2 (by linarith [hA.c12])
    linarith [five_le_exp_two]
  have hTn : T ≤ #P := by
    rw [hT_def]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := Real.rpow_nonneg hL0.le (3 * (ξ / 4))
    linarith
  have hAA : (#(A - A) : ℝ) ^ 2 ≤ Real.exp (4 * L ^ (ξ / 10000)) / 16 := by
    have k1 : (#(A - A) : ℝ) ≤ #A * #A := by exact_mod_cast card_sub_le
    have k2 : (#A : ℝ) ≤ Real.exp (L ^ (ξ / 10000)) / 2 := by linarith
    have k3 : (#(A - A) : ℝ) ≤ (Real.exp (L ^ (ξ / 10000)) / 2) ^ 2 :=
      k1.trans (by rw [sq]; exact mul_le_mul k2 k2 (Nat.cast_nonneg _) (by positivity))
    calc (#(A - A) : ℝ) ^ 2 ≤ ((Real.exp (L ^ (ξ / 10000)) / 2) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) k3 2
      _ = Real.exp (4 * L ^ (ξ / 10000)) / 16 := by
          rw [show 4 * L ^ (ξ / 10000) = ((4 : ℕ) : ℝ) * L ^ (ξ / 10000) by norm_num,
            Real.exp_natCast_mul]
          ring
  have hι : #(P.image (algebraMap K ℂ)) = #P :=
    card_image_of_injective _ (algebraMap K ℂ).injective
  have hDd : (D (P.image (algebraMap K ℂ)) : ℝ) ≤ C * #P / √L := by
    have h := hD
    unfold FewDistances at h
    rw [hι, hn, Real.log_exp] at h
    exact h
  have hbound := badBound_of_heightArith hA hε hCG hn hAA (Nat.cast_nonneg _) hbox hΛ0 hΛ
    (Nat.cast_nonneg _) hDd
  obtain ⟨V, hVP, hVcard, z₀, -, Dn, hD1, hDle, hV⟩ :=
    heights_of_pairs hK Lg (by positivity) hcov.cover hpairs hCG hGK hT hTn hbound hP
  -- the final heights
  have hN : ((#A ^ 2 * #((intBox fun j => 2 * M j).image (shortPart Lg)) + r : ℕ) : ℝ) + 1 ≤
      2 * Real.exp (4 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * L ^ (ξ / 4)) := by
    push_cast
    have k1 : (#A : ℝ) ^ 2 ≤ (Real.exp (L ^ (ξ / 10000)) / 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    have k2 : (#((intBox fun j => 2 * M j).image (shortPart Lg)) : ℝ) ≤
        Real.exp (L ^ (ξ / 10000) * (2 + L ^ (ξ / 4))) :=
      (card_image_shortPart_le M Lg).trans hshort
    have k3 := mul_le_mul k1 k2 (Nat.cast_nonneg _) (by positivity)
    have e1 : Real.exp (L ^ (ξ / 10000)) ^ 2 = Real.exp (2 * L ^ (ξ / 10000)) := by
      rw [← Real.exp_natCast_mul]; norm_num
    have e : (Real.exp (L ^ (ξ / 10000)) / 2) ^ 2 *
        Real.exp (L ^ (ξ / 10000) * (2 + L ^ (ξ / 4))) =
        Real.exp (4 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * L ^ (ξ / 4)) / 4 := by
      rw [div_pow, e1, div_mul_eq_mul_div, ← Real.exp_add]
      have : 2 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * (2 + L ^ (ξ / 4)) =
          4 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * L ^ (ξ / 4) := by ring
      rw [this]
      norm_num
    rw [e] at k3
    have k4 : (r : ℝ) + 1 ≤ Real.exp (4 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * L ^ (ξ / 4)) := by
      have h1 := Real.add_one_le_exp (L ^ (ξ / 10000))
      have h2 : Real.exp (L ^ (ξ / 10000)) ≤
          Real.exp (4 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * L ^ (ξ / 4)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_nonneg (zero_le_one.trans hμ1) (Real.rpow_nonneg hL0.le (ξ / 4))
        linarith
      linarith [hcov.rank]
    have := Real.exp_pos (4 * L ^ (ξ / 10000) + L ^ (ξ / 10000) * L ^ (ξ / 4))
    linarith
  refine ⟨V, hVP, hVcard, (Dn : K), -((Dn : K) * z₀), Nat.cast_ne_zero.2 (by omega),
    fun z hz => ?_⟩
  obtain ⟨hint, hσ⟩ := hV z hz
  have e : (Dn : K) * z + -((Dn : K) * z₀) = (Dn : K) * (z - z₀) := by ring
  rw [e]
  exact ⟨hint, fun σ => posLog_le_of_heightArith hA hdeg hmμ hxd hN (by positivity) hSb hDle
    (norm_nonneg _) (hσ σ)⟩

set_option maxHeartbeats 1000000 in
/-- **The height assertion of Section 21.2** (`HeightsFromCover`), from the two elimination
estimates `SmallSolutions` ((19.2)) and `EliminationEstimate` ((19.1)) and the bound of Guth and
Katz. -/
theorem heightsFromCover_of_estimates (hS : SmallSolutions) (hE : EliminationEstimate) :
    HeightsFromCover := by
  intro C ξ ε hξ hξ1 hε
  obtain ⟨Cz, Cm, L₀, hCm, hpm⟩ := exists_pair_multipliers hS hE (τ := ξ / 4) (by positivity)
  obtain ⟨CG, hCG, hGK⟩ := GuthKatzBridge.guthKatz_richMotions
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1
    ((eventually_heightArith Cz Cm CG C hξ hξ1 hε).and (Filter.eventually_ge_atTop L₀))
  refine ⟨⌈Real.exp (max L₁ 0)⌉₊ + 1, fun K _ P r β M A hnP hK hdeg hD hcov => ?_⟩
  have hP1 : (⌈Real.exp (max L₁ 0)⌉₊ : ℝ) + 1 ≤ #P := by exact_mod_cast hnP
  have hP0 : (0 : ℝ) < #P := by
    have := Nat.cast_nonneg (α := ℝ) ⌈Real.exp (max L₁ 0)⌉₊
    linarith
  set L := Real.log (2 * #P) with hL_def
  have hn : 2 * (#P : ℝ) = Real.exp L := (Real.exp_log (by positivity)).symm
  have hLL₁ : L₁ ≤ L := by
    have k1 : Real.exp (max L₁ 0) ≤ 2 * #P := by
      have := Nat.le_ceil (Real.exp (max L₁ 0))
      linarith
    have k2 : max L₁ 0 ≤ L := by
      rw [hL_def, ← Real.log_exp (max L₁ 0)]
      exact Real.log_le_log (Real.exp_pos _) k1
    exact (le_max_left _ _).trans k2
  obtain ⟨hA, hL₀⟩ := hL₁ L hLL₁
  have hμL : L ^ (ξ / 10000) < L := by
    have h1 := hA.c16
    have h2 := hA.hμ
    have := Real.sqrt_nonneg L
    nlinarith
  -- `r ≥ 1`
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      subst h
      have hcard := card_le_of_cover hcov.cover
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hcard
      have hA2 := two_mul_card_le_exp hcov.offsets
      have : Real.exp L ≤ Real.exp (L ^ (ξ / 10000)) := by rw [← hn]; linarith
      have := Real.exp_le_exp.1 this
      linarith
    · exact h
  -- a largest width, and the normalization `β_{j₁} = 1`
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_max_image univ M ⟨⟨0, hr⟩, mem_univ _⟩
  set c := β j₁ with hc_def
  have hc : c ≠ 0 := hcov.ne_zero j₁
  have hfinj : Function.Injective fun z : K => c⁻¹ * z := mul_right_injective₀ (inv_ne_zero hc)
  set P' := P.image fun z => c⁻¹ * z with hP'_def
  set A' := A.image fun z => c⁻¹ * z with hA'_def
  set β' : Fin r → K := fun i => c⁻¹ * β i with hβ'_def
  have hP' : #P' = #P := card_image_of_injective _ hfinj
  have hA' : #A' = #A := card_image_of_injective _ hfinj
  have hcov' : CoverHyp P' β' M A' (L ^ (ξ / 10000)) := by
    refine ⟨hcov.one_le, fun i => mul_ne_zero (inv_ne_zero hc) (hcov.ne_zero i), ?_, hcov.rank,
      ?_, ?_⟩
    · intro z' hz'
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hz'
      obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.1 (hcov.cover hz)
      obtain ⟨xv, hxv, rfl⟩ := mem_prog.1 hy
      refine mem_add.2 ⟨c⁻¹ * a, mem_image_of_mem _ ha, ∑ i, (xv i : K) * β' i,
        mem_prog.2 ⟨xv, hxv, rfl⟩, ?_⟩
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hβ'_def]; ring
    · rw [hA']
      exact hcov.offsets
    · rw [hP']
      exact hcov.widths
  have hι : ∀ Q : Finset K, #(Q.image (algebraMap K ℂ)) = #Q := fun Q =>
    card_image_of_injective _ (algebraMap K ℂ).injective
  have hc' : algebraMap K ℂ c⁻¹ ≠ 0 := (map_ne_zero (algebraMap K ℂ)).2 (inv_ne_zero hc)
  have himg : P'.image (algebraMap K ℂ) =
      (P.image (algebraMap K ℂ)).image fun w => algebraMap K ℂ c⁻¹ * w + 0 := by
    rw [hP'_def, Finset.image_image, Finset.image_image]
    congr 1
    funext z
    simp [map_mul]
  have hD' : FewDistances C (P'.image (algebraMap K ℂ)) := by
    have hDeq : D (P'.image (algebraMap K ℂ)) = D (P.image (algebraMap K ℂ)) := by
      rw [himg, D_image_similarity _ _ _ hc']
    unfold FewDistances at hD ⊢
    rw [hDeq, hι P', hP', ← hι P]
    exact hD
  have hβ' : β' j₁ = 1 := inv_mul_cancel₀ hc
  obtain ⟨V', hV'P, hV'card, a', b', ha', hV'⟩ := heights_normalized hξ hε hCm hCG hGK hpm hA hL₀
    hK (P := P') (A := A') (β := β') (M := M) (by rw [hP']; exact hn) hdeg hD' hcov' j₁ hβ'
    (fun j => hj₁ j (mem_univ _))
  have hcinj : Function.Injective fun z : K => c * z := mul_right_injective₀ hc
  refine ⟨V'.image fun z => c * z, ?_, ?_, a' * c⁻¹, b', mul_ne_zero ha' (inv_ne_zero hc), ?_⟩
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    obtain ⟨z, hzP, rfl⟩ := mem_image.1 (hV'P hz')
    rw [mul_inv_cancel_left₀ hc]
    exact hzP
  · rw [card_image_of_injective _ hcinj]
    have : (#P' : ℝ) = #P := by exact_mod_cast hP'
    rw [← this]
    exact hV'card
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    have e : a' * c⁻¹ * (c * z') + b' = a' * z' + b' := by
      rw [mul_assoc, inv_mul_cancel_left₀ hc]
    rw [e]
    exact hV' z' hz'

/-- **Proposition 21.1 of the manuscript with Section 21.5**, now on the theorem of Sanders, on
Proposition 18.1 (`SmallDifferenceSets`) and on the two elimination estimates (19.2)
(`SmallSolutions`) and (19.1) (`EliminationEstimate`): `exists_compressed_of_statements` with the
height assertion supplied by `heightsFromCover_of_estimates`. -/
theorem exists_compressed_of_estimates (hSa : Sanders) (h18 : SmallDifferenceSets)
    (hS : SmallSolutions) (hE : EliminationEstimate) (C : ℝ) {a ρ ε : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hρa : ρ + 0.4 * a < 0.2) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ #P → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ V ⊆ P, (1 - ε) * #P ≤ #V ∧ ∃ lam mu : ℂ, lam ≠ 0 ∧
        ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
          (finrank ℚ K : ℝ) ≤ 100 * Wof P ^ 2 ∧
          ∃ V' : Finset K, V'.image (algebraMap K ℂ) = V.image (fun z => lam * z + mu) ∧
          ∃ (r : ℕ) (β : Fin r → K) (M : Fin r → ℕ) (A : Finset K),
            Compressed K V' β M A a ρ :=
  exists_compressed_of_statements hSa h18 (heightsFromCover_of_estimates hS hE) C ha hρ hρa hε

end ArithmeticRigidity.AssertionB
