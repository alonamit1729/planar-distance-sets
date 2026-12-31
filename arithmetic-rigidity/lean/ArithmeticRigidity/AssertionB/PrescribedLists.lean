/-
Section 17.2 of Price's manuscript (Hexagon 2612.03581v1): estimate (17.3), the comparisons at a
prescribed list of outliers, from (13.1) in the middle range.

"17.2. A comparison at a prescribed list of outliers. Write `O(x)` for the list of good primes
where `x` is an outlier. There is a sufficiently large fixed `a` such that for any `a` good primes
`J`, comparisons `xy, x′y′` with `J ⊆ O(x)`, `y ∈ V_J`, `y′ ∈ P_J` (17.3) number
`O_a(n³LS^{−100})` in the middle range of both direct target orders. There is no condition on
`x′`. We count ends separately later. We use (13.1). ... On cosets of mass `≤ S^{−1000}` use the
partition by this coset and (13.1). Use the inverse swapped motion on `x′ ↦ y` in the same way.
Thus there remain at most `S^{2000}` coset pairs. ... Equation (13.1) summed over coset pairs
proves the claim for `ϵa/2 > C∗ + 10000`. All subset and sign choices cost constants depending on
`a`." (Section 17.2)

Here `S = L = log(2n)`, `K₀ = exp(L^{3/20})`, `a = 2r` with `ϵr ≥ C∗ + 8800`, and each use of
(13.1) is `card_mid_marked_le` (first match) or `card_mid_marked_snd_le` (second match) of
`MiddleRange.lean`, with parts of mass `λn²`, `λ = L^{C∗}/q_I ≤ L^{C∗−ϵr}` or `λ = L^{−1000}`.
Instead of the inverse swapped motion on `x′ ↦ y` we use the second match `y ↦ x′` of the swapped
motion, labelled by the coset of the target: the same count.

* `midBnd`: the bound of (13.1) for parts of mass `λn²`; `midBnd_le`, `eventually_rpow_mul_exp_lt`,
  `listBound_eventually`: the numerics in `L`.
* `card_caseA_le`: Case A, a pole of the multiplier at each place of `I` forces the source
  residue of `y ↦ y′` (parts: the joint classes of the source over `I`).
* `card_light_src_le`, `card_light_tgt_le`: Case B with a light coset of `x`, resp. `x′` (parts:
  the cosets, first and second match of the swapped motion).
* `card_heavy_pair_le`: Case B for one pair of heavy cosets (parts: translation residues).
* `card_unitCase_le`: Case B; `listCmp_subset_cover`: the cover of the list comparisons by the
  two cases; `card_listCmp_le`: the sum over the sublists and choices.
* `listComparisons`: **`ListComparisons`**, estimate (17.3), on the Guth–Katz theorem and the
  point-line bound; so `classesStart_of_goodStart`, `residueClasses_of_goodStart`,
  `smallDifferenceSets_of_goodStart`: Proposition 18.1 from Proposition 16.1 and `GoodStart`.
-/
import ArithmeticRigidity.AssertionB.CosetClasses

open Finset NumberField IsDedekindDomain Filter
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Numerics

/-- The bound of (13.1) in the middle range `K₀ ≤ k ≤ n/K₀`, for `n` points, `L = log(2n)` and
parts of mass `λn²` (`card_mid_marked_le`). -/
noncomputable def midBnd (n L CI CG K₀ lam : ℝ) : ℝ :=
  n ^ 3 * (1 / K₀ + 2 * CI * (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) +
    10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ + 2 / K₀))

theorem midBnd_eq (n L CI CG K₀ lam : ℝ) :
    midBnd n L CI CG K₀ lam = n ^ 3 * midBnd 1 L CI CG K₀ lam := by
  unfold midBnd
  ring

theorem midBnd_nonneg {n L CI CG K₀ lam : ℝ} (hn : 0 ≤ n) (hL : 0 ≤ L) (hCI : 0 ≤ CI)
    (hCG : 0 ≤ CG) (hK₀ : 0 ≤ K₀) (hl : 0 ≤ lam) : 0 ≤ midBnd n L CI CG K₀ lam := by
  unfold midBnd
  have h1 : 0 ≤ CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hCG _) (Real.rpow_nonneg hl _)) (by linarith)
  have h2 : 0 ≤ 10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hCG _)) (Real.rpow_nonneg hK₀ _)
  have h3 : 0 ≤ 4 * CG / K₀ := div_nonneg (by linarith) hK₀
  have h4 : 0 ≤ 2 / K₀ := div_nonneg (by norm_num) hK₀
  have h5 : 0 ≤ 1 / K₀ := div_nonneg (by norm_num) hK₀
  have h6 : 0 ≤ 2 * CI * (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) +
      10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ + 2 / K₀) :=
    mul_nonneg (by linarith) (by linarith)
  exact mul_nonneg (pow_nonneg hn 3) (by linarith)

theorem midBnd_mono {n L CI CG K₀ lam lam' : ℝ} (hn : 0 ≤ n) (hL : 0 ≤ L) (hCI : 0 ≤ CI)
    (hCG : 0 ≤ CG) (hl : 0 ≤ lam) (h : lam ≤ lam') :
    midBnd n L CI CG K₀ lam ≤ midBnd n L CI CG K₀ lam' := by
  unfold midBnd
  have h1 : lam ^ (1 / 4 : ℝ) ≤ lam' ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hl h (by norm_num)
  have h2 : 0 ≤ CG ^ (1 / 2 : ℝ) * (2 * L + 1) :=
    mul_nonneg (Real.rpow_nonneg hCG _) (by linarith)
  have h3 : CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) ≤
      CG ^ (1 / 2 : ℝ) * lam' ^ (1 / 4 : ℝ) * (2 * L + 1) := by
    have := mul_le_mul_of_nonneg_left h1 h2
    calc CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) =
          CG ^ (1 / 2 : ℝ) * (2 * L + 1) * lam ^ (1 / 4 : ℝ) := by ring
      _ ≤ CG ^ (1 / 2 : ℝ) * (2 * L + 1) * lam' ^ (1 / 4 : ℝ) := this
      _ = CG ^ (1 / 2 : ℝ) * lam' ^ (1 / 4 : ℝ) * (2 * L + 1) := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * CI)
  have h5 : 1 / K₀ + 2 * CI * (CG ^ (1 / 2 : ℝ) * lam ^ (1 / 4 : ℝ) * (2 * L + 1) +
      10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ + 2 / K₀) ≤
      1 / K₀ + 2 * CI * (CG ^ (1 / 2 : ℝ) * lam' ^ (1 / 4 : ℝ) * (2 * L + 1) +
      10 * CG ^ (2 / 3 : ℝ) * K₀ ^ (-(1 / 3) : ℝ) + 4 * CG / K₀ + 2 / K₀) := by
    nlinarith
  exact mul_le_mul_of_nonneg_left h5 (pow_nonneg hn 3)

/-- At `K₀ = exp(L^{3/20})` the terms of (13.1) other than the part mass are at most
`k₁ exp(−L^{3/20}/3)`. -/
theorem midBnd_le {L CI CG lam : ℝ} (hL : 0 ≤ L) (hCI : 0 ≤ CI) (hCG : 0 ≤ CG) :
    midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) lam ≤
      (1 + 2 * CI * (10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2)) *
        Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) +
      2 * CI * CG ^ (1 / 2 : ℝ) * (lam ^ (1 / 4 : ℝ) * (2 * L + 1)) := by
  unfold midBnd
  set x := L ^ (3 / 20 : ℝ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hL _
  set E := Real.exp (-(1 / 3) * x) with hE
  have hu : 1 / Real.exp x ≤ E := by
    rw [one_div, ← Real.exp_neg, hE]
    exact Real.exp_le_exp.2 (by linarith)
  have hu0 : 0 ≤ 1 / Real.exp x := le_of_lt (by positivity)
  have hK3 : Real.exp x ^ (-(1 / 3) : ℝ) = E := by
    rw [← Real.exp_mul, hE]
    congr 1
    ring
  rw [hK3]
  have h4 : 4 * CG / Real.exp x = 4 * CG * (1 / Real.exp x) := by ring
  have h2 : 2 / Real.exp x = 2 * (1 / Real.exp x) := by ring
  rw [h4, h2]
  have hCG3 : 0 ≤ CG ^ (2 / 3 : ℝ) := Real.rpow_nonneg hCG _
  have k1 : CI * CG * (1 / Real.exp x) ≤ CI * CG * E :=
    mul_le_mul_of_nonneg_left hu (mul_nonneg hCI hCG)
  have k2 : CI * (1 / Real.exp x) ≤ CI * E := mul_le_mul_of_nonneg_left hu hCI
  nlinarith

/-- `L^s exp(−L^{3/20}/3) → 0`. -/
theorem eventually_rpow_mul_exp_lt (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L ^ s * Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) < ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 / 3 * s) (1 / 3)
    (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20))
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with L hL hL0
  simp only [Function.comp] at hL
  rwa [← Real.rpow_mul hL0.le, show (3 / 20 : ℝ) * (20 / 3 * s) = s by ring] at hL

/-- **The numerics of (17.3).** For large `L`: with `A` choices of the sublist `I`, `2^r` choices
of signs in Case A, 2 light cases and `L^{1000} · L^{1000}` heavy coset pairs in Case B, and part
masses `λ` with `λ^{1/4} ≤ L^{−2200}`, resp. `L^{−1000}`, the sum of the bounds of (13.1) is at
most `L^{−99}` (normalized by `n³`). -/
theorem listBound_eventually (r : ℕ) {A CI CG : ℝ} (hA : 0 ≤ A) (hCI : 0 ≤ CI) (hCG : 0 ≤ CG) :
    ∀ᶠ L : ℝ in atTop, ∀ lam : ℝ, 0 ≤ lam → lam ^ (1 / 4 : ℝ) ≤ L ^ (-2200 : ℝ) →
      A * (2 ^ r * midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) lam +
        2 * midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) (L ^ (-1000 : ℝ)) +
        L ^ (1000 : ℝ) * L ^ (1000 : ℝ) * midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) lam) ≤
      L ^ (-99 : ℝ) := by
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ = 1 + 2 * CI * (10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2) :=
    ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℝ, k₂ = 2 * CI * CG ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hk₁1 : 1 ≤ k₁ := by
    have : 0 ≤ 2 * CI * (10 * CG ^ (2 / 3 : ℝ) + 4 * CG + 2) :=
      mul_nonneg (by linarith) (by have := Real.rpow_nonneg hCG (2 / 3 : ℝ); linarith)
    rw [hk₁]
    linarith
  have hk₂0 : 0 ≤ k₂ := by
    rw [hk₂]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hCG _)
  have h2r : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = A * (2 ^ r + 3) * k₁ := ⟨_, rfl⟩
  have hB₁0 : 0 ≤ B₁ := by
    rw [hB₁]
    exact mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)
  have hε : 0 < 1 / (2 * B₁ + 1) := by positivity
  have hev := ((eventually_rpow_mul_exp_lt 2099 hε).and
    (eventually_two_terms (c := 1 / 2) (c₁ := 3 * A * k₂ * (2 ^ r + 3)) (c₂ := 0) (e := 99)
      (e₁ := 199) (e₂ := 199) (by norm_num) (by norm_num) (by norm_num))).and
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hev] with L ⟨⟨hexp, hpoly⟩, hL1⟩
  intro lam hl hlam
  have hL0 : 0 < L := by linarith
  set E := Real.exp (-(1 / 3) * L ^ (3 / 20 : ℝ)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  -- the two kinds of parts
  have hM1 := midBnd_le (lam := lam) hL0.le hCI hCG
  have hM2 := midBnd_le (lam := L ^ (-1000 : ℝ)) hL0.le hCI hCG
  rw [← hk₁, ← hE, mul_assoc 2 CI, ← mul_assoc 2, ← hk₂] at hM1 hM2
  have h3L : 2 * L + 1 ≤ 3 * L := by linarith
  have hlam1 : lam ^ (1 / 4 : ℝ) * (2 * L + 1) ≤ 3 * L ^ (-2199 : ℝ) := by
    have e : L ^ (-2199 : ℝ) = L ^ (-2200 : ℝ) * L := by
      rw [← Real.rpow_add_one hL0.ne']; norm_num
    rw [e]
    have := mul_le_mul hlam h3L (by linarith) (Real.rpow_nonneg hL0.le _)
    linarith
  have hlam2 : (L ^ (-1000 : ℝ)) ^ (1 / 4 : ℝ) * (2 * L + 1) ≤ 3 * L ^ (-249 : ℝ) := by
    have e1 : (L ^ (-1000 : ℝ)) ^ (1 / 4 : ℝ) = L ^ (-250 : ℝ) := by
      rw [← Real.rpow_mul hL0.le]; norm_num
    have e2 : L ^ (-249 : ℝ) = L ^ (-250 : ℝ) * L := by
      rw [← Real.rpow_add_one hL0.ne']; norm_num
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left h3L (Real.rpow_nonneg hL0.le (-250 : ℝ))
    linarith
  -- powers of `L`
  have p1 : L ^ (-2199 : ℝ) ≤ L ^ (-199 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have p2 : L ^ (-249 : ℝ) ≤ L ^ (-199 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have p3 : L ^ (1000 : ℝ) * L ^ (1000 : ℝ) = L ^ (2000 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have p4 : L ^ (2000 : ℝ) * L ^ (-2199 : ℝ) = L ^ (-199 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have p5 : L ^ (2000 : ℝ) = L ^ (-99 : ℝ) * L ^ (2099 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have p6 : 1 ≤ L ^ (2000 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have p7 : 0 ≤ L ^ (-199 : ℝ) := Real.rpow_nonneg hL0.le _
  have p8 : 0 ≤ L ^ (-99 : ℝ) := Real.rpow_nonneg hL0.le _
  rw [p3]
  -- each normalized bound
  have hN1 : midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) lam ≤
      k₁ * E + 3 * k₂ * L ^ (-2199 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlam1 hk₂0
    linarith
  have hN2 : midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) (L ^ (-1000 : ℝ)) ≤
      k₁ * E + 3 * k₂ * L ^ (-249 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlam2 hk₂0
    linarith
  have hsum : 2 ^ r * midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) lam +
      2 * midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) (L ^ (-1000 : ℝ)) +
      L ^ (2000 : ℝ) * midBnd 1 L CI CG (Real.exp (L ^ (3 / 20 : ℝ))) lam ≤
      (2 ^ r + 3) * k₁ * (L ^ (2000 : ℝ) * E) + 3 * k₂ * (2 ^ r + 3) * L ^ (-199 : ℝ) := by
    have q1 := mul_le_mul_of_nonneg_left hN1 (by linarith : (0 : ℝ) ≤ 2 ^ r)
    have q2 := mul_le_mul_of_nonneg_left hN2 (by norm_num : (0 : ℝ) ≤ 2)
    have q3 := mul_le_mul_of_nonneg_left hN1 (by linarith : (0 : ℝ) ≤ L ^ (2000 : ℝ))
    have r1 : 2 ^ r * (3 * k₂ * L ^ (-2199 : ℝ)) ≤ 2 ^ r * (3 * k₂ * L ^ (-199 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p1 (by linarith)) (by linarith)
    have r2 : 2 * (3 * k₂ * L ^ (-249 : ℝ)) ≤ 2 * (3 * k₂ * L ^ (-199 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p2 (by linarith)) (by norm_num)
    have r3 : L ^ (2000 : ℝ) * (3 * k₂ * L ^ (-2199 : ℝ)) = 3 * k₂ * L ^ (-199 : ℝ) := by
      rw [← p4]; ring
    have r4 : (2 ^ r + 2) * (k₁ * E) ≤ (2 ^ r + 2) * (k₁ * (L ^ (2000 : ℝ) * E)) := by
      have : E ≤ L ^ (2000 : ℝ) * E := le_mul_of_one_le_left hE0 p6
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by linarith))
        (by linarith)
    nlinarith
  -- the exponential part
  have hX : k₁ * (L ^ (2000 : ℝ) * E) * (A * (2 ^ r + 3)) ≤ 1 / 2 * L ^ (-99 : ℝ) := by
    have hx1 : L ^ (2099 : ℝ) * E < 1 / (2 * B₁ + 1) := hexp
    have hx2 : L ^ (2000 : ℝ) * E = L ^ (-99 : ℝ) * (L ^ (2099 : ℝ) * E) := by
      rw [p5]; ring
    have hx3 : B₁ * (L ^ (2099 : ℝ) * E) ≤ 1 / 2 := by
      have h0 : 0 ≤ L ^ (2099 : ℝ) * E := mul_nonneg (Real.rpow_nonneg hL0.le _) hE0
      have h1 : B₁ * (L ^ (2099 : ℝ) * E) ≤ B₁ * (1 / (2 * B₁ + 1)) :=
        mul_le_mul_of_nonneg_left hx1.le hB₁0
      have h2 : B₁ * (1 / (2 * B₁ + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
    rw [hx2]
    have : k₁ * (L ^ (-99 : ℝ) * (L ^ (2099 : ℝ) * E)) * (A * (2 ^ r + 3)) =
        L ^ (-99 : ℝ) * (B₁ * (L ^ (2099 : ℝ) * E)) := by
      rw [hB₁]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hx3 p8
    linarith
  have hY : 3 * A * k₂ * (2 ^ r + 3) * L ^ (-199 : ℝ) ≤ 1 / 2 * L ^ (-99 : ℝ) := by
    simp only [zero_mul, add_zero] at hpoly
    exact hpoly.le
  have := mul_le_mul_of_nonneg_left hsum hA
  nlinarith

theorem card_le_of_forall_mem {α : Type*} {S : Finset α} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ S, (#S : ℝ) ≤ B) : (#S : ℝ) ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · rw [hS, card_empty, Nat.cast_zero]
    exact hB
  · exact h x hx

end Numerics

section Cases

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P : Finset K} {K₀ CI CG : ℝ}

omit [NumberField K] in
/-- The swapped target order has multiplier `−u`. -/
theorem motK_swap_fst (q : (K × K) × (K × K)) : (motK (q.1, q.2.swap)).1 = -(motK q).1 := by
  simp only [motK, Prod.fst_swap, Prod.snd_swap]
  ring

/-- `|u| = 1`: the two coordinates of `u` have reciprocal valuations at every place. -/
theorem val_coord_mul_eq_one {u : K} (hu : ‖(u : ℂ)‖ = 1) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    𝔭.valuation K (coordHom hK 0 u) * 𝔭.valuation K (coordHom hK 1 u) = 1 := by
  rw [← Valuation.map_mul, coordHom_zero, coordHom_one, RingHom.id_apply, mul_conj_eq_one hu,
    Valuation.map_one]

/-- A nonunit `|u| = 1` without a pole in `z̄` has a pole in `z`. -/
theorem one_lt_val_coord_zero {u : K} (hu : ‖(u : ℂ)‖ = 1) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h0 : 𝔭.valuation K (coordHom hK 0 u) ≠ 1) (h1 : ¬ 1 < 𝔭.valuation K (coordHom hK 1 u)) :
    1 < 𝔭.valuation K (coordHom hK 0 u) := by
  have hprod := val_coord_mul_eq_one (hK := hK) hu 𝔭
  by_contra hcon
  refine h0 (le_antisymm (not_lt.1 hcon) ?_)
  calc (1 : ℤᵐ⁰) = 𝔭.valuation K (coordHom hK 0 u) * 𝔭.valuation K (coordHom hK 1 u) :=
        hprod.symm
    _ ≤ 𝔭.valuation K (coordHom hK 0 u) := mul_le_of_le_one_right' (not_lt.1 h1)

/-- `|u| = 1` and a unit in `z` at every place of `I`: a unit in both coordinates there. -/
theorem unitOn_of_val_zero {u : K} (hu : ‖(u : ℂ)‖ = 1) {I : Finset (HeightOneSpectrum (𝓞 K))}
    (h : ∀ 𝔭 ∈ I, 𝔭.valuation K (coordHom hK 0 u) = 1) : UnitOn hK I u := by
  intro 𝔭 h𝔭 j
  have hprod := val_coord_mul_eq_one (hK := hK) hu 𝔭
  rw [h 𝔭 h𝔭, one_mul] at hprod
  fin_cases j
  · exact h 𝔭 h𝔭
  · exact hprod

theorem unitOn_neg {I : Finset (HeightOneSpectrum (𝓞 K))} {u : K} (h : UnitOn hK I u) :
    UnitOn hK I (-u) := by
  intro 𝔭 h𝔭 j
  rw [map_neg, Valuation.map_neg]
  exact h 𝔭 h𝔭 j

/-- **Case A of Section 17.2**: "If at least `a/2` places are nonunit for the in-order motion,
fix their subset and signs. On `y ↦ y′` one source residue per such place is forced, since both
points are integral there. By (17.2) and the definition of `V_J`, this prescribed class has mass
at most `S^{C∗−ϵa/2}`." Let `V ⊆ P` consist of non-outliers on `I` whose joint classes over `I` in
the coordinates `c` have at most `λ|P|` points. The comparisons in the middle range with
`y ∈ V`, `y′` a non-outlier on `I`, and a pole of `σ_{c𝔭} u` at every `𝔭 ∈ I` (`u` the
multiplier) number at most the bound of (13.1) for parts of mass `λn²`. -/
theorem card_caseA_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    {I : Finset (HeightOneSpectrum (𝓞 K))} (c : HeightOneSpectrum (𝓞 K) → Fin 2)
    {V : Finset K} {lam : ℝ} (hl : 0 ≤ lam) (hVP : V ⊆ P)
    (hVo : ∀ z ∈ V, ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 z)
    (hVc : ∀ z ∈ V, (#(jcls hK a z₀ P I c z) : ℝ) ≤ lam * #P)
    {𝒬 : Finset ((K × K) × (K × K))} (h𝒬 : 𝒬 ⊆ cmpBetween P.offDiag P.offDiag)
    (hmid : ∀ q ∈ 𝒬, MidRange P K₀ (motK q)) (hy : ∀ q ∈ 𝒬, q.1.2 ∈ V)
    (hy' : ∀ q ∈ 𝒬, ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 q.2.2)
    (hpole : ∀ q ∈ 𝒬, ∀ 𝔭 ∈ I, 1 < 𝔭.valuation K (coordHom hK (c 𝔭) (motK q).1)) :
    (#𝒬 : ℝ) ≤ midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
  classical
  have hlab : ∀ m : K × K, ∀ C : Finset K,
      (if m.1 ∈ V then some (jcls hK a z₀ P I c m.1) else none) = some C →
        m.1 ∈ V ∧ jcls hK a z₀ P I c m.1 = C := by
    intro m C h
    by_cases hz : m.1 ∈ V
    · rw [ite_eq_left hz, Option.some_inj] at h
      exact ⟨hz, h⟩
    · rw [ite_eq_right hz] at h
      exact absurd h (Option.some_ne_none C).symm
  have hpart : ∀ C : Finset K, (#((P ×ˢ P).filter fun m =>
      (if m.1 ∈ V then some (jcls hK a z₀ P I c m.1) else none) = some C) : ℝ) ≤
        lam * #P ^ 2 := by
    intro C
    refine card_le_of_forall_mem (mul_nonneg hl (sq_nonneg _)) fun m₁ hm₁ => ?_
    obtain ⟨hz₁, hC₁⟩ := hlab m₁ C (mem_filter.1 hm₁).2
    refine le_trans (Nat.cast_le.2 (card_le_card (t := C ×ˢ P) fun m hm => ?_)) ?_
    · obtain ⟨hmP, hm'⟩ := mem_filter.1 hm
      obtain ⟨hz, hCm⟩ := hlab m C hm'
      refine mem_product.2 ⟨?_, (mem_product.1 hmP).2⟩
      rw [← hCm]
      exact mem_jcls_self ha (hVP hz) (hVo _ hz)
    · rw [card_product, Nat.cast_mul, ← hC₁]
      have := mul_le_mul_of_nonneg_right (hVc _ hz₁) (Nat.cast_nonneg (α := ℝ) #P)
      calc (#(jcls hK a z₀ P I c m₁.1) : ℝ) * #P ≤ lam * #P * #P := this
        _ = lam * #P ^ 2 := by ring
  have hmk : ∀ q ∈ 𝒬, (if q.1.2 ∈ V then some (jcls hK a z₀ P I c q.1.2) else none) =
      some (if hex : ∃ z, z ∈ V ∧ (motK q).1 * z + (motK q).2 ∈ P ∧
          ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 ((motK q).1 * z + (motK q).2) then
        jcls hK a z₀ P I c hex.choose else ∅) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (h𝒬 hq)
    have hne : q.1.1 ≠ q.1.2 := (mem_offDiag.1 h1).2.2
    have hq22 : q.2.2 ∈ P := (mem_offDiag.1 h2).2.1
    have happ := motK_apply_snd hne
    have hyV := hy q hq
    have hex : ∃ z, z ∈ V ∧ (motK q).1 * z + (motK q).2 ∈ P ∧
        ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 ((motK q).1 * z + (motK q).2) :=
      ⟨q.1.2, hyV, by rw [happ]; exact hq22, by rw [happ]; exact hy' q hq⟩
    rw [ite_eq_left hyV, dite_eq_left hex, Option.some_inj]
    obtain ⟨-, -, hzo⟩ := hex.choose_spec
    refine jcls_eq_of_mem (mem_jcls.2 ⟨hVP hyV, fun 𝔭 h𝔭 => ⟨hVo _ hyV 𝔭 h𝔭, ?_⟩⟩)
    refine sameRes_of_pole ha (hpole q hq 𝔭 h𝔭) (nInt_of_not_outlier (hzo 𝔭 h𝔭) (c 𝔭)) ?_
    rw [happ]
    exact nInt_of_not_outlier (hy' q hq 𝔭 h𝔭) (c 𝔭)
  exact card_mid_marked_snd_le hPL hCI hGK hCG hl hK₀
    (fun m => if m.1 ∈ V then some (jcls hK a z₀ P I c m.1) else none)
    (fun g => if hex : ∃ z, z ∈ V ∧ g.1 * z + g.2 ∈ P ∧
        ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 (g.1 * z + g.2) then
      jcls hK a z₀ P I c hex.choose else ∅) hpart h𝒬 hmid hmk

/-- **Case B, a light coset of the source**: "All matches `x ↦ y′` in the swapped order for one
motion require a single such source coset. On cosets of mass `≤ S^{−1000}` use the partition by
this coset and (13.1)." Comparisons in the middle range (here already in the swapped order),
with multiplier a unit on `I`, first target a non-outlier on `I`, and first source in a joint
coset over `I` of at most `λ|P|` points, number at most the bound of (13.1) for parts of mass
`λn²` (first match). -/
theorem card_light_src_le (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    {I : Finset (HeightOneSpectrum (𝓞 K))} {lam : ℝ} (hl : 0 ≤ lam)
    {𝒬 : Finset ((K × K) × (K × K))} (h𝒬 : 𝒬 ⊆ cmpBetween P.offDiag P.offDiag)
    (hmid : ∀ q ∈ 𝒬, MidRange P K₀ (motK q)) (hu : ∀ q ∈ 𝒬, UnitOn hK I (motK q).1)
    (hy' : ∀ q ∈ 𝒬, ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 q.2.1)
    (hlight : ∀ q ∈ 𝒬, (#(jcos hK a P I q.1.1) : ℝ) ≤ lam * #P) :
    (#𝒬 : ℝ) ≤ midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
  classical
  have hlab : ∀ m : K × K, ∀ C : Finset K,
      (if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.2) ∧ (#(jcos hK a P I m.1) : ℝ) ≤ lam * #P then
        some (jcos hK a P I m.1) else none) = some C →
        (#(jcos hK a P I m.1) : ℝ) ≤ lam * #P ∧ jcos hK a P I m.1 = C := by
    intro m C h
    by_cases hz : (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.2) ∧ (#(jcos hK a P I m.1) : ℝ) ≤ lam * #P
    · rw [ite_eq_left hz, Option.some_inj] at h
      exact ⟨hz.2, h⟩
    · rw [ite_eq_right hz] at h
      exact absurd h (Option.some_ne_none C).symm
  have hpart : ∀ C : Finset K, (#((P ×ˢ P).filter fun m =>
      (if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.2) ∧ (#(jcos hK a P I m.1) : ℝ) ≤ lam * #P then
        some (jcos hK a P I m.1) else none) = some C) : ℝ) ≤ lam * #P ^ 2 := by
    intro C
    refine card_le_of_forall_mem (mul_nonneg hl (sq_nonneg _)) fun m₁ hm₁ => ?_
    obtain ⟨hC₁l, hC₁⟩ := hlab m₁ C (mem_filter.1 hm₁).2
    refine le_trans (Nat.cast_le.2 (card_le_card (t := C ×ˢ P) fun m hm => ?_)) ?_
    · obtain ⟨hmP, hm'⟩ := mem_filter.1 hm
      obtain ⟨-, hCm⟩ := hlab m C hm'
      refine mem_product.2 ⟨?_, (mem_product.1 hmP).2⟩
      rw [← hCm]
      exact mem_jcos_self (mem_product.1 hmP).1
    · rw [card_product, Nat.cast_mul, ← hC₁]
      have := mul_le_mul_of_nonneg_right hC₁l (Nat.cast_nonneg (α := ℝ) #P)
      calc (#(jcos hK a P I m₁.1) : ℝ) * #P ≤ lam * #P * #P := this
        _ = lam * #P ^ 2 := by ring
  have hmk : ∀ q ∈ 𝒬, (if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 q.2.1) ∧
        (#(jcos hK a P I q.1.1) : ℝ) ≤ lam * #P then some (jcos hK a P I q.1.1) else none) =
      some (if hex : ∃ z, z ∈ P ∧ (motK q).1 * z + (motK q).2 ∈ P ∧
          ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 ((motK q).1 * z + (motK q).2) then
        jcos hK a P I hex.choose else ∅) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (h𝒬 hq)
    have hq11 : q.1.1 ∈ P := (mem_offDiag.1 h1).1
    have hq21 : q.2.1 ∈ P := (mem_offDiag.1 h2).1
    have happ := motK_apply_fst q
    have hex : ∃ z, z ∈ P ∧ (motK q).1 * z + (motK q).2 ∈ P ∧
        ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 ((motK q).1 * z + (motK q).2) :=
      ⟨q.1.1, hq11, by rw [happ]; exact hq21, by rw [happ]; exact hy' q hq⟩
    rw [ite_eq_left ⟨hy' q hq, hlight q hq⟩, dite_eq_left hex, Option.some_inj]
    obtain ⟨-, -, hzo⟩ := hex.choose_spec
    refine jcos_eq_of_mem (mem_jcos.2 ⟨hq11, fun 𝔭 h𝔭 j => ?_⟩)
    refine sameCos_of_unit (hu q hq 𝔭 h𝔭 j) (nInt_of_not_outlier (hzo 𝔭 h𝔭) j) ?_
    rw [happ]
    exact nInt_of_not_outlier (hy' q hq 𝔭 h𝔭) j
  exact card_mid_marked_le hPL hCI hGK hCG hl hK₀
    (fun m => if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.2) ∧ (#(jcos hK a P I m.1) : ℝ) ≤ lam * #P then
        some (jcos hK a P I m.1) else none)
    (fun g => if hex : ∃ z, z ∈ P ∧ g.1 * z + g.2 ∈ P ∧
        ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 (g.1 * z + g.2) then jcos hK a P I hex.choose else ∅)
    hpart h𝒬 hmid hmk

/-- **Case B, a light coset of the target**: "Use the inverse swapped motion on `x′ ↦ y` in the
same way." Comparisons in the middle range (in the swapped order), with multiplier a unit on
`I`, second source a non-outlier on `I`, and second target in a joint coset over `I` of at most
`λ|P|` points, number at most the bound of (13.1) for parts of mass `λn²` (second match,
labelled by the coset of the target, which the motion forces). -/
theorem card_light_tgt_le (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    {I : Finset (HeightOneSpectrum (𝓞 K))} {lam : ℝ} (hl : 0 ≤ lam)
    {𝒬 : Finset ((K × K) × (K × K))} (h𝒬 : 𝒬 ⊆ cmpBetween P.offDiag P.offDiag)
    (hmid : ∀ q ∈ 𝒬, MidRange P K₀ (motK q)) (hu : ∀ q ∈ 𝒬, UnitOn hK I (motK q).1)
    (hy : ∀ q ∈ 𝒬, ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 q.1.2)
    (hlight : ∀ q ∈ 𝒬, (#(jcos hK a P I q.2.2) : ℝ) ≤ lam * #P) :
    (#𝒬 : ℝ) ≤ midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
  classical
  have hlab : ∀ m : K × K, ∀ C : Finset K,
      (if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.1) ∧ (#(jcos hK a P I m.2) : ℝ) ≤ lam * #P then
        some (jcos hK a P I m.2) else none) = some C →
        (#(jcos hK a P I m.2) : ℝ) ≤ lam * #P ∧ jcos hK a P I m.2 = C := by
    intro m C h
    by_cases hz : (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.1) ∧ (#(jcos hK a P I m.2) : ℝ) ≤ lam * #P
    · rw [ite_eq_left hz, Option.some_inj] at h
      exact ⟨hz.2, h⟩
    · rw [ite_eq_right hz] at h
      exact absurd h (Option.some_ne_none C).symm
  have hpart : ∀ C : Finset K, (#((P ×ˢ P).filter fun m =>
      (if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.1) ∧ (#(jcos hK a P I m.2) : ℝ) ≤ lam * #P then
        some (jcos hK a P I m.2) else none) = some C) : ℝ) ≤ lam * #P ^ 2 := by
    intro C
    refine card_le_of_forall_mem (mul_nonneg hl (sq_nonneg _)) fun m₁ hm₁ => ?_
    obtain ⟨hC₁l, hC₁⟩ := hlab m₁ C (mem_filter.1 hm₁).2
    refine le_trans (Nat.cast_le.2 (card_le_card (t := P ×ˢ C) fun m hm => ?_)) ?_
    · obtain ⟨hmP, hm'⟩ := mem_filter.1 hm
      obtain ⟨-, hCm⟩ := hlab m C hm'
      refine mem_product.2 ⟨(mem_product.1 hmP).1, ?_⟩
      rw [← hCm]
      exact mem_jcos_self (mem_product.1 hmP).2
    · rw [card_product, Nat.cast_mul, ← hC₁]
      have := mul_le_mul_of_nonneg_left hC₁l (Nat.cast_nonneg (α := ℝ) #P)
      calc (#P : ℝ) * #(jcos hK a P I m₁.2) ≤ #P * (lam * #P) := this
        _ = lam * #P ^ 2 := by ring
  have hmk : ∀ q ∈ 𝒬, (if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 q.1.2) ∧
        (#(jcos hK a P I q.2.2) : ℝ) ≤ lam * #P then some (jcos hK a P I q.2.2) else none) =
      some (if hex : ∃ z, z ∈ P ∧ (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 z) ∧
          (motK q).1 * z + (motK q).2 ∈ P then
        jcos hK a P I ((motK q).1 * hex.choose + (motK q).2) else ∅) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (h𝒬 hq)
    have hne : q.1.1 ≠ q.1.2 := (mem_offDiag.1 h1).2.2
    have hq12 : q.1.2 ∈ P := (mem_offDiag.1 h1).2.1
    have hq22 : q.2.2 ∈ P := (mem_offDiag.1 h2).2.1
    have happ := motK_apply_snd hne
    have hex : ∃ z, z ∈ P ∧ (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 z) ∧
        (motK q).1 * z + (motK q).2 ∈ P :=
      ⟨q.1.2, hq12, hy q hq, by rw [happ]; exact hq22⟩
    rw [ite_eq_left ⟨hy q hq, hlight q hq⟩, dite_eq_left hex, Option.some_inj]
    obtain ⟨-, hzo, -⟩ := hex.choose_spec
    refine jcos_eq_of_mem (mem_jcos.2 ⟨hq22, fun 𝔭 h𝔭 j => ?_⟩)
    have h := sameCos_image_of_unit (t := (motK q).2) (hu q hq 𝔭 h𝔭 j)
      (nInt_of_not_outlier (hzo 𝔭 h𝔭) j) (nInt_of_not_outlier (hy q hq 𝔭 h𝔭) j)
    rwa [happ] at h
  exact card_mid_marked_snd_le hPL hCI hGK hCG hl hK₀
    (fun m => if (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 m.1) ∧ (#(jcos hK a P I m.2) : ℝ) ≤ lam * #P then
        some (jcos hK a P I m.2) else none)
    (fun g => if hex : ∃ z, z ∈ P ∧ (∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 z) ∧ g.1 * z + g.2 ∈ P then
        jcos hK a P I (g.1 * hex.choose + g.2) else ∅)
    hpart h𝒬 hmid hmk

/-- **Case B, one pair of heavy cosets**: "For fixed multipliers on `I` partition potential
matches `y ↦ y′` by their translation residues in one chosen coordinate per prime there. Each
part has area at most `S^{C∗−ϵa/2}` by fixing the target, and the motion uses one part." If the
multipliers are `≡ u₀` modulo every place of `I` in the coordinates `c` (`u₀` a unit there), the
comparisons in the middle range with `y ∈ V` number at most the bound of (13.1) for parts of mass
`λn²` (second match, labelled by the translation-residue class). -/
theorem card_heavy_pair_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    {I : Finset (HeightOneSpectrum (𝓞 K))} (c : HeightOneSpectrum (𝓞 K) → Fin 2) {u₀ : K}
    (hu₀ : ∀ 𝔭 ∈ I, 𝔭.valuation K (coordHom hK (c 𝔭) u₀) = 1) {V : Finset K}
    {lam : ℝ} (hl : 0 ≤ lam) (hVP : V ⊆ P) (hVo : ∀ z ∈ V, ∀ 𝔭 ∈ I, ¬ Outlier hK a z₀ 𝔭 z)
    (hVc : ∀ z ∈ V, (#(jcls hK a z₀ P I c z) : ℝ) ≤ lam * #P)
    {𝒬 : Finset ((K × K) × (K × K))} (h𝒬 : 𝒬 ⊆ cmpBetween P.offDiag P.offDiag)
    (hmid : ∀ q ∈ 𝒬, MidRange P K₀ (motK q)) (hy : ∀ q ∈ 𝒬, q.1.2 ∈ V)
    (hres : ∀ q ∈ 𝒬, ∀ 𝔭 ∈ I,
      𝔭.valuation K (coordHom hK (c 𝔭) (motK q).1 - coordHom hK (c 𝔭) u₀) < 1) :
    (#𝒬 : ℝ) ≤ midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
  classical
  have hlab : ∀ m : K × K, ∀ T : Finset (K × K),
      (if m.1 ∈ V then some (trcls hK a I c u₀ (V ×ˢ P) m) else none) = some T →
        m.1 ∈ V ∧ trcls hK a I c u₀ (V ×ˢ P) m = T := by
    intro m T h
    by_cases hz : m.1 ∈ V
    · rw [ite_eq_left hz, Option.some_inj] at h
      exact ⟨hz, h⟩
    · rw [ite_eq_right hz] at h
      exact absurd h (Option.some_ne_none T).symm
  have hpart : ∀ T : Finset (K × K), (#((P ×ˢ P).filter fun m =>
      (if m.1 ∈ V then some (trcls hK a I c u₀ (V ×ˢ P) m) else none) = some T) : ℝ) ≤
        lam * #P ^ 2 := by
    intro T
    refine card_le_of_forall_mem (mul_nonneg hl (sq_nonneg _)) fun m₁ hm₁ => ?_
    obtain ⟨-, hT₁⟩ := hlab m₁ T (mem_filter.1 hm₁).2
    refine le_trans (Nat.cast_le.2 (card_le_card (t := T) fun m hm => ?_)) ?_
    · obtain ⟨hmP, hm'⟩ := mem_filter.1 hm
      obtain ⟨hz, hTm⟩ := hlab m T hm'
      rw [← hTm]
      exact mem_trcls_self ha (mem_product.2 ⟨hz, (mem_product.1 hmP).2⟩)
    · rw [← hT₁]
      have h := card_trcls_le hu₀ hVP hVo (mul_nonneg hl (Nat.cast_nonneg _)) hVc m₁
      calc (#(trcls hK a I c u₀ (V ×ˢ P) m₁) : ℝ) ≤ #P * (lam * #P) := h
        _ = lam * #P ^ 2 := by ring
  have hmk : ∀ q ∈ 𝒬, (if q.1.2 ∈ V then some (trcls hK a I c u₀ (V ×ˢ P) (q.1.2, q.2.2))
      else none) = some (if hex : ∃ z, z ∈ V ∧ (motK q).1 * z + (motK q).2 ∈ P then
        trcls hK a I c u₀ (V ×ˢ P) (hex.choose, (motK q).1 * hex.choose + (motK q).2)
      else ∅) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 (h𝒬 hq)
    have hne : q.1.1 ≠ q.1.2 := (mem_offDiag.1 h1).2.2
    have hq22 : q.2.2 ∈ P := (mem_offDiag.1 h2).2.1
    have happ := motK_apply_snd hne
    have hyV := hy q hq
    have hex : ∃ z, z ∈ V ∧ (motK q).1 * z + (motK q).2 ∈ P :=
      ⟨q.1.2, hyV, by rw [happ]; exact hq22⟩
    rw [ite_eq_left hyV, dite_eq_left hex, Option.some_inj]
    obtain ⟨hzV, -⟩ := hex.choose_spec
    refine trcls_eq_of_rel fun 𝔭 h𝔭 => ?_
    have h := tRes_of_match ha (t := (motK q).2) (hres q hq 𝔭 h𝔭)
      (nInt_of_not_outlier (hVo _ hzV 𝔭 h𝔭) (c 𝔭)) (nInt_of_not_outlier (hVo _ hyV 𝔭 h𝔭) (c 𝔭))
    rwa [happ] at h
  exact card_mid_marked_snd_le hPL hCI hGK hCG hl hK₀
    (fun m => if m.1 ∈ V then some (trcls hK a I c u₀ (V ×ˢ P) m) else none)
    (fun g => if hex : ∃ z, z ∈ V ∧ g.1 * z + g.2 ∈ P then
        trcls hK a I c u₀ (V ×ˢ P) (hex.choose, g.1 * hex.choose + g.2) else ∅)
    hpart h𝒬 hmid hmk

end Cases

section Assembly

variable {K : IntermediateField ℚ ℂ} [NumberField K]

open scoped Classical in
/-- Case A of Section 17.2 for a sublist `I ⊆ J` and signs `T ⊆ I`: the comparisons of
`listCmp J` whose multiplier has a pole in `z̄` at the places of `T` and in `z` at those of
`I \ T`. -/
noncomputable def poleCmp (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (Cs K₀ : ℝ) (J I T : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset ((K × K) × (K × K)) :=
  (listCmp hK a z₀ P Cs K₀ J).filter fun q =>
    ∀ 𝔭 ∈ I, 1 < 𝔭.valuation K (coordHom hK (cOf T 𝔭) (motK q).1)

open scoped Classical in
/-- Case B of Section 17.2 for a sublist `I ⊆ J`: the comparisons of `listCmp J` whose multiplier
is a unit at the places of `I`. -/
noncomputable def unitCmp (hK : ConjStable K) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P : Finset K) (Cs K₀ : ℝ) (J I : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset ((K × K) × (K × K)) :=
  (listCmp hK a z₀ P Cs K₀ J).filter fun q => UnitOn hK I (motK q).1

variable {hK : ConjStable K} {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P : Finset K}
  {Cs K₀ CI CG : ℝ}

open scoped Classical in
theorem mem_poleCmp {J I T : Finset (HeightOneSpectrum (𝓞 K))} {q : (K × K) × (K × K)} :
    q ∈ poleCmp hK a z₀ P Cs K₀ J I T ↔ q ∈ listCmp hK a z₀ P Cs K₀ J ∧
      ∀ 𝔭 ∈ I, 1 < 𝔭.valuation K (coordHom hK (cOf T 𝔭) (motK q).1) := by
  unfold poleCmp
  exact mem_filter

open scoped Classical in
theorem mem_unitCmp {J I : Finset (HeightOneSpectrum (𝓞 K))} {q : (K × K) × (K × K)} :
    q ∈ unitCmp hK a z₀ P Cs K₀ J I ↔ q ∈ listCmp hK a z₀ P Cs K₀ J ∧ UnitOn hK I (motK q).1 := by
  unfold unitCmp
  exact mem_filter

open scoped Classical in
/-- **The two cases of Section 17.2.** If `#J = 2r`, every comparison of `listCmp J` has a
sublist `I ⊆ J` of `r` places at which its multiplier is a unit (Case B), or at each of which it
has a pole, in `z̄` on a subset `T ⊆ I` and in `z` on `I \ T` (Case A): "If at least `a/2` places
are nonunit for the in-order motion, fix their subset and signs. ... Otherwise fix the unit
subset `I ⊆ J`, `|I| > a/2`." -/
theorem listCmp_subset_cover {J : Finset (HeightOneSpectrum (𝓞 K))} {r : ℕ} (hJ : #J = 2 * r) :
    listCmp hK a z₀ P Cs K₀ J ⊆ (J.powersetCard r).biUnion fun I =>
      (I.powerset.biUnion fun T => poleCmp hK a z₀ P Cs K₀ J I T) ∪
        unitCmp hK a z₀ P Cs K₀ J I := by
  intro q hq
  obtain ⟨hcmp, -⟩ := mem_listCmp.1 hq
  obtain ⟨h1, -, hd⟩ := mem_cmpBetween.1 hcmp
  have hne : q.1.1 ≠ q.1.2 := (mem_offDiag.1 h1).2.2
  have hu := norm_motK hne hd
  by_cases hNr : r ≤ #(J.filter fun 𝔭 => 𝔭.valuation K (coordHom hK 0 (motK q).1) ≠ 1)
  · obtain ⟨I, hIN, hIr⟩ := exists_subset_card_eq hNr
    have hIJ : I ⊆ J := hIN.trans (filter_subset _ _)
    refine mem_biUnion.2 ⟨I, mem_powersetCard.2 ⟨hIJ, hIr⟩, mem_union_left _ ?_⟩
    refine mem_biUnion.2 ⟨I.filter fun 𝔭 => 1 < 𝔭.valuation K (coordHom hK 1 (motK q).1),
      mem_powerset.2 (filter_subset _ _), mem_poleCmp.2 ⟨hq, fun 𝔭 h𝔭 => ?_⟩⟩
    unfold cOf
    by_cases h1 : 1 < 𝔭.valuation K (coordHom hK 1 (motK q).1)
    · rw [ite_eq_left (mem_filter.2 ⟨h𝔭, h1⟩)]
      exact h1
    · rw [ite_eq_right (show 𝔭 ∉ I.filter fun 𝔭 =>
          1 < 𝔭.valuation K (coordHom hK 1 (motK q).1) from fun h => h1 (mem_filter.1 h).2)]
      exact one_lt_val_coord_zero hu (mem_filter.1 (hIN h𝔭)).2 h1
  · have hJN : r ≤ #(J \ J.filter fun 𝔭 => 𝔭.valuation K (coordHom hK 0 (motK q).1) ≠ 1) := by
      have := card_sdiff_add_card_eq_card (filter_subset (fun 𝔭 =>
        𝔭.valuation K (coordHom hK 0 (motK q).1) ≠ 1) J)
      omega
    obtain ⟨I, hIJN, hIr⟩ := exists_subset_card_eq hJN
    have hIJ : I ⊆ J := hIJN.trans sdiff_subset
    refine mem_biUnion.2 ⟨I, mem_powersetCard.2 ⟨hIJ, hIr⟩, mem_union_right _ ?_⟩
    refine mem_unitCmp.2 ⟨hq, unitOn_of_val_zero hu fun 𝔭 h𝔭 => ?_⟩
    obtain ⟨h𝔭J, h𝔭N⟩ := mem_sdiff.1 (hIJN h𝔭)
    by_contra hcon
    exact h𝔭N (mem_filter.2 ⟨h𝔭J, hcon⟩)

open scoped Classical in
/-- **Case B, one pair of heavy cosets, for (17.3)**: the comparisons of `unitCmp J I` with `x` in
the joint coset `C₁` and `x′` in `C₂` number at most the bound of (13.1) for parts of mass
`λn²`, if the joint classes over `I` of the points of `V_J` have at most `λ|P|` points. "For
each, the first-residue multiplier is prescribed on `I`. At every place there, in a nonintegral
coordinate of `x`, the difference from `y` has fixed negative order and leading residue. The
difference from `x′` to `y′` in the same coordinate has the same order, with leading residue
fixed by the other coset." -/
theorem card_heavyCase_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    (hL : 0 ≤ Real.log (2 * #P)) {J I : Finset (HeightOneSpectrum (𝓞 K))} (hIJ : I ⊆ J)
    {lam : ℝ} (hl : 0 ≤ lam)
    (hVc : ∀ z ∈ Vset hK a z₀ P Cs J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
      (#(jcls hK a z₀ P I c z) : ℝ) ≤ lam * #P) (C₁ C₂ : Finset K) :
    (#((unitCmp hK a z₀ P Cs K₀ J I).filter fun q =>
      jcos hK a P I q.1.1 = C₁ ∧ jcos hK a P I q.2.1 = C₂) : ℝ) ≤
      midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
  refine card_le_of_forall_mem (midBnd_nonneg (Nat.cast_nonneg _) hL hCI hCG (by linarith) hl)
    fun q₀ hq₀ => ?_
  obtain ⟨hq₀U, hC₁, hC₂⟩ := mem_filter.1 hq₀
  obtain ⟨hq₀L, hu₀⟩ := mem_unitCmp.1 hq₀U
  obtain ⟨hcmp₀, hx₀o, hy₀V, hy₀'o, -, -⟩ := mem_listCmp.1 hq₀L
  have hne₀ : q₀.1.1 ≠ q₀.1.2 := (mem_offDiag.1 (mem_cmpBetween.1 hcmp₀).1).2.2
  -- at each place, a coordinate in which `x₀` is not integral
  obtain ⟨c, hc⟩ : ∃ c : HeightOneSpectrum (𝓞 K) → Fin 2,
      c = fun 𝔭 => if NInt hK a z₀ 𝔭 0 q₀.1.1 then 1 else 0 := ⟨_, rfl⟩
  have hcx₀ : ∀ 𝔭 ∈ I, ¬ NInt hK a z₀ 𝔭 (c 𝔭) q₀.1.1 := by
    intro 𝔭 h𝔭
    have ho := hx₀o 𝔭 (hIJ h𝔭)
    unfold Outlier at ho
    have hc𝔭 : c 𝔭 = if NInt hK a z₀ 𝔭 0 q₀.1.1 then 1 else 0 := by rw [hc]
    by_cases h0 : NInt hK a z₀ 𝔭 0 q₀.1.1
    · rw [hc𝔭, ite_eq_left h0]
      exact fun h1 => ho ⟨h0, h1⟩
    · rw [hc𝔭, ite_eq_right h0]
      exact h0
  refine card_heavy_pair_le (hK := hK) (z₀ := z₀) (I := I) ha hPL hCI hGK hCG hK₀ c
    (u₀ := (motK q₀).1)
    (fun 𝔭 h𝔭 => hu₀ 𝔭 h𝔭 (c 𝔭)) hl (Vset_subset J)
    (fun z hz 𝔭 h𝔭 => (mem_Vset.1 hz).2.1 𝔭 (hIJ h𝔭)) (fun z hz => hVc z hz c)
    (fun q hq => (mem_listCmp.1 (mem_unitCmp.1 (mem_filter.1 hq).1).1).1)
    (fun q hq => (mem_listCmp.1 (mem_unitCmp.1 (mem_filter.1 hq).1).1).2.2.2.2.1)
    (fun q hq => (mem_listCmp.1 (mem_unitCmp.1 (mem_filter.1 hq).1).1).2.2.1) ?_
  intro q hq 𝔭 h𝔭
  obtain ⟨hqU, hq1, hq2⟩ := mem_filter.1 hq
  obtain ⟨hqL, hu⟩ := mem_unitCmp.1 hqU
  obtain ⟨hcmp, -, hyV, hy'o, -, -⟩ := mem_listCmp.1 hqL
  obtain ⟨h1, h2, -⟩ := mem_cmpBetween.1 hcmp
  have hne : q.1.1 ≠ q.1.2 := (mem_offDiag.1 h1).2.2
  have hx : q.1.1 ∈ jcos hK a P I q₀.1.1 := by
    rw [hC₁.trans hq1.symm]
    exact mem_jcos_self (mem_offDiag.1 h1).1
  have hx' : q.2.1 ∈ jcos hK a P I q₀.2.1 := by
    rw [hC₂.trans hq2.symm]
    exact mem_jcos_self (mem_offDiag.1 h2).1
  exact val_sub_lt_one_of_cosets (motK_sub hne) (motK_sub hne₀) (hu 𝔭 h𝔭 (c 𝔭)) (hcx₀ 𝔭 h𝔭)
    ((mem_jcos.1 hx).2 𝔭 h𝔭 (c 𝔭)) ((mem_jcos.1 hx').2 𝔭 h𝔭 (c 𝔭))
    (nInt_of_not_outlier ((mem_Vset.1 hyV).2.1 𝔭 (hIJ h𝔭)) _)
    (nInt_of_not_outlier ((mem_Vset.1 hy₀V).2.1 𝔭 (hIJ h𝔭)) _)
    (nInt_of_not_outlier (hy'o 𝔭 (hIJ h𝔭)) _) (nInt_of_not_outlier (hy₀'o 𝔭 (hIJ h𝔭)) _)

open scoped Classical in
/-- **Case B of Section 17.2**: the comparisons of `listCmp J` whose multiplier is a unit on
`I ⊆ J` number at most twice the bound of (13.1) for parts of mass `λ′n²` (a coset of `x` or of
`x′` with at most `λ′n` points) plus `(1/λ′)²` times the bound for parts of mass `λn²` (pairs of
heavy cosets: "Thus there remain at most `S^{2000}` coset pairs"). -/
theorem card_unitCase_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    (hL : 0 ≤ Real.log (2 * #P)) (hn : 0 < (#P : ℝ)) {J I : Finset (HeightOneSpectrum (𝓞 K))}
    (hIJ : I ⊆ J) {lam lam' : ℝ} (hl : 0 ≤ lam) (hl' : 0 < lam')
    (hVc : ∀ z ∈ Vset hK a z₀ P Cs J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
      (#(jcls hK a z₀ P I c z) : ℝ) ≤ lam * #P) :
    (#(unitCmp hK a z₀ P Cs K₀ J I) : ℝ) ≤
      2 * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam' +
        1 / lam' * (1 / lam') * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
  obtain ⟨H, hH⟩ : ∃ H : Finset (Finset K),
      H = (P.image (jcos hK a P I)).filter fun C => lam' * #P < (#C : ℝ) := ⟨_, rfl⟩
  obtain ⟨𝒬₁, h𝒬₁⟩ : ∃ 𝒬₁ : Finset ((K × K) × (K × K)), 𝒬₁ =
      (unitCmp hK a z₀ P Cs K₀ J I).filter fun q =>
        (#(jcos hK a P I q.1.1) : ℝ) ≤ lam' * #P := ⟨_, rfl⟩
  obtain ⟨𝒬₂, h𝒬₂⟩ : ∃ 𝒬₂ : Finset ((K × K) × (K × K)), 𝒬₂ =
      (unitCmp hK a z₀ P Cs K₀ J I).filter fun q =>
        (#(jcos hK a P I q.2.1) : ℝ) ≤ lam' * #P := ⟨_, rfl⟩
  have hsw : Function.Injective fun q : (K × K) × (K × K) => (q.1, q.2.swap) := by
    intro q q' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.swap_injective h.2)
  -- the cover
  have hcover : unitCmp hK a z₀ P Cs K₀ J I ⊆ (𝒬₁ ∪ 𝒬₂) ∪ (H ×ˢ H).biUnion fun CC =>
      (unitCmp hK a z₀ P Cs K₀ J I).filter fun q =>
        jcos hK a P I q.1.1 = CC.1 ∧ jcos hK a P I q.2.1 = CC.2 := by
    intro q hq
    by_cases h1 : (#(jcos hK a P I q.1.1) : ℝ) ≤ lam' * #P
    · exact mem_union_left _ (mem_union_left _ (by rw [h𝒬₁]; exact mem_filter.2 ⟨hq, h1⟩))
    by_cases h2 : (#(jcos hK a P I q.2.1) : ℝ) ≤ lam' * #P
    · exact mem_union_left _ (mem_union_right _ (by rw [h𝒬₂]; exact mem_filter.2 ⟨hq, h2⟩))
    obtain ⟨hcmp, -⟩ := mem_listCmp.1 (mem_unitCmp.1 hq).1
    obtain ⟨hq1, hq2, -⟩ := mem_cmpBetween.1 hcmp
    refine mem_union_right _ (mem_biUnion.2 ⟨(jcos hK a P I q.1.1, jcos hK a P I q.2.1), ?_,
      mem_filter.2 ⟨hq, rfl, rfl⟩⟩)
    rw [hH]
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_image_of_mem _ (mem_offDiag.1 hq1).1, not_le.1 h1⟩,
      mem_filter.2 ⟨mem_image_of_mem _ (mem_offDiag.1 hq2).1, not_le.1 h2⟩⟩
  have hnat := (card_le_card hcover).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) card_biUnion_le))
  have hreal : (#(unitCmp hK a z₀ P Cs K₀ J I) : ℝ) ≤ #𝒬₁ + #𝒬₂ + ∑ CC ∈ H ×ˢ H,
      (#((unitCmp hK a z₀ P Cs K₀ J I).filter fun q =>
        jcos hK a P I q.1.1 = CC.1 ∧ jcos hK a P I q.2.1 = CC.2) : ℝ) := by
    exact_mod_cast hnat
  -- a light coset of `x`: the first match of the swapped motion
  have hb1 : (#𝒬₁ : ℝ) ≤ midBnd #P (Real.log (2 * #P)) CI CG K₀ lam' := by
    rw [← card_image_of_injective 𝒬₁ hsw]
    refine card_light_src_le (hK := hK) (a := a) (z₀ := z₀) (I := I) hPL hCI hGK hCG hK₀ hl'.le
      ?_ ?_ ?_ ?_ ?_ <;>
      intro q' hq' <;> obtain ⟨q, hq, rfl⟩ := mem_image.1 hq' <;> rw [h𝒬₁] at hq <;>
      obtain ⟨hqU, hlight⟩ := mem_filter.1 hq <;> obtain ⟨hqL, hu⟩ := mem_unitCmp.1 hqU <;>
      obtain ⟨hcmp, -, hyV, hy'o, -, hmid⟩ := mem_listCmp.1 hqL
    · exact swap_mem_cmp hcmp
    · exact hmid
    · show UnitOn hK I (motK (q.1, q.2.swap)).1
      rw [motK_swap_fst]
      exact unitOn_neg hu
    · exact fun 𝔭 h𝔭 => hy'o 𝔭 (hIJ h𝔭)
    · exact hlight
  -- a light coset of `x′`: the second match of the swapped motion
  have hb2 : (#𝒬₂ : ℝ) ≤ midBnd #P (Real.log (2 * #P)) CI CG K₀ lam' := by
    rw [← card_image_of_injective 𝒬₂ hsw]
    refine card_light_tgt_le (hK := hK) (a := a) (z₀ := z₀) (I := I) hPL hCI hGK hCG hK₀ hl'.le
      ?_ ?_ ?_ ?_ ?_ <;>
      intro q' hq' <;> obtain ⟨q, hq, rfl⟩ := mem_image.1 hq' <;> rw [h𝒬₂] at hq <;>
      obtain ⟨hqU, hlight⟩ := mem_filter.1 hq <;> obtain ⟨hqL, hu⟩ := mem_unitCmp.1 hqU <;>
      obtain ⟨hcmp, -, hyV, hy'o, -, hmid⟩ := mem_listCmp.1 hqL
    · exact swap_mem_cmp hcmp
    · exact hmid
    · show UnitOn hK I (motK (q.1, q.2.swap)).1
      rw [motK_swap_fst]
      exact unitOn_neg hu
    · exact fun 𝔭 h𝔭 => (mem_Vset.1 hyV).2.1 𝔭 (hIJ h𝔭)
    · exact hlight
  -- the heavy cosets number at most `1/λ′`
  have hHc : (#H : ℝ) ≤ 1 / lam' := by
    have h := card_heavy_le (hK := hK) (a := a) (Z := P) (I := I) (μ := lam' * #P)
    rw [← hH] at h
    rw [le_div_iff₀ hl']
    have h' : (#H : ℝ) * lam' * #P ≤ 1 * #P := by linarith
    exact le_of_mul_le_mul_right h' hn
  have hM := midBnd_nonneg (n := #P) (L := Real.log (2 * #P)) (CI := CI) (CG := CG) (K₀ := K₀)
    (Nat.cast_nonneg _) hL hCI hCG (by linarith) hl
  have hb3 : ∑ CC ∈ H ×ˢ H, (#((unitCmp hK a z₀ P Cs K₀ J I).filter fun q =>
        jcos hK a P I q.1.1 = CC.1 ∧ jcos hK a P I q.2.1 = CC.2) : ℝ) ≤
      1 / lam' * (1 / lam') * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
    calc _ ≤ ∑ _CC ∈ H ×ˢ H, midBnd #P (Real.log (2 * #P)) CI CG K₀ lam :=
          sum_le_sum fun CC _ => card_heavyCase_le ha hPL hCI hGK hCG hK₀ hL hIJ hl hVc CC.1 CC.2
      _ = (#H : ℝ) * #H * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
          rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      _ ≤ 1 / lam' * (1 / lam') * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam :=
          mul_le_mul_of_nonneg_right (mul_le_mul hHc hHc (Nat.cast_nonneg _)
            (le_trans (Nat.cast_nonneg _) hHc)) hM
  linarith

open scoped Classical in
/-- **The count of Section 17.2.** If `#J = 2r` and `λ ≥ L^{C∗}/q_I` for every `r` places
`I ⊆ J`, the comparisons of (17.3) number at most `(2r choose r)` times
`2^r M(λ) + 2M(L^{−1000}) + L^{2000} M(λ)`, `M` the bound of (13.1) ("All subset and sign choices
cost constants depending on `a`"). -/
theorem card_listCmp_le (ha : ∀ 𝔭 c, a 𝔭 c ≠ 0) (hPL : PointLineBound CI) (hCI : 0 ≤ CI)
    (hGK : RichMotionTail (P.image (algebraMap K ℂ)) CG) (hCG : 0 ≤ CG) (hK₀ : 2 ≤ K₀)
    (hL1 : 1 ≤ Real.log (2 * #P)) {J : Finset (HeightOneSpectrum (𝓞 K))} {r : ℕ}
    (hJ : #J = 2 * r) (hJp : ∀ 𝔭 ∈ J, 0 < (resChar 𝔭.asIdeal : ℝ)) {lam : ℝ}
    (hlam : ∀ I ⊆ J, #I = r →
      Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) ≤ lam) :
    (#(listCmp hK a z₀ P Cs K₀ J) : ℝ) ≤ ((2 * r).choose r : ℝ) *
      (2 ^ r * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam +
        2 * midBnd #P (Real.log (2 * #P)) CI CG K₀ (Real.log (2 * #P) ^ (-1000 : ℝ)) +
        Real.log (2 * #P) ^ (1000 : ℝ) * Real.log (2 * #P) ^ (1000 : ℝ) *
          midBnd #P (Real.log (2 * #P)) CI CG K₀ lam) := by
  have hL0 : 0 < Real.log (2 * #P) := by linarith
  have hn : 0 < (#P : ℝ) := by
    by_contra h
    have h0 : (#P : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero, Real.log_zero] at hL1
    linarith
  have hnat := (card_le_card (listCmp_subset_cover (hK := hK) (a := a) (z₀ := z₀) (P := P)
    (Cs := Cs) (K₀ := K₀) hJ)).trans (card_biUnion_le.trans (sum_le_sum fun I _ =>
      (card_union_le _ _).trans (add_le_add card_biUnion_le le_rfl)))
  have hreal : (#(listCmp hK a z₀ P Cs K₀ J) : ℝ) ≤ ∑ I ∈ J.powersetCard r,
      ((∑ T ∈ I.powerset, (#(poleCmp hK a z₀ P Cs K₀ J I T) : ℝ)) +
        #(unitCmp hK a z₀ P Cs K₀ J I)) := by
    exact_mod_cast hnat
  have hl : 0 ≤ lam := by
    obtain ⟨I, hIJ, hIr⟩ := exists_subset_card_eq (show r ≤ #J by omega)
    exact le_trans (div_nonneg (Real.rpow_nonneg hL0.le _)
      (prod_pos fun 𝔭 h𝔭 => hJp 𝔭 (hIJ h𝔭)).le) (hlam I hIJ hIr)
  have hl' : 0 < Real.log (2 * #P) ^ (-1000 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hinv : 1 / Real.log (2 * #P) ^ (-1000 : ℝ) = Real.log (2 * #P) ^ (1000 : ℝ) := by
    rw [Real.rpow_neg hL0.le, one_div, inv_inv]
  have hM := midBnd_nonneg (n := #P) (L := Real.log (2 * #P)) (CI := CI) (CG := CG) (K₀ := K₀)
    (Nat.cast_nonneg _) hL0.le hCI hCG (by linarith) hl
  have hterm : ∀ I ∈ J.powersetCard r,
      (∑ T ∈ I.powerset, (#(poleCmp hK a z₀ P Cs K₀ J I T) : ℝ)) +
        #(unitCmp hK a z₀ P Cs K₀ J I) ≤
      2 ^ r * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam +
        2 * midBnd #P (Real.log (2 * #P)) CI CG K₀ (Real.log (2 * #P) ^ (-1000 : ℝ)) +
        Real.log (2 * #P) ^ (1000 : ℝ) * Real.log (2 * #P) ^ (1000 : ℝ) *
          midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
    intro I hI
    obtain ⟨hIJ, hIr⟩ := mem_powersetCard.1 hI
    have hq : 0 < ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) := prod_pos fun 𝔭 h𝔭 => hJp 𝔭 (hIJ h𝔭)
    have hlI : 0 ≤ Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) :=
      div_nonneg (Real.rpow_nonneg hL0.le _) hq.le
    have hVc : ∀ z ∈ Vset hK a z₀ P Cs J, ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2,
        (#(jcls hK a z₀ P I c z) : ℝ) ≤
          (Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ)) * #P := by
      intro z hz c
      refine ((mem_Vset.1 hz).2.2 I hIJ c).trans (le_of_eq ?_)
      ring
    have hmono := midBnd_mono (n := #P) (K₀ := K₀) (Nat.cast_nonneg _) hL0.le hCI hCG hlI
      (hlam I hIJ hIr)
    -- Case A
    have hA : ∑ T ∈ I.powerset, (#(poleCmp hK a z₀ P Cs K₀ J I T) : ℝ) ≤
        2 ^ r * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
      calc _ ≤ ∑ _T ∈ I.powerset, midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
            refine sum_le_sum fun T _ => (card_caseA_le (hK := hK) (z₀ := z₀) (I := I) ha hPL hCI
              hGK hCG hK₀ (cOf T) hlI
              (Vset_subset J) (fun z hz 𝔭 h𝔭 => (mem_Vset.1 hz).2.1 𝔭 (hIJ h𝔭))
              (fun z hz => hVc z hz (cOf T)) ?_ ?_ ?_ ?_ ?_).trans hmono
            · exact fun q hq => (mem_listCmp.1 (mem_poleCmp.1 hq).1).1
            · exact fun q hq => (mem_listCmp.1 (mem_poleCmp.1 hq).1).2.2.2.2.1
            · exact fun q hq => (mem_listCmp.1 (mem_poleCmp.1 hq).1).2.2.1
            · exact fun q hq 𝔭 h𝔭 => (mem_listCmp.1 (mem_poleCmp.1 hq).1).2.2.2.1 𝔭 (hIJ h𝔭)
            · exact fun q hq => (mem_poleCmp.1 hq).2
        _ = 2 ^ r * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam := by
            rw [sum_const, nsmul_eq_mul, card_powerset, hIr]
            push_cast
            ring
    -- Case B
    have hB := card_unitCase_le ha hPL hCI hGK hCG hK₀ hL0.le hn hIJ hlI hl' hVc
    rw [hinv] at hB
    have hB' : Real.log (2 * #P) ^ (1000 : ℝ) * Real.log (2 * #P) ^ (1000 : ℝ) *
        midBnd #P (Real.log (2 * #P)) CI CG K₀
          (Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ)) ≤
        Real.log (2 * #P) ^ (1000 : ℝ) * Real.log (2 * #P) ^ (1000 : ℝ) *
          midBnd #P (Real.log (2 * #P)) CI CG K₀ lam :=
      mul_le_mul_of_nonneg_left hmono (mul_nonneg (Real.rpow_nonneg hL0.le _)
        (Real.rpow_nonneg hL0.le _))
    linarith
  calc (#(listCmp hK a z₀ P Cs K₀ J) : ℝ) ≤ _ := hreal
    _ ≤ ∑ _I ∈ J.powersetCard r, (2 ^ r * midBnd #P (Real.log (2 * #P)) CI CG K₀ lam +
        2 * midBnd #P (Real.log (2 * #P)) CI CG K₀ (Real.log (2 * #P) ^ (-1000 : ℝ)) +
        Real.log (2 * #P) ^ (1000 : ℝ) * Real.log (2 * #P) ^ (1000 : ℝ) *
          midBnd #P (Real.log (2 * #P)) CI CG K₀ lam) := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, hJ]

end Assembly

/-- **Estimate (17.3) of Section 17.2**, the statement `ListComparisons`, on the Guth–Katz theorem
(`guthKatz`) and the point-line bound (`pointLineBound`): with `a = 2r`,
`r = ⌈(|C∗| + 8800)/ϵ⌉`, the comparisons number at most `n³L^{−99}` for large `n`. -/
theorem listComparisons : ListComparisons := by
  intro ϵ Cs hϵ
  obtain ⟨CI, hCI1, hPL⟩ := pointLineBound
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  have hCI : 0 ≤ CI := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈(|Cs| + 8800) / ϵ⌉₊ := ⟨_, rfl⟩
  have hpos : 0 < (|Cs| + 8800) / ϵ := div_pos (by positivity) hϵ
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  have hϵr : |Cs| + 8800 ≤ ϵ * r := by
    have h := Nat.le_ceil ((|Cs| + 8800) / ϵ)
    rw [← hr, div_le_iff₀ hϵ] at h
    linarith
  have hCs : Cs - ϵ * r ≤ -8800 := by
    have := le_abs_self Cs
    linarith
  have hev := (listBound_eventually r (A := ((2 * r).choose r : ℝ)) (Nat.cast_nonneg _) hCI
    hCG).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨2 * r, by omega, 1, max 1 ⌈Real.exp X⌉₊, ?_⟩
  intro K _ P hnP hK a z₀ ha J hJ hJp
  have hn1 : (1 : ℝ) ≤ #P := by
    have : 1 ≤ #P := le_trans (le_max_left _ _) hnP
    exact_mod_cast this
  have hn0 : (0 : ℝ) < #P := by linarith
  have hnX : Real.exp X ≤ #P := by
    have h1 : ⌈Real.exp X⌉₊ ≤ #P := le_trans (le_max_right _ _) hnP
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hXL : X ≤ Real.log (2 * #P) := by
    have h1 : X ≤ Real.log #P := by
      rw [← Real.log_exp X]
      exact Real.log_le_log (Real.exp_pos X) hnX
    have h2 := Real.log_le_log hn0 (by linarith : (#P : ℝ) ≤ 2 * #P)
    linarith
  obtain ⟨hbound, hL1⟩ := hX _ hXL
  have hL0 : 0 < Real.log (2 * #P) := by linarith
  have hK₀ : 2 ≤ Real.exp (Real.log (2 * #P) ^ (3 / 20 : ℝ)) := by
    have h1 : 1 ≤ Real.log (2 * #P) ^ (3 / 20 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have h2 := Real.add_one_le_exp (Real.log (2 * #P) ^ (3 / 20 : ℝ))
    linarith
  have hJpos : ∀ 𝔭 ∈ J, 0 < (resChar 𝔭.asIdeal : ℝ) := fun 𝔭 h𝔭 =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) (hJp 𝔭 h𝔭)
  have hlam : ∀ I ⊆ J, #I = r → Real.log (2 * #P) ^ Cs / ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) ≤
      Real.log (2 * #P) ^ (Cs - ϵ * r) := by
    intro I hIJ hIr
    have hprod : Real.log (2 * #P) ^ (ϵ * r) ≤ ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) := by
      calc Real.log (2 * #P) ^ (ϵ * r) = ∏ _𝔭 ∈ I, Real.log (2 * #P) ^ ϵ := by
            rw [prod_const, hIr, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        _ ≤ ∏ 𝔭 ∈ I, (resChar 𝔭.asIdeal : ℝ) :=
            prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos hL0 _).le)
              fun 𝔭 h𝔭 => hJp 𝔭 (hIJ h𝔭)
    rw [Real.rpow_sub hL0]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) (Real.rpow_pos_of_pos hL0 _)
      hprod
  have hcount := card_listCmp_le (hK := hK) (a := a) (z₀ := z₀) ha hPL hCI (hGK _) hCG hK₀ hL1
    (r := r) (by omega) hJpos hlam
  have hl : 0 ≤ Real.log (2 * #P) ^ (Cs - ϵ * r) := Real.rpow_nonneg hL0.le _
  have hl4 : (Real.log (2 * #P) ^ (Cs - ϵ * r)) ^ (1 / 4 : ℝ) ≤
      Real.log (2 * #P) ^ (-2200 : ℝ) := by
    rw [← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hb := hbound _ hl hl4
  simp only [midBnd_eq (#P : ℝ)] at hcount
  have h2 := mul_le_mul_of_nonneg_left hb (pow_nonneg hn0.le 3)
  nlinarith

/-- **Sections 17.1 to 17.3 give `ClassesStart` from the output of Section 17.1 alone**
(`GoodStart`), since estimate (17.3) of Section 17.2 is proved (`listComparisons`). -/
theorem classesStart_of_goodStart (hG : GoodStart) : ClassesStart :=
  classesStart_of_good hG listComparisons

/-- **Proposition 17.1 at `S = L` from the output of Section 17.1.** -/
theorem residueClasses_of_goodStart (hG : GoodStart) : ResidueClasses :=
  residueClasses_of_good hG listComparisons

/-- **Proposition 18.1 from Proposition 16.1 and the output of Section 17.1.** -/
theorem smallDifferenceSets_of_goodStart (h16 : LargeCharacteristics) (hG : GoodStart) :
    SmallDifferenceSets :=
  smallDifferenceSets_of_good h16 hG listComparisons

end ArithmeticRigidity.AssertionB
