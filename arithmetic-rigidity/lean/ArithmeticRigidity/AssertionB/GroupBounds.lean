/-
The bound for one group in the proof of Proposition 16.1 of Price's manuscript (Hexagon
2612.03581v1), with the numbers of the manuscript.

Section 16, proof of Proposition 16.1: "Put `ζ = θ/10`, take `b` even with `ζb/2 > C + 50`, then
take `A` sufficiently large for Section 15. Assign every unordered pair in `U` to the earlier of
its two groups ... Work separately for each `j` with segments thus beginning in `U_j`, so their
second points belong to `V = U_{≥j}`. Use the active places for this `j`." The active places are
"the eligible places of intervals strictly before `j` in the unrestricted range".

"Such a selected motion is unit at all inactive places. A nonunit over `p > √n F^{−20}` would give
`l_g ≤ √n F^{20} L^C` by property 1. A nonunit over `R ≤ p ≤ √n F^{−20}` for `j ≤ N` would give
`l_g ≤ nL^C/R ≤ n/R^{0.6}`. Both use the forced input residue. Also, at active places in any
interval with start `R' > n^{1/(2b)}`, the motion is nonunit over fewer than `b` distinct rational
primes in that interval. Otherwise `b` such primes give a product exceeding `√n` and `b` forced
input residues. By (15.1) on `V`, this gives `l_g ≤ √n L^C`, impossible."

THIS FILE (Claude):
* `ClassesOut`: the output of `LargeResidueClasses` for one point set and one list of places.
* `grp`, `sfx`, `gsegs`: the group `U_j`, the set `U_{≥j}` and the segments from `U_j` to
  `U_{≥j}`; `ivPl`, `actPl`, `smallIv`: the listed places of the interval `i`, the active places
  for `j` and the intervals before `j` with `R_i ≤ n^{1/(2b)}`, `b = 2s`; `k2`: the cutoff
  `n/R_j^{0.5}` of (15.2) for `j < N`.
* `inactive_classes` and `large_classes`: the class bounds for "unit at all inactive places" and
  for "fewer than `b` distinct rational primes" in a large interval.
* `card_sdiff_rem_le`: the cost of the segment exclusions of a group, at most
  `|U_j| n segCost + C_b n² L^{−0.1}`.
* `exists_group_bound`: for each `j ≤ N`, all segments from `U_j` to `U_{≥j}` but
  `|U_j| n segCost + n² cmpCost` have at most `2(2L^{|C|+10} + 1)^{N d (⌊L^{2ζ}⌋ + b)}` order
  vectors per length.
-/
import ArithmeticRigidity.AssertionB.OrderNumerics

open Finset Module NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

section Out

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The output of `LargeResidueClasses` for one point set with `n` points, `L = log 2n`, one list
`Λ` of places, the constants `C_p`, `C_b`, `A` and `b`: the normalization `a, z₀`, the sets
`U ⊆ P₀`, the groups `ix ≤ N`, property 1, property 2 ((15.1) and the double agreements), (15.2)
and the two bounds of Section 10.9. -/
structure ClassesOut (hK : ConjStable K) (n : ℕ) (L Cp Cb A : ℝ) (b : ℕ)
    (Λ : Finset (HeightOneSpectrum (𝓞 K))) (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K)
    (P₀ U : Finset K) (ix : K → ℕ) (N : ℕ) : Prop where
  sub : U ⊆ P₀
  ne : ∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0
  int : ∀ x ∈ P₀, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x
  iv : ∀ i : ℕ, i < N ↔ ivStart n A i ≤ eligBound n
  ix_le : ∀ x ∈ U, ix x ≤ N
  p1 : ∀ 𝔭 ∈ Λ, ∀ c : Fin 2, ∀ x ∈ U,
    (#(U.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
      n * L ^ Cp / min (resChar 𝔭.asIdeal : ℝ) (Real.sqrt n)
  p2 : ∀ j ≤ N, ∀ i < j, ∀ J ⊆ Λ, (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → #J ≤ b →
    Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
    ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2), ∀ x ∈ U, j ≤ ix x →
      (#(U.filter fun y => j ≤ ix y ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
        n * L ^ Cp / min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (Real.sqrt n)
  dbl : ∀ j ≤ N, ∀ i < j, ∀ 𝔭 ∈ Λ, InIv n A i (resChar 𝔭.asIdeal) → ∀ x ∈ U, j ≤ ix x →
    (#(U.filter fun y => j ≤ ix y ∧ SameRes hK a 𝔭 0 x y ∧ SameRes hK a 𝔭 1 x y) : ℝ) ≤
      n / (resChar 𝔭.asIdeal * L ^ (100 : ℝ))
  e152 : ∀ j < N, ∀ (ε : Fin 2) (M : Finset (K × K)),
    (∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧ kStar n ≤ #(omatch hK P₀ ε g) ∧
      (#(omatch hK P₀ ε g) : ℝ) ≤ n / ivStart n A j ^ (1 / 2 : ℝ)) →
    ∑ g ∈ M, (#(omatch hK (U.filter fun x => ix x = j) ε g) : ℝ) ^ 2 ≤
      Cb * n ^ 3 * L ^ (-29 : ℝ)
  rich : (#(P₀.offDiag.filter fun q => RichSeg P₀ (L ^ (1 / 10 : ℝ)) q) : ℝ) ≤
    Cb * n ^ 2 * L ^ (-1 / 10 : ℝ)
  e109 : (#((cmpBetween P₀.offDiag P₀.offDiag).filter fun q =>
      ¬ RichSeg P₀ (L ^ (1 / 10 : ℝ)) q.1 ∧
      (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) ≤ kStar n ∧
      (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) ≤ kStar n) : ℝ) ≤
    Cb * n ^ 3 * L ^ (1 / 10 : ℝ)

end Out

/-! ### The groups, the active places and the intervals -/

/-- The group `U_j = {x ∈ U : ix x = j}`. -/
def grp {K : Type*} (U : Finset K) (ix : K → ℕ) (j : ℕ) : Finset K :=
  U.filter fun x => ix x = j

/-- The set `U_{≥j} = {x ∈ U : j ≤ ix x}`. -/
def sfx {K : Type*} (U : Finset K) (ix : K → ℕ) (j : ℕ) : Finset K :=
  U.filter fun x => j ≤ ix x

/-- The segments from `U_j` to `U_{≥j}`. -/
def gsegs {K : Type*} [DecidableEq K] (U : Finset K) (ix : K → ℕ) (j : ℕ) : Finset (K × K) :=
  (grp U ix j ×ˢ sfx U ix j).filter fun q => q.1 ≠ q.2

theorem mem_grp {K : Type*} {U : Finset K} {ix : K → ℕ} {j : ℕ} {x : K} :
    x ∈ grp U ix j ↔ x ∈ U ∧ ix x = j := mem_filter

theorem mem_sfx {K : Type*} {U : Finset K} {ix : K → ℕ} {j : ℕ} {x : K} :
    x ∈ sfx U ix j ↔ x ∈ U ∧ j ≤ ix x := mem_filter

theorem mem_gsegs {K : Type*} [DecidableEq K] {U : Finset K} {ix : K → ℕ} {j : ℕ}
    {q : K × K} : q ∈ gsegs U ix j ↔ q.1 ∈ grp U ix j ∧ q.2 ∈ sfx U ix j ∧ q.1 ≠ q.2 := by
  rw [gsegs, mem_filter, mem_product, and_assoc]

theorem grp_subset_sfx {K : Type*} (U : Finset K) (ix : K → ℕ) (j : ℕ) :
    grp U ix j ⊆ sfx U ix j := fun x hx => by
  rw [mem_grp] at hx
  exact mem_sfx.2 ⟨hx.1, hx.2.ge⟩

section Places

variable {K : Type*} [Field K] [NumberField K]

/-- The listed places of the interval `i`: eligible, over a prime in `[R_i, R_{i+1})`. -/
noncomputable def ivPl (n : ℕ) (A : ℝ) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (i : ℕ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  Λ.filter fun 𝔭 => InIv n A i (resChar 𝔭.asIdeal)

open Classical in
/-- The active places for the group `j`: the eligible places of the intervals `i < j`. -/
noncomputable def actPl (n : ℕ) (A : ℝ) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (j : ℕ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (range j).biUnion (ivPl n A Λ)

omit [NumberField K] in
theorem mem_ivPl {n : ℕ} {A : ℝ} {Λ : Finset (HeightOneSpectrum (𝓞 K))} {i : ℕ}
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ ivPl n A Λ i ↔ 𝔭 ∈ Λ ∧ InIv n A i (resChar 𝔭.asIdeal) := mem_filter

omit [NumberField K] in
theorem mem_actPl {n : ℕ} {A : ℝ} {Λ : Finset (HeightOneSpectrum (𝓞 K))} {j : ℕ}
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ actPl n A Λ j ↔ ∃ i < j, 𝔭 ∈ Λ ∧ InIv n A i (resChar 𝔭.asIdeal) := by
  classical
  rw [actPl, mem_biUnion]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, mem_range.1 hi, mem_ivPl.1 h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, mem_range.2 hi, mem_ivPl.2 h⟩

omit [NumberField K] in
theorem actPl_subset (n : ℕ) (A : ℝ) (Λ : Finset (HeightOneSpectrum (𝓞 K))) (j : ℕ) :
    actPl n A Λ j ⊆ Λ := fun 𝔭 h𝔭 => by
  obtain ⟨i, -, h, -⟩ := mem_actPl.1 h𝔭
  exact h

omit [NumberField K] in
theorem ivPl_subset_actPl {n : ℕ} {A : ℝ} {Λ : Finset (HeightOneSpectrum (𝓞 K))} {i j : ℕ}
    (hi : i ∈ range j) : ivPl n A Λ i ⊆ actPl n A Λ j := by
  classical
  exact subset_biUnion_of_mem (ivPl n A Λ) hi

end Places

/-- The intervals before `j` with `R_i ≤ n^{1/(2b)}`, `b = 2s`. -/
noncomputable def smallIv (n : ℕ) (A : ℝ) (s j : ℕ) : Finset ℕ :=
  (range j).filter fun i => ivStart n A i ≤ (n : ℝ) ^ (1 / (4 * s : ℝ))

/-- The cutoff `K₂` of the selected motions in the group `j`: `n/R_j^{0.5}` for `j < N`, and
`K_*` for the final group. -/
noncomputable def k2 (n : ℕ) (A : ℝ) (N j : ℕ) : ℝ :=
  if j < N then n / ivStart n A j ^ (1 / 2 : ℝ) else kStar n

/-! ### Facts about `n` and `L` -/

theorem four_le_of_log {n : ℕ} (hL : 3 ≤ Real.log (2 * n)) : 4 ≤ n := by
  have hn : (0 : ℝ) < 2 * n := by
    by_contra h
    push Not at h
    have : Real.log (2 * n) ≤ 0 := by
      have h0 : (2 : ℝ) * n = 0 := le_antisymm h (by positivity)
      rw [h0, Real.log_zero]
    linarith
  have h1 : Real.exp 3 ≤ 2 * n := by
    rw [← Real.exp_log hn]
    exact Real.exp_le_exp.2 hL
  have h2 : (8 : ℝ) ≤ Real.exp 3 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [this]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 3
    norm_num at this
    linarith
  have : (4 : ℝ) ≤ n := by linarith
  exact_mod_cast this

/-! ### Unit at the inactive places, and few nonunit primes in the large intervals -/

section Bounds

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K} {n : ℕ}
  {L Cp Cb A : ℝ} {b : ℕ} {Λ : Finset (HeightOneSpectrum (𝓞 K))}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P₀ U : Finset K} {ix : K → ℕ} {N : ℕ}

/-- `L^{C_p} < F^{25}` and `F ≥ 1` give `L^{C_p} F^{20} < F^{45}`. -/
theorem rpow_mul_bigF_lt {L Cp : ℝ} {n : ℕ} (hL : 1 ≤ L) (hF : L ^ |Cp| < bigF n ^ 25) :
    L ^ Cp * bigF n ^ 20 < bigF n ^ 45 := by
  have h1 : L ^ Cp ≤ L ^ |Cp| := Real.rpow_le_rpow_of_exponent_le hL (le_abs_self Cp)
  have hF0 : 0 < bigF n ^ 20 := pow_pos (bigF_pos n) 20
  calc L ^ Cp * bigF n ^ 20 < bigF n ^ 25 * bigF n ^ 20 :=
        mul_lt_mul_of_pos_right (h1.trans_lt hF) hF0
    _ = bigF n ^ 45 := by rw [← pow_add]

/-- The bound `nL^{C_p}/(√n F^{−20}) < K_*/F^5` for the ineligible places. -/
theorem ineligible_lt {L Cp : ℝ} {n : ℕ} (hn : 0 < n) (hL : 1 ≤ L)
    (hF : L ^ |Cp| < bigF n ^ 25) :
    n * L ^ Cp / eligBound n < kStar n / bigF n ^ 5 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hF0 : 0 < bigF n := bigF_pos n
  have e1 : n * L ^ Cp / eligBound n = Real.sqrt n * (L ^ Cp * bigF n ^ 20) := by
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [eligBound, div_div_eq_mul_div, div_eq_iff hs.ne']
    linear_combination (-(L ^ Cp * bigF n ^ 20)) * hsq
  have e2 : kStar n / bigF n ^ 5 = Real.sqrt n * bigF n ^ 45 := by
    rw [kStar]
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left (rpow_mul_bigF_lt hL hF) hs

/-- **Unit at the inactive places** (Section 16: "A nonunit over `p > √n F^{−20}` would give
`l_g ≤ √n F^{20} L^C` by property 1. A nonunit over `R ≤ p ≤ √n F^{−20}` for `j ≤ N` would give
`l_g ≤ nL^C/R ≤ n/R^{0.6}`"): at a listed place that is not active for the group `j`, the single
coordinate classes in `U` of the points of `U_j` have fewer points than
`max(K_*/F^5, K₂/R_j^{0.1})`. -/
theorem inactive_classes (hc : ClassesOut hK n L Cp Cb A b Λ a z₀ P₀ U ix N)
    (hLdef : L = Real.log (2 * n)) (hL : 3 ≤ L) (hn : 0 < n) (hF : L ^ |Cp| < bigF n ^ 25)
    (hA : 3 * |Cp| + 20 ≤ A) (hΛ : ∀ 𝔭 ∈ Λ, L ^ A < resChar 𝔭.asIdeal) {j : ℕ} :
    ∀ 𝔭 ∈ Λ, 𝔭 ∉ actPl n A Λ j → ∃ B : ℝ, 0 ≤ B ∧
      B < max (kStar n / bigF n ^ 5) (k2 n A N j / ivStart n A j ^ (1 / 10 : ℝ)) ∧
      ∀ c : Fin 2, ∀ x ∈ grp U ix j,
        (#(U.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤ B := by
  intro 𝔭 h𝔭 hna
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnum : 0 ≤ (n : ℝ) * L ^ Cp := mul_nonneg hn'.le (Real.rpow_nonneg hL0.le _)
  have hEs : eligBound n ≤ Real.sqrt n := eligBound_le_sqrt n
  have hE0 : 0 < eligBound n :=
    div_pos (Real.sqrt_pos.2 hn') (pow_pos (bigF_pos n) 20)
  by_cases hel : (resChar 𝔭.asIdeal : ℝ) ≤ eligBound n
  · -- an eligible place of an interval `i ≥ j`
    have hR0 : ivStart n A 0 < resChar 𝔭.asIdeal := by
      rw [ivStart_zero, ← hLdef]
      exact hΛ 𝔭 h𝔭
    obtain ⟨i, hi1, hi2⟩ := exists_interval (by linarith [abs_nonneg Cp]) (hLdef ▸ hL1) hR0
    have hiv : InIv n A i (resChar 𝔭.asIdeal) := ⟨hi1, hi2, hel⟩
    have hji : j ≤ i := by
      by_contra hij
      push Not at hij
      exact hna (mem_actPl.2 ⟨i, hij, h𝔭, hiv⟩)
    have hiN : i < N := (hc.iv i).2 (hi1.trans hel)
    have hjN : j < N := lt_of_le_of_lt hji hiN
    have hA0 : 0 ≤ A := by linarith [abs_nonneg Cp]
    have hRj : ivStart n A j ≤ resChar 𝔭.asIdeal :=
      (ivStart_mono hA0 (hLdef ▸ hL1.le) hji).trans hi1
    have hR0' : 0 < ivStart n A j := Real.rpow_pos_of_pos (hLdef ▸ hL0) _
    refine ⟨n * L ^ Cp / ivStart n A j, div_nonneg hnum hR0'.le, ?_, ?_⟩
    · apply lt_max_of_lt_right
      simp only [k2, hjN, ↓reduceIte]
      -- `nL^C/R < n/R^{0.6}`, as `L^C < R^{0.4}`
      obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ivStart n A j := ⟨_, rfl⟩
      rw [← hR] at hR0' ⊢
      have hsplit : R = R ^ (1 / 2 : ℝ) * R ^ (1 / 10 : ℝ) * R ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hR0', ← Real.rpow_add hR0']
        norm_num
      have hLR : L ^ Cp < R ^ (2 / 5 : ℝ) := by
        have h1 : L ^ Cp < L ^ (A * (2 / 5)) :=
          Real.rpow_lt_rpow_of_exponent_lt hL1 (by linarith [le_abs_self Cp, abs_nonneg Cp])
        have h2 : L ^ (A * (2 / 5)) ≤ R ^ (2 / 5 : ℝ) := by
          rw [Real.rpow_mul hL0.le]
          apply Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) _ (by norm_num)
          have := ivStart_mono (n := n) hA0 (hLdef ▸ hL1.le) (Nat.zero_le j)
          rw [ivStart_zero, ← hLdef] at this
          rw [hR]
          exact this
        exact h1.trans_le h2
      have ha : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR0' _
      have hb : 0 < R ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hR0' _
      have hcc : 0 < R ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hR0' _
      rw [div_div]
      conv_lhs => rw [hsplit]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      calc (n : ℝ) * L ^ Cp * (R ^ (1 / 2 : ℝ) * R ^ (1 / 10 : ℝ)) =
            (n * (R ^ (1 / 2 : ℝ) * R ^ (1 / 10 : ℝ))) * L ^ Cp := by ring
        _ < (n * (R ^ (1 / 2 : ℝ) * R ^ (1 / 10 : ℝ))) * R ^ (2 / 5 : ℝ) :=
            mul_lt_mul_of_pos_left hLR (by positivity)
        _ = n * (R ^ (1 / 2 : ℝ) * R ^ (1 / 10 : ℝ) * R ^ (2 / 5 : ℝ)) := by ring
    · intro c x hx
      have hxU := (mem_grp.1 hx).1
      refine (hc.p1 𝔭 h𝔭 c x hxU).trans (div_le_div_of_nonneg_left hnum hR0' ?_)
      exact le_min hRj (hRj.trans (hel.trans hEs))
  · -- an ineligible place
    push Not at hel
    refine ⟨n * L ^ Cp / eligBound n, div_nonneg hnum hE0.le,
      lt_max_of_lt_left (ineligible_lt hn hL1.le hF), ?_⟩
    intro c x hx
    have hxU := (mem_grp.1 hx).1
    exact (hc.p1 𝔭 h𝔭 c x hxU).trans
      (div_le_div_of_nonneg_left hnum hE0 (le_min hel.le hEs))

omit [NumberField K] in
/-- In a large interval, `b = 2s` places with distinct primes have `∏ p ≥ √n`. -/
theorem sqrt_le_prod_of_large {n : ℕ} {A : ℝ} {s i : ℕ} (hs : 1 ≤ s)
    {Λ J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : J ⊆ ivPl n A Λ i) (hJs : #J = 2 * s)
    (hlarge : ¬ ivStart n A i ≤ (n : ℝ) ^ (1 / (4 * s : ℝ))) :
    Real.sqrt n ≤ ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := by
  push Not at hlarge
  have h0 : 0 ≤ (n : ℝ) ^ (1 / (4 * s : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hle : ∀ 𝔭 ∈ J, (n : ℝ) ^ (1 / (4 * s : ℝ)) ≤ resChar 𝔭.asIdeal := fun 𝔭 h𝔭 =>
    hlarge.le.trans (mem_ivPl.1 (hJ h𝔭)).2.1
  calc Real.sqrt n = ((n : ℝ) ^ (1 / (4 * s : ℝ))) ^ (2 * s) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
        congr 1
        have : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
        push_cast
        field_simp
        ring
    _ = ∏ _𝔭 ∈ J, (n : ℝ) ^ (1 / (4 * s : ℝ)) := by rw [prod_const, hJs]
    _ ≤ ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := prod_le_prod₀ (fun _ _ => h0) hle

omit [NumberField K] in
/-- In a small interval, `s` places have `∏ p ≤ √n` ("since the products are at most
`n^{1.1/4}`"). -/
theorem prod_le_sqrt_of_small {n : ℕ} {A : ℝ} {s i : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    {Λ J : Finset (HeightOneSpectrum (𝓞 K))} (hJ : J ⊆ ivPl n A Λ i) (hJs : #J = s)
    (hsmall : ivStart n A i ≤ (n : ℝ) ^ (1 / (4 * s : ℝ))) :
    ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) ≤ Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hle : ∀ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) ≤ (n : ℝ) ^ (11 / (40 * s : ℝ)) := by
    intro 𝔭 h𝔭
    have h1 := (mem_ivPl.1 (hJ h𝔭)).2.2.1
    rw [ivStart_succ] at h1
    refine h1.le.trans ?_
    calc ivStart n A i ^ (11 / 10 : ℝ) ≤ ((n : ℝ) ^ (1 / (4 * s : ℝ))) ^ (11 / 10 : ℝ) :=
          Real.rpow_le_rpow (ivStart_nonneg n A i) hsmall (by norm_num)
      _ = (n : ℝ) ^ (11 / (40 * s : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 1
          field_simp
          ring
  calc ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) ≤ ∏ _𝔭 ∈ J, (n : ℝ) ^ (11 / (40 * s : ℝ)) :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hle
    _ = (n : ℝ) ^ (11 / 40 : ℝ) := by
        rw [prod_const, hJs, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
        congr 1
        field_simp
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ = Real.sqrt n := (Real.sqrt_eq_rpow _).symm

/-- **Few nonunit primes in a large interval** (Section 16: "Otherwise `b` such primes give a
product exceeding `√n` and `b` forced input residues. By (15.1) on `V`, this gives
`l_g ≤ √n L^C`, impossible"): in an interval before `j` with `R_i > n^{1/(2b)}`, the joint classes
in `U_{≥j}` of (15.1) over `b = 2s` places with distinct primes have fewer points than
`K_*/F^5`. -/
theorem large_classes {s : ℕ} (hc : ClassesOut hK n L Cp Cb A (2 * s) Λ a z₀ P₀ U ix N)
    (hL : 1 ≤ L) (hn : 0 < n) (hF : L ^ |Cp| < bigF n ^ 25) (hs : 1 ≤ s) {j : ℕ}
    (hj : j ≤ N) :
    ∀ i ∈ range j, i ∉ smallIv n A s j → ∃ B : ℝ, 0 ≤ B ∧
      B < max (kStar n / bigF n ^ 5) (k2 n A N j / ivStart n A j ^ (1 / 10 : ℝ)) ∧
      ∀ J ⊆ ivPl n A Λ i, #J = 2 * s →
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
        ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ grp U ix j,
          (#((sfx U ix j).filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤ B := by
  intro i hi hns
  have hlarge : ¬ ivStart n A i ≤ (n : ℝ) ^ (1 / (4 * s : ℝ)) := fun h =>
    hns (mem_filter.2 ⟨hi, h⟩)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hnum : 0 ≤ (n : ℝ) * L ^ Cp := mul_nonneg hn'.le (Real.rpow_nonneg (by linarith) _)
  have hE0 : 0 < eligBound n := div_pos hsq (pow_pos (bigF_pos n) 20)
  refine ⟨n * L ^ Cp / Real.sqrt n, div_nonneg hnum hsq.le, ?_, ?_⟩
  · apply lt_max_of_lt_left
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left hnum hE0 (eligBound_le_sqrt n))
      (ineligible_lt hn hL hF)
  · intro J hJ hJs hJinj c x hx
    obtain ⟨hxU, hxj⟩ := mem_grp.1 hx
    have hJΛ : J ⊆ Λ := fun 𝔭 h𝔭 => (mem_ivPl.1 (hJ h𝔭)).1
    have h2 := hc.p2 j hj i (mem_range.1 hi) J hJΛ (fun 𝔭 h𝔭 => (mem_ivPl.1 (hJ h𝔭)).2)
      hJs.le hJinj c x hxU hxj.ge
    rw [min_eq_right (sqrt_le_prod_of_large hs hJ hJs hlarge)] at h2
    refine le_trans ?_ h2
    have hsub : (sfx U ix j).filter (fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) ⊆
        U.filter fun y => j ≤ ix y ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y := by
      intro y hy
      obtain ⟨hy, hys⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨(mem_sfx.1 hy).1, (mem_sfx.1 hy).2, hys⟩
    exact_mod_cast card_le_card hsub

/-! ### The cost of the segment exclusions of a group -/

omit [NumberField K] in
/-- Facts about an active place: it is listed, of an interval `i < j`, and its prime is at most
`√n F^{−20} ≤ √n ≤ n`. -/
theorem active_facts {n : ℕ} {A : ℝ} {Λ : Finset (HeightOneSpectrum (𝓞 K))} {j : ℕ}
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ actPl n A Λ j) :
    ∃ i < j, 𝔭 ∈ Λ ∧ InIv n A i (resChar 𝔭.asIdeal) ∧
      (resChar 𝔭.asIdeal : ℝ) ≤ Real.sqrt n ∧ resChar 𝔭.asIdeal ≤ n := by
  obtain ⟨i, hij, h𝔭Λ, hiv⟩ := mem_actPl.1 h𝔭
  have h1 : (resChar 𝔭.asIdeal : ℝ) ≤ Real.sqrt n := hiv.2.2.trans (eligBound_le_sqrt n)
  have h2 : Real.sqrt n ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
  refine ⟨i, hij, h𝔭Λ, hiv, h1, ?_⟩
  exact_mod_cast h1.trans h2

/-- `∑ 1/p ≤ L^ζ σ(L)` over listed places with `p ≤ n`, with `d ≤ L^ζ`. -/
theorem sum_inv_le_sigL {n : ℕ} (hn : 1 ≤ n) {L ζ : ℝ} (hLdef : L = Real.log (2 * n))
    (hL : 1 ≤ L) (hd : (finrank ℚ K : ℝ) ≤ L ^ ζ) (F : Finset (HeightOneSpectrum (𝓞 K)))
    (hF : ∀ 𝔭 ∈ F, resChar 𝔭.asIdeal ≤ n) :
    ∑ 𝔭 ∈ F, (resChar 𝔭.asIdeal : ℝ)⁻¹ ≤ L ^ ζ * sigL L := by
  have h := sum_inv_places_le n hn F hF
  rw [← hLdef] at h
  exact h.trans (mul_le_mul_of_nonneg_right hd (sigL_nonneg hL))

/-- **The cost of the segment exclusions of a group** (Section 16): the segments from `U_j` to
`U_{≥j}` that do not remain number at most `|U_j| n segCost + C_b n² L^{−0.1}`. -/
theorem card_sdiff_rem_le {s : ℕ} {ζ : ℝ}
    (hc : ClassesOut hK n L Cp Cb A (2 * s) Λ a z₀ P₀ U ix N) (hLdef : L = Real.log (2 * n))
    (hL : 3 ≤ L) (hW : 1 ≤ Real.log L) (hn : 0 < n) (hA : 1 ≤ A)
    (hX : 2 * (s : ℝ) ≤ L ^ (2 * ζ)) (hs : 1 ≤ s) (hd : (finrank ℚ K : ℝ) ≤ L ^ ζ) {j : ℕ}
    (hj : j ≤ N) :
    (#(gsegs U ix j \ remSegs hK a (gsegs U ix j) (actPl n A Λ j) (L ^ (|Cp| + 10))
        (smallIv n A s j) (ivPl n A Λ) ⌊L ^ (2 * ζ)⌋₊ (RichSeg P₀ (L ^ (1 / 10 : ℝ)))) : ℝ) ≤
      #(grp U ix j) * n * segCost Cp ζ s L + Cb * n ^ 2 * L ^ (-1 / 10 : ℝ) := by
  classical
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ0 := sigL_nonneg hL1
  have hy0 : 0 ≤ L ^ ζ := Real.rpow_nonneg hL0.le _
  have hCp0 : 0 ≤ L ^ Cp := Real.rpow_nonneg hL0.le _
  have hT : 0 < L ^ (|Cp| + 10) := Real.rpow_pos_of_pos hL0 _
  have hsX : s ≤ ⌊L ^ (2 * ζ)⌋₊ + 1 := by
    have : (s : ℝ) ≤ L ^ (2 * ζ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have := Nat.le_floor this
    omega
  have hSeg : gsegs U ix j ⊆ grp U ix j ×ˢ sfx U ix j := filter_subset _ _
  -- the class bounds of Proposition 15.1 in the forms used
  have hdbl : ∀ 𝔭 ∈ actPl n A Λ j, ∀ x ∈ grp U ix j,
      (#((sfx U ix j).filter fun y => DblAt hK a 𝔭 (x, y)) : ℝ) ≤
        n / (resChar 𝔭.asIdeal * L ^ (100 : ℝ)) := by
    intro 𝔭 h𝔭 x hx
    obtain ⟨i, hij, h𝔭Λ, hiv, -, -⟩ := active_facts h𝔭
    obtain ⟨hxU, hxj⟩ := mem_grp.1 hx
    refine le_trans ?_ (hc.dbl j hj i hij 𝔭 h𝔭Λ hiv x hxU hxj.ge)
    have hsub : (sfx U ix j).filter (fun y => DblAt hK a 𝔭 (x, y)) ⊆
        U.filter fun y => j ≤ ix y ∧ SameRes hK a 𝔭 0 x y ∧ SameRes hK a 𝔭 1 x y := by
      intro y hy
      obtain ⟨hy, hyd⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨(mem_sfx.1 hy).1, (mem_sfx.1 hy).2, hyd⟩
    exact_mod_cast card_le_card hsub
  have hsing : ∀ 𝔭 ∈ actPl n A Λ j, ∀ c : Fin 2, ∀ x ∈ grp U ix j,
      (#((sfx U ix j).filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
        n * L ^ Cp / resChar 𝔭.asIdeal := by
    intro 𝔭 h𝔭 c x hx
    obtain ⟨i, hij, h𝔭Λ, hiv, hps, -⟩ := active_facts h𝔭
    have h1 := hc.p1 𝔭 h𝔭Λ c x (mem_grp.1 hx).1
    rw [min_eq_left hps] at h1
    refine le_trans ?_ h1
    exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  have h151 : ∀ i ∈ smallIv n A s j, ∀ J ⊆ ivPl n A Λ i, #J = s →
      Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
      ∀ c : HeightOneSpectrum (𝓞 K) → Fin 2, ∀ x ∈ grp U ix j,
        (#((sfx U ix j).filter fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
          n * L ^ Cp / ∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ) := by
    intro i hi J hJ hJs hJinj c x hx
    obtain ⟨hir, hsmall⟩ := mem_filter.1 hi
    obtain ⟨hxU, hxj⟩ := mem_grp.1 hx
    have hJΛ : J ⊆ Λ := fun 𝔭 h𝔭 => (mem_ivPl.1 (hJ h𝔭)).1
    have h2 := hc.p2 j hj i (mem_range.1 hir) J hJΛ (fun 𝔭 h𝔭 => (mem_ivPl.1 (hJ h𝔭)).2)
      (by omega) hJinj c x hxU hxj.ge
    rw [min_eq_left (prod_le_sqrt_of_small hs hn hJ hJs hsmall)] at h2
    refine le_trans ?_ h2
    have hsub : (sfx U ix j).filter (fun y => ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) ⊆
        U.filter fun y => j ≤ ix y ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y := by
      intro y hy
      obtain ⟨hy, hys⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨(mem_sfx.1 hy).1, (mem_sfx.1 hy).2, hys⟩
    exact_mod_cast card_le_card hsub
  have key := card_sdiff_remSegs_le (hK := hK) (a := a) hSeg hdbl hsing hT
    (hβ := mul_nonneg hn'.le hCp0) h151 hsX (RichSeg P₀ (L ^ (1 / 10 : ℝ)))
  -- the sums of reciprocals
  have hσ : ∑ 𝔭 ∈ actPl n A Λ j, (resChar 𝔭.asIdeal : ℝ)⁻¹ ≤ L ^ ζ * sigL L := by
    apply sum_inv_le_sigL hn hLdef hL1 hd
    intro 𝔭 h𝔭
    obtain ⟨_, _, _, _, _, h⟩ := active_facts h𝔭
    exact h
  have hσi : ∀ i ∈ smallIv n A s j,
      ∑ 𝔭 ∈ ivPl n A Λ i, (resChar 𝔭.asIdeal : ℝ)⁻¹ ≤ L ^ ζ * sigL L := by
    intro i hi
    apply sum_inv_le_sigL hn hLdef hL1 hd
    intro 𝔭 h𝔭
    obtain ⟨_, _, _, _, _, h⟩ := active_facts (ivPl_subset_actPl (mem_filter.1 hi).1 h𝔭)
    exact h
  have hC : (0 : ℝ) < ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos hsX
  have hG0 : (0 : ℝ) ≤ #(grp U ix j) := Nat.cast_nonneg _
  have hP : 0 < L ^ (100 : ℝ) := Real.rpow_pos_of_pos hL0 _
  -- the four terms
  have t1 : (#(grp U ix j) : ℝ) *
        ∑ 𝔭 ∈ actPl n A Λ j, (n : ℝ) / (resChar 𝔭.asIdeal * L ^ (100 : ℝ)) ≤
      #(grp U ix j) * n * (L ^ ζ * sigL L / L ^ (100 : ℝ)) := by
    have e : ∑ 𝔭 ∈ actPl n A Λ j, (n : ℝ) / (resChar 𝔭.asIdeal * L ^ (100 : ℝ)) =
        n * ((∑ 𝔭 ∈ actPl n A Λ j, (resChar 𝔭.asIdeal : ℝ)⁻¹) / L ^ (100 : ℝ)) := by
      rw [div_eq_mul_inv _ (L ^ (100 : ℝ)), sum_mul, mul_sum]
      refine sum_congr rfl fun 𝔭 _ => ?_
      simp only [div_eq_mul_inv, mul_inv]
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hσ hP.le) hn'.le) hG0
  have t2 : 2 * (#(grp U ix j) : ℝ) *
        (∑ 𝔭 ∈ actPl n A Λ j, (n : ℝ) * L ^ Cp / resChar 𝔭.asIdeal) / L ^ (|Cp| + 10) ≤
      #(grp U ix j) * n * (2 * (L ^ Cp * (L ^ ζ * sigL L)) / L ^ (|Cp| + 10)) := by
    have e : ∑ 𝔭 ∈ actPl n A Λ j, (n : ℝ) * L ^ Cp / resChar 𝔭.asIdeal =
        n * L ^ Cp * ∑ 𝔭 ∈ actPl n A Λ j, (resChar 𝔭.asIdeal : ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun 𝔭 _ => div_eq_mul_inv _ _
    rw [e]
    have h2 : 2 * (#(grp U ix j) : ℝ) *
          (n * L ^ Cp * ∑ 𝔭 ∈ actPl n A Λ j, (resChar 𝔭.asIdeal : ℝ)⁻¹) / L ^ (|Cp| + 10) =
        #(grp U ix j) * n * (2 * (L ^ Cp *
          ∑ 𝔭 ∈ actPl n A Λ j, (resChar 𝔭.asIdeal : ℝ)⁻¹) / L ^ (|Cp| + 10)) := by ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hT.le)
      (mul_nonneg hG0 hn'.le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ hCp0) (by norm_num)
  have hsm : (#(smallIv n A s j) : ℝ) ≤ 11 * Real.log L + 1 := by
    have h1 : #(smallIv n A s j) ≤ j := (card_filter_le _ _).trans (card_range j).le
    have h2 := card_intervals_le hA (by rw [← hLdef]; exact hW) hc.iv
    rw [← hLdef] at h2
    calc (#(smallIv n A s j) : ℝ) ≤ N := by exact_mod_cast h1.trans hj
      _ ≤ _ := h2
  have t3 : ∑ i ∈ smallIv n A s j, (#(grp U ix j) : ℝ) * (n * L ^ Cp) *
        (2 * ∑ 𝔭 ∈ ivPl n A Λ i, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s /
          ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ) ≤
      (11 * Real.log L + 1) * (#(grp U ix j) * n * (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s /
        ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ))) := by
    have hterm : 0 ≤ (#(grp U ix j) : ℝ) * n * (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s /
        ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ)) :=
      mul_nonneg (mul_nonneg hG0 hn'.le) (div_nonneg (mul_nonneg hCp0
        (pow_nonneg (mul_nonneg (by norm_num) (mul_nonneg hy0 hσ0)) s)) hC.le)
    calc _ ≤ ∑ _i ∈ smallIv n A s j, (#(grp U ix j) : ℝ) * n *
          (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s / ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ)) := by
          refine sum_le_sum fun i hi => ?_
          have hsi0 : 0 ≤ ∑ 𝔭 ∈ ivPl n A Λ i, (resChar 𝔭.asIdeal : ℝ)⁻¹ :=
            sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
          have hpow : (2 * ∑ 𝔭 ∈ ivPl n A Λ i, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s ≤
              (2 * (L ^ ζ * sigL L)) ^ s :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) hsi0)
              (mul_le_mul_of_nonneg_left (hσi i hi) (by norm_num)) s
          have e : (#(grp U ix j) : ℝ) * (n * L ^ Cp) *
                (2 * ∑ 𝔭 ∈ ivPl n A Λ i, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s /
                ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ) =
              #(grp U ix j) * n * (L ^ Cp *
                (2 * ∑ 𝔭 ∈ ivPl n A Λ i, (resChar 𝔭.asIdeal : ℝ)⁻¹) ^ s /
                ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ)) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hCp0) hC.le) (mul_nonneg hG0 hn'.le)
      _ = #(smallIv n A s j) * (#(grp U ix j) * n *
          (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s / ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsm hterm
  have t4 : (#((gsegs U ix j).filter (RichSeg P₀ (L ^ (1 / 10 : ℝ)))) : ℝ) ≤
      Cb * n ^ 2 * L ^ (-1 / 10 : ℝ) := by
    refine le_trans ?_ hc.rich
    have hsub : (gsegs U ix j).filter (RichSeg P₀ (L ^ (1 / 10 : ℝ))) ⊆
        P₀.offDiag.filter fun q => RichSeg P₀ (L ^ (1 / 10 : ℝ)) q := by
      refine filter_subset_filter _ fun q hq => ?_
      obtain ⟨h1, h2, h3⟩ := mem_gsegs.1 hq
      exact mem_offDiag.2 ⟨hc.sub (mem_grp.1 h1).1, hc.sub (mem_sfx.1 h2).1, h3⟩
    exact_mod_cast card_le_card hsub
  calc _ ≤ _ := key
    _ ≤ #(grp U ix j) * n * (L ^ ζ * sigL L / L ^ (100 : ℝ)) +
          #(grp U ix j) * n * (2 * (L ^ Cp * (L ^ ζ * sigL L)) / L ^ (|Cp| + 10)) +
          (11 * Real.log L + 1) * (#(grp U ix j) * n * (L ^ Cp * (2 * (L ^ ζ * sigL L)) ^ s /
            ((⌊L ^ (2 * ζ)⌋₊ + 1).choose s : ℝ))) +
          Cb * n ^ 2 * L ^ (-1 / 10 : ℝ) := add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ = _ := by rw [segCost]; ring

/-- **The cost of the excluded comparisons of a group** (Section 16), in the form of
`exists_group_good`, at most `n² (cmpCost − C_b L^{−0.1})`: with `D ≤ C_d n L^{−1/2}` distances,
`Z = C_b n³ L^{0.1}` comparisons of (10.9), `Y = C_b n³ L^{−29}` in (15.2), `φ₁ = F^5` and
`φ₂ ≥ L^{A/10}`. -/
theorem sqrt_cost_le {n m : ℕ} {L Cb Cd CG A φ₁ φ₂ : ℝ} (hLdef : L = Real.log (2 * n))
    (hL : 3 ≤ L) (hm : m ≤ n) (hCb : 0 ≤ Cb) (hCd : 0 ≤ Cd) (hCG : 0 ≤ CG)
    (hφ₁ : φ₁ = bigFL L ^ 5) (hφ₂ : L ^ (A / 10) ≤ φ₂) :
    Real.sqrt (Cd * n * L ^ (-1 / 2 : ℝ) * (Cb * n ^ 3 * L ^ (1 / 10 : ℝ) +
        2 * (8 * CG * (m : ℝ) ^ 3 * (4 + 6 * Real.log m) / φ₁ +
          Real.sqrt (Cb * n ^ 3 * L ^ (-29 : ℝ) * (8 * CG * (m : ℝ) ^ 3 * (4 + 6 * Real.log m))) +
          8 * CG * (m : ℝ) ^ 3 * (4 + 6 * Real.log m) / φ₂))) ≤
      n ^ 2 * Real.sqrt (Cd * L ^ (-1 / 2 : ℝ) * (Cb * L ^ (1 / 10 : ℝ) +
        2 * (8 * CG * (4 + 6 * L) / bigFL L ^ 5 +
          Real.sqrt (Cb * L ^ (-29 : ℝ) * (8 * CG * (4 + 6 * L))) +
          8 * CG * (4 + 6 * L) / L ^ (A / 10)))) := by
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hlog0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hlog : Real.log m ≤ L := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact hL0.le
    · rw [hLdef]
      have hm0 : (0 : ℝ) < m := by exact_mod_cast h
      exact Real.log_le_log hm0 (by linarith)
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = 8 * CG * (m : ℝ) ^ 3 * (4 + 6 * Real.log m) := ⟨_, rfl⟩
  obtain ⟨Γ₀, hΓ₀def⟩ : ∃ Γ : ℝ, Γ = 8 * CG * (4 + 6 * L) := ⟨_, rfl⟩
  rw [← hΓdef, ← hΓ₀def]
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓdef]
    exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (Nat.cast_nonneg m) 3))
      (by linarith)
  have hΓ₀0 : 0 ≤ Γ₀ := by rw [hΓ₀def]; exact mul_nonneg (by linarith) (by linarith)
  have hΓ : Γ ≤ n ^ 3 * Γ₀ := by
    rw [hΓdef, hΓ₀def]
    have h3 : (m : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmn 3
    calc 8 * CG * (m : ℝ) ^ 3 * (4 + 6 * Real.log m) ≤ 8 * CG * (n : ℝ) ^ 3 * (4 + 6 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by linarith)) (by linarith)
            (by linarith) (mul_nonneg (by linarith) (pow_nonneg hn0 3))
      _ = n ^ 3 * (8 * CG * (4 + 6 * L)) := by ring
  have hF5 : 0 < bigFL L ^ 5 := pow_pos (Real.exp_pos _) 5
  have hLA : 0 < L ^ (A / 10) := Real.rpow_pos_of_pos hL0 _
  have hn3 : (0 : ℝ) ≤ n ^ 3 := pow_nonneg hn0 3
  have e1 : Γ / φ₁ ≤ n ^ 3 * (Γ₀ / bigFL L ^ 5) := by
    rw [hφ₁, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hΓ hF5.le
  have e2 : Γ / φ₂ ≤ n ^ 3 * (Γ₀ / L ^ (A / 10)) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_left hΓ0 hLA hφ₂).trans (div_le_div_of_nonneg_right hΓ hLA.le)
  have hY0 : 0 ≤ Cb * L ^ (-29 : ℝ) := mul_nonneg hCb (Real.rpow_nonneg hL0.le _)
  have e3 : Real.sqrt (Cb * n ^ 3 * L ^ (-29 : ℝ) * Γ) ≤
      n ^ 3 * Real.sqrt (Cb * L ^ (-29 : ℝ) * Γ₀) := by
    calc Real.sqrt (Cb * n ^ 3 * L ^ (-29 : ℝ) * Γ) ≤
          Real.sqrt (((n : ℝ) ^ 3) ^ 2 * (Cb * L ^ (-29 : ℝ) * Γ₀)) := by
          apply Real.sqrt_le_sqrt
          calc Cb * n ^ 3 * L ^ (-29 : ℝ) * Γ = (n : ℝ) ^ 3 * (Cb * L ^ (-29 : ℝ)) * Γ := by
                ring
            _ ≤ (n : ℝ) ^ 3 * (Cb * L ^ (-29 : ℝ)) * (n ^ 3 * Γ₀) :=
                mul_le_mul_of_nonneg_left hΓ (mul_nonneg hn3 hY0)
            _ = ((n : ℝ) ^ 3) ^ 2 * (Cb * L ^ (-29 : ℝ) * Γ₀) := by ring
      _ = n ^ 3 * Real.sqrt (Cb * L ^ (-29 : ℝ) * Γ₀) := by
          rw [Real.sqrt_mul' _ (mul_nonneg hY0 hΓ₀0), Real.sqrt_sq hn3]
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Cb * L ^ (1 / 10 : ℝ) + 2 * (Γ₀ / bigFL L ^ 5 +
      Real.sqrt (Cb * L ^ (-29 : ℝ) * Γ₀) + Γ₀ / L ^ (A / 10)) := ⟨_, rfl⟩
  rw [← hEdef]
  have hin : Cb * n ^ 3 * L ^ (1 / 10 : ℝ) + 2 * (Γ / φ₁ +
      Real.sqrt (Cb * n ^ 3 * L ^ (-29 : ℝ) * Γ) + Γ / φ₂) ≤ n ^ 3 * E := by
    rw [hEdef]
    nlinarith
  have hD0 : 0 ≤ Cd * L ^ (-1 / 2 : ℝ) := mul_nonneg hCd (Real.rpow_nonneg hL0.le _)
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    have : 0 ≤ Γ₀ / bigFL L ^ 5 := div_nonneg hΓ₀0 hF5.le
    have : 0 ≤ Γ₀ / L ^ (A / 10) := div_nonneg hΓ₀0 hLA.le
    have : 0 ≤ Real.sqrt (Cb * L ^ (-29 : ℝ) * Γ₀) := Real.sqrt_nonneg _
    have : 0 ≤ Cb * L ^ (1 / 10 : ℝ) := mul_nonneg hCb (Real.rpow_nonneg hL0.le _)
    linarith
  calc Real.sqrt (Cd * n * L ^ (-1 / 2 : ℝ) * (Cb * n ^ 3 * L ^ (1 / 10 : ℝ) + 2 * (Γ / φ₁ +
        Real.sqrt (Cb * n ^ 3 * L ^ (-29 : ℝ) * Γ) + Γ / φ₂))) ≤
        Real.sqrt (((n : ℝ) ^ 2) ^ 2 * (Cd * L ^ (-1 / 2 : ℝ) * E)) := by
        apply Real.sqrt_le_sqrt
        calc Cd * n * L ^ (-1 / 2 : ℝ) * (Cb * n ^ 3 * L ^ (1 / 10 : ℝ) + 2 * (Γ / φ₁ +
              Real.sqrt (Cb * n ^ 3 * L ^ (-29 : ℝ) * Γ) + Γ / φ₂)) ≤
              Cd * n * L ^ (-1 / 2 : ℝ) * (n ^ 3 * E) :=
              mul_le_mul_of_nonneg_left hin (by
                have := mul_nonneg hD0 hn0
                calc (0 : ℝ) ≤ Cd * L ^ (-1 / 2 : ℝ) * n := this
                  _ = Cd * n * L ^ (-1 / 2 : ℝ) := by ring)
          _ = ((n : ℝ) ^ 2) ^ 2 * (Cd * L ^ (-1 / 2 : ℝ) * E) := by ring
    _ = n ^ 2 * Real.sqrt (Cd * L ^ (-1 / 2 : ℝ) * E) := by
        rw [Real.sqrt_mul' _ (mul_nonneg hD0 hE0), Real.sqrt_sq (pow_nonneg hn0 2)]

/-- **The bound for one group** (Section 16, proof of Proposition 16.1): for each `j ≤ N`, all
segments from `U_j` to `U_{≥j}` but `|U_j| n segCost + n² cmpCost` have, for each length, at most
`2(2L^{|C|+10} + 1)^{N d (⌊L^{2ζ}⌋ + b)}` order vectors on the listed places, `b = 2s`. -/
theorem exists_group_bound {s : ℕ} {ζ Cd CG : ℝ}
    (hc : ClassesOut hK n L Cp Cb A (2 * s) Λ a z₀ P₀ U ix N) (hLdef : L = Real.log (2 * n))
    (hL : 3 ≤ L) (hW : 1 ≤ Real.log L) (hF : L ^ |Cp| < bigF n ^ 25)
    (hX : 2 * (s : ℝ) ≤ L ^ (2 * ζ)) (hs : 1 ≤ s) (hA : 3 * |Cp| + 20 ≤ A)
    (hd : (finrank ℚ K : ℝ) ≤ L ^ ζ) (hΛ : ∀ 𝔭 ∈ Λ, L ^ A < resChar 𝔭.asIdeal)
    (hnP₀ : #P₀ ≤ n) (hCb : 0 ≤ Cb) (hCd : 0 ≤ Cd) (hCG : 0 ≤ CG)
    (hGK : ∀ Q : Finset ℂ, RichMotionTail Q CG)
    (hD : (#(P₀.offDiag.image fun σ : K × K => ‖(σ.1 : ℂ) - σ.2‖) : ℝ) ≤
      Cd * n * L ^ (-1 / 2 : ℝ))
    {j : ℕ} (hj : j ≤ N) :
    ∃ Good ⊆ gsegs U ix j, (#(gsegs U ix j \ Good) : ℝ) ≤
        #(grp U ix j) * n * segCost Cp ζ s L + n ^ 2 * cmpCost Cb Cd CG A L ∧
      ∀ r : ℝ, (#((Good.filter fun σ => ‖(σ.1 : ℂ) - σ.2‖ = r).image
          fun σ (𝔭 : Λ) => orderVector K (σ.2 - σ.1) 𝔭) : ℝ) ≤
        2 * (2 * L ^ (|Cp| + 10) + 1) ^ (N * (finrank ℚ K * (⌊L ^ (2 * ζ)⌋₊ + 2 * s))) := by
  classical
  have hL0 : 0 < L := by linarith
  have hn4 : 4 ≤ n := four_le_of_log (hLdef ▸ hL)
  have hn : 0 < n := by omega
  have hA0 : 0 ≤ A := by linarith [abs_nonneg Cp]
  have hT0 : 0 ≤ L ^ (|Cp| + 10) := Real.rpow_nonneg hL0.le _
  have hiv0 : 0 < ivStart n A j := by
    rw [ivStart, ← hLdef]
    exact Real.rpow_pos_of_pos hL0 _
  have hφ₂ : L ^ (A / 10) ≤ ivStart n A j ^ (1 / 10 : ℝ) := by
    have h1 : ivStart n A 0 ≤ ivStart n A j :=
      ivStart_mono hA0 (by rw [← hLdef]; linarith) (Nat.zero_le j)
    rw [ivStart_zero, ← hLdef] at h1
    calc L ^ (A / 10) = (L ^ A) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_mul hL0.le]
          congr 1
          ring
      _ ≤ ivStart n A j ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) h1 (by norm_num)
  have h152 : ∀ (ε : Fin 2) (M : Finset (K × K)), (∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧
      kStar n < #(omatch hK P₀ ε g) ∧ (#(omatch hK P₀ ε g) : ℝ) ≤ k2 n A N j) →
      ∑ g ∈ M, (#(omatch hK (grp U ix j) ε g) : ℝ) ^ 2 ≤ Cb * n ^ 3 * L ^ (-29 : ℝ) := by
    intro ε M hM
    by_cases hjN : j < N
    · refine hc.e152 j hjN ε M fun g hg => ⟨(hM g hg).1, (hM g hg).2.1.le, ?_⟩
      have h := (hM g hg).2.2
      simp only [k2, hjN, ↓reduceIte] at h
      exact h
    · rcases M.eq_empty_or_nonempty with hM0 | ⟨g, hg⟩
      · rw [hM0, sum_empty]
        exact mul_nonneg (mul_nonneg hCb (pow_nonneg (Nat.cast_nonneg n) 3))
          (Real.rpow_nonneg hL0.le _)
      · exfalso
        have h := hM g hg
        simp only [k2, hjN, ↓reduceIte] at h
        linarith [h.2.1, h.2.2]
  have hloss := card_sdiff_rem_le hc hLdef hL hW hn (by linarith [abs_nonneg Cp]) hX hs hd hj
  obtain ⟨Good, hGood, hcnt, hvec⟩ := exists_group_good (hK := hK) (z₀ := z₀) hc.ne
    (Q := P₀) (G := grp U ix j) (U' := U) (V := sfx U ix j)
    (fun x hx => hc.sub (mem_grp.1 hx).1) (filter_subset _ _) (grp_subset_sfx U ix j)
    (fun x hx => hc.sub (mem_sfx.1 hx).1) hc.int
    (fun q hq => mem_gsegs.1 hq) (actPl_subset n A Λ j) hT0
    (ivs := range j) (fun i hi => ivPl_subset_actPl hi)
    (fun 𝔭 h𝔭 => by
      obtain ⟨i, hij, h𝔭Λ, hiv⟩ := mem_actPl.1 h𝔭
      exact ⟨i, mem_range.2 hij, mem_ivPl.2 ⟨h𝔭Λ, hiv⟩⟩)
    hloss hCG hGK (two_le_kStar hn4) (pow_pos (bigF_pos n) 5) (Real.rpow_pos_of_pos hiv0 _)
    (mul_nonneg (mul_nonneg hCb (pow_nonneg (Nat.cast_nonneg n) 3)) (Real.rpow_nonneg hL0.le _))
    h152 hc.e109 hD (inactive_classes hc hLdef hL hn hF hA hΛ)
    (large_classes hc (by linarith) hn hF hs hj)
  refine ⟨Good, hGood, ?_, fun r => (hvec r).trans ?_⟩
  · refine hcnt.trans ?_
    have hsq := sqrt_cost_le (m := #P₀) (Cb := Cb) (Cd := Cd) (CG := CG) (A := A)
      (φ₁ := bigF n ^ 5) (φ₂ := ivStart n A j ^ (1 / 10 : ℝ)) hLdef hL hnP₀ hCb hCd hCG
      (by rw [bigF_eq, ← hLdef]) hφ₂
    rw [cmpCost]
    linarith
  · have h1 : 1 ≤ 2 * L ^ (|Cp| + 10) + 1 := by linarith
    have h2 : #(range j) * (finrank ℚ K * (⌊L ^ (2 * ζ)⌋₊ + 2 * s)) ≤
        N * (finrank ℚ K * (⌊L ^ (2 * ζ)⌋₊ + 2 * s)) := by
      rw [card_range]
      exact Nat.mul_le_mul_right _ hj
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h2) (by norm_num)

end Bounds

end ArithmeticRigidity.AssertionB
