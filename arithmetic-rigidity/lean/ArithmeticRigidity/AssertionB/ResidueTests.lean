/-
Proposition 15.1 of Price's manuscript (Hexagon 2612.03581v1) in the unrestricted range, in the
form Section 16 uses it (`LargeResidueClasses`), from Propositions 10.1 and 13.1 and the incidence
bound (15.4).

"Take the normalizations of Section 13 with the present `B`. In the unrestricted range intersect
the resulting set with that of Proposition 10.1, using spread up to a similarity, with no change
to the arithmetic coordinates. Denote the set so obtained by `P₀`, of size `(1 − o(1))n`."
(Section 15)

"Take `U` to be the remainder after all tests of type 1. Run the intervals to completion, using as
`U_j` the union of all groups removed during interval `j`, and as `U_{N+1}` the final remainder.
The suffix property holds because completed upper bounds persist under taking subsets. Apply
(15.8) separately to each interval to obtain (15.2). This proves Proposition 15.1." (Section 15.4)

THIS FILE (Claude):
* `NormalizedSet`: the named hypothesis for **Propositions 10.1 and 13.1** in the unrestricted
  range as Section 15 uses them: nonzero normalizations `a, z₀` at the places of `Λ` and a set
  `P₀ ⊆ P` with `|P \ P₀| ≤ δn`, all coordinates of its points integral at those places, each
  single first residue class of at most `nL^{−B}` points, `B = 10⁸`, and the two consequences of
  Section 10.9 on `P₀` stated in `LargeResidueClasses`.
* `TestIncidences`: the named hypothesis for **the incidence bound (15.4)**, for every such `P₀`
  with at least `n/2` points: `IncTests` with a constant `C_b`.
* `ResArith`, `eventually_resArith`: the inequalities in `L` that the assembly uses, true for all
  large `L`.
* `card_sdiff_phase_lt`: the stop rule at Price's parameters: test 1 removes fewer than
  `nL^{−1/50}` points.
* `runSeq`, `TestSetting.exists_groups`: the sets after the successive intervals and the groups
  `U_j`: property 2 on `U_{≥j}` for the intervals before `j`, and (15.2).
* `largeResidueClasses_of_tests`: **Proposition 15.1 with Propositions 10.1, 13.1 and Section
  10.9 as Section 16 uses them**: `LargeResidueClasses` from `NormalizedSet` and
  `TestIncidences`, with `C = 10⁷`, `K₀ = 240(C_G + 1)2^b` (`C_G` of Guth and Katz),
  `κ = K₀n²L^{−49}` per removed point, `A ≥ 15000150` and `C_b = max(8K₀, C_b')`.
* `largeCharacteristics_of_tests`, `smallDifferenceSets_of_tests`: Propositions 16.1 and 18.1
  from these two named hypotheses (and the joint test (12.1) for the latter).
-/
import ArithmeticRigidity.AssertionB.StopRule
import ArithmeticRigidity.AssertionB.OrderAllocations

open Finset NumberField IsDedekindDomain Filter
open scoped Topology

namespace ArithmeticRigidity.AssertionB

/-- **Propositions 10.1 and 13.1 of the manuscript in the unrestricted range**, as Section 15
uses them, with the consequence of Proposition 10.1 and (9.7) stated in Section 10.9. For
`S = L = log 2n`, `D(P) ≤ C_d n/√L`, `A` large and every finite list `Λ` of places over primes
`p > L^A`: nonzero normalizations `a, z₀` and a set `P₀ ⊆ P` with `|P \ P₀| ≤ δn` ("omitting
`O(nS^{−0.0003})` points", then intersected with the set of Proposition 10.1), on which all
coordinates are integral at all listed places and "each single first residue at each place has
mass `≤ S^{−B}`", `B = 10⁸` (Section 15), and the two consequences of Section 10.9 on `P₀`: at
most `C_b n²L^{−0.1}` segments on lines with more than `L^{0.1}` points of `P₀`, and at most
`C_b n³L^{0.1}` comparisons of segments of `P₀` whose first segment is on no such line and whose
two in-order multiplicities are at most `K_* = √n F^{50}`. Weaker than the manuscript: `δn` for
each `δ > 0` and large `n`, and constants that may depend on `A`. It is not proved in this
library. -/
def NormalizedSet : Prop :=
  ∀ Cd : ℝ, ∃ A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∃ Cb : ℝ, ∀ δ : ℝ, 0 < δ →
    ∃ n₀ : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ A < resChar 𝔭.asIdeal) →
      ∃ (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (P₀ : Finset K),
        P₀ ⊆ P ∧ (#(P \ P₀) : ℝ) ≤ δ * #P ∧
        (∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) ∧ (∀ x ∈ P₀, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x) ∧
        (∀ 𝔭 ∈ Λ, ∀ c : Fin 2, ∀ x ∈ P₀,
          (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
            #P * Real.log (2 * #P) ^ (-(10 ^ 8 : ℝ))) ∧
        (#(P₀.offDiag.filter fun q => RichSeg P₀ (Real.log (2 * #P) ^ (1 / 10 : ℝ)) q) : ℝ) ≤
          Cb * #P ^ 2 * Real.log (2 * #P) ^ (-1 / 10 : ℝ) ∧
        (#((cmpBetween P₀.offDiag P₀.offDiag).filter fun q =>
            ¬ RichSeg P₀ (Real.log (2 * #P) ^ (1 / 10 : ℝ)) q.1 ∧
            (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) ≤ kStar #P ∧
            (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) ≤ kStar #P) : ℝ) ≤
          Cb * #P ^ 3 * Real.log (2 * #P) ^ (1 / 10 : ℝ)

/-- **The incidence bound (15.4) of Section 15.1** in the unrestricted range: for `S = L`,
`D(P) ≤ C_d n/√L`, the integer `b ≥ 2` and `A` large in terms of `b`, for every finite list `Λ` of
places over primes `p > L^A`, nonzero normalizations `a, z₀` and every `P₀ ⊆ P` of at least `n/2`
points with all coordinates integral at the places of `Λ` and single first residue classes of at
most `nL^{−B}` points, `B = 10⁸` ("individual diffuseness on `P₀`"), the bound (15.4) holds for the
three tests on every current set `W ⊆ P₀`, in the form `IncTests` of `TestPhases.lean`, with a
constant `C_b`: `∑_g k_g l_g ≤ C_b n³L^{−499}`. Its proof in the manuscript (Sections 15.1 and 15.2)
uses (15.3), the point-line bound of Section 2.1, the theorems of Stevens and de Zeeuw and of
Murphy, Petridis, Pham, Rudnev and Stevens, and Section 14. It is not proved in this library. -/
def TestIncidences : Prop :=
  ∀ Cd : ℝ, ∀ b : ℕ, 2 ≤ b → ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ (Cb : ℝ) (n₀ : ℕ),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ A < resChar 𝔭.asIdeal) →
      ∀ (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (P₀ : Finset K), P₀ ⊆ P →
      (#P : ℝ) ≤ 2 * #P₀ →
      (∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) → (∀ x ∈ P₀, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x) →
      (∀ 𝔭 ∈ Λ, ∀ c : Fin 2, ∀ x ∈ P₀,
        (#(P₀.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
          #P * Real.log (2 * #P) ^ (-(10 ^ 8 : ℝ))) →
      IncTests hK a P₀ Λ #P b A Cb

/-- The inequalities in `L = log 2n` that the assembly uses. -/
structure ResArith (Cb₁ Cd X CbT δ L : ℝ) : Prop where
  hL : 3 ≤ L
  hW : 1000 ≤ Real.log L
  hexp : 8 * L ^ (1000000 : ℕ) ≤ Real.exp L
  hCbT : CbT ≤ L
  hCb₁ : 4 * Cb₁ ≤ L ^ (6 / 100 : ℝ)
  hX : 4 * Cd * X < L ^ (32 / 100 : ℝ)
  hδ : 2 / δ ≤ L ^ (1 / 50 : ℝ)

/-- `8L^k ≤ e^L` for all large `L`. -/
theorem eventually_pow_le_exp (k : ℕ) : ∀ᶠ L : ℝ in atTop, 8 * L ^ k ≤ Real.exp L := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [h] with L h3
  have h3' : L ^ k * Real.exp (-L) ≤ 1 / 8 := h3
  have he : 0 < Real.exp L := Real.exp_pos L
  have e1 : L ^ k * Real.exp (-L) * Real.exp L = L ^ k := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have b1 := mul_le_mul_of_nonneg_right h3' he.le
  rw [e1] at b1
  linarith

/-- **The inequalities hold for all large `L`.** -/
theorem eventually_resArith (Cb₁ Cd X CbT δ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ResArith Cb₁ Cd X CbT δ L := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (3 : ℝ), hlog.eventually_ge_atTop 1000,
    eventually_pow_le_exp 1000000,
    eventually_ge_atTop CbT, eventually_const_le (4 * Cb₁) (by norm_num : (0 : ℝ) < 6 / 100),
    eventually_const_le (4 * Cd * X + 1) (by norm_num : (0 : ℝ) < 32 / 100),
    eventually_const_le (2 / δ) (by norm_num : (0 : ℝ) < 1 / 50)]
    with L h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, by linarith, h7⟩

/-- `L^{1000} ≤ F = exp((log L)^{6100})` when `log L ≥ 1000`. -/
theorem pow_thousand_le_bigFL {L : ℝ} (hL : 0 < L) (hW : 1000 ≤ Real.log L) :
    L ^ 1000 ≤ bigFL L := by
  rw [bigFL]
  calc L ^ 1000 = Real.exp (Real.log L) ^ 1000 := by rw [Real.exp_log hL]
    _ = Real.exp ((1000 : ℕ) * Real.log L) := by rw [Real.exp_natCast_mul]
    _ ≤ Real.exp (Real.log L ^ 6100) := by
        rw [Real.exp_le_exp]
        push_cast
        have h1 : Real.log L ^ 2 ≤ Real.log L ^ 6100 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have h2 : 1000 * Real.log L ≤ Real.log L ^ 2 := by nlinarith
        generalize Real.log L ^ 6100 = w at h1 ⊢
        linarith

/-- The number `N` of interval starts `R_i = L^{A·1.1^i}` not exceeding the eligibility bound. -/
theorem exists_numIntervals {n : ℕ} {A : ℝ} (hA : 0 < A) (hL : 1 < Real.log (2 * n)) :
    ∃ N : ℕ, ∀ i : ℕ, i < N ↔ ivStart n A i ≤ eligBound n := by
  classical
  have hex : ∃ i, eligBound n < ivStart n A i := by
    have h1 : Tendsto (fun i : ℕ => A * (11 / 10 : ℝ) ^ i) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 11 / 10)).const_mul_atTop hA
    have h2 := (tendsto_rpow_atTop_of_base_gt_one _ hL).comp h1
    exact (h2.eventually_gt_atTop (eligBound n)).exists
  refine ⟨Nat.find hex, fun i => ⟨fun hi => not_lt.1 (Nat.find_min hex hi), fun hi => ?_⟩⟩
  by_contra hNi
  have h1 : ivStart n A (Nat.find hex) ≤ ivStart n A i :=
    ivStart_mono hA.le hL.le (not_lt.1 hNi)
  have h2 := Nat.find_spec hex
  linarith

/-- The sets after the successive intervals: `W₀ = U`, `W_{i+1} = f_i(W_i)`. -/
def runSeq {α : Type*} (f : ℕ → α → α) (U : α) : ℕ → α
  | 0 => U
  | i + 1 => f i (runSeq f U i)

section Assembly

variable {K : IntermediateField ℚ ℂ} [NumberField K] {hK : ConjStable K}
  {a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K} {P₀ : Finset K}
  {Λ : Finset (HeightOneSpectrum (𝓞 K))} {b : ℕ} {A C K₀ Cb : ℝ}

omit [NumberField K] in
/-- The threshold of tests 1 and 2 with the exponent `C = 10⁷` as a real number. -/
theorem listThr_eq (n : ℕ) (J : Finset (HeightOneSpectrum (𝓞 K))) :
    listThr n J = n * Real.log (2 * n) ^ (10 ^ 7 : ℝ) /
      min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (Real.sqrt n) := by
  unfold listThr
  rw [show (10 ^ 7 : ℝ) = ((10000000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

omit [NumberField K] in
/-- The threshold of test 3 with the exponent `100` as a real number. -/
theorem dblThr_eq (n : ℕ) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    dblThr n 𝔭 = n / (resChar 𝔭.asIdeal * Real.log (2 * n) ^ (100 : ℝ)) := by
  unfold dblThr
  rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **The stop rule at Price's parameters** (Section 15.4): the run of test 1 from `P₀` removes
fewer than `nL^{−1/50}` points. -/
theorem card_sdiff_phase_lt {P : Finset K} (hP₀P : P₀ ⊆ P) {Cb₁ Cd CbT δ : ℝ}
    (ho : ResArith (max Cb₁ 0) (max Cd 0) (16 * K₀ + 16 * C * 600000004 + max Cb₁ 0) CbT δ
      (Real.log (2 * (#P : ℝ))))
    (hS : TestSetting hK a z₀ P₀ Λ #P b A C K₀ Cb) {U : Finset K}
    (hrun : RunTo hK P₀ (kStar #P) (#P / Real.log (2 * #P) ^ (1000000 : ℕ))
      (K₀ * #P ^ 2 / Real.log (2 * #P) ^ 49) P₀ U)
    (hrich : (#(P₀.offDiag.filter fun q => RichSeg P₀ (Real.log (2 * #P) ^ (1 / 10 : ℝ)) q) : ℝ) ≤
      Cb₁ * #P ^ 2 * Real.log (2 * #P) ^ (-1 / 10 : ℝ))
    (hcmp : (#((cmpBetween P₀.offDiag P₀.offDiag).filter fun q =>
        ¬ RichSeg P₀ (Real.log (2 * #P) ^ (1 / 10 : ℝ)) q.1 ∧
        (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) ≤ kStar #P ∧
        (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) ≤ kStar #P) : ℝ) ≤
      Cb₁ * #P ^ 3 * Real.log (2 * #P) ^ (1 / 10 : ℝ))
    (hFD : FewDistances Cd (P.image (algebraMap K ℂ))) :
    (#(P₀ \ U) : ℝ) * Real.log (2 * #P) ^ (1 / 50 : ℝ) < #P := by
  classical
  have hL3 : 3 ≤ Real.log (2 * (#P : ℝ)) := hS.hL
  have hP4 : 4 ≤ #P := hS.four_le
  have hPpos : (0 : ℝ) < #P := by
    have : (4 : ℝ) ≤ #P := by exact_mod_cast hP4
    linarith
  have hexpL : Real.exp (Real.log (2 * (#P : ℝ))) = 2 * #P := Real.exp_log (by positivity)
  have hexp := ho.hexp
  rw [hexpL] at hexp
  have hCbt := ho.hCb₁
  have hX := ho.hX
  have hC := hS.hC
  have hGK := hS.hGK
  have hK₀ : 0 ≤ K₀ := le_trans (by positivity) hS.hK₀
  have hD := hFD
  unfold FewDistances at hD
  rw [card_image_of_injective _ (algebraMap K ℂ).injective] at hD
  generalize hLdef : Real.log (2 * (#P : ℝ)) = L at hL3 hexp hCbt hX hrun hrich hcmp hD ⊢
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- `t = L^{1/100}`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = L ^ (1 / 100 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos hL0 _
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_rpow hL1 (by norm_num)
  have htpow : ∀ k : ℕ, t ^ k = L ^ ((k : ℝ) / 100) := fun k => by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    ring_nf
  have ht2 : t ^ 2 = L ^ (1 / 50 : ℝ) := by rw [htpow]; norm_num
  have ht6 : t ^ 6 = L ^ (6 / 100 : ℝ) := by rw [htpow]; norm_num
  have ht10 : t ^ 10 = L ^ (1 / 10 : ℝ) := by rw [htpow]; norm_num
  have ht32 : t ^ 32 = L ^ (32 / 100 : ℝ) := by rw [htpow]; norm_num
  have ht50 : t ^ 50 = Real.sqrt L := by rw [htpow, Real.sqrt_eq_rpow]; norm_num
  have ht4 : t ^ 4 ≤ L := by
    rw [htpow]
    calc L ^ (((4 : ℕ) : ℝ) / 100) ≤ L ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  -- `Z = L^{10⁶}`, `4Z ≤ n`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = L ^ (1000000 : ℕ) := ⟨_, rfl⟩
  rw [← hZ] at hexp hrun
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact one_le_pow₀ hL1
  have hZ0 : 0 < Z := by linarith
  have hZn : 4 * Z ≤ #P := by linarith
  have hLZ : L ≤ Z := by rw [hZ]; exact le_self_pow₀ hL1 (by norm_num)
  have hlogZ : Real.log Z = 1000000 * Real.log L := by
    rw [hZ, Real.log_pow]
    norm_num
  -- the inputs of the stop rule
  have hκ0 : 0 ≤ K₀ * (#P : ℝ) ^ 2 / L ^ 49 := by positivity
  have hκ1 : K₀ * (#P : ℝ) ^ 2 / L ^ 49 ≤ K₀ * (#P : ℝ) ^ 2 :=
    div_le_self (by positivity) (one_le_pow₀ hL1)
  have hup : 2 ≤ (#P : ℝ) / Z := by
    rw [le_div_iff₀ hZ0]
    linarith
  have hlogt : Real.log L ≤ 100 * t := by
    have h1 : Real.log t = Real.log L / 100 := by
      rw [ht, Real.log_rpow hL0]
      ring
    have h2 := Real.log_le_sub_one_of_pos ht0
    linarith
  have hlog : 4 + 6 * Real.log (#P / (#P / Z)) ≤ 600000004 * t := by
    rw [div_div_cancel₀ hPpos.ne', hlogZ]
    linarith
  have hrich' : (#(P₀.offDiag.filter fun q => RichSeg P₀ (L ^ (1 / 10 : ℝ)) q) : ℝ) * t ^ 10 ≤
      max Cb₁ 0 * (#P : ℝ) ^ 2 := by
    have e2 : L ^ (-1 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = 1 := by
      rw [← Real.rpow_add hL0]
      norm_num
    rw [ht10]
    have h1 := mul_le_mul_of_nonneg_right hrich (Real.rpow_nonneg hL0.le (1 / 10 : ℝ))
    calc _ ≤ Cb₁ * (#P : ℝ) ^ 2 * L ^ (-1 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := h1
      _ = Cb₁ * (#P : ℝ) ^ 2 := by rw [mul_assoc, e2, mul_one]
      _ ≤ max Cb₁ 0 * (#P : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hcmp' : (#((cmpBetween P₀.offDiag P₀.offDiag).filter fun q =>
        ¬ RichSeg P₀ (L ^ (1 / 10 : ℝ)) q.1 ∧
        (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) ≤ kStar #P ∧
        (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) ≤ kStar #P) : ℝ) ≤
      max Cb₁ 0 * (#P : ℝ) ^ 3 * t ^ 10 := by
    rw [ht10]
    refine hcmp.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_nonneg hL0.le _)
  have hD' : (D (P.image (algebraMap K ℂ)) : ℝ) * t ^ 50 ≤ max Cd 0 * #P := by
    have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
    rw [ht50]
    rw [le_div_iff₀ hsq] at hD
    calc _ ≤ Cd * #P := hD
      _ ≤ max Cd 0 * #P := mul_le_mul_of_nonneg_right (le_max_left _ _) hPpos.le
  have hnt : 4 * t ^ 4 ≤ #P := by linarith
  have hCbt' : 4 * max Cb₁ 0 ≤ t ^ 6 := by rw [ht6]; exact hCbt
  have hX' : 4 * max Cd 0 * (16 * K₀ + 16 * C * 600000004 + max Cb₁ 0) < t ^ 32 := by
    rw [ht32]; exact hX
  have hstop := card_sdiff_run_lt (hK := hK) hC hGK hP₀P hrun hκ0 hκ1 hup hlog hrich' hcmp'
    hD' (le_max_right _ _) (by norm_num) ht1 hnt hCbt' hX'
  rw [ht2] at hstop
  exact hstop

/-- **The groups `U_j`** (Section 15.4): from `U ⊆ P₀` with the conclusions of test 1, run the
intervals in increasing order, `W₀ = U` and `W_{i+1}` the set after the interval `i`; the group of
`x ∈ U` is the last `j ≤ N` with `x ∈ W_j`, so that `U_{≥j} = W_j` for `j ≤ N`. Then property 2
holds on `U_{≥j}` for the intervals before `j`, and (15.2) holds for the groups `j < N` with
`8κn` on the right, by (15.8) for the run of the interval `j`. -/
theorem TestSetting.exists_groups {n : ℕ} (hS : TestSetting hK a z₀ P₀ Λ n b A C K₀ Cb)
    {U : Finset K} (hUP : U ⊆ P₀) (hU : ∀ 𝔭 ∈ Λ, ListConcl hK a U {𝔭} (listThr n {𝔭}))
    (N : ℕ) :
    ∃ ix : K → ℕ, (∀ x ∈ U, ix x ≤ N) ∧
      (∀ j ≤ N, ∀ i < j, ∀ J ⊆ Λ, (∀ 𝔭 ∈ J, InIv n A i (resChar 𝔭.asIdeal)) → #J ≤ b →
        Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
        ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2), ∀ x ∈ U, j ≤ ix x →
          (#(U.filter fun y => j ≤ ix y ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
            listThr n J) ∧
      (∀ j ≤ N, ∀ i < j, ∀ 𝔭 ∈ Λ, InIv n A i (resChar 𝔭.asIdeal) → ∀ x ∈ U, j ≤ ix x →
        (#(U.filter fun y => j ≤ ix y ∧ SameRes hK a 𝔭 0 x y ∧ SameRes hK a 𝔭 1 x y) : ℝ) ≤
          dblThr n 𝔭) ∧
      (∀ j < N, ∀ (ε : Fin 2) (M : Finset (K × K)),
        (∀ g ∈ M, InRange hK P₀ ε (kStar n) (n / ivStart n A j ^ (1 / 2 : ℝ)) g) →
        ∑ g ∈ M, (#(omatch hK (U.filter fun x => ix x = j) ε g) : ℝ) ^ 2 ≤
          8 * (K₀ * n ^ 2 / Real.log (2 * n) ^ 49) * n) := by
  classical
  have hiv := hS.interval_run hUP hU
  choose! f hfrun hfconc using hiv
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Finset K, W = runSeq f U := ⟨_, rfl⟩
  have hW0 : W 0 = U := by rw [hW]; rfl
  have hWs : ∀ i, W (i + 1) = f i (W i) := fun i => by rw [hW]; rfl
  have hWU : ∀ i, W i ⊆ U := by
    intro i
    induction i with
    | zero => exact hW0 ▸ subset_rfl
    | succ i ih =>
      rw [hWs]
      exact (hfrun i (W i) ih).subset.trans ih
  have hWstep : ∀ i, W (i + 1) ⊆ W i := fun i => by
    rw [hWs]
    exact (hfrun i (W i) (hWU i)).subset
  have hanti : ∀ i j, i ≤ j → W j ⊆ W i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => exact (hWstep j).trans ih
  have hmem : ∀ x ∈ U, x ∈ W (Nat.findGreatest (fun j => x ∈ W j) N) := fun x hx =>
    Nat.findGreatest_spec (P := fun j => x ∈ W j) (Nat.zero_le N) (by rw [hW0]; exact hx)
  have hchar : ∀ j ≤ N, ∀ x ∈ U, (j ≤ Nat.findGreatest (fun j => x ∈ W j) N ↔ x ∈ W j) :=
    fun j hj x hx => ⟨fun h => hanti _ _ h (hmem x hx), fun h => Nat.le_findGreatest hj h⟩
  have hWP : ∀ j, W j ⊆ P₀ := fun j => (hWU j).trans hUP
  have hK₀ : 0 ≤ K₀ := le_trans (by have := hS.hC; positivity) hS.hK₀
  refine ⟨fun x => Nat.findGreatest (fun j => x ∈ W j) N, fun x _ => Nat.findGreatest_le N,
    ?_, ?_, ?_⟩
  · -- property 2, (15.1)
    intro j hj i hij J hJΛ hJiv hJb hinj c x hx hjx
    have hxW : x ∈ W j := (hchar j hj x hx).1 hjx
    have e : (U.filter fun y => j ≤ Nat.findGreatest (fun j => y ∈ W j) N ∧
        ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) = zcls hK a (W j) (graphZ J c) x := by
      ext y
      rw [mem_filter, mem_zcls, forall_mem_graphZ (R := fun 𝔭 c' => SameRes hK a 𝔭 c' x y)]
      constructor
      · rintro ⟨hy, hjy, hs⟩
        exact ⟨(hchar j hj y hy).1 hjy, hs⟩
      · rintro ⟨hy, hs⟩
        exact ⟨hWU j hy, (hchar j hj y (hWU j hy)).2 hy, hs⟩
    have hLC : ListConcl hK a (W j) J (listThr n J) := by
      rcases Nat.lt_or_ge #J 2 with hJ2 | hJ2
      · rcases Nat.lt_or_ge #J 1 with hJ1 | hJ1
        · rw [card_eq_zero.1 (show #J = 0 by omega)]
          exact hS.listConcl_empty (hWP j)
        · obtain ⟨𝔭, rfl⟩ := card_eq_one.1 (show #J = 1 by omega)
          exact (hU 𝔭 (hJΛ (mem_singleton_self 𝔭))).mono (hWU j)
      · exact ((hfconc i (W i) (hWU i)).2 J hJΛ hJiv hJ2 hJb hinj).mono
          (hWs i ▸ hanti (i + 1) j hij)
    rw [e]
    exact hLC c x hxW
  · -- property 2, double agreements
    intro j hj i hij 𝔭 h𝔭 hiv x hx hjx
    have hxW : x ∈ W j := (hchar j hj x hx).1 hjx
    have e : (U.filter fun y => j ≤ Nat.findGreatest (fun j => y ∈ W j) N ∧
        SameRes hK a 𝔭 0 x y ∧ SameRes hK a 𝔭 1 x y) = zcls hK a (W j) (bothZ 𝔭) x := by
      ext y
      rw [mem_filter, mem_zcls, forall_mem_bothZ (R := fun 𝔭 c' => SameRes hK a 𝔭 c' x y)]
      constructor
      · rintro ⟨hy, hjy, hs⟩
        exact ⟨(hchar j hj y hy).1 hjy, hs⟩
      · rintro ⟨hy, hs⟩
        exact ⟨hWU j hy, (hchar j hj y (hWU j hy)).2 hy, hs⟩
    have hDC : DblConcl hK a (W j) 𝔭 (dblThr n 𝔭) :=
      ((hfconc i (W i) (hWU i)).1 𝔭 h𝔭 hiv).mono (hWs i ▸ hanti (i + 1) j hij)
    rw [e]
    exact hDC x hxW
  · -- (15.2)
    intro j hj ε M hM
    have hrunj := hfrun j (W j) (hWU j)
    rw [← hWs] at hrunj
    have hκ : 0 ≤ K₀ * (n : ℝ) ^ 2 / Real.log (2 * n) ^ 49 :=
      div_nonneg (by positivity) (pow_nonneg (log_two_mul_nonneg n) 49)
    have hsum := sum_sq_run_le hrunj hκ ε M hM
    have hsubj : (U.filter fun x => Nat.findGreatest (fun j => x ∈ W j) N = j) ⊆
        W j \ W (j + 1) := by
      intro x hx
      obtain ⟨hxU, hxj⟩ := mem_filter.1 hx
      refine mem_sdiff.2 ⟨?_, fun hx' => ?_⟩
      · rw [← hxj]
        exact hmem x hxU
      · have := Nat.le_findGreatest (P := fun j => x ∈ W j) (Nat.succ_le_of_lt hj) hx'
        omega
    have hcard : (#(W j \ W (j + 1)) : ℝ) ≤ n := by
      have h1 : W j \ W (j + 1) ⊆ P₀ := sdiff_subset.trans (hWP j)
      have := (card_le_card h1).trans hS.hP₀
      exact_mod_cast this
    calc _ ≤ ∑ g ∈ M, (#(omatch hK (W j \ W (j + 1)) ε g) : ℝ) ^ 2 := by
          refine sum_le_sum fun g _ => ?_
          have : (#(omatch hK (U.filter fun x => Nat.findGreatest (fun j => x ∈ W j) N = j)
              ε g) : ℝ) ≤ #(omatch hK (W j \ W (j + 1)) ε g) := by
            exact_mod_cast card_le_card (omatch_mono hsubj ε g)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      _ ≤ 8 * (K₀ * (n : ℝ) ^ 2 / Real.log (2 * n) ^ 49) * #(W j \ W (j + 1)) := hsum
      _ ≤ 8 * (K₀ * (n : ℝ) ^ 2 / Real.log (2 * n) ^ 49) * n :=
          mul_le_mul_of_nonneg_left hcard (by positivity)

end Assembly

/-- **Proposition 15.1 with Propositions 10.1, 13.1 and Section 10.9, as Section 16 uses them**
(`LargeResidueClasses`), from the named hypotheses `NormalizedSet` (Propositions 10.1 and 13.1
with Section 10.9) and `TestIncidences` (the incidence bound (15.4)), with `C = 10⁷`. For the
integer `b ≥ 2`: `K₀ = 240(C_G + 1)2^b` with the constant `C_G` of Guth and Katz,
`A ≥ max(A₁, A₀, 15000150)`, `C_b = max(8K₀, C_b')`; Proposition 13.1 is used with `min(δ/2, 1/2)`.
Test 1 is run at all places (`TestSetting.phase_one`), the stop rule shows that it removes fewer
than `nL^{−1/50} ≤ δn/2` points (`card_sdiff_phase_lt`), the intervals are run in increasing order
(`TestSetting.exists_groups`) and (15.2) follows from (15.8) with `8κn = 8K₀n³L^{−49}`. -/
theorem largeResidueClasses_of_tests (hN : NormalizedSet) (hT : TestIncidences) :
    LargeResidueClasses := by
  intro Cd
  refine ⟨10 ^ 7, fun b hb => ?_⟩
  obtain ⟨CG, hCG, hGK⟩ := guthKatz
  obtain ⟨A₁, hA₁⟩ := hN Cd
  obtain ⟨A₂, hA₂⟩ := hT Cd b hb
  refine ⟨max (max A₁ A₂) 15000150, fun A hA => ?_⟩
  have hAA₁ : A₁ ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have hAA₂ : A₂ ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have hA15 : (15000150 : ℝ) ≤ A := le_trans (le_max_right _ _) hA
  obtain ⟨CbN, hCbN⟩ := hA₁ A hAA₁
  obtain ⟨CbT, n₀T, hT'⟩ := hA₂ A hAA₂
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 240 * (CG + 1) * 2 ^ b := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  refine ⟨max (8 * K₀) CbN, fun δ hδ => ?_⟩
  obtain ⟨n₀N, hN'⟩ := hCbN (min (δ / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
  have hev := eventually_resArith (max CbN 0) (max Cd 0)
    (16 * K₀ + 16 * CG * 600000004 + max CbN 0) CbT δ
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hLt.eventually hev)
  refine ⟨max (max n₀N n₀T) n₁, ?_⟩
  intro K _ P hP hK hFD Λ hΛ
  have ho := hn₁ #P (le_of_max_le_right hP)
  have hPN : n₀N ≤ #P := le_trans (le_max_left _ _) (le_of_max_le_left hP)
  have hPT : n₀T ≤ #P := le_trans (le_max_right _ _) (le_of_max_le_left hP)
  obtain ⟨a, z₀, P₀, hP₀P, hPP₀, ha, hint, hdiff, hrich, hcmp⟩ := hN' K P hPN hK hFD Λ hΛ
  have hn0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  have hsd : (#(P \ P₀) : ℝ) + #P₀ = #P := by
    exact_mod_cast card_sdiff_add_card_eq_card hP₀P
  have hmin : min (δ / 2) (1 / 2) * (#P : ℝ) ≤ 1 / 2 * #P :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hn0
  have hhalf : (#P : ℝ) ≤ 2 * #P₀ := by linarith
  have hinc := hT' K P hPT hK hFD Λ hΛ a z₀ P₀ hP₀P hhalf ha hint hdiff
  have hL0 : 0 < Real.log (2 * (#P : ℝ)) := by linarith [ho.hL]
  have hL1 : 1 ≤ Real.log (2 * (#P : ℝ)) := by linarith [ho.hL]
  have hS : TestSetting hK a z₀ P₀ Λ #P b A CG K₀ CbT :=
    { hC := hCG
      hGK := hGK
      hL := ho.hL
      hF := pow_thousand_le_bigFL hL0 ho.hW
      hK₀ := hK₀.ge
      hCb := ho.hCbT
      hb := by omega
      hA := hA15
      hP₀ := card_le_card hP₀P
      ha := ha
      hint := hint
      hdiff := hdiff
      hΛ := hΛ
      inc := hinc }
  -- test 1 at all places, and the stop rule
  obtain ⟨U, hrun, hU⟩ := hS.phase_one
  have hstop := card_sdiff_phase_lt hP₀P ho hS hrun hrich hcmp hFD
  have hUP₀ : U ⊆ P₀ := hrun.subset
  have hPU : (#(P \ U) : ℝ) ≤ δ * #P := by
    have h1 : (#(P \ U) : ℝ) + #U = #P := by
      exact_mod_cast card_sdiff_add_card_eq_card (hUP₀.trans hP₀P)
    have h2 : (#(P₀ \ U) : ℝ) + #U = #P₀ := by exact_mod_cast card_sdiff_add_card_eq_card hUP₀
    have h3 : min (δ / 2) (1 / 2) * (#P : ℝ) ≤ δ / 2 * #P :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
    have hT0 : 0 < Real.log (2 * (#P : ℝ)) ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have h4 : (#(P₀ \ U) : ℝ) ≤ δ / 2 * #P := by
      have e : 2 / δ * (δ / 2) = 1 := by field_simp
      have h5 : (#P : ℝ) ≤ δ / 2 * #P * Real.log (2 * (#P : ℝ)) ^ (1 / 50 : ℝ) := by
        calc (#P : ℝ) = 2 / δ * (δ / 2) * #P := by rw [e, one_mul]
          _ ≤ Real.log (2 * (#P : ℝ)) ^ (1 / 50 : ℝ) * (δ / 2) * #P :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho.hδ (by positivity)) hn0
          _ = δ / 2 * #P * Real.log (2 * (#P : ℝ)) ^ (1 / 50 : ℝ) := by ring
      exact (lt_of_mul_lt_mul_right (lt_of_lt_of_le hstop h5) hT0.le).le
    linarith
  -- the intervals
  obtain ⟨N, hNiff⟩ := exists_numIntervals (n := #P) (by linarith : (0 : ℝ) < A)
    (by linarith [ho.hL])
  obtain ⟨ix, hix, hp2, hdbl, h152⟩ := hS.exists_groups hUP₀ hU N
  refine ⟨a, z₀, P₀, U, ix, N, hUP₀, hP₀P, hPU, ha, hint, hNiff, hix, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- property 1
    intro 𝔭 h𝔭 c x hx
    have e : (U.filter fun y => SameRes hK a 𝔭 c x y) =
        zcls hK a U (graphZ {𝔭} fun _ => c) x := by
      ext y
      rw [mem_filter, mem_zcls, graphZ_singleton]
      simp only [mem_singleton, forall_eq]
    rw [e]
    have h1 := hU 𝔭 h𝔭 (fun _ => c) x hx
    rw [listThr_eq, prod_singleton] at h1
    exact h1
  · -- property 2, (15.1)
    intro j hj i hij J hJΛ hJiv hJb hinj c x hx hjx
    have h1 := hp2 j hj i hij J hJΛ hJiv hJb hinj c x hx hjx
    rw [listThr_eq] at h1
    exact h1
  · -- property 2, double agreements
    intro j hj i hij 𝔭 h𝔭 hiv x hx hjx
    have h1 := hdbl j hj i hij 𝔭 h𝔭 hiv x hx hjx
    rw [dblThr_eq] at h1
    exact h1
  · -- (15.2)
    intro j hj ε M hM
    refine (h152 j hj ε M fun g hg => hM g hg).trans ?_
    have e1 : 8 * (K₀ * (#P : ℝ) ^ 2 / Real.log (2 * #P) ^ 49) * #P =
        8 * K₀ * (#P : ℝ) ^ 3 * Real.log (2 * #P) ^ (-49 : ℝ) := by
      rw [Real.rpow_neg hL0.le, show (49 : ℝ) = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e1]
    have h1 : Real.log (2 * (#P : ℝ)) ^ (-49 : ℝ) ≤ Real.log (2 * #P) ^ (-29 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc 8 * K₀ * (#P : ℝ) ^ 3 * Real.log (2 * #P) ^ (-49 : ℝ)
        ≤ 8 * K₀ * (#P : ℝ) ^ 3 * Real.log (2 * #P) ^ (-29 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ max (8 * K₀) CbN * (#P : ℝ) ^ 3 * Real.log (2 * #P) ^ (-29 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (Real.rpow_nonneg hL0.le _)
  · -- Section 10.9: segments on rich lines
    refine hrich.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (Real.rpow_nonneg hL0.le _)
  · -- Section 10.9: comparisons
    refine hcmp.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (Real.rpow_nonneg hL0.le _)

/-- **Proposition 16.1 from Propositions 10.1, 13.1 and the incidence bound (15.4)**: the
hypothesis `LargeResidueClasses` of Section 16 is `largeResidueClasses_of_tests`. -/
theorem largeCharacteristics_of_tests (hN : NormalizedSet) (hT : TestIncidences) :
    LargeCharacteristics :=
  largeCharacteristics_of_classes (largeResidueClasses_of_tests hN hT)

/-- **Proposition 18.1 from Propositions 10.1, 13.1, the incidence bound (15.4) and the joint
test (12.1).** -/
theorem smallDifferenceSets_of_tests (hN : NormalizedSet) (hT : TestIncidences)
    (hJT : JointTest) : SmallDifferenceSets :=
  smallDifferenceSets_of_classes (largeResidueClasses_of_tests hN hT) hJT

end ArithmeticRigidity.AssertionB
