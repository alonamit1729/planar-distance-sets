import ArithmeticRigidity.PartII.FibreSums
import ArithmeticRigidity.PartII.MainProofAux
import ArithmeticRigidity.PartII.Fibres
import ArithmeticRigidity.PartII.Classical
import ArithmeticRigidity.Constants
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Part II, Section 7: proof of the Main Theorem for `ℤ[i]`

Formalization of `\section{Proof of the Main Theorem}` (label `ds:sec:proof`) of
`hexagon/part2.tex`. The result is

`mainTheoremGauss_of_sections :
   TheoremE → PropositionF → PropositionN → LemmaT → FibrePropsB → FibrePropsC →
   ReductionLemma → Classical.LandauTheorem → MainTheoremGauss`,

the Main Theorem `ds:thm:main` for `𝒪 = ℤ[i]` from the section-level results, each in the exact
form stated in `FibreSums.lean` (Theorem E), `Fibres.lean` (Proposition F, Proposition N, Lemma T,
Lemma `ds:lem:fibreprops`(b), (c)), `Reduction.lean` (Lemma `ds:lem:red`) and `Classical.lean`
(Landau). The local-global theorem enters only through Lemma T, and Lemma `ds:lem:HR` only
through Theorem E and Proposition F.

## Structure (as in the paper)

* **Step 0** (the limit object). `IsLimit R S F`: the measures
  `λ_j = R_j⁻² ∑_{z ∈ S_j} δ_{(z/R_j, z)}` converge weakly to `F dm`, `F : G → [0,1]` measurable,
  `F = 0` outside `B̄ × Ô`. `step0_limit` (a subsequence has a limit) is proved from
  `step0_compact` (proved: weak compactness, by Mathlib's Prokhorov theorem and the
  Lévy–Prokhorov metric, after completing `λ_j` to a probability measure by a point mass far
  away), `limit_supp` (proved: the limit is carried by `B̄ × Ô`), `exists_density` (proved:
  Radon–Nikodym, `λ ≤ m` gives `λ = F dm`, `0 ≤ F ≤ 1`) and `step0_le` (**sorry**: `λ ≤ m`, from
  the box count `ds:eq:boxcount`). `step0_star` (proved, in `MainProofAux.lean`): `H = F ⋆ F̃` is
  continuous and bounded. Proved: `H` vanishes for `|w| > 2` (`star_eq_zero`), hence
  `Ψ_H(t, ·) = 0` for `t > 4` (`Psi_eq_zero`).
* **Step 1** (smoothing at level `k`). `eta k = 2^{-k}`, `M_k = k!`, `Bk`, `Fk`, `Hk`
  (`MainProofAux.lean`), and on the side of the integers `boxJK`, `muJK`, `FJK`.
  `step1_Hk_props`, `step1_Hk_tendsto` (`ds:eq:Hk`): proved in `MainProofAux.lean` (continuity of
  translation in `L¹(G)`; the sets `B_k` are a neighbourhood base at `0`).
  `step1_transfer` (Lemma `ds:lem:transfer`): **sorry**.
* **Step 2** (the parameters). `step2_c0` (proved): the constant `c₀` from Proposition N.
  `step2_muhat` (proved): the verification of `ds:eq:muhat`. `main_liminf`
  (proved) makes the choices in the paper's order `F → c₀ → ε → (Q, K) → k → j`.
* **Step 3** (most norms of the right type are distances). `step3_core` (proved): the counting,
  for one `j`. `main_liminf` (proved from the lemmas above): `D(S_j) ≥ (δ_∞ - c') 𝒩(4R_j²)` for
  all large `j`, for every `c' > 0`.
* **The constant**: `constant_step` (proved), and the final theorem (proved from the above).

The two `sorry`s of this file are `step0_le` and `step1_transfer`; each is a self-contained
lemma. Both need the same two facts, which are not formalized: `m(I × (a + MÔ)) = |I| / M²`
(that is, `[Ô : MÔ] = M²`: the classes of `ℤ[i]` modulo `M` exhaust `Ô / MÔ`), and the count of
the points of `a + Mℤ[i]` in a rectangle (`ds:eq:boxcount`, Riemann sums).

## ISSUES (Section 7 of the paper)

1. Step 3 uses `|S| ≤ (π + o(1)) R²` (the number of lattice points in the disc) to get the
   constants `c'/4` and `c₀/2` from `ε = min(c₀/8, c₀c'/16)`. Here only the bound
   `|S| ≤ (4R + 1)² ≤ 25 R²` of `Reduction.lean` is used, with `ε = min(c₀/50, c₀c'/100)`; the rest
   of the bookkeeping is the paper's.
2. Step 2 takes `c' = τ₀δ/8` and "The constant" uses `δ_∞ ≥ δ`, which needs
   `|𝒪 ∩ {|z| ≤ R}| = (π + o(1)) R²`. Here `main_liminf` is proved for every `c' > 0`, and
   `constant_step` takes `c' = τ δ_∞ / 2` in the normalisation `πδ_∞ = ∫ F`; it needs only
   `δ_∞ > 0`, for which the crude bound `|𝒪 ∩ {|z| ≤ R}| ≥ R²/4` suffices (`card_disc_ge`).
3. Step 2 applies Proposition N to get `(Leb × ν){Ψ_H > 0} ≥ 4δ_∞`, then continuity from below
   along `c → 0`. No measurability of `Ψ_H` is needed for this (outer measure), so
   Lemma `ds:lem:fibreprops`(d) is not used in Section 7.
4. Step 3, "`V` is contained in `[0,4] × Ẑ`" and "every point of `V` whose components at the
   primes dividing `M` are nonzero lies over `V_k`": with `V = {Ψ_H > 3c₀}` read inside the
   domain of definition of `σ` (`PsiPos`, see `Fibres.lean`, ISSUES 2), `V ⊂ V_k ∩ {t ≤ 4}`
   exactly. The paper's `V_k' = V_k ∩ ([0,4) × Ẑ_M)` is replaced by `V_k ∩ ([0,4] × Ẑ_M)`, which
   is also relatively open in `[0,4] × Ẑ_M`.
5. Step 3 applies Lemma `ds:lem:fibreprops`(b) to `H_k` and `H`; this needs `H = F ⋆ F̃` bounded
   and continuous on `G` ("this function is uniformly continuous on `G`", before `ds:eq:starcont`):
   `step0_star`.
6. Proposition F is applied with accuracy `c₀/8`, and Lemma `ds:lem:transfer` with `o(1) ≤ c₀/8`;
   the exceptional set of Proposition F and the loss in Lemma T are each taken `≤ (c'/8) 𝒩(X)`.
7. The weak convergence in Step 0 is stated against all continuous functions on `G` (the measures
   live on the compact set `B̄ × Ô` as soon as `R_j > 0`).
8. Lemma `ds:lem:transfer` is used for `d ∈ 𝒪` only, and is stated so.
9. `ds:eq:starcont` and `F_k → F` are used in `L¹` instead of `L²`: for `0 ≤ F, F' ≤ 1`,
   `‖F ⋆ F̃ - F' ⋆ F̃'‖_∞ ≤ 2 ‖F - F'‖₁` (`Adm.star_sub_le`). This is all that Step 1 needs, and
   the Lipschitz bound for `F_k` in `w` is not needed for the continuity of `H_k`.
10. Step 0, "the total masses `|S_j|/R_j²` are bounded": true for `R_j ≥ 1` only (for small
    `R_j > 0` the mass `R_j⁻² |S_j|` of `S_j = {0}` is unbounded); harmless, since `R_j → ∞`.
    `step0_compact` discards the first terms.
11. Step 0 is split: `step0_limit` is proved from `step0_compact`, `limit_supp`,
    `exists_density` and the one remaining statement `step0_le` (`λ ≤ m`). The statements of
    `step0_limit` and of the other step lemmas are unchanged. No error was found in the paper's
    Steps 0 to 2.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ArithmeticRigidity.PartII.MainProof

open ArithmeticRigidity.PartII.Fibres ArithmeticRigidity.PartII.FibreSums

noncomputable section

/-! ## Step 0: the limit object -/

/-- `∫ g dλ`, where `λ = R⁻² ∑_{z ∈ S} δ_{(z/R, z)}`. -/
def lam (R : ℝ) (S : Finset ℂ) (g : G → ℝ) : ℝ := (R ^ 2)⁻¹ * ∑ z ∈ S, g (emb R z)

/-- The limit object of Step 0: `λ_j → F dm` weakly, with `F : G → [0,1]` measurable and
`F = 0` outside `B̄ × Ô`. -/
structure IsLimit (R : ℕ → ℝ) (S : ℕ → Finset ℂ) (F : G → ℝ) : Prop where
  meas : Measurable F
  nonneg : ∀ x, 0 ≤ F x
  le_one : ∀ x, F x ≤ 1
  supp : ∀ x : G, 1 < ‖x.1‖ → F x = 0
  tendsto : ∀ g : G → ℝ, Continuous g →
    Tendsto (fun j => lam (R j) (S j) g) atTop (𝓝 (∫ x, g x * F x ∂mG))

/-- Radon–Nikodym: a finite measure `μ ≤ m` carried by `B̄ × Ô` is `F dm` with `F : G → [0,1]`
measurable, `F = 0` outside `B̄ × Ô`. -/
theorem exists_density {μ : Measure G} [IsFiniteMeasure μ] (hle : μ ≤ mG)
    (hK : μ {x : G | 1 < ‖x.1‖} = 0) :
    ∃ F : G → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ 1) ∧
      (∀ x : G, 1 < ‖x.1‖ → F x = 0) ∧
      ∀ g : G → ℝ, ∫ x, g x ∂μ = ∫ x, g x * F x ∂mG := by
  classical
  have hsf : SigmaFinite mG := by unfold mG haarOhat; infer_instance
  have hac : μ ≪ mG := Measure.absolutelyContinuous_of_le hle
  have hE : MeasurableSet {x : G | 1 < ‖x.1‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hρm := Measure.measurable_rnDeriv μ mG
  have h1 : μ.rnDeriv mG ≤ᵐ[mG] 1 := Measure.rnDeriv_le_one_of_le hle
  have h2 : ∀ᵐ x ∂mG, x ∈ {x : G | 1 < ‖x.1‖} → μ.rnDeriv mG x = 0 := by
    have h3 : ∫⁻ x in {x : G | 1 < ‖x.1‖}, μ.rnDeriv mG x ∂mG = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, hK]
    rw [lintegral_eq_zero_iff hρm] at h3
    exact (ae_restrict_iff' hE).mp h3
  refine ⟨fun x => if 1 < ‖x.1‖ then 0 else min (μ.rnDeriv mG x).toReal 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite hE measurable_const (hρm.ennreal_toReal.min measurable_const)
  · intro x; dsimp only; split_ifs
    · exact le_rfl
    · exact le_min ENNReal.toReal_nonneg zero_le_one
  · intro x; dsimp only; split_ifs
    · exact zero_le_one
    · exact min_le_right _ _
  · intro x hx; simp [hx]
  · intro g
    rw [← integral_rnDeriv_smul hac]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    by_cases hx : 1 < ‖x.1‖
    · simp [hx, hx2 hx]
    · have h4 : (μ.rnDeriv mG x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx1)
      simp [hx, min_eq_left h4, mul_comm]

/-- The limit of the measures `λ_j` is carried by `B̄ × Ô`. -/
theorem limit_supp {R : ℕ → ℝ} {S : ℕ → Finset ℂ} (hR : Tendsto R atTop atTop)
    (hS : ∀ j, (S j : Set ℂ) ⊆ latticeDisc gaussLattice (R j)) {μ : Measure G} [IsFiniteMeasure μ]
    (hμ : ∀ g : G → ℝ, Continuous g →
      Tendsto (fun j => lam (R j) (S j) g) atTop (𝓝 (∫ x, g x ∂μ))) :
    μ {x : G | 1 < ‖x.1‖} = 0 := by
  set g : G → ℝ := fun x => min 1 (max 0 (‖x.1‖ - 1)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_min zero_le_one (le_max_left _ _)
  have hev : ∀ᶠ j in atTop, lam (R j) (S j) g = 0 := by
    filter_upwards [hR.eventually_gt_atTop 0] with j hj
    unfold lam
    rw [Finset.sum_eq_zero, mul_zero]
    intro z hz
    have hz' : ‖z‖ ≤ R j := (hS j hz).2
    have h1 : ‖(emb (R j) z).1‖ ≤ 1 := by
      show ‖z / (R j : ℂ)‖ ≤ 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hj.le]
      exact (div_le_one hj).mpr hz'
    show min 1 (max 0 (‖(emb (R j) z).1‖ - 1)) = 0
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  have hint0 : ∫ x, g x ∂μ = 0 :=
    tendsto_nhds_unique (hμ g hgc) (tendsto_const_nhds.congr' (hev.mono fun j hj => hj.symm))
  have hgi : Integrable g μ :=
    Integrable.of_bound hgc.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hg0 x)]; exact min_le_left _ _)
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).mp hint0
  refine measure_mono_null (fun x hx => ?_) hae
  show g x ≠ 0
  have hx' : (1 : ℝ) < ‖x.1‖ := hx
  have : 0 < g x := lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
  exact this.ne'
/-- Step 0, compactness: a subsequence of the measures `λ_j` converges weakly to a finite measure
`λ` on `G`. -/
theorem step0_compact (R : ℕ → ℝ) (S : ℕ → Finset ℂ) (hR : Tendsto R atTop atTop)
    (hS : ∀ j, (S j : Set ℂ) ⊆ latticeDisc gaussLattice (R j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure G, IsFiniteMeasure μ ∧
      ∀ g : G → ℝ, Continuous g →
        Tendsto (fun j => lam (R (φ j)) (S (φ j)) g) atTop (𝓝 (∫ x, g x ∂μ)) := by
  classical
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hR.eventually_ge_atTop 1)
  have hR1 : ∀ j, 1 ≤ R (j + J) := fun j => hJ _ (by omega)
  set x0 : G := ((5 : ℂ), 0) with hx0
  set a : ℕ → ℝ := fun j => (R (j + J) ^ 2)⁻¹ with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by rw [ha]; positivity
  set m : ℕ → ℝ := fun j => a j * (S (j + J)).card with hm
  have hm25 : ∀ j, m j ≤ 25 := by
    intro j
    have hc : ((S (j + J)).card : ℝ) ≤ 25 * R (j + J) ^ 2 := by
      refine (card_le_of_subset_latticeDisc boxCoords_gauss (by linarith [hR1 j]) (hS _)).trans ?_
      nlinarith [hR1 j]
    show (R (j + J) ^ 2)⁻¹ * _ ≤ 25
    rw [inv_mul_le_iff₀ (by have := hR1 j; positivity)]; linarith
  have hemb : ∀ j, ∀ z ∈ S (j + J), ‖(emb (R (j + J)) z).1‖ ≤ 1 := by
    intro j z hz
    have hj : 0 < R (j + J) := by linarith [hR1 j]
    show ‖z / (R (j + J) : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hj.le]
    exact (div_le_one hj).mpr (hS _ hz).2
  set ν0 : ℕ → Measure G := fun j =>
    ENNReal.ofReal (1 / 26) • ((∑ z ∈ S (j + J), ENNReal.ofReal (a j) • Measure.dirac (emb (R (j + J)) z))
      + ENNReal.ofReal (26 - m j) • Measure.dirac x0) with hν0
  have hprob : ∀ j, IsProbabilityMeasure (ν0 j) := by
    intro j
    refine ⟨?_⟩
    simp only [hν0, smul_apply, add_apply, Measure.coe_finsetSum, Finset.sum_apply,
      measure_univ, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (ha0 j)) (by linarith [hm25 j]),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    congr 1
    show 1 / 26 * (((S (j + J)).card : ℝ) * a j + (26 - a j * (S (j + J)).card)) = 1
    ring
  -- integrals against `ν0 j`
  have hint : ∀ j (f : G → ℝ), ∫ x, f x ∂(ν0 j)
      = 1 / 26 * (lam (R (j + J)) (S (j + J)) f + (26 - m j) * f x0) := by
    intro j f
    have hd : ∀ y : G, Integrable f (Measure.dirac y) := fun y => integrable_dirac eNorm_lt_top
    have h1 : Integrable f (∑ z ∈ S (j + J), ENNReal.ofReal (a j) • Measure.dirac (emb (R (j + J)) z)) :=
      integrable_finsetSum_measure.mpr fun z _ => (hd _).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal (26 - m j) • Measure.dirac x0) :=
      (hd _).smul_measure ENNReal.ofReal_ne_top
    simp only [hν0]
    rw [integral_smul_measure, integral_add_measure h1 h2, integral_smul_measure,
      integral_finsetSum_measure (fun z _ => (hd _).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (ha0 j),
      ENNReal.toReal_ofReal (by linarith [hm25 j]), ← Finset.mul_sum]
    rfl
  -- tightness and a convergent subsequence
  set ν : ℕ → ProbabilityMeasure G := fun j => ⟨ν0 j, hprob j⟩ with hν
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 5 ×ˢ (Set.univ : Set Ohat)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure G) : Measure G) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨_, hK, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hx0K : x0 ∈ Metric.closedBall (0 : ℂ) 5 ×ˢ (Set.univ : Set Ohat) :=
      ⟨by simp [hx0], trivial⟩
    have hzK : ∀ z ∈ S (j + J), emb (R (j + J)) z ∈ Metric.closedBall (0 : ℂ) 5 ×ˢ (Set.univ : Set Ohat) :=
      fun z hz => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hemb j z hz], trivial⟩
    have h0 : ν0 j (Metric.closedBall (0 : ℂ) 5 ×ˢ (Set.univ : Set Ohat))ᶜ = 0 := by
      simp only [hν0, smul_apply, add_apply, Measure.coe_finsetSum, Finset.sum_apply,
        smul_eq_mul]
      rw [Measure.dirac_apply' _ hK.isClosed.measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx0K), mul_zero, add_zero, Finset.sum_eq_zero, mul_zero]
      intro z hz
      rw [Measure.dirac_apply' _ hK.isClosed.measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hzK z hz)), mul_zero]
    show ν0 j _ ≤ ε
    rw [h0]; exact zero_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨νL, -, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  -- the cut-off
  set χr : G → ℝ := fun x => max 0 (min 1 (3 - ‖x.1‖)) with hχr
  have hχc : Continuous χr := by fun_prop
  have hχ0 : ∀ x, 0 ≤ χr x := fun x => le_max_left _ _
  have hχ1 : ∀ x, χr x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  set χ : G → ℝ≥0 := fun x => (χr x).toNNReal with hχ
  have hχm : Measurable χ := hχc.measurable.real_toNNReal
  set μ : Measure G := ((26 : ℝ≥0∞) • (νL : Measure G)).withDensity (fun x => (χ x : ℝ≥0∞)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun x => ?_) ?_)
    · show ((χ x : ℝ≥0) : ℝ≥0∞) ≤ 1
      exact_mod_cast (Real.toNNReal_le_one.2 (hχ1 x))
    · simp
  refine ⟨fun j => ψ j + J, fun i j h => Nat.add_lt_add_right (hψ h) J, μ, hμfin, fun g hg => ?_⟩
  -- the bounded continuous function `χ g`
  have hcs : HasCompactSupport fun x => χr x * g x := by
    refine HasCompactSupport.intro (K := Metric.closedBall (0 : ℂ) 3 ×ˢ (Set.univ : Set Ohat))
      ((isCompact_closedBall _ _).prod isCompact_univ) fun x hx => ?_
    have h3 : 3 < ‖x.1‖ := by
      by_contra h
      exact hx ⟨by rw [Metric.mem_closedBall, dist_zero_right]; push Not at h; exact h, trivial⟩
    have : χr x = 0 := by
      show max 0 (min 1 (3 - ‖x.1‖)) = 0
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [this, zero_mul]
  obtain ⟨C, hC⟩ := (hχc.mul hg).bounded_above_of_compact_support hcs
  set f : G →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => χr x * g x)
    (hχc.mul hg) C hC with hf
  have h1 := (hlim f).const_mul 26
  have hμg : ∫ x, g x ∂μ = 26 * ∫ x, f x ∂(νL : Measure G) := by
    rw [hμ, integral_withDensity_eq_integral_smul hχm, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat, smul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (χ x : ℝ≥0) • g x = χr x * g x
    rw [NNReal.smul_def, smul_eq_mul, hχ]
    simp [Real.coe_toNNReal _ (hχ0 x)]
  rw [hμg]
  refine h1.congr fun j => ?_
  show 26 * ∫ x, f x ∂(ν0 (ψ j)) = _
  rw [hint]
  have hfx0 : f x0 = 0 := by
    show χr x0 * g x0 = 0
    have : χr x0 = 0 := by
      show max 0 (min 1 (3 - ‖(5 : ℂ)‖)) = 0
      norm_num
    rw [this, zero_mul]
  have hlam : lam (R (ψ j + J)) (S (ψ j + J)) f = lam (R (ψ j + J)) (S (ψ j + J)) g := by
    unfold lam
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    show χr _ * g _ = g _
    have : χr (emb (R (ψ j + J)) z) = 1 := by
      show max 0 (min 1 (3 - ‖(emb (R (ψ j + J)) z).1‖)) = 1
      rw [min_eq_left (by linarith [hemb (ψ j) z hz]), max_eq_right zero_le_one]
    rw [this, one_mul]
  rw [hfx0, hlam]; ring
/-- Step 0, `λ ≤ m`: a weak limit of the measures `λ_j` is at most the Haar measure. -/
theorem step0_le {R : ℕ → ℝ} {S : ℕ → Finset ℂ} (hR : Tendsto R atTop atTop)
    (hS : ∀ j, (S j : Set ℂ) ⊆ latticeDisc gaussLattice (R j)) {μ : Measure G} [IsFiniteMeasure μ]
    (hμ : ∀ g : G → ℝ, Continuous g →
      Tendsto (fun j => lam (R j) (S j) g) atTop (𝓝 (∫ x, g x ∂μ))) : μ ≤ mG := by
  sorry -- PART-II: ds:sec:proof Step 0, `λ ≤ m`: the box count ds:eq:boxcount (needs
        -- `m(I × (a + MÔ)) = |I| / M²`, i.e. `[Ô : MÔ] = M²`), the decomposition of open sets
        -- into boxes, and outer regularity of `m`

/-- Step 0: a sequence of subsets of the discs of radii `R_j → ∞` has a subsequence with a limit
object. -/
theorem step0_limit (R : ℕ → ℝ) (S : ℕ → Finset ℂ) (hR : Tendsto R atTop atTop)
    (hS : ∀ j, (S j : Set ℂ) ⊆ latticeDisc gaussLattice (R j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : G → ℝ, IsLimit (R ∘ φ) (S ∘ φ) F := by
  obtain ⟨φ, hφ, μ, hfin, hμ⟩ := step0_compact R S hR hS
  have hRφ : Tendsto (R ∘ φ) atTop atTop := hR.comp hφ.tendsto_atTop
  have hSφ : ∀ j, ((S ∘ φ) j : Set ℂ) ⊆ latticeDisc gaussLattice ((R ∘ φ) j) := fun j => hS (φ j)
  obtain ⟨F, hFm, hF0, hF1, hFs, hFint⟩ :=
    exists_density (step0_le hRφ hSφ hμ) (limit_supp hRφ hSφ hμ)
  exact ⟨φ, hφ, F, hFm, hF0, hF1, hFs, fun g hg => by rw [← hFint g]; exact hμ g hg⟩

/-- Step 0: `H = F ⋆ F̃` is continuous and bounded. -/
theorem step0_star {F : G → ℝ} (hmeas : Measurable F) (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1)
    (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) :
    Continuous (starConv F) ∧ ∃ C, ∀ x, |starConv F x| ≤ C := by
  have h := adm_of_supp hmeas h0 h1 hsupp
  exact ⟨h.star_continuous, _, h.star_abs_le⟩

/-- Step 0: `H = F ⋆ F̃` vanishes for `|w| > 2`. -/
theorem star_eq_zero {F : G → ℝ} (hF : ∀ x : G, 1 < ‖x.1‖ → F x = 0) {d : G}
    (hd : 2 < ‖d.1‖) : starConv F d = 0 := by
  unfold starConv
  have h : ∀ u : G, F u * F (u - d) = 0 := by
    intro u
    by_cases h : 1 < ‖u.1‖
    · rw [hF u h, zero_mul]
    · have h2 : 1 < ‖(u - d).1‖ := by
        have h1 : ‖d.1‖ ≤ ‖u.1‖ + ‖(u - d).1‖ := by
          have h3 : d.1 = u.1 - (u - d).1 := by simp
          rw [h3]; exact norm_sub_le _ _
        push Not at h; linarith
      rw [hF _ h2, mul_zero]
  simp [h]

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- If `H` vanishes for `|w| > 2` then `Ψ_H(t, ν) = 0` for `t > 4`. -/
theorem Psi_eq_zero {H : G → ℝ} (hH : ∀ y : G, 2 < ‖y.1‖ → H y = 0) {x : ℝ × Zhat}
    (hx : 4 < x.1) : Psi H x = 0 := by
  unfold Psi
  have h : ∀ (s : ℝ) (y : Ohat), H ((Real.sqrt x.1 : ℂ) * e s, y) = 0 := by
    intro s y
    apply hH
    show 2 < ‖(Real.sqrt x.1 : ℂ) * e s‖
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) hx
  simp [h]

/-! ## Step 1: smoothing at level `k` -/

-- `eta k = 2^{-k}`, `Bk k = [-η_k/2, η_k/2]² × M_k Ô`, `Fk`, `Hk = Fk ⋆ F̃k` are defined in
-- `MainProofAux.lean`.

/-- `B_{j,k} = {M_k t : t ∈ 𝒪, |Re t|, |Im t| ≤ η_k R_j / (2 M_k)}`. -/
def boxJK (R : ℝ) (k : ℕ) : Finset ℂ :=
  ((Finset.Icc (-⌊eta k * R / (2 * k.factorial)⌋) ⌊eta k * R / (2 * k.factorial)⌋) ×ˢ
    (Finset.Icc (-⌊eta k * R / (2 * k.factorial)⌋) ⌊eta k * R / (2 * k.factorial)⌋)).image
    fun t : ℤ × ℤ => (k.factorial : ℂ) * ((t.1 : ℂ) + (t.2 : ℂ) * Complex.I)

open _root_.Classical in
/-- `μ_{j,k}`: the uniform probability measure on `B_{j,k}`. -/
def muJK (R : ℝ) (k : ℕ) : ℂ →₀ ℝ :=
  Finsupp.onFinset (boxJK R k) (fun z => if z ∈ boxJK R k then ((boxJK R k).card : ℝ)⁻¹ else 0)
    (fun z hz => by by_contra h; simp [h] at hz)

/-- `F_{j,k} = 1_{S_j} * μ_{j,k}`. -/
def FJK (R : ℝ) (S : Finset ℂ) (k : ℕ) : ℂ → ℝ := smooth S (muJK R k)

/-- Step 1: `H_k` is a continuous function on `ℂ × 𝒪/M_k` with compact support. -/
theorem step1_Hk_props {F : G → ℝ} (hmeas : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (h1 : ∀ x, F x ≤ 1) (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) (k : ℕ) (hk : 1 ≤ k) :
    Continuous (Hk F k) ∧ HasCompactSupport (Hk F k) ∧ LevelFn k.factorial (Hk F k) :=
  Hk_props (adm_of_supp hmeas h0 h1 hsupp) hsupp k

/-- Step 1, `ds:eq:Hk`: `‖H_k - H‖_∞ → 0`. -/
theorem step1_Hk_tendsto {F : G → ℝ} (hmeas : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (h1 : ∀ x, F x ≤ 1) (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ x, |Hk F k x - starConv F x| ≤ c :=
  Hk_tendsto (adm_of_supp hmeas h0 h1 hsupp) hsupp hc

/-- Step 1, Lemma `ds:lem:transfer`: for fixed `k`, as `j → ∞`,
`sup_z |F_{j,k}(z) - F_k(z/R_j, z)| → 0` and
`sup_d |R_j⁻² (F_{j,k} * F̃_{j,k})(d) - H_k(d/R_j, d)| → 0`. -/
theorem step1_transfer {R : ℕ → ℝ} {S : ℕ → Finset ℂ} {F : G → ℝ} (hR : Tendsto R atTop atTop)
    (hS : ∀ j, (S j : Set ℂ) ⊆ latticeDisc gaussLattice (R j)) (hlim : IsLimit R S F)
    (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    (∀ᶠ j in atTop, ∀ z ∈ gaussLattice, |FJK (R j) (S j) k z - Fk F k (emb (R j) z)| ≤ c) ∧
    (∀ᶠ j in atTop, ∀ d ∈ gaussLattice,
      |(R j ^ 2)⁻¹ * autoConv (FJK (R j) (S j) k) d - Hk F k (emb (R j) d)| ≤ c) := by
  sorry -- PART-II: ds:sec:proof Step 1, Lemma ds:lem:transfer: weak convergence on the boxes
        -- `x - B_k` (portmanteau; the boundary is `m`-null), equicontinuity from ds:eq:boxcount,
        -- Riemann sums of the Lipschitz functions `g_{a,d}`. Missing: `m(B_k) = η_k² / M_k²`
        -- (`[Ô : MÔ] = M²`; `MÔ` is a neighbourhood of `0` by `range_nsmul_mem_nhds`, so its
        -- indicator is continuous), `|B_{j,k}| = R_j² m(B_k) (1 + o(1))`, and the Riemann sums.
        -- The first statement can be had without ds:eq:boxcount by testing `λ_j → F dm` against
        -- Lipschitz functions `φ(w - ·) 1_{a + MÔ}` above and below `1_{x - B_k}` (the family is
        -- equicontinuous in `w` because the masses of `λ_j` are bounded, and `F ≤ 1`).

/-! ## Step 2: the parameters -/

/-- Step 2, `ds:eq:c0`: by Proposition N there is `c₀ > 0` with
`(Leb × ν){Ψ_H > 3c₀} ≥ (4/π) ∫ F - c'`. -/
theorem step2_c0 (hN : PropositionN) {F : G → ℝ} (hmeas : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (h1 : ∀ x, F x ≤ 1) (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) {c' : ℝ} (hc' : 0 < c') :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ENNReal.ofReal (4 / Real.pi * (∫ x, F x ∂mG) - c') ≤ typeMeasure (PsiPos (starConv F) (3 * c₀)) := by
  have hπ := Real.pi_pos
  have hsub : {x : G | 0 < F x} ⊆ Metric.closedBall (0 : ℂ) 1 ×ˢ (Set.univ : Set Ohat) := by
    intro x hx
    refine ⟨?_, trivial⟩
    by_contra h
    have h2 : 1 < ‖x.1‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using h
    have h3 := hsupp x h2
    simp only [Set.mem_ofPred_eq] at hx; linarith
  have hfinite : mG {x | 0 < F x} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [mG, Measure.prod_prod, measure_univ, mul_one]
    exact measure_closedBall_lt_top
  obtain ⟨hN1, hN2⟩ := hN F hmeas (fun x => ⟨h0 x, h1 x⟩) hfinite
  have h3 : ENNReal.ofReal (4 / Real.pi * (∫ x, F x ∂mG))
      ≤ typeMeasure (PsiPos (starConv F) 0) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_right hN2 _).trans hN1
  by_cases hI : 4 / Real.pi * (∫ x, F x ∂mG) - c' ≤ 0
  · exact ⟨1, one_pos, by rw [ENNReal.ofReal_of_nonpos hI]; exact zero_le⟩
  push Not at hI
  have hunion : PsiPos (starConv F) 0
      = ⋃ n : ℕ, PsiPos (starConv F) (3 * (1 / ((n : ℝ) + 1))) := by
    ext x
    simp only [PsiPos, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hd, hp⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < Psi (starConv F) x / 3 by positivity)
      exact ⟨n, hd, by linarith⟩
    · rintro ⟨n, hd, hp⟩
      exact ⟨hd, lt_of_le_of_lt (by positivity) hp⟩
  have hmono : Monotone (fun n : ℕ => PsiPos (starConv F) (3 * (1 / ((n : ℝ) + 1)))) := by
    rintro m n hmn x ⟨hd, hp⟩
    refine ⟨hd, lt_of_le_of_lt ?_ hp⟩
    have h4 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hmn
    linarith
  have hlt : ENNReal.ofReal (4 / Real.pi * (∫ x, F x ∂mG) - c')
      < typeMeasure (PsiPos (starConv F) 0) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) h3
  rw [hunion, hmono.measure_iUnion] at hlt
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn.le⟩

theorem muJK_nonneg (R : ℝ) (k : ℕ) (z : ℂ) : 0 ≤ muJK R k z := by
  unfold muJK
  rw [Finsupp.onFinset_apply]
  split_ifs <;> positivity

theorem muJK_support (R : ℝ) (k : ℕ) : ∀ z ∈ (muJK R k).support, z ∈ gaussLattice := by
  intro z hz
  have hz' : z ∈ boxJK R k := by
    by_contra h
    rw [Finsupp.mem_support_iff] at hz
    exact hz (by unfold muJK; rw [Finsupp.onFinset_apply, if_neg h])
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz'
  exact ⟨k.factorial * t.1, k.factorial * t.2, by push_cast; ring⟩

theorem muJK_sum (R : ℝ) (k : ℕ) (hR : 0 ≤ R) : ((muJK R k).sum fun _ w => w) = 1 := by
  unfold muJK
  rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
  have hne : (boxJK R k).Nonempty := ⟨0, by
    refine Finset.mem_image.mpr ⟨(0, 0), ?_, by simp⟩
    have h0 : (0 : ℤ) ≤ ⌊eta k * R / (2 * k.factorial)⌋ :=
      Int.floor_nonneg.mpr (by unfold eta; positivity)
    simp [Finset.mem_product, Finset.mem_Icc, h0]⟩
  rw [Finset.sum_congr rfl (fun z hz => if_pos hz), Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')

theorem ip_add_left (x y z : ℂ) : ip (x + y) z = ip x z + ip y z := by
  unfold ip; rw [add_mul, Complex.add_re]

theorem abs_ip_le (x z : ℂ) : |ip x z| ≤ ‖x‖ * ‖z‖ := by
  unfold ip
  calc |(x * (starRingEnd ℂ) z).re| ≤ ‖x * (starRingEnd ℂ) z‖ := Complex.abs_re_le_norm _
    _ = ‖x‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]

theorem e_sub_int (m : ℤ) (x : ℝ) : e (-((m : ℝ) + x)) = e (-x) := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * ((-((m : ℝ) + x) : ℝ) : ℂ) * Complex.I)
      = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 2 * (Real.pi : ℂ) * ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem norm_one_sub_e (x : ℝ) : ‖1 - e x‖ ≤ 2 * Real.pi * |x| := by
  unfold e
  have h : (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, norm_sub_rev]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Step 2, verification of `ds:eq:muhat`: if `k ≥ Q` and `π K η_k ≤ ε/2` then
`1 - |μ̂(θ)|² ≤ ε` on `𝔐(Q, K; 4R²)`. -/
theorem step2_muhat {Q K ε R : ℝ} {k : ℕ} (hR : 0 < R) (hK : 0 ≤ K) (hkQ : Q ≤ k)
    (hkK : Real.pi * K * eta k ≤ ε / 2) :
    ∀ θ ∈ majorArcs Q K (4 * R ^ 2), 1 - ‖hat (muJK R k) θ‖ ^ 2 ≤ ε := by
  rintro θ ⟨a, ⟨a1, a2, rfl⟩, q, ⟨q1, q2, rfl⟩, hq0, hqQ, hθ⟩
  have hπ := Real.pi_pos
  have hη : 0 < eta k := by unfold eta; positivity
  have hsqrt : Real.sqrt (4 * R ^ 2) = 2 * R := by
    rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hθ
  set qc : ℂ := (q1 : ℂ) + q2 * Complex.I with hqc
  set ac : ℂ := (a1 : ℂ) + a2 * Complex.I with hac
  -- `N(q)` is a positive integer `≤ k`, so it divides `k!`
  have hNq : N qc = ((q1 ^ 2 + q2 ^ 2 : ℤ) : ℝ) := by rw [hqc, N_gauss]; push_cast; ring
  set nq : ℤ := q1 ^ 2 + q2 ^ 2 with hnq
  have hnq0 : 0 < nq := by rw [hNq] at hq0; exact_mod_cast hq0
  have hnqk : nq.toNat ≤ k := by
    have h1 : (nq : ℝ) ≤ k := by rw [← hNq]; exact hqQ.trans hkQ
    have h2 : nq ≤ (k : ℤ) := by exact_mod_cast h1
    omega
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < nq.toNat) hnqk
  have hc' : (k.factorial : ℂ) = (nq : ℂ) * (c : ℂ) := by
    have h3 : ((nq.toNat : ℤ) : ℂ) = (nq : ℂ) := by rw [Int.toNat_of_nonneg hnq0.le]
    rw [hc]; push_cast; rw [← h3]; push_cast; ring
  have hqne : qc ≠ 0 := by
    intro h; rw [h] at hq0; simp [N] at hq0
  have hqq : qc * (starRingEnd ℂ) qc = (nq : ℂ) := by
    rw [Complex.mul_conj]
    have : Complex.normSq qc = N qc := rfl
    rw [this, hNq]; push_cast; ring
  -- the key pointwise bound
  have key : ∀ z ∈ boxJK R k, ‖1 - e (-ip θ z)‖ ≤ Real.pi * K * eta k := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ht
    set L := ⌊eta k * R / (2 * k.factorial)⌋ with hL
    have hLle : (L : ℝ) ≤ eta k * R / (2 * k.factorial) := Int.floor_le _
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    set z : ℂ := (k.factorial : ℂ) * ((t.1 : ℂ) + (t.2 : ℂ) * Complex.I) with hz'
    have hbd : ∀ s : ℤ, -L ≤ s → s ≤ L → |(k.factorial : ℝ) * s| ≤ eta k * R / 2 := by
      intro s h1 h2
      have h3 : |(s : ℝ)| ≤ L := by
        rw [abs_le]; constructor
        · exact_mod_cast h1
        · exact_mod_cast h2
      rw [abs_mul, abs_of_pos hfac]
      calc (k.factorial : ℝ) * |(s : ℝ)| ≤ k.factorial * (eta k * R / (2 * k.factorial)) :=
            mul_le_mul_of_nonneg_left (h3.trans hLle) hfac.le
        _ = eta k * R / 2 := by field_simp
    have hznorm : ‖z‖ ≤ eta k * R := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have hre : z.re = (k.factorial : ℝ) * t.1 := by simp [hz']
      have him : z.im = (k.factorial : ℝ) * t.2 := by simp [hz']
      rw [hre, him]
      linarith [hbd t.1 ht.1.1 ht.1.2, hbd t.2 ht.2.1 ht.2.2]
    -- the rational part gives an integer
    set m : ℤ := c * ((a1 * q1 + a2 * q2) * t.1 + (a2 * q1 - a1 * q2) * t.2) with hm
    have hint : ip (ac / qc) z = (m : ℝ) := by
      unfold ip
      have h1 : ac / qc * (starRingEnd ℂ) z
          = ac * (starRingEnd ℂ) qc * (c : ℂ) * (starRingEnd ℂ) ((t.1 : ℂ) + (t.2 : ℂ) * Complex.I) := by
        rw [hz', map_mul, Complex.conj_natCast, hc', ← hqq]
        field_simp
      rw [h1, hac, hqc, hm]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hsplit : ip θ z = (m : ℝ) + ip (θ - ac / qc) z := by
      rw [← hint, ← ip_add_left]; congr 1; ring
    rw [hsplit, e_sub_int]
    refine (norm_one_sub_e _).trans ?_
    rw [abs_neg]
    have h5 : |ip (θ - ac / qc) z| ≤ K / (2 * R) * (eta k * R) :=
      (abs_ip_le _ _).trans (mul_le_mul hθ hznorm (norm_nonneg _) (by positivity))
    have h6 : K / (2 * R) * (eta k * R) = K * eta k / 2 := by field_simp
    rw [h6] at h5
    calc 2 * Real.pi * |ip (θ - ac / qc) z| ≤ 2 * Real.pi * (K * eta k / 2) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = Real.pi * K * eta k := by ring
  -- average
  have hne : (boxJK R k).Nonempty := ⟨0, by
    refine Finset.mem_image.mpr ⟨(0, 0), ?_, by simp⟩
    have h0 : (0 : ℤ) ≤ ⌊eta k * R / (2 * k.factorial)⌋ :=
      Int.floor_nonneg.mpr (by positivity)
    simp [Finset.mem_product, Finset.mem_Icc, h0]⟩
  have hcard : (0 : ℝ) < (boxJK R k).card := by exact_mod_cast hne.card_pos
  have hhat : hat (muJK R k) θ = ∑ z ∈ boxJK R k, (((boxJK R k).card : ℝ)⁻¹ : ℂ) * e (-ip θ z) := by
    unfold hat muJK
    rw [Finsupp.onFinset_sum _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [if_pos hz]; push_cast; rfl
  have hone : (1 : ℂ) = ∑ z ∈ boxJK R k, (((boxJK R k).card : ℝ)⁻¹ : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀]; exact_mod_cast hcard.ne'
  have hdiff : ‖1 - hat (muJK R k) θ‖ ≤ Real.pi * K * eta k := by
    rw [hhat]
    nth_rewrite 1 [hone]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ boxJK R k, ‖(((boxJK R k).card : ℝ)⁻¹ : ℂ) - (((boxJK R k).card : ℝ)⁻¹ : ℂ) * e (-ip θ z)‖
        ≤ ∑ z ∈ boxJK R k, ((boxJK R k).card : ℝ)⁻¹ * (Real.pi * K * eta k) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have h7 : (((boxJK R k).card : ℝ)⁻¹ : ℂ) - (((boxJK R k).card : ℝ)⁻¹ : ℂ) * e (-ip θ z)
              = (((boxJK R k).card : ℝ)⁻¹ : ℂ) * (1 - e (-ip θ z)) := by ring
          rw [h7, norm_mul]
          have h8 : ‖(((boxJK R k).card : ℝ)⁻¹ : ℂ)‖ = ((boxJK R k).card : ℝ)⁻¹ := by
            rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [h8]
          exact mul_le_mul_of_nonneg_left (key z hz) (by positivity)
      _ = Real.pi * K * eta k := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
  have h9 : 1 - ‖hat (muJK R k) θ‖ ≤ ‖1 - hat (muJK R k) θ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (hat (muJK R k) θ)
    simpa using this
  nlinarith [sq_nonneg (1 - ‖hat (muJK R k) θ‖)]
/-! ## Step 3: most norms of the right type are distances -/

theorem Phi_finite (n : ℕ) : (Phi gaussLattice n).Finite := by
  refine (latticeDisc_gauss_finite (Real.sqrt n)).subset ?_
  rintro d ⟨hd, hN⟩
  refine ⟨hd, ?_⟩
  rw [N_eq] at hN
  rw [← hN, Real.sqrt_sq (norm_nonneg _)]

theorem mem_normsUpTo {X : ℝ} (hX : 0 ≤ X) {n : ℕ} :
    n ∈ normsUpTo gaussLattice X ↔ n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X := by
  classical
  simp only [normsUpTo, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (Nat.le_floor_iff hX).mp (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by have := (Nat.le_floor_iff hX).mpr h2; omega, h1⟩

theorem r_pos {n : ℕ} (hn : n ∈ normSet gaussLattice) : 0 < r gaussLattice n := by
  obtain ⟨z, hz, -, hN⟩ := hn
  exact (Set.ncard_pos (Phi_finite n)).mpr ⟨z, hz, hN⟩

theorem one_le_of_mem_normSet {n : ℕ} (hn : n ∈ normSet gaussLattice) : 1 ≤ n :=
  (mem_normSet_gauss.mp hn).1

/-- Step 3, the counting for one set `S`: the three bounds for the terms of `ds:eq:Tnsplit`
(Markov's inequality for `e_n`; `ε |S| r(n) ≤ (c₀/2) R² r(n)`; the main term), and the
conclusion that the norms `n ≤ X` of the right type (`n ∈ Vn`, where `Ψ n > 2c₀`), outside the two
exceptional sets, are squared distances of `S`. -/
theorem step3_core {S : Finset ℂ} {R c₀ c' ε : ℝ} (hS : (S : Set ℂ) ⊆ latticeDisc gaussLattice R)
    (hR : 0 < R) (hc₀ : 0 < c₀) (hc' : 0 < c') (hε : 0 < ε) (hε1 : ε ≤ c₀ / 50)
    (hε2 : ε ≤ c₀ * c' / 100) (hcard : (S.card : ℝ) ≤ 25 * R ^ 2)
    (Ψ A err : ℕ → ℝ) (herr0 : ∀ n, 0 ≤ err n)
    (herr : ∑ n ∈ normsUpTo gaussLattice (4 * R ^ 2), err n / r gaussLattice n
      ≤ ε * S.card * normCount gaussLattice (4 * R ^ 2))
    (hT : ∀ n ∈ normsUpTo gaussLattice (4 * R ^ 2),
      A n - ε * S.card * r gaussLattice n - err n ≤ T S n)
    (E Vn : Set ℕ)
    (hA : ∀ n ∈ normsUpTo gaussLattice (4 * R ^ 2), n ∉ E →
      R ^ 2 * r gaussLattice n * (Ψ n - c₀ / 4) ≤ A n)
    (hV : ∀ n ∈ Vn, 2 * c₀ < Ψ n) :
    (({n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ 4 * R ^ 2 ∧ n ∈ Vn}.ncard : ℝ))
      - c' / 4 * normCount gaussLattice (4 * R ^ 2)
      - ({n : ℕ | n ∈ E ∧ (n : ℝ) ≤ 4 * R ^ 2}.ncard : ℝ) ≤ D S := by
  classical
  have hX0 : (0 : ℝ) ≤ 4 * R ^ 2 := by positivity
  set X := 4 * R ^ 2 with hXdef
  set NN := normsUpTo gaussLattice X with hNN
  set Bad := NN.filter (fun n => c₀ * R ^ 2 * r gaussLattice n < err n) with hBad
  have hN0 : (0 : ℝ) ≤ normCount gaussLattice X := Nat.cast_nonneg _
  have hBadcard : (Bad.card : ℝ) ≤ c' / 4 * normCount gaussLattice X := by
    have h1 : (Bad.card : ℝ) * (c₀ * R ^ 2) ≤ ∑ n ∈ NN, err n / r gaussLattice n := by
      calc (Bad.card : ℝ) * (c₀ * R ^ 2) = ∑ n ∈ Bad, c₀ * R ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Bad, err n / r gaussLattice n := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := Finset.mem_filter.mp hn
            have hr : (0 : ℝ) < r gaussLattice n := by
              exact_mod_cast r_pos ((mem_normsUpTo hX0).mp hn'.1).1
            rw [le_div_iff₀ hr]; exact hn'.2.le
        _ ≤ ∑ n ∈ NN, err n / r gaussLattice n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun n _ _ => div_nonneg (herr0 n) (Nat.cast_nonneg _))
    have h2 : (Bad.card : ℝ) * (c₀ * R ^ 2)
        ≤ (c₀ * c' / 100) * (25 * R ^ 2) * normCount gaussLattice X := by
      refine h1.trans (herr.trans ?_)
      have h3 : ε * S.card ≤ (c₀ * c' / 100) * (25 * R ^ 2) :=
        mul_le_mul hε2 hcard (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h3 hN0
    have h3 : 0 < c₀ * R ^ 2 := by positivity
    have e : (c₀ * c' / 100) * (25 * R ^ 2) * (normCount gaussLattice X : ℝ)
        = (c' / 4 * normCount gaussLattice X) * (c₀ * R ^ 2) := by ring
    rw [e] at h2
    exact le_of_mul_le_mul_right h2 h3
  have hsub : {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ n ∈ Vn}
      ⊆ (normDiffs S ∪ (Bad : Set ℕ)) ∪ {n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X} := by
    rintro n ⟨hnN, hnX, hnV⟩
    by_cases hnE : n ∈ E
    · exact Or.inr ⟨hnE, hnX⟩
    have hmem : n ∈ NN := (mem_normsUpTo hX0).mpr ⟨hnN, hnX⟩
    by_cases hbad : c₀ * R ^ 2 * r gaussLattice n < err n
    · exact Or.inl (Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, hbad⟩)))
    refine Or.inl (Or.inl ⟨one_le_of_mem_normSet hnN, ?_⟩)
    have hTn := hT n hmem
    have hAn := hA n hmem hnE
    have hVn := hV n hnV
    have hrr : (0 : ℝ) < r gaussLattice n := by exact_mod_cast r_pos hnN
    have p : 0 < R ^ 2 * r gaussLattice n := by positivity
    have a1 : R ^ 2 * r gaussLattice n * (2 * c₀ - c₀ / 4) < A n :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) p) hAn
    have a2 : ε * S.card * r gaussLattice n ≤ (c₀ / 50) * (25 * R ^ 2) * r gaussLattice n :=
      mul_le_mul_of_nonneg_right (mul_le_mul hε1 hcard (Nat.cast_nonneg _) (by positivity)) hrr.le
    have a3 : err n ≤ c₀ * R ^ 2 * r gaussLattice n := not_lt.mp hbad
    have a4 := mul_pos p hc₀
    have : (0 : ℝ) < T S n := by nlinarith
    exact_mod_cast this
  have hfinD : (normDiffs S).Finite :=
    (finite_norms_le gaussLattice X).subset (normDiffs_subset sub_mem_gaussLattice hS)
  have hfinE : {n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.Finite :=
    (Set.finite_le_nat ⌊X⌋₊).subset (fun n hn => Nat.le_floor hn.2)
  have hle : {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ n ∈ Vn}.ncard
      ≤ (normDiffs S).ncard + Bad.card + {n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.ncard := by
    calc _ ≤ ((normDiffs S ∪ (Bad : Set ℕ)) ∪ {n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}).ncard :=
          Set.ncard_le_ncard hsub ((hfinD.union Bad.finite_toSet).union hfinE)
      _ ≤ (normDiffs S ∪ (Bad : Set ℕ)).ncard + {n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.ncard :=
          Set.ncard_union_le _ _
      _ ≤ (normDiffs S).ncard + (Bad : Set ℕ).ncard + {n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
      _ = _ := by rw [Set.ncard_coe_finset]
  have hD : D S = (normDiffs S).ncard :=
    D_eq_ncard_normDiffs_gauss (hS.trans (fun z hz => hz.1))
  have hle' : ({n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ n ∈ Vn}.ncard : ℝ)
      ≤ (D S : ℝ) + Bad.card + ({n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.ncard : ℝ) := by
    rw [hD]; exact_mod_cast hle
  linarith

theorem normCount_pos {X : ℝ} (hX : 1 ≤ X) : 0 < normCount gaussLattice X := by
  refine (Set.ncard_pos (finite_norms_le _ _)).mpr ⟨1, ?_, by simpa using hX⟩
  exact mem_normSet_gauss.mpr ⟨le_rfl, 1, 0, by norm_num⟩

/-- Steps 2 and 3: for a sequence with limit object `F` and every `c' > 0`,
`D(S_j) ≥ (δ_∞ - c') 𝒩(4R_j²)` for all large `j`, where `πδ_∞ = ∫ F dm`. -/
theorem main_liminf (hE : TheoremE) (hF : PropositionF) (hN : PropositionN) (hT : LemmaT)
    (hB : FibrePropsB) (hC : FibrePropsC) (hred : ReductionLemma)
    {R : ℕ → ℝ} {S : ℕ → Finset ℂ} {F : G → ℝ} (hR : Tendsto R atTop atTop)
    (hS : ∀ j, (S j : Set ℂ) ⊆ latticeDisc gaussLattice (R j)) (hlim : IsLimit R S F)
    {c' : ℝ} (hc' : 0 < c') :
    ∀ᶠ j in atTop, ((∫ x, F x ∂mG) / Real.pi - c') * normCount gaussLattice (4 * R j ^ 2)
      ≤ D (S j) := by
  have hπ := Real.pi_pos
  set H := starConv F with hHdef
  have hsuppH : ∀ y : G, 2 < ‖y.1‖ → H y = 0 := fun y hy => star_eq_zero hlim.supp hy
  obtain ⟨hHcont, hHbdd⟩ := step0_star hlim.meas hlim.nonneg hlim.le_one hlim.supp
  -- Step 2: the constant `c₀`, then `ε`, then `(Q, K)`, then `k`
  obtain ⟨c₀, hc₀, hV⟩ := step2_c0 hN hlim.meas hlim.nonneg hlim.le_one hlim.supp hc'
  set ε := min (c₀ / 50) (c₀ * c' / 100) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨Q, K, X₀, hQ, hK, hEE⟩ := hE ε hε
  have hk1 := step1_Hk_tendsto hlim.meas hlim.nonneg hlim.le_one hlim.supp hc₀
  have hk2 : ∀ᶠ k : ℕ in atTop, Q ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop Q
  have hk3 : ∀ᶠ k : ℕ in atTop, Real.pi * K * eta k ≤ ε / 2 := by
    have h0 : Tendsto (fun k : ℕ => Real.pi * K * eta k) atTop (𝓝 (Real.pi * K * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h0
    exact h0.eventually_le_const (by positivity)
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
    (hk1.and (hk2.and (hk3.and (eventually_ge_atTop 1)))).exists
  set M := k.factorial with hMdef
  have hM : 1 ≤ M := Nat.factorial_pos k
  obtain ⟨hkc, hkcs, hklev⟩ := step1_Hk_props hlim.meas hlim.nonneg hlim.le_one hlim.supp k hk4
  have hkbdd : ∃ C, ∀ x, |Hk F k x| ≤ C := by
    obtain ⟨C, hC⟩ := hkc.bounded_above_of_compact_support hkcs
    exact ⟨C, fun x => by simpa using hC x⟩
  -- Proposition F for `H_k`, and the set `V_k`
  obtain ⟨E, -, hEo, hEF⟩ := hF M (Hk F k) (c₀ / 8) hM hkc hkcs hklev (by positivity)
  obtain ⟨⟨U, hUo, hU⟩, -, hCH'⟩ := hC M hM
  obtain ⟨hdep, hcontOn⟩ := hCH' (Hk F k) hkc hkcs hklev
  obtain ⟨U', hU'o, hU'⟩ := (continuousOn_iff'.mp hcontOn) (Set.Ioi (2 * c₀)) isOpen_Ioi
  set Vk : Set (ℝ × Zhat) := (U ∩ U') ∩ {x | 0 ≤ x.1 ∧ x.1 ≤ 4} with hVkdef
  have hVk : ∀ x, x ∈ Vk ↔ x ∈ OmegaM M ∧ 2 * c₀ < Psi (Hk F k) x ∧ x.1 ≤ 4 := by
    intro x
    have h1 : x ∈ OmegaM M ↔ x ∈ U ∧ 0 ≤ x.1 := by rw [hU]; rfl
    have h2 : x ∈ OmegaM M → (x ∈ U' ↔ 2 * c₀ < Psi (Hk F k) x) := by
      intro hx
      have h3 := Set.ext_iff.mp hU' x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, hx, and_true] at h3
      exact h3.symm
    constructor
    · rintro ⟨⟨hxU, hxU'⟩, hx0, hx4⟩
      have hxO := h1.mpr ⟨hxU, hx0⟩
      exact ⟨hxO, (h2 hxO).mp hxU', hx4⟩
    · rintro ⟨hxO, hps, hx4⟩
      exact ⟨⟨(h1.mp hxO).1, (h2 hxO).mpr hps⟩, (h1.mp hxO).2, hx4⟩
  have hlevel : LevelSet M Vk := by
    intro t ν ν' h
    have hO : (t, ν) ∈ OmegaM M ↔ (t, ν') ∈ OmegaM M := by
      constructor
      · rintro ⟨h0, hp⟩
        exact ⟨h0, fun p hpM => by
          have h7 : ν p ∈ Set.range Np ∧ ν p ≠ 0 := hp p hpM
          rw [h p hpM] at h7; exact h7⟩
      · rintro ⟨h0, hp⟩
        exact ⟨h0, fun p hpM => by
          have h7 : ν' p ∈ Set.range Np ∧ ν' p ≠ 0 := hp p hpM
          rw [← h p hpM] at h7; exact h7⟩
    rw [hVk, hVk, hO, hdep t ν ν' h]
  have hVsub : PsiPos H (3 * c₀) ⊆ Vk := by
    rintro x ⟨hxd, hx3⟩
    have hxO : x ∈ OmegaM M := ⟨hxd.1, fun p _ => hxd.2 p⟩
    have hb := hB (Hk F k) H c₀ hkc hHcont hkbdd hHbdd hk1 x
    rw [abs_le] at hb
    refine (hVk x).mpr ⟨hxO, by linarith [hb.1], ?_⟩
    by_contra h4
    have h5 := Psi_eq_zero hsuppH (not_le.mp h4)
    linarith
  have hfin : typeMeasure Vk < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (t := Set.Icc (0 : ℝ) 4 ×ˢ (Set.univ : Set Zhat)) ?_) ?_
    · rintro x ⟨-, h0, h4⟩; exact ⟨⟨h0, h4⟩, trivial⟩
    · rw [typeMeasure, Measure.prod_prod]; simp
  have hmeasure : 4 / Real.pi * (∫ x, F x ∂mG) - c' ≤ (typeMeasure Vk).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (hV.trans (measure_mono hVsub))
  have ha : (∫ x, F x ∂mG) / Real.pi - c' / 4 - c' / 8 < 1 / 4 * (typeMeasure Vk).toReal := by
    have h1 : 4 / Real.pi * (∫ x, F x ∂mG) = 4 * ((∫ x, F x ∂mG) / Real.pi) := by ring
    rw [h1] at hmeasure
    linarith
  -- Step 3: the index `j`
  have hTj := hR.eventually (hT M Vk (U ∩ U') hM (hUo.inter hU'o) rfl hlevel _ ha)
  have hX : Tendsto (fun j => 4 * R j ^ 2) atTop atTop :=
    ((Filter.tendsto_pow_atTop two_ne_zero).comp hR).const_mul_atTop (by norm_num)
  have hEj := hX.eventually (hEo.eventually_le_const (show (0 : ℝ) < c' / 8 by positivity))
  have htr := (step1_transfer hR hS hlim k hk4 (show (0 : ℝ) < c₀ / 8 by positivity)).2
  filter_upwards [hTj, hEj, htr, hR.eventually_ge_atTop 1, hX.eventually_ge_atTop X₀]
    with j hTj hEj htr hR1 hX0
  have hRpos : 0 < R j := by linarith
  have hX1 : 1 ≤ 4 * R j ^ 2 := by nlinarith
  have hNpos : (0 : ℝ) < normCount gaussLattice (4 * R j ^ 2) := by
    exact_mod_cast normCount_pos hX1
  rw [div_le_iff₀ hNpos] at hEj
  have hcard : ((S j).card : ℝ) ≤ 25 * R j ^ 2 := by
    refine (card_le_of_subset_latticeDisc boxCoords_gauss hRpos.le (hS j)).trans ?_
    nlinarith
  obtain ⟨-, err, herr0, herr, hTn⟩ := hred (R j) (S j) (muJK (R j) k) Q K ε hRpos (hS j)
    (muJK_nonneg _ _) (muJK_support _ _) (muJK_sum _ _ hRpos.le) hQ hK hε
    (step2_muhat hRpos (by linarith) hk2 hk3) (hEE _ hX0)
  have key := step3_core (hS j) hRpos hc₀ hc' hε (min_le_left _ _) (min_le_right _ _) hcard
    (fun n => Psi (Hk F k) (type (R j) n))
    (fun n => ∑ᶠ d ∈ Phi gaussLattice n, autoConv (smooth (S j) (muJK (R j) k)) d)
    err herr0 herr hTn E {n | type (R j) n ∈ Vk} ?_ ?_
  · have key' : (({n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ 4 * R j ^ 2 ∧
        type (R j) n ∈ Vk}.ncard : ℝ))
        - c' / 4 * normCount gaussLattice (4 * R j ^ 2)
        - ({n : ℕ | n ∈ E ∧ (n : ℝ) ≤ 4 * R j ^ 2}.ncard : ℝ) ≤ D (S j) := key
    nlinarith [mul_pos hc' hNpos]
  · intro n hn hnE
    obtain ⟨hnN, hnX⟩ := (mem_normsUpTo (by positivity)).mp hn
    have hPF := hEF (R j) n hRpos hnN hnE hnX
    have hrpos : (0 : ℝ) < r gaussLattice n := by exact_mod_cast r_pos hnN
    have hr : (r gaussLattice n : ℝ) = ((Phi_finite n).toFinset.card : ℝ) := by
      unfold r; rw [Set.ncard_eq_toFinset_card _ (Phi_finite n)]
    have hs1 : ∑ᶠ d ∈ Phi gaussLattice n, Hk F k (emb (R j) d)
        = ∑ d ∈ (Phi_finite n).toFinset, Hk F k (emb (R j) d) :=
      finsum_mem_eq_finite_toFinset_sum _ (Phi_finite n)
    have hs2 : ∑ᶠ d ∈ Phi gaussLattice n, autoConv (smooth (S j) (muJK (R j) k)) d
        = ∑ d ∈ (Phi_finite n).toFinset, autoConv (smooth (S j) (muJK (R j) k)) d :=
      finsum_mem_eq_finite_toFinset_sum _ (Phi_finite n)
    rw [hs1, abs_le] at hPF
    show R j ^ 2 * r gaussLattice n * (Psi (Hk F k) (type (R j) n) - c₀ / 4)
      ≤ ∑ᶠ d ∈ Phi gaussLattice n, autoConv (smooth (S j) (muJK (R j) k)) d
    rw [hs2]
    have h1 : ∀ d ∈ (Phi_finite n).toFinset, R j ^ 2 * (Hk F k (emb (R j) d) - c₀ / 8)
        ≤ autoConv (smooth (S j) (muJK (R j) k)) d := by
      intro d hd
      have hdL : d ∈ gaussLattice := ((Phi_finite n).mem_toFinset.mp hd).1
      have h2 := htr d hdL
      rw [abs_le] at h2
      have h3 : Hk F k (emb (R j) d) - c₀ / 8
          ≤ (R j ^ 2)⁻¹ * autoConv (smooth (S j) (muJK (R j) k)) d := by
        have := h2.1; unfold FJK at this; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (R j))
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h4
    have h4 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hr] at h4
    have h5 : (Psi (Hk F k) (type (R j) n) - c₀ / 8) * r gaussLattice n
        ≤ ∑ d ∈ (Phi_finite n).toFinset, Hk F k (emb (R j) d) :=
      (le_div_iff₀ hrpos).mp (by linarith [hPF.1])
    have h6 : (r gaussLattice n : ℝ) * (Psi (Hk F k) (type (R j) n) - c₀ / 4)
        ≤ ∑ d ∈ (Phi_finite n).toFinset, Hk F k (emb (R j) d) - r gaussLattice n * (c₀ / 8) := by
      linarith
    calc R j ^ 2 * r gaussLattice n * (Psi (Hk F k) (type (R j) n) - c₀ / 4)
        = R j ^ 2 * (r gaussLattice n * (Psi (Hk F k) (type (R j) n) - c₀ / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
      _ ≤ _ := h4
  · intro n hn
    exact ((hVk _).mp hn).2.1

/-! ## The constant -/

theorem card_disc_ge {R : ℝ} (hR : 0 ≤ R) :
    R ^ 2 / 4 ≤ ((latticeDisc gaussLattice R).ncard : ℝ) := by
  set L := ⌊R / 2⌋₊ with hL
  have hL1 : R / 2 < L + 1 := Nat.lt_floor_add_one _
  have hL2 : (L : ℝ) ≤ R / 2 := Nat.floor_le (by positivity)
  let f : ℕ × ℕ → ℂ := fun t => (((t.1 : ℤ) : ℂ)) + (((t.2 : ℤ) : ℂ)) * Complex.I
  have hinj : Function.Injective f := by
    intro s t h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [f, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, sub_self] at h1 h2
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  set P := (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).image f with hP
  have hPsub : (P : Set ℂ) ⊆ latticeDisc gaussLattice R := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at ht
    refine ⟨⟨t.1, t.2, rfl⟩, ?_⟩
    have ha : (t.1 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp ht.1
    have hb : (t.2 : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp ht.2
    have ha0 : (0 : ℝ) ≤ t.1 := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ t.2 := Nat.cast_nonneg _
    have hnorm : ‖f t‖ ^ 2 = (t.1 : ℝ) ^ 2 + (t.2 : ℝ) ^ 2 := by
      rw [← N_eq]
      have := N_gauss (t.1 : ℤ) (t.2 : ℤ)
      simpa [f] using this
    have h2 : ‖f t‖ ^ 2 ≤ R ^ 2 := by rw [hnorm]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) hR).mp h2
  have hcard : P.card = (L + 1) * (L + 1) := by
    rw [hP, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range]
  have h1 : (P.card : ℝ) ≤ ((latticeDisc gaussLattice R).ncard : ℝ) := by
    have h := Set.ncard_le_ncard hPsub (latticeDisc_gauss_finite R)
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have h3 : R ^ 2 / 4 ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) := by nlinarith
  calc R ^ 2 / 4 ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) := h3
    _ = P.card := by rw [hcard]; push_cast; ring
    _ ≤ _ := h1

/-- "The constant": a sequence of counterexamples to the Main Theorem with `|S_j|/R_j² → a`
cannot satisfy `D(S_j) ≥ (a/π - c') 𝒩(4R_j²)` eventually for every `c' > 0`. -/
theorem constant_step (hL : Classical.LandauTheorem) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    {R : ℕ → ℝ} {S : ℕ → Finset ℂ} (hR : Tendsto R atTop atTop)
    (hdense : ∀ j, δ * (latticeDisc gaussLattice (R j)).ncard ≤ (S j).card)
    (hsmall : ∀ j, (D (S j) : ℝ)
      < (1 - τ) * cSq * (S j).card / Real.sqrt (Real.log (S j).card))
    {a : ℝ} (ha : Tendsto (fun j => (R j ^ 2)⁻¹ * ((S j).card : ℝ)) atTop (𝓝 a))
    (hD : ∀ c' : ℝ, 0 < c' → ∀ᶠ j in atTop,
      (a / Real.pi - c') * normCount gaussLattice (4 * R j ^ 2) ≤ D (S j)) : False := by
  have hπ := Real.pi_pos
  have hc : 0 < cSq := cTri_pos.trans cTri_lt_cSq
  have ha0 : 0 < a := by
    have h1 : ∀ᶠ j in atTop, δ / 4 ≤ (R j ^ 2)⁻¹ * ((S j).card : ℝ) := by
      filter_upwards [hR.eventually_gt_atTop 0] with j hj
      have h4 : δ * (R j ^ 2 / 4) ≤ (S j).card :=
        (mul_le_mul_of_nonneg_left (card_disc_ge hj.le) hδ.le).trans (hdense j)
      calc δ / 4 = (R j ^ 2)⁻¹ * (δ * (R j ^ 2 / 4)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    exact lt_of_lt_of_le (by positivity) (ge_of_tendsto ha h1)
  set c' := τ * a / (2 * Real.pi) with hc'def
  have hc' : 0 < c' := by positivity
  have hx : Tendsto (fun j => 4 * R j ^ 2) atTop atTop :=
    ((Filter.tendsto_pow_atTop two_ne_zero).comp hR).const_mul_atTop (by norm_num)
  have hu := hL.comp hx
  have hlogR : Tendsto (fun j => Real.log (R j ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((Filter.tendsto_pow_atTop two_ne_zero).comp hR)
  have hlogv : Tendsto (fun j => Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ))) atTop
      (𝓝 (Real.log a)) := (Real.continuousAt_log ha0.ne').tendsto.comp ha
  have hden : Tendsto (fun j => Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)) + Real.log (R j ^ 2))
      atTop atTop := hlogv.add_atTop hlogR
  have hnum : Tendsto (fun j => Real.log 4 - Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ))) atTop
      (𝓝 (Real.log 4 - Real.log a)) := tendsto_const_nhds.sub hlogv
  have hq : Tendsto (fun j => 1 + (Real.log 4 - Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)))
      / (Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)) + Real.log (R j ^ 2))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (hnum.div_atTop hden)
  have hz : Tendsto (fun j => Real.sqrt (1 + (Real.log 4 - Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)))
      / (Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)) + Real.log (R j ^ 2)))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto (1 + 0)).comp hq
    rw [add_zero, Real.sqrt_one] at h
    exact h
  have hRHS : Tendsto (fun j => (1 - τ) * cSq * ((R j ^ 2)⁻¹ * ((S j).card : ℝ) *
      Real.sqrt (1 + (Real.log 4 - Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)))
      / (Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)) + Real.log (R j ^ 2))))) atTop
      (𝓝 ((1 - τ) * cSq * (a * 1))) := (ha.mul hz).const_mul _
  have hLHS : Tendsto (fun j => (a / Real.pi - c') * ((normCount gaussLattice (4 * R j ^ 2) : ℝ)
      * Real.sqrt (Real.log (4 * R j ^ 2)) / (4 * R j ^ 2) * 4)) atTop
      (𝓝 ((a / Real.pi - c') * (Real.pi / 4 * cSq * 4))) := (hu.mul_const 4).const_mul _
  have hev : ∀ᶠ j in atTop, (a / Real.pi - c') * ((normCount gaussLattice (4 * R j ^ 2) : ℝ)
      * Real.sqrt (Real.log (4 * R j ^ 2)) / (4 * R j ^ 2) * 4)
      ≤ (1 - τ) * cSq * ((R j ^ 2)⁻¹ * ((S j).card : ℝ) *
      Real.sqrt (1 + (Real.log 4 - Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)))
      / (Real.log ((R j ^ 2)⁻¹ * ((S j).card : ℝ)) + Real.log (R j ^ 2)))) := by
    filter_upwards [hD c' hc', hR.eventually_gt_atTop 0, hden.eventually_gt_atTop 0,
      hx.eventually_gt_atTop 1, ha.eventually (eventually_gt_nhds ha0)] with j hDj hRj hdenj hxj hvj
    have hR2 : 0 < R j ^ 2 := by positivity
    have hsm := (hsmall j).le
    generalize ((S j).card : ℝ) = s at *
    generalize (normCount gaussLattice (4 * R j ^ 2) : ℝ) = NN at *
    generalize (D (S j) : ℝ) = DD at *
    have hlogs : Real.log s = Real.log ((R j ^ 2)⁻¹ * s) + Real.log (R j ^ 2) := by
      rw [← Real.log_mul hvj.ne' hR2.ne']
      congr 1; field_simp
    have hlogx : Real.log (4 * R j ^ 2) = Real.log 4 + Real.log (R j ^ 2) :=
      Real.log_mul (by norm_num) hR2.ne'
    have hlogs_pos : 0 < Real.log s := by rw [hlogs]; exact hdenj
    have hlogx_pos : 0 < Real.log (4 * R j ^ 2) := Real.log_pos hxj
    have hratio : 1 + (Real.log 4 - Real.log ((R j ^ 2)⁻¹ * s))
        / (Real.log ((R j ^ 2)⁻¹ * s) + Real.log (R j ^ 2))
        = Real.log (4 * R j ^ 2) / Real.log s := by
      rw [hlogx]
      have h0 : Real.log ((R j ^ 2)⁻¹ * s) + Real.log (R j ^ 2) = Real.log s := hlogs.symm
      rw [h0, eq_div_iff hlogs_pos.ne', add_mul, div_mul_cancel₀ _ hlogs_pos.ne']
      linarith
    have h1 : (a / Real.pi - c') * NN ≤ (1 - τ) * cSq * s / Real.sqrt (Real.log s) :=
      hDj.trans hsm
    have hp : 0 ≤ Real.sqrt (Real.log (4 * R j ^ 2)) / R j ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 hp
    have hsq : 0 < Real.sqrt (Real.log s) := Real.sqrt_pos.mpr hlogs_pos
    rw [hratio, Real.sqrt_div hlogx_pos.le]
    calc (a / Real.pi - c') * (NN * Real.sqrt (Real.log (4 * R j ^ 2)) / (4 * R j ^ 2) * 4)
        = (a / Real.pi - c') * NN * (Real.sqrt (Real.log (4 * R j ^ 2)) / R j ^ 2) := by
          field_simp
      _ ≤ _ := h2
      _ = _ := by field_simp
  have hfinal := le_of_tendsto_of_tendsto hLHS hRHS hev
  have e : (a / Real.pi - c') * (Real.pi / 4 * cSq * 4) = a * cSq * (1 - τ / 2) := by
    rw [hc'def]; field_simp
  rw [e] at hfinal
  nlinarith [mul_pos (mul_pos ha0 hc) hτ]

/-! ## The Main Theorem -/

/-- **The Main Theorem `ds:thm:main` for `𝒪 = ℤ[i]`**, from Theorem E, Proposition F,
Proposition N, Lemma T, Lemma `ds:lem:fibreprops`(b), (c), the reduction lemma `ds:lem:red` and
Landau's theorem. -/
theorem mainTheoremGauss_of_sections (hE : TheoremE) (hF : PropositionF) (hN : PropositionN)
    (hT : LemmaT) (hB : FibrePropsB) (hC : FibrePropsC) (hred : ReductionLemma)
    (hL : Classical.LandauTheorem) : MainTheoremGauss := by
  by_contra hne
  unfold MainTheoremGauss MainTheoremFor at hne
  push Not at hne
  obtain ⟨δ, τ, hδ, hτ, h⟩ := hne
  choose R hR S hS hdense hsmall using fun j : ℕ => h j
  have hRtop : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, F, hlim⟩ := step0_limit R S hRtop hS
  have hRφ : Tendsto (R ∘ φ) atTop atTop := hRtop.comp hφ.tendsto_atTop
  have ha : Tendsto (fun j => ((R ∘ φ) j ^ 2)⁻¹ * (((S ∘ φ) j).card : ℝ)) atTop
      (𝓝 (∫ x, F x ∂mG)) := by
    have h1 := hlim.tendsto (fun _ => 1) continuous_const
    simpa [lam] using h1
  exact constant_step hL hδ hτ hRφ (fun j => hdense (φ j)) (fun j => hsmall (φ j)) ha
    (fun c' hc' => main_liminf hE hF hN hT hB hC hred hRφ (fun j => hS (φ j)) hlim hc')

end

end ArithmeticRigidity.PartII.MainProof
