import ArithmeticRigidity.PartII.FibreSums
import ArithmeticRigidity.PartII.Fibres
import ArithmeticRigidity.PartII.Classical
import ArithmeticRigidity.Constants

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
  `F = 0` outside `B̄ × Ô`. `step0_limit` (**sorry**): a subsequence has a limit.
  `step0_star` (**sorry**): `H = F ⋆ F̃` is continuous and bounded. Proved: `H` vanishes for
  `|w| > 2` (`star_eq_zero`), hence `Ψ_H(t, ·) = 0` for `t > 4` (`Psi_eq_zero`).
* **Step 1** (smoothing at level `k`). `eta k = 2^{-k}`, `M_k = k!`, `Bk`, `Fk`, `Hk`, and on the
  side of the integers `boxJK`, `muJK`, `FJK`. `step1_Hk_props`, `step1_Hk_tendsto` (`ds:eq:Hk`),
  `step1_transfer` (Lemma `ds:lem:transfer`): **sorry**.
* **Step 2** (the parameters). `step2_c0` (proved): the constant `c₀` from Proposition N.
  `step2_muhat` (**sorry**, elementary): the verification of `ds:eq:muhat`. `main_liminf`
  (proved) makes the choices in the paper's order `F → c₀ → ε → (Q, K) → k → j`.
* **Step 3** (most norms of the right type are distances). `step3_core` (proved): the counting,
  for one `j`. `main_liminf` (proved from the lemmas above): `D(S_j) ≥ (δ_∞ - c') 𝒩(4R_j²)` for
  all large `j`, for every `c' > 0`.
* **The constant**: `constant_step` (proved), and the final theorem (proved from the above).

The six `sorry`s of this file are `step0_limit`, `step0_star`, `step1_Hk_props`,
`step1_Hk_tendsto`, `step1_transfer`, `step2_muhat`; each is a self-contained lemma.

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
-/

open MeasureTheory Filter Topology
open scoped ENNReal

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

/-- Step 0: a sequence of subsets of the discs of radii `R_j → ∞` has a subsequence with a limit
object. -/
theorem step0_limit (R : ℕ → ℝ) (S : ℕ → Finset ℂ) (hR : Tendsto R atTop atTop)
    (hS : ∀ j, (S j : Set ℂ) ⊆ latticeDisc gaussLattice (R j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : G → ℝ, IsLimit (R ∘ φ) (S ∘ φ) F := by
  sorry -- PART-II: ds:sec:proof Step 0, weak-* sequential compactness of the measures `λ_j` on
        -- the compact metrizable space `B̄ × Ô` (Riesz–Markov, Banach–Alaoglu); `λ ≤ m` from
        -- the box count ds:eq:boxcount and outer regularity; Radon–Nikodym

/-- Step 0: `H = F ⋆ F̃` is continuous and bounded. -/
theorem step0_star {F : G → ℝ} (hmeas : Measurable F) (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1)
    (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) :
    Continuous (starConv F) ∧ ∃ C, ∀ x, |starConv F x| ≤ C := by
  sorry -- PART-II: ds:sec:proof Step 0, `F ⋆ F̃` is uniformly continuous on `G` for `F ∈ L²(G)`
        -- (continuity of translation in `L²(G)`), and `|F ⋆ F̃| ≤ ‖F‖₂²`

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

/-- `η_k = 2^{-k}`. -/
def eta (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

/-- `B_k = [-η_k/2, η_k/2]² × M_k Ô`, `M_k = k!`. -/
def Bk (k : ℕ) : Set G :=
  {x | |x.1.re| ≤ eta k / 2 ∧ |x.1.im| ≤ eta k / 2 ∧ ∃ y : Ohat, x.2 = k.factorial • y}

/-- `F_k(x) = m(B_k)⁻¹ ∫_{B_k} F(x - u) dm(u)`. -/
def Fk (F : G → ℝ) (k : ℕ) (x : G) : ℝ := (mG (Bk k)).toReal⁻¹ * ∫ u in Bk k, F (x - u) ∂mG

/-- `H_k = F_k ⋆ F̃_k`. -/
def Hk (F : G → ℝ) (k : ℕ) : G → ℝ := starConv (Fk F k)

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
    Continuous (Hk F k) ∧ HasCompactSupport (Hk F k) ∧ LevelFn k.factorial (Hk F k) := by
  sorry -- PART-II: ds:sec:proof Step 1, `F_k` has level `M_k`, vanishes for `|w| > 2` and is
        -- Lipschitz in `w` (translation invariance of the Haar measure `m`, `m(B_k) > 0`), hence
        -- `H_k = F_k ⋆ F̃_k` is continuous of level `M_k` with compact support

/-- Step 1, `ds:eq:Hk`: `‖H_k - H‖_∞ → 0`. -/
theorem step1_Hk_tendsto {F : G → ℝ} (hmeas : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (h1 : ∀ x, F x ≤ 1) (hsupp : ∀ x : G, 1 < ‖x.1‖ → F x = 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ x, |Hk F k x - starConv F x| ≤ c := by
  sorry -- PART-II: ds:sec:proof Step 1, `F_k → F` in `L²(m)` (the sets `B_k` form a neighbourhood
        -- base at `0`: approximate identity on the group `G`) and ds:eq:starcont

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
        -- Riemann sums of the Lipschitz functions `g_{a,d}`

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

/-- Step 2, verification of `ds:eq:muhat`: if `k ≥ Q` and `π K η_k ≤ ε/2` then
`1 - |μ̂(θ)|² ≤ ε` on `𝔐(Q, K; 4R²)`. -/
theorem step2_muhat {Q K ε R : ℝ} {k : ℕ} (hR : 0 < R) (hK : 0 ≤ K) (hkQ : Q ≤ k)
    (hkK : Real.pi * K * eta k ≤ ε / 2) :
    ∀ θ ∈ majorArcs Q K (4 * R ^ 2), 1 - ‖hat (muJK R k) θ‖ ^ 2 ≤ ε := by
  sorry -- PART-II: ds:sec:proof Step 2, verification of ds:eq:muhat (elementary: for `Mt` in the
        -- support, `⟨a/q, Mt⟩ ∈ ℤ` because `N(q) ∣ k!`, and `|⟨β, Mt⟩| ≤ K η_k / (2√2)`; then
        -- `|1 - μ̂(θ)| ≤ π K η_k ≤ ε/2`)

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
