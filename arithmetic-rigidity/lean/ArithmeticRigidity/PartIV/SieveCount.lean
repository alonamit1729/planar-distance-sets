/-
# Part IV, Lemma `nc:lem:count`: counting norms by reduced representatives

Main results, for every `K : CField` and fractional ideal `𝔞`:

* `count_le_sum` (first inequality of Lemma `nc:lem:count`, for `ℰ = 𝒩_𝔞`): for all radii `R`
  and every `c₁ > 0`,
  `#{ν ∈ 𝒩_𝔞 : t_R(ν) ∈ 𝔗_{c₁}} ≤ ∑_{0 ≠ y ∈ 𝔞 ∩ 𝔅(R')} 1 / r_*(N(y))`,
  `R'_σ = √(c₁ e^{2C_Λ} R_σ R_{σ∘τ})`; from `ReducedRep` and `FibreFinite`.
* `countingBound_of : ReducedRep K C_Λ → FibreFinite K 𝔞 → FibreMajorant K 𝔞 C_G →
    SplitMertens K → PrimeZetaTwo K → LemmaR K 𝔞 → CountingBound K 𝔞`
  (`nc:eq:C4`). Of Lemma R only `nc:eq:R1` with `𝔢 = (1)` and `ε₁ = 1/2` is used.

The proof is the paper's: each orbit of `U¹` in `Φ_ν` has a reduced element in `𝔅(R')`;
`1/r_* ≤ C_G 2^{-𝗉^z(y)} = C_G E ρ_𝐐(y)` for a random set `𝐐` of split primes of norm `≤ z`;
`nc:eq:R1` for every realisation; `E V_𝐐 ≤ C₀/√(log z)`; `z = x^{γ₁}`.

## ISSUES

1. `SettingStatements.CountingBound` is stated for every `c₁ > 0`; the paper has
   `c₁ = 9 e^{2C_Λ}`. The proof works verbatim for every `c₁ > 0` (no rescaling of `R` is
   needed): `x(R') = (c₁ e^{2C_Λ})^g x(R)`.
2. (Paper, lines 1626 to 1632.) The proof takes `x ≥ x₁ := max(Y₀, 2^{1/γ₁})`. Three more
   conditions are needed and are added to `x₁` here:
   (a) `z = x^{γ₁} ≥ 3`, not only `≥ 2`, if `nc:eq:Ppr` is quoted for `y ≥ 3` as stated there;
   (b) `N𝔢 = 1 ≤ log x(R')` in Lemma `nc:lem:R` (true as soon as `x(R') ≥ e`);
   (c) `x(R') ≥ Y₀` and `z ≤ x(R')^{2γ₁}`: immediate for the paper's `c₁` since then
   `C₅ ≥ 1`, but they need `x ≥ Y₀/C₅` and `x ≥ C₅^{-2}` for a general `c₁` (ISSUE 1).
   None of this affects the statement.
3. The second inequality of the lemma for a general set `ℰ ⊆ 𝒩_𝔞` (used in Lemma `nc:lem:X`) is
   not stated separately; `count_le_sum` and `avg_sieveInd` give it.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveClassical

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

theorem covolA_nonneg : 0 ≤ covolA K 𝔞 := by
  unfold covolA
  exact mul_nonneg (by positivity) (by exact_mod_cast FractionalIdeal.absNorm_nonneg 𝔞)

/-- `𝔞 ∩ 𝔅(R)` as a finite set. -/
def boxPts (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (R : (K.K →+* ℂ) → ℝ) : Finset K.K := (finite_modelSetK K 𝔞 R).toFinset

theorem mem_boxPts {R : (K.K →+* ℂ) → ℝ} {y : K.K} :
    y ∈ boxPts K 𝔞 R ↔ y ∈ 𝔞 ∧ ∀ w : InfinitePlace K.K, w y ≤ R w.embedding := by
  unfold boxPts
  rw [Set.Finite.mem_toFinset, modelSetK, Set.mem_ofPred_eq, mem_box_iff]

/-- A point all of whose conjugates are bounded by radii lies in the box. -/
theorem mem_boxPts_of_norm_le {R : (K.K →+* ℂ) → ℝ} {y : K.K} (hy : y ∈ 𝔞)
    (h : ∀ σ : K.K →+* ℂ, ‖σ y‖ ≤ R σ) : y ∈ boxPts K 𝔞 R :=
  mem_boxPts.2 ⟨hy, fun w => by rw [← norm_embedding_eq]; exact h _⟩

/-- **Reduced representatives lie in `𝔅(R')`.** If `t_R(N d) ∈ 𝔗_{c₁}` and `ud` is reduced, then
`ud ∈ 𝔅(R')` with `R'_σ = √(c₁ e^{2C_Λ} R_σ R_{σ∘τ})`. -/
theorem reduced_mem_boxPts {CΛ c₁ : ℝ} {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {d : K.K}
    (hd : d ∈ 𝔞) (htype : ∀ ρ : InfinitePlace K.F, normAtPlace ρ (typeAt K R (relNorm K d)) ≤ c₁)
    {u : (𝓞 K.K)ˣ}
    (hu : ∀ σ : K.K →+* ℂ, ‖σ (((u : 𝓞 K.K) : K.K) * d)‖ ^ 2
      ≤ Real.exp (2 * CΛ) * (‖σ d‖ * ‖σ (tau K d)‖)) :
    ((u : 𝓞 K.K) : K.K) * d ∈ boxPts K 𝔞 (geoRadii K (c₁ * Real.exp (2 * CΛ)) R) := by
  refine mem_boxPts_of_norm_le ?_ fun σ => ?_
  · have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem (u : 𝓞 K.K) hd
    rwa [Algebra.smul_def] at this
  · unfold geoRadii
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    refine (hu σ).trans ?_
    have h1 := htype (mk (σ.comp (incl K)))
    rw [normAtPlace_typeAt hR, div_le_iff₀ (Xrad_pos hR _), Xrad_mk hR, place_relNorm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * CΛ)).le
    linarith

variable (K 𝔞)

/-- The orbits of `U¹` in `Φ_ν`. -/
def orbits (ν : K.F) : Set (Set K.K) := {o | ∃ d ∈ fibre K 𝔞 ν, o = orbitU1 K d}

variable {K 𝔞}

/-- If every orbit of `Φ_ν` meets the finite set `D`, then `r_*(ν) ≤ #{y ∈ D : N(y) = ν}`. -/
theorem rStar_le_card (hfin : FibreFinite K 𝔞) (ν : K.F) (D : Finset K.K)
    (h : ∀ d ∈ fibre K 𝔞 ν, ∃ u ∈ U1 K, ((u : 𝓞 K.K) : K.K) * d ∈ D) :
    rStar K 𝔞 ν ≤ (D.filter fun y => relNorm K y = ν).card := by
  have hO : (orbits K 𝔞 ν).Finite := hfin ν
  have hch : ∀ o ∈ orbits K 𝔞 ν, ∃ y ∈ D.filter (fun y => relNorm K y = ν), orbitU1 K y = o := by
    rintro o ⟨d, hd, rfl⟩
    obtain ⟨u, hu, huD⟩ := h d hd
    exact ⟨_, Finset.mem_filter.2 ⟨huD, (smul_mem_fibre hu hd).2⟩, orbitU1_smul hu d⟩
  choose! f hf using hch
  have : rStar K 𝔞 ν = hO.toFinset.card := Set.ncard_eq_toFinset_card _ hO
  rw [this]
  refine Finset.card_le_card_of_injOn f (fun o ho => (hf o (hO.mem_toFinset.1 ho)).1) ?_
  intro o ho o' ho' hoo'
  have ho1 := hO.mem_toFinset.1 (Finset.mem_coe.1 ho)
  have ho2 := hO.mem_toFinset.1 (Finset.mem_coe.1 ho')
  rw [← (hf o ho1).2, ← (hf o' ho2).2, hoo']

theorem one_le_rStar (hfin : FibreFinite K 𝔞) {ν : K.F} (hν : ν ∈ normSetA K 𝔞) :
    1 ≤ rStar K 𝔞 ν := by
  obtain ⟨y, hy, _, hN⟩ := hν
  have hO : (orbits K 𝔞 ν).Finite := hfin ν
  have hne : (orbits K 𝔞 ν).Nonempty := ⟨orbitU1 K y, y, ⟨hy, hN⟩, rfl⟩
  exact (Set.ncard_pos hO).2 hne

/-- **Lemma `nc:lem:count`, first inequality** (for `ℰ = 𝒩_𝔞`):
`#{ν ∈ 𝒩_𝔞 : t_R(ν) ∈ 𝔗_{c₁}} ≤ ∑_{0 ≠ y ∈ 𝔞 ∩ 𝔅(R')} 1/r_*(N(y))`. -/
theorem count_le_sum {CΛ : ℝ} (hRed : ReducedRep K CΛ) (hfin : FibreFinite K 𝔞) {c₁ : ℝ}
    {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    (normCount K 𝔞 R (typeBox K c₁) : ℝ)
      ≤ ∑ y ∈ (boxPts K 𝔞 (geoRadii K (c₁ * Real.exp (2 * CΛ)) R)).filter (fun y => y ≠ 0),
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) := by
  set D := (boxPts K 𝔞 (geoRadii K (c₁ * Real.exp (2 * CΛ)) R)).filter (fun y => y ≠ 0) with hD
  set 𝒩 := normsOfType K 𝔞 R (typeBox K c₁) with h𝒩
  -- every orbit of such a fibre meets `D`
  have hmeet : ∀ ν ∈ 𝒩, ∀ d ∈ fibre K 𝔞 ν, ∃ u ∈ U1 K, ((u : 𝓞 K.K) : K.K) * d ∈ D := by
    rintro ν ⟨⟨y, _, hy0, hyν⟩, htype⟩ d ⟨hd𝔞, hdν⟩
    have hν0 : ν ≠ 0 := by rw [← hyν]; exact fun h => hy0 ((relNorm_eq_zero K).1 h)
    have hd0 : d ≠ 0 := fun h => hν0 (by rw [← hdν, h, relNorm_zero])
    obtain ⟨u, hu, hσ⟩ := hRed d hd0
    refine ⟨u, hu, Finset.mem_filter.2 ⟨reduced_mem_boxPts hR hd𝔞 ?_ fun σ => (hσ σ).2, ?_⟩⟩
    · rw [hdν]; exact htype.1
    · exact mul_ne_zero (by exact_mod_cast u.ne_zero) hd0
  have hsub : 𝒩 ⊆ ↑(D.image (relNorm K)) := by
    intro ν hν
    obtain ⟨y, hy, _, hyν⟩ := hν.1
    obtain ⟨u, hu, huD⟩ := hmeet ν hν y ⟨hy, hyν⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, huD, (smul_mem_fibre hu ⟨hy, hyν⟩).2⟩)
  have h𝒩fin : 𝒩.Finite := (Finset.finite_toSet _).subset hsub
  have hcard : (normCount K 𝔞 R (typeBox K c₁) : ℝ) = (h𝒩fin.toFinset.card : ℝ) := by
    unfold normCount
    rw [← h𝒩, Set.ncard_eq_toFinset_card _ h𝒩fin]
  rw [hcard]
  have hsub' : h𝒩fin.toFinset ⊆ D.image (relNorm K) := fun ν hν =>
    Finset.mem_coe.1 (hsub (h𝒩fin.mem_toFinset.1 hν))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := D) (t := D.image (relNorm K))
    (g := relNorm K) (fun y hy => Finset.mem_image_of_mem _ hy)
    (fun y => 1 / (rStar K 𝔞 (relNorm K y) : ℝ))
  rw [← hfib]
  calc (h𝒩fin.toFinset.card : ℝ) = ∑ _ν ∈ h𝒩fin.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ ν ∈ h𝒩fin.toFinset, ∑ y ∈ D with relNorm K y = ν,
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) := by
        refine Finset.sum_le_sum fun ν hν => ?_
        have hν' := h𝒩fin.mem_toFinset.1 hν
        have h1 : ∑ y ∈ D with relNorm K y = ν, 1 / (rStar K 𝔞 (relNorm K y) : ℝ)
            = ((D.filter fun y => relNorm K y = ν).card : ℝ) / (rStar K 𝔞 ν : ℝ) := by
          rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2],
            Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [h1]
        have h2 : (0 : ℝ) < rStar K 𝔞 ν := by exact_mod_cast one_le_rStar hfin hν'.1
        rw [le_div_iff₀ h2, one_mul]
        exact_mod_cast rStar_le_card hfin ν D (hmeet ν hν')
    _ ≤ ∑ ν ∈ D.image (relNorm K), ∑ y ∈ D with relNorm K y = ν,
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub' fun ν _ _ =>
          Finset.sum_nonneg fun y _ => by positivity

/-- The sum of `nc:eq:R1` with `𝔢 = (1)` is the sum over `𝔞 ∩ 𝔅(Y)`. -/
theorem finsum_top_eq (𝒬 : Finset (PrimeF K)) (Y : (K.K →+* ℂ) → ℝ) :
    ∑ᶠ y ∈ {y : K.K | y ∈ ((⊤ : Ideal (𝓞 K.K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y},
      sieveInd K 𝔞 𝒬 y = ∑ y ∈ boxPts K 𝔞 Y, sieveInd K 𝔞 𝒬 y := by
  have : {y : K.K | y ∈ ((⊤ : Ideal (𝓞 K.K)) :
        FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ∧ mixedEmbedding K.K y ∈ box K Y}
      = ↑(boxPts K 𝔞 Y) := by
    ext y
    rw [FractionalIdeal.coeIdeal_top, one_mul, Finset.mem_coe, mem_boxPts, Set.mem_ofPred_eq,
      mem_box_iff]
  rw [this, finsum_mem_coe_finset]

/-- **`nc:eq:C4`** (Lemma `nc:lem:count`, second statement), for every `c₁ > 0`. -/
theorem countingBound_of {CΛ CG : ℝ} (hCG : 0 ≤ CG) (hRed : ReducedRep K CΛ)
    (hfin : FibreFinite K 𝔞) (hMaj : FibreMajorant K 𝔞 CG) (hM : SplitMertens K)
    (hZ : PrimeZetaTwo K) (hLR : LemmaR K 𝔞) : CountingBound K 𝔞 := by
  intro c₁ hc₁
  obtain ⟨cg, _, hLR⟩ := hLR
  obtain ⟨Q₁, 𝒦₁, γ₁, Y₀, _, _, hγ0, _, _, H⟩ := hLR (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, hAvg⟩ := avgFactor_le K hM hZ
  set c : ℝ := c₁ * Real.exp (2 * CΛ) with hc
  have hc0 : 0 < c := mul_pos hc₁ (Real.exp_pos _)
  set C5 : ℝ := Real.sqrt (c ^ Fintype.card (K.K →+* ℂ)) with hC5
  have hC5pos : 0 < C5 := Real.sqrt_pos.2 (pow_pos hc0 _)
  set V₁ : ℝ := Real.pi ^ nrComplexPlaces K.K * (2 : ℝ) ^ nrRealPlaces K.K with hV₁
  have hV₁0 : 0 ≤ V₁ := by positivity
  have hcov : 0 ≤ covolA K 𝔞 := covolA_nonneg
  refine ⟨CG * (3 / 2 * (V₁ * C5 / covolA K 𝔞)) * (C₀ / Real.sqrt γ₁),
    max (max (Y₀ / C5) (Real.exp 1 / C5)) (max (Real.exp (Real.log 3 / γ₁)) (max (1 / C5 ^ 2) 1)),
    fun R hR hx => ?_⟩
  set x := xR K R with hxdef
  have hx1 : Y₀ / C5 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : Real.exp 1 / C5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : Real.exp (Real.log 3 / γ₁) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : 1 / C5 ^ 2 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hx5 : 1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  -- the radii `R'`
  set R' := geoRadii K c R with hR'def
  have hR' : IsRadii K.K R' := isRadii_geoRadii hc0 hR
  have hxR' : xR K R' = C5 * x := xR_geoRadii hc0 hR
  -- `z = x^{γ₁}`
  set z : ℝ := x ^ γ₁ with hz
  have hlogx : Real.log 3 / γ₁ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx3
    rwa [Real.log_exp] at this
  have hlogz : Real.log z = γ₁ * Real.log x := Real.log_rpow hx0 γ₁
  have hz3 : 3 ≤ z := by
    have h1 : Real.log 3 ≤ γ₁ * Real.log x := by
      rw [div_le_iff₀ hγ0] at hlogx; linarith
    have h2 : z = Real.exp (γ₁ * Real.log x) := by
      rw [hz, Real.rpow_def_of_pos hx0, mul_comm]
    rw [h2]
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (γ₁ * Real.log x) := Real.exp_le_exp.2 h1
  have hlogx0 : 0 < Real.log x := by
    have : 0 < Real.log 3 / γ₁ := div_pos (Real.log_pos (by norm_num)) hγ0
    linarith
  have hzle : z ≤ xR K R' ^ (2 * γ₁) := by
    rw [hxR', Real.rpow_mul (mul_pos hC5pos hx0).le, Real.rpow_two, hz]
    refine Real.rpow_le_rpow hx0.le ?_ hγ0.le
    have h1 : 1 ≤ C5 ^ 2 * x := by
      rw [div_le_iff₀ (by positivity)] at hx4; linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hx0.le]
  have hY0 : Y₀ ≤ xR K R' := by
    rw [hxR']; rw [div_le_iff₀ hC5pos] at hx1; linarith
  have hlogR' : (1 : ℝ) ≤ Real.log (xR K R') := by
    rw [hxR']
    have : Real.exp 1 ≤ C5 * x := by rw [div_le_iff₀ hC5pos] at hx2; linarith
    have := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at this
  set 𝒮 := splitUpTo K z with h𝒮
  have h𝒮split : ∀ 𝔭 ∈ 𝒮, IsSplitPrime K 𝔭 := fun 𝔭 h => (mem_splitUpTo.1 h).1
  set D := boxPts K 𝔞 R' with hD
  set B : ℝ := volBox K R' / covolA K 𝔞 with hB
  have hB0 : 0 ≤ B := div_nonneg (by unfold volBox; rw [hxR']; positivity) hcov
  -- `nc:eq:R1` for each realisation
  have hR1 : ∀ 𝒬 ∈ 𝒮.powerset, ∑ y ∈ D, sieveInd K 𝔞 𝒬 y ≤ 3 / 2 * sieveV K 𝒬 * B := by
    intro 𝒬 h𝒬
    have h𝒬' : ∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z := fun 𝔭 h =>
      mem_splitUpTo.1 (Finset.mem_powerset.1 h𝒬 h)
    have h1 := (H R' z 𝒬 hR' hY0 (by linarith) hzle h𝒬').1 ⊤ (by simp)
      (by rw [Ideal.absNorm_top]; exact_mod_cast hlogR')
      (fun 𝔓 _ h => 𝔓.isPrime.ne_top (top_le_iff.1 h))
    rw [finsum_top_eq, Ideal.absNorm_top] at h1
    have e : (1 + 1 / 2 : ℝ) * sieveV K 𝒬 * (volBox K R' / (((1 : ℕ) : ℝ) * covolA K 𝔞))
        = 3 / 2 * sieveV K 𝒬 * B := by
      rw [hB]; norm_num
    rw [e] at h1
    exact h1
  -- the chain of inequalities
  have hstep1 := count_le_sum (c₁ := c₁) hRed hfin hR
  rw [← hc, ← hR'def, ← hD] at hstep1
  have hstep2 : ∑ y ∈ D.filter (fun y => y ≠ 0), 1 / (rStar K 𝔞 (relNorm K y) : ℝ)
      ≤ ∑ y ∈ D.filter (fun y => y ≠ 0),
          CG * ((1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, sieveInd K 𝔞 𝒬 y) := by
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hyD, hy0⟩ := Finset.mem_filter.1 hy
    have h1 := hMaj 𝒮 h𝒮split y (mem_boxPts.1 hyD).1 hy0
    have h2 := avg_sieveInd K 𝔞 ∅ 𝒮 y
    simp only [Finset.empty_union] at h2
    rw [h2, sieveInd_empty K 𝔞 hy0, one_mul]
    exact h1
  have hstep3 : ∑ y ∈ D.filter (fun y => y ≠ 0),
      CG * ((1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, sieveInd K 𝔞 𝒬 y)
      ≤ CG * ((1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, ∑ y ∈ D, sieveInd K 𝔞 𝒬 y) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hCG
    refine Finset.sum_le_sum fun 𝒬 _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun y _ _ => sieveInd_nonneg K 𝔞 𝒬 y
  have hstep4 : (1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, ∑ y ∈ D, sieveInd K 𝔞 𝒬 y
      ≤ 3 / 2 * B * avgFactor K 𝒮 := by
    have h1 : ∑ 𝒬 ∈ 𝒮.powerset, ∑ y ∈ D, sieveInd K 𝔞 𝒬 y
        ≤ ∑ 𝒬 ∈ 𝒮.powerset, 3 / 2 * sieveV K 𝒬 * B := Finset.sum_le_sum hR1
    have h2 := avg_sieveV K (𝒲 := ∅) (𝒮' := 𝒮) (Finset.disjoint_empty_left _)
    simp only [Finset.empty_union] at h2
    have h3 : sieveV K ∅ = 1 := by unfold sieveV; simp
    rw [h3, one_mul] at h2
    calc (1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, ∑ y ∈ D, sieveInd K 𝔞 𝒬 y
        ≤ (1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, 3 / 2 * sieveV K 𝒬 * B :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 / 2 * B * ((1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, sieveV K 𝒬) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun 𝒬 _ => by ring
      _ = 3 / 2 * B * avgFactor K 𝒮 := by rw [h2]
  have hstep5 : avgFactor K 𝒮 ≤ C₀ / Real.sqrt (Real.log z) := hAvg z hz3
  have hBx : B = V₁ * C5 / covolA K 𝔞 * x := by
    rw [hB]; unfold volBox; rw [hxR', hV₁]; ring
  have hsqrt : Real.sqrt (Real.log z) = Real.sqrt γ₁ * Real.sqrt (Real.log x) := by
    rw [hlogz, Real.sqrt_mul hγ0.le]
  have hfinal : CG * (3 / 2 * B * (C₀ / Real.sqrt (Real.log z)))
      = CG * (3 / 2 * (V₁ * C5 / covolA K 𝔞)) * (C₀ / Real.sqrt γ₁) * sa x := by
    rw [hBx, hsqrt]
    unfold sa
    have h1 : Real.sqrt γ₁ ≠ 0 := (Real.sqrt_pos.2 hγ0).ne'
    have h2 : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.2 hlogx0).ne'
    field_simp
  rw [← hfinal]
  calc (normCount K 𝔞 R (typeBox K c₁) : ℝ)
      ≤ CG * ((1 / 2 : ℝ) ^ 𝒮.card * ∑ 𝒬 ∈ 𝒮.powerset, ∑ y ∈ D, sieveInd K 𝔞 𝒬 y) :=
        hstep1.trans (hstep2.trans hstep3)
    _ ≤ CG * (3 / 2 * B * avgFactor K 𝒮) := mul_le_mul_of_nonneg_left hstep4 hCG
    _ ≤ CG * (3 / 2 * B * (C₀ / Real.sqrt (Real.log z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep5 (by positivity)) hCG

end

end Sieve
end PartIV
end ArithmeticRigidity
