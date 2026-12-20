/-
# Part IV, Proposition `nc:prop:F`, Step 7: the exceptional set is small

Paper: `hexagon/part4.tex`, lines 2763-2783 (Step 7 of the proof of Proposition `nc:prop:F`),
with Lemma `nc:lem:count` (first inequality, for a general `ℰ`), `nc:eq:R1`, `nc:eq:EV`.

## Main results

* `PF.propFExceptional : FibreMajorant K 𝔞 CG → SplitMertens K → LemmaR K 𝔞 →
    FibF.PropFExceptional K 𝔞`
  (and `propFExceptional_of`, with `ReducedRep`, `FibreFinite`, `PrimeZetaTwo` as hypotheses).
* `PF.exceptional_count` (the quantitative form): for a thick set `P` and `k₁`,
  `#{ν ∈ ℰ_P : t_R(ν) ∈ 𝔗_9} ≤ C x (log x)^{-1/2-1/14}` for `x = x(R) ≥ x₁`.
* `PF.count_le_sum_of`: Lemma `nc:lem:count`, first inequality, for every `ℰ ⊆ 𝒩_𝔞`
  (`SieveCount.count_le_sum` is the case `ℰ = 𝒩_𝔞`), together with the finiteness of
  `{ν ∈ ℰ : t_R(ν) ∈ 𝔗_{c₁}}`.
* `PF.finite_exceptional`: for `E ⊆ 𝒩_𝔞` the set `{ν ∈ E : t_R(ν) ∈ 𝔗_c}` is finite. This is
  the finiteness that `PropositionF`(ii) (stated with `Set.ncard`) does not contain; it applies
  to the set `E` produced by `FibF.propositionF_of` since `E ⊆ 𝒩_𝔞` is part of that statement.
* `PF.expect_sieveInd`, `PF.expect_sieveV`: `E ρ_𝐐(y)` and `E V_𝐐` for a random set `𝐐 ⊆ 𝒮`
  whose primes are chosen independently with arbitrary probabilities `p_𝔭` (the paper's
  `𝐐_ψ`: `3/4` on `P_ψ`, `1/2` elsewhere); the expectation is the weighted sum over
  `𝒮.powerset` with weights `PF.wt`.
* `PF.thickProd_le`: `E V_{𝐐_ψ} ≤ C (log z)^{-4/7}` from `SplitMertens`, `PrimeZetaTwo`, `IsThick`.

## Remaining hypotheses

(L) `Sieve.SplitMertens K` (`nc:eq:Ppr`, second formula).
(P) `Sieve.FibreMajorant K 𝔞 CG` (Lemma `nc:lem:fibre`(c), Lemma G), `LemmaR K 𝔞`
    (Lemma `nc:lem:R`; only `nc:eq:R1` with `𝔢 = (1)`, `ε₁ = 1/2` is used).

## ISSUES

1. (Paper, line 2773.) The displayed inequality
   `#{ν ∈ ℰ_ψ : t_R(ν) ∈ 𝔗_9} ≤ 2^{|𝒢|²} ∑_y 2^{-𝗉^z(y)} 2^{k₁-𝗉^z_ψ(y)}` is correct; the sum can
   be restricted to the `y` with `N(y) ∈ ℰ_ψ` (this is what Lemma `nc:lem:count` gives), and for
   those `y` the factor `2^{k₁-𝗉^z_ψ(y)}` is `≥ 1` because `𝗉^z_ψ(y) < k₁`. The proof needs that
   "`𝔭 ∣ 𝔪_{N(y)}`" in the sense of the sieve (`y ∈ 𝔓𝔞`) implies it in the sense of the
   definition of `ℰ_ψ` (`N(y) ∈ 𝔭𝔫₀`): `PFNorm.dvdM_of_hits` (multiplicativity of the ideal norm).
2. The same conditions on `x` as in `SieveCount.lean`, ISSUE 2 (`z ≥ 3`, `x(R') ≥ e`,
   `x(R') ≥ Y₀`) are needed; no effect on the statement.
3. The exponent: the paper has `(log z)^{-1/2-1/14}`; this is `(log z)^{-4/7}` here.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFNorm
import ArithmeticRigidity.PartIV.SieveMain

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace PF

open PartIII Sieve

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## Lemma `nc:lem:count`, first inequality, for a general set `ℰ` -/

/-- **Lemma `nc:lem:count`, first inequality, for `ℰ ⊆ 𝒩_𝔞`**:
`#{ν ∈ ℰ : t_R(ν) ∈ 𝔗_{c₁}} ≤ ∑_{0 ≠ y ∈ 𝔞 ∩ 𝔅(R'), N(y) ∈ ℰ} 1/r_*(N(y))`; and the set on the
left is finite. -/
theorem count_le_sum_of {CΛ : ℝ} (hRed : ReducedRep K CΛ) (hfin : FibreFinite K 𝔞) {c₁ : ℝ}
    {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (E : Set K.F) (hE : E ⊆ normSetA K 𝔞) :
    {ν | ν ∈ E ∧ typeAt K R ν ∈ typeBox K c₁}.Finite ∧
    (({ν | ν ∈ E ∧ typeAt K R ν ∈ typeBox K c₁}.ncard : ℝ))
      ≤ ∑ y ∈ (boxPts K 𝔞 (geoRadii K (c₁ * Real.exp (2 * CΛ)) R)).filter
            (fun y => y ≠ 0 ∧ relNorm K y ∈ E),
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) := by
  set D := (boxPts K 𝔞 (geoRadii K (c₁ * Real.exp (2 * CΛ)) R)).filter
    (fun y => y ≠ 0 ∧ relNorm K y ∈ E) with hD
  set 𝒩 : Set K.F := {ν | ν ∈ E ∧ typeAt K R ν ∈ typeBox K c₁} with h𝒩
  have hmeet : ∀ ν ∈ 𝒩, ∀ d ∈ fibre K 𝔞 ν, ∃ u ∈ U1 K, ((u : 𝓞 K.K) : K.K) * d ∈ D := by
    rintro ν ⟨hνE, htype⟩ d ⟨hd𝔞, hdν⟩
    obtain ⟨y, _, hy0, hyν⟩ := hE hνE
    have hν0 : ν ≠ 0 := by rw [← hyν]; exact fun h => hy0 ((relNorm_eq_zero K).1 h)
    have hd0 : d ≠ 0 := fun h => hν0 (by rw [← hdν, h, relNorm_zero])
    obtain ⟨u, hu, hσ⟩ := hRed d hd0
    refine ⟨u, hu, Finset.mem_filter.2 ⟨reduced_mem_boxPts hR hd𝔞 ?_ fun σ => (hσ σ).2, ?_, ?_⟩⟩
    · rw [hdν]; exact htype.1
    · exact mul_ne_zero (by exact_mod_cast u.ne_zero) hd0
    · rw [(smul_mem_fibre hu ⟨hd𝔞, hdν⟩).2]; exact hνE
  have hsub : 𝒩 ⊆ ↑(D.image (relNorm K)) := by
    intro ν hν
    obtain ⟨y, hy, _, hyν⟩ := hE hν.1
    obtain ⟨u, hu, huD⟩ := hmeet ν hν y ⟨hy, hyν⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, huD, (smul_mem_fibre hu ⟨hy, hyν⟩).2⟩)
  have h𝒩fin : 𝒩.Finite := (Finset.finite_toSet _).subset hsub
  refine ⟨h𝒩fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ h𝒩fin]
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
        have h2 : (0 : ℝ) < rStar K 𝔞 ν := by exact_mod_cast one_le_rStar hfin (hE hν'.1)
        rw [le_div_iff₀ h2, one_mul]
        exact_mod_cast rStar_le_card hfin ν D (hmeet ν hν')
    _ ≤ ∑ ν ∈ D.image (relNorm K), ∑ y ∈ D with relNorm K y = ν,
          1 / (rStar K 𝔞 (relNorm K y) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub' fun ν _ _ =>
          Finset.sum_nonneg fun y _ => by positivity

/-! ## Random sets of primes with unequal probabilities -/

/-- The probability that the random set `𝐐 ⊆ 𝒮` equals `𝒬`, when the primes `𝔭 ∈ 𝒮` are put in
`𝐐` independently with probabilities `p 𝔭`. -/
def wt (𝒮 : Finset (PrimeF K)) (p : PrimeF K → ℝ) (𝒬 : Finset (PrimeF K)) : ℝ :=
  (∏ 𝔭 ∈ 𝒬, p 𝔭) * ∏ 𝔭 ∈ 𝒮 \ 𝒬, (1 - p 𝔭)

theorem wt_nonneg (𝒮 : Finset (PrimeF K)) {p : PrimeF K → ℝ} (hp : ∀ 𝔭, 0 ≤ p 𝔭 ∧ p 𝔭 ≤ 1)
    (𝒬 : Finset (PrimeF K)) : 0 ≤ wt 𝒮 p 𝒬 :=
  mul_nonneg (Finset.prod_nonneg fun 𝔭 _ => (hp 𝔭).1)
    (Finset.prod_nonneg fun 𝔭 _ => by linarith [(hp 𝔭).2])

variable (K 𝔞) in
/-- `E ρ_𝐐(y) = ∏_{𝔭 ∈ 𝒮, 𝔭 ∣ 𝔪_{N(y)}} (1 - p_𝔭)`. -/
theorem expect_sieveInd (𝒮 : Finset (PrimeF K)) (p : PrimeF K → ℝ) {y : K.K} (hy : y ≠ 0) :
    ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 p 𝒬 * sieveInd K 𝔞 𝒬 y
      = ∏ 𝔭 ∈ 𝒮, (if Hits K 𝔞 y 𝔭 then 1 - p 𝔭 else 1) := by
  have h1 : ∀ 𝔭 ∈ 𝒮, (if Hits K 𝔞 y 𝔭 then 1 - p 𝔭 else 1)
      = p 𝔭 * (if ¬ Hits K 𝔞 y 𝔭 then 1 else 0) + (1 - p 𝔭) := by
    intro 𝔭 _
    by_cases h : Hits K 𝔞 y 𝔭 <;> simp [h]
  rw [Finset.prod_congr rfl h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun 𝒬 _ => ?_
  have h2 : sieveInd K 𝔞 𝒬 y = ∏ 𝔭 ∈ 𝒬, (if ¬ Hits K 𝔞 y 𝔭 then (1 : ℝ) else 0) := by
    rw [sieveInd_eq, Finset.prod_ite_zero, Finset.prod_const_one]
    simp [hy]
  rw [Finset.prod_mul_distrib, ← h2]
  unfold wt
  ring

variable (K) in
/-- `E V_𝐐 = ∏_{𝔭 ∈ 𝒮} (p_𝔭 (1 - 1/N𝔭)² + 1 - p_𝔭)`. -/
theorem expect_sieveV (𝒮 : Finset (PrimeF K)) (p : PrimeF K → ℝ) :
    ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 p 𝒬 * sieveV K 𝒬
      = ∏ 𝔭 ∈ 𝒮, (p 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2 + (1 - p 𝔭)) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun 𝒬 _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold wt sieveV
  ring


/-! ## The product for a thick set of primes -/

/-- The probabilities of `𝐐_ψ` (Step 7): `3/4` at the primes of `P`, `1/2` at the others. -/
def pP (P : Set (PrimeF K)) (𝔭 : PrimeF K) : ℝ := if 𝔭 ∈ P then 3 / 4 else 1 / 2

theorem pP_bounds (P : Set (PrimeF K)) (𝔭 : PrimeF K) : 0 ≤ pP P 𝔭 ∧ pP P 𝔭 ≤ 1 := by
  unfold pP; split_ifs <;> constructor <;> norm_num

theorem thickFactor_le (P : Set (PrimeF K)) (𝔭 : PrimeF K) :
    pP P 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2 + (1 - pP P 𝔭)
      ≤ Real.exp (-(1 / (qv K 𝔭 : ℝ)) - (if 𝔭 ∈ P then 1 / 2 * (1 / (qv K 𝔭 : ℝ)) else 0)
          + 1 / (qv K 𝔭 : ℝ) ^ 2) := by
  set q : ℝ := (qv K 𝔭 : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have h1 : pP P 𝔭 * (1 - 1 / q) ^ 2 + (1 - pP P 𝔭)
      = (-(2 * pP P 𝔭 * (1 / q)) + pP P 𝔭 * (1 / q ^ 2)) + 1 := by
    by_cases h : q = 0
    · rw [h]; norm_num
    · field_simp
      ring
  rw [h1]
  refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
  have h2 : pP P 𝔭 * (1 / q ^ 2) ≤ 1 / q ^ 2 := by
    have : 0 ≤ 1 / q ^ 2 := by positivity
    nlinarith [(pP_bounds P 𝔭).2]
  have h3 : -(2 * pP P 𝔭 * (1 / q)) = -(1 / q) - (if 𝔭 ∈ P then 1 / 2 * (1 / q) else 0) := by
    unfold pP; split_ifs <;> ring
  linarith

variable (K) in
/-- **`E V_{𝐐_ψ} ≤ C (log z)^{-1/2-1/14}`** (Step 7; `nc:eq:EV` with `nc:eq:Ppsi`). -/
theorem thickProd_le (hM : SplitMertens K) (hZ : PrimeZetaTwo K) {P : Set (PrimeF K)}
    (hP : FibF.IsThick K P) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℝ, 3 ≤ z →
      ∏ 𝔭 ∈ splitUpTo K z, (pP P 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2 + (1 - pP P 𝔭))
        ≤ C₀ * Real.log z ^ (-(4 / 7) : ℝ) := by
  obtain ⟨C, hC⟩ := hM
  obtain ⟨C', hC'⟩ := hZ
  obtain ⟨hsplit, CP, hCP⟩ := hP
  refine ⟨Real.exp (C + 1 / 2 * CP + C'), Real.exp_pos _, fun z hz => ?_⟩
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  set 𝒮 := splitUpTo K z with h𝒮
  have h1 : ∏ 𝔭 ∈ 𝒮, (pP P 𝔭 * (1 - 1 / (qv K 𝔭 : ℝ)) ^ 2 + (1 - pP P 𝔭))
      ≤ Real.exp (∑ 𝔭 ∈ 𝒮, (-(1 / (qv K 𝔭 : ℝ))
          - (if 𝔭 ∈ P then 1 / 2 * (1 / (qv K 𝔭 : ℝ)) else 0) + 1 / (qv K 𝔭 : ℝ) ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun 𝔭 _ => ?_) fun 𝔭 _ => thickFactor_le P 𝔭
    have := pP_bounds P 𝔭
    nlinarith [sq_nonneg (1 - 1 / (qv K 𝔭 : ℝ)), mul_nonneg this.1 (sq_nonneg (1 - 1 / (qv K 𝔭 : ℝ)))]
  refine h1.trans ?_
  have hset : {𝔭 : PrimeF K | 𝔭 ∈ P ∧ (qv K 𝔭 : ℝ) ≤ z} = ↑(𝒮.filter fun 𝔭 => 𝔭 ∈ P) := by
    ext 𝔭
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, h𝒮, mem_splitUpTo]
    exact ⟨fun h => ⟨⟨hsplit 𝔭 h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hthick := hCP z hz
  rw [hset, finsum_mem_coe_finset] at hthick
  have h2 : ∑ 𝔭 ∈ 𝒮, (-(1 / (qv K 𝔭 : ℝ))
        - (if 𝔭 ∈ P then 1 / 2 * (1 / (qv K 𝔭 : ℝ)) else 0) + 1 / (qv K 𝔭 : ℝ) ^ 2)
      ≤ C + 1 / 2 * CP + C' + Real.log (Real.log z) * (-(4 / 7)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_filter, ← Finset.mul_sum]
    have a1 := (abs_le.1 (hC z hz)).1
    have a2 := hC' 𝒮
    linarith
  refine (Real.exp_le_exp.2 h2).trans (le_of_eq ?_)
  rw [Real.exp_add, Real.rpow_def_of_pos hlz]

/-! ## Step 7 -/

/-- **Step 7 of the proof of Proposition `nc:prop:F`, quantitative form**: for a thick set `P`
and `k₁`, `#{ν ∈ ℰ_P : t_R(ν) ∈ 𝔗_9} ≤ C x (log x)^{-1/2-1/14}` for `x = x(R) ≥ x₁`. -/
theorem exceptional_count {CΛ CG : ℝ} (hCG : 0 ≤ CG) (hRed : ReducedRep K CΛ)
    (hfin : FibreFinite K 𝔞) (hMaj : FibreMajorant K 𝔞 CG) (hM : SplitMertens K)
    (hZ : PrimeZetaTwo K) (hLR : LemmaR K 𝔞) {P : Set (PrimeF K)} (k₁ : ℕ)
    (hP : FibF.IsThick K P) :
    ∃ C x₁ : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → x₁ ≤ xR K R →
      (({ν | ν ∈ FibF.fewDiv K 𝔞 P k₁ ∧ typeAt K R ν ∈ typeBox K 9}.ncard : ℝ))
        ≤ C * (xR K R * Real.log (xR K R) ^ (-(4 / 7) : ℝ)) := by
  obtain ⟨cg, _, hLR⟩ := hLR
  obtain ⟨Q₁, 𝒦₁, γ₁, Y₀, _, _, hγ0, _, _, H⟩ := hLR (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, hProd⟩ := thickProd_le K hM hZ hP
  set c : ℝ := 9 * Real.exp (2 * CΛ) with hc
  have hc0 : 0 < c := mul_pos (by norm_num) (Real.exp_pos _)
  set C5 : ℝ := Real.sqrt (c ^ Fintype.card (K.K →+* ℂ)) with hC5
  have hC5pos : 0 < C5 := Real.sqrt_pos.2 (pow_pos hc0 _)
  set V₁ : ℝ := Real.pi ^ nrComplexPlaces K.K * (2 : ℝ) ^ nrRealPlaces K.K with hV₁
  have hV₁0 : 0 ≤ V₁ := by positivity
  have hcov : 0 ≤ covolA K 𝔞 := covolA_nonneg
  refine ⟨CG * 2 ^ k₁ * (3 / 2 * (V₁ * C5 / covolA K 𝔞)) * (C₀ * γ₁ ^ (-(4 / 7) : ℝ)),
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
  set R' := geoRadii K c R with hR'def
  have hR' : IsRadii K.K R' := isRadii_geoRadii hc0 hR
  have hxR' : xR K R' = C5 * x := xR_geoRadii hc0 hR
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
  have hwt := wt_nonneg 𝒮 (pP_bounds P)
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
  have hstep1 := (count_le_sum_of (c₁ := 9) hRed hfin hR (FibF.fewDiv K 𝔞 P k₁)
    (fun ν h => h.1)).2
  rw [← hc, ← hR'def, ← hD] at hstep1
  set D' := D.filter (fun y => y ≠ 0 ∧ relNorm K y ∈ FibF.fewDiv K 𝔞 P k₁) with hD'
  have hstep2 : ∑ y ∈ D', 1 / (rStar K 𝔞 (relNorm K y) : ℝ)
      ≤ ∑ y ∈ D', CG * 2 ^ k₁ * ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * sieveInd K 𝔞 𝒬 y := by
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hyD, hy0, hyE⟩ := Finset.mem_filter.1 hy
    have h1 := hMaj 𝒮 h𝒮split y (mem_boxPts.1 hyD).1 hy0
    rw [expect_sieveInd K 𝔞 𝒮 (pP P) hy0]
    set T := 𝒮.filter fun 𝔭 => Hits K 𝔞 y 𝔭 with hT
    set T' := T.filter fun 𝔭 => 𝔭 ∈ P with hT'
    have hprod : ∏ 𝔭 ∈ 𝒮, (if Hits K 𝔞 y 𝔭 then 1 - pP P 𝔭 else 1)
        = (1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ T'.card := by
      rw [← Finset.prod_filter, ← hT]
      have : ∀ 𝔭 ∈ T, 1 - pP P 𝔭 = (1 / 2 : ℝ) * (if 𝔭 ∈ P then 1 / 2 else 1) := by
        intro 𝔭 _; unfold pP; split_ifs <;> norm_num
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcard : T'.card < k₁ := by
      by_contra hcon
      exact hyE.2 ⟨T', not_lt.1 hcon, fun 𝔭 h𝔭 =>
        ⟨(Finset.mem_filter.1 h𝔭).2,
          dvdM_of_hits 𝔞 (Finset.mem_filter.1 (Finset.mem_filter.1 h𝔭).1).2⟩⟩
    have h2 : (1 : ℝ) ≤ 2 ^ k₁ * (1 / 2 : ℝ) ^ T'.card := by
      have h3 : (1 / 2 : ℝ) ^ k₁ ≤ (1 / 2 : ℝ) ^ T'.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard.le
      have h4 : (2 : ℝ) ^ k₁ * (1 / 2 : ℝ) ^ k₁ = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k₁]
    rw [hprod]
    have h5 : (0 : ℝ) ≤ CG * (1 / 2 : ℝ) ^ T.card := mul_nonneg hCG (by positivity)
    calc 1 / (rStar K 𝔞 (relNorm K y) : ℝ) ≤ CG * (1 / 2 : ℝ) ^ T.card := h1
      _ ≤ CG * (1 / 2 : ℝ) ^ T.card * (2 ^ k₁ * (1 / 2 : ℝ) ^ T'.card) := by nlinarith
      _ = _ := by ring
  have hstep3 : ∑ y ∈ D', CG * 2 ^ k₁ * ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * sieveInd K 𝔞 𝒬 y
      ≤ CG * 2 ^ k₁ * ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * ∑ y ∈ D, sieveInd K 𝔞 𝒬 y := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun 𝒬 _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hwt 𝒬)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun y _ _ => sieveInd_nonneg K 𝔞 𝒬 y
  have hstep4 : ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * ∑ y ∈ D, sieveInd K 𝔞 𝒬 y
      ≤ 3 / 2 * B * (C₀ * Real.log z ^ (-(4 / 7) : ℝ)) := by
    calc ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * ∑ y ∈ D, sieveInd K 𝔞 𝒬 y
        ≤ ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * (3 / 2 * sieveV K 𝒬 * B) :=
          Finset.sum_le_sum fun 𝒬 h𝒬 => mul_le_mul_of_nonneg_left (hR1 𝒬 h𝒬) (hwt 𝒬)
      _ = 3 / 2 * B * ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * sieveV K 𝒬 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun 𝒬 _ => by ring
      _ ≤ 3 / 2 * B * (C₀ * Real.log z ^ (-(4 / 7) : ℝ)) := by
          rw [expect_sieveV]
          exact mul_le_mul_of_nonneg_left (hProd z hz3) (by positivity)
  have hBx : B = V₁ * C5 / covolA K 𝔞 * x := by
    rw [hB]; unfold volBox; rw [hxR', hV₁]; ring
  have hrpow : Real.log z ^ (-(4 / 7) : ℝ)
      = γ₁ ^ (-(4 / 7) : ℝ) * Real.log x ^ (-(4 / 7) : ℝ) := by
    rw [hlogz, Real.mul_rpow hγ0.le hlogx0.le]
  calc (({ν | ν ∈ FibF.fewDiv K 𝔞 P k₁ ∧ typeAt K R ν ∈ typeBox K 9}.ncard : ℝ))
      ≤ CG * 2 ^ k₁ * ∑ 𝒬 ∈ 𝒮.powerset, wt 𝒮 (pP P) 𝒬 * ∑ y ∈ D, sieveInd K 𝔞 𝒬 y :=
        hstep1.trans (hstep2.trans hstep3)
    _ ≤ CG * 2 ^ k₁ * (3 / 2 * B * (C₀ * Real.log z ^ (-(4 / 7) : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep4 (by positivity)
    _ = _ := by rw [hBx, hrpow]; ring

/-- `C x (log x)^{-1/2-1/14} ≤ ε' x/√(log x)` for large `x`. -/
theorem small_of_rpow (C : ℝ) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * (x * Real.log x ^ (-(4 / 7) : ℝ)) ≤ ε' * sa x := by
  set A : ℝ := |C| + 1 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨Real.exp ((A / ε') ^ 14), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hl : (A / ε') ^ 14 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hl0 : 0 < Real.log x := lt_of_lt_of_le (by positivity) hl
  set ℓ := Real.log x with hℓ
  have h1 : ℓ ^ (-(4 / 7) : ℝ) = ℓ ^ (-(1 / 2) : ℝ) * ℓ ^ (-(1 / 14) : ℝ) := by
    rw [← Real.rpow_add hl0]; norm_num
  have h2 : ℓ ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt ℓ := by
    rw [Real.rpow_neg hl0.le, Real.sqrt_eq_rpow, one_div, one_div]
  have h3 : ℓ ^ (-(1 / 14) : ℝ) ≤ ε' / A := by
    rw [Real.rpow_neg hl0.le]
    have h4 : A / ε' ≤ ℓ ^ ((1 / 14 : ℝ)) := by
      have h5 := Real.rpow_le_rpow (by positivity) hl (show (0 : ℝ) ≤ 1 / 14 by norm_num)
      have h6 : ((A / ε') ^ 14) ^ (1 / 14 : ℝ) = A / ε' := by
        have := Real.pow_rpow_inv_natCast (show 0 ≤ A / ε' by positivity)
          (show (14 : ℕ) ≠ 0 by norm_num)
        rw [show (1 / 14 : ℝ) = ((14 : ℕ) : ℝ)⁻¹ by norm_num]
        exact this
      rwa [h6] at h5
    have h7 : (ℓ ^ (1 / 14 : ℝ))⁻¹ ≤ (A / ε')⁻¹ := inv_anti₀ (by positivity) h4
    rwa [inv_div] at h7
  have hsq : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hl0
  have hrp : 0 ≤ ℓ ^ (-(1 / 14) : ℝ) := Real.rpow_nonneg hl0.le _
  have hCA : C ≤ A := by rw [hA]; linarith [le_abs_self C]
  unfold sa
  rw [h1, h2]
  have h8 : 0 ≤ x * (1 / Real.sqrt ℓ * ℓ ^ (-(1 / 14) : ℝ)) := by positivity
  calc C * (x * (1 / Real.sqrt ℓ * ℓ ^ (-(1 / 14) : ℝ)))
      ≤ A * (x * (1 / Real.sqrt ℓ * ℓ ^ (-(1 / 14) : ℝ))) := mul_le_mul_of_nonneg_right hCA h8
    _ ≤ A * (x * (1 / Real.sqrt ℓ * (ε' / A))) := by
        refine mul_le_mul_of_nonneg_left ?_ hA0.le
        refine mul_le_mul_of_nonneg_left ?_ hx0.le
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ε' * (x / Real.sqrt ℓ) := by field_simp

/-- **Step 7 of the proof of Proposition `nc:prop:F`** from the hypotheses of the sieve
section. -/
theorem propFExceptional_of {CΛ CG : ℝ} (hCG : 0 ≤ CG) (hRed : ReducedRep K CΛ)
    (hfin : FibreFinite K 𝔞) (hMaj : FibreMajorant K 𝔞 CG) (hM : SplitMertens K)
    (hZ : PrimeZetaTwo K) (hLR : LemmaR K 𝔞) : FibF.PropFExceptional K 𝔞 := by
  intro P k₁ hP ε' hε'
  obtain ⟨C, x₁, h⟩ := exceptional_count hCG hRed hfin hMaj hM hZ hLR k₁ hP
  obtain ⟨x₂, h2⟩ := small_of_rpow C hε'
  exact ⟨max x₁ x₂, fun R hR hx =>
    (h R hR (le_trans (le_max_left _ _) hx)).trans (h2 _ (le_trans (le_max_right _ _) hx))⟩

/-- **Step 7** with the proved inputs discharged: the remaining hypotheses are Lemma G
(`FibreMajorant`, (P)), Mertens for the split primes (`SplitMertens`, (L)) and Lemma R (P). -/
theorem propFExceptional {CG : ℝ} (hCG : 0 ≤ CG) (hMaj : FibreMajorant K 𝔞 CG)
    (hM : SplitMertens K) (hLR : LemmaR K 𝔞) : FibF.PropFExceptional K 𝔞 :=
  propFExceptional_of hCG (reducedRep K) (Geo.fibreFinite K 𝔞) hMaj hM (primeZetaTwo K) hLR

/-- The finiteness that `PropositionF`(ii) and `PropFExceptional` (stated with `Set.ncard`) do
not contain: for every `E ⊆ 𝒩_𝔞`, the set `{ν ∈ E : t_R(ν) ∈ 𝔗_c}` is finite. -/
theorem finite_exceptional {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (c : ℝ) (E : Set K.F)
    (hE : E ⊆ normSetA K 𝔞) : {ν | ν ∈ E ∧ typeAt K R ν ∈ typeBox K c}.Finite :=
  (finite_normsOfType_typeBox (𝔞 := 𝔞) hR c).subset fun _ h => ⟨hE h.1, h.2⟩

end
end PF
end PartIV
end ArithmeticRigidity
