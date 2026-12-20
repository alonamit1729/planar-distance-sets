/-
# Part IV, Lemma `nc:lem:R`: case (II) of `nc:eq:R2` (items 5, 6, 7), proved

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, items 5, 6, 7; `hexagon/part3.tex`,
proof of Lemma `cm:lem:R`: "Case (II): small denominators", `cm:eq:classes`, `cm:eq:cellint`,
`cm:eq:J`, "The Ramanujan-type sum", "Conclusion".

## Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`)

* `caseII_of_items : 𝔞 ≠ 0 → SplitPair K → SplitSieve K 𝔞 → VLower K → ClassSums K 𝔞 c →
  ArchSum K 𝔞 c → RamanujanSum K → LemR.CaseII K 𝔞 c` (the conclusion, from the three items of
  `CaseIIItems.lean`);
* **`caseII : 𝔞 ≠ 0 → SplitPair K → SplitSieve K 𝔞 → VLower K → LemR.CaseII K 𝔞 c`** (the three
  items are theorems: `classSums`, `archSum`, `ramanujanSum`);
* `lemmaRBalanced_of_dichotomy`, `lemmaR_of_dichotomy`: Lemma `nc:lem:R` from (P) `SplitPair`,
  (P) `Dichotomy`, (L) `BlockMertens`, (L) `VLower` only (`lemmaR_of_blocks` without its
  hypothesis `CaseII`).

## The proof, and how it differs from the paper's

With `φ = t + η`, `𝔣 = 𝔣_𝔞(t)`, `N𝔣 ≤ H²`, `|η_σ| ≤ H/ϱ`, `H = (log 𝓎)^{4g+1}`:

1. `𝒬 = 𝒬' ⊔ 𝒬''`, where `𝒬''` is the set of the `𝔭 ∈ 𝒬` with a prime of `K` above `𝔭` dividing
   `𝔣`; `𝔓𝔓` is the set of the primes of `K` above `𝒬''`, `𝔔 = ∏ 𝔓𝔓`. Then
   `ρ_𝒬 = ρ_{𝒬'} · 1_ℛ`, `1_ℛ(y) = ∑_{𝔡 ∣ 𝔔} μ(𝔡) 1_{𝔡𝔞}(y)`, `V_𝒬 = V_{𝒬'} ∏_{𝔓 ∈ 𝔓𝔓}(1 - 1/N𝔓)`,
   `N𝔔 ≤ N𝔣²` (`CaseIISplit.lean`).
2. `ρ_{𝒬'} = ϑ⁺ - (ϑ⁺ - ρ_{𝒬'})`, `0 ≤ ϑ⁺ - ρ_{𝒬'} ≤ ℰ`; the sum of `ℰ 1_ℛ` is
   `≤ ε_b V_𝒬 vol/covol + 2^{ω(𝔔)} C 𝓎^{1-κ}` (`err_part` with `LemR.level_error` for each `𝔡 ∣ 𝔔`).
3. `∑_y ϑ⁺(y) 1_ℛ(y) e(⟨φ,y⟩) = ∑_𝔠 ∑_{𝔡 ∣ 𝔔} a⁺_𝔠 μ(𝔡) (T_{𝔡𝔠}(φ) - 1)` (`theta_indR_sum`), and
   by item 5 (`ClassSums`), as `𝔠` is prime to `𝔣`: `T_{𝔡𝔠}(φ) = 1_{𝔣 ∣ 𝔡} T_{(1)}(η)/(N𝔡 N𝔠) +
   O(H² 𝓎^{1-1/2g})`. So the sum is `T_{(1)}(η) (∑_𝔠 a⁺_𝔠/N𝔠) ∑_{𝔡 ∣ 𝔔, 𝔣 ∣ 𝔡} μ(𝔡)/N𝔡 +
   O(H⁶ 𝓎^{1-κ})` (`main_part`).
4. Item 7 (`RamanujanSum`) bounds the last sum by `∏_{𝔓𝔓}(1 - 1/N𝔓) min(1, C N𝔣^{-1/2})`; item 6
   (`ArchSum`) gives `|T_{(1)}(η)| ≤ C 𝓎 min(1, 1/(|η_σ| Y_σ))`; and `φ ∉ 𝔐_𝔞(Q₁, 𝒦₁; Y)` means
   `N𝔣 > Q₁` or `|η_σ| Y_σ > 𝒦₁` for some `σ`.

## ISSUES (comparison with the paper; no error was found in items 5, 6, 7)

1. **No classes modulo `M𝔞`, no integral `J`.** The paper splits `𝔞` into classes modulo `M𝔞`
   (`M = N𝔣`), sums `ϑ⁺` over each class with `cm:eq:classes`/`cm:eq:cellint` (comparison of a
   lattice sum with the integral `J(η, Y)`), and bounds `J` by `nc:eq:J`. Here the indicator of
   `ℛ` is expanded by inclusion and exclusion over `𝔡 ∣ 𝔔`, each `T_{𝔡𝔠}(φ)` is compared (by a
   differencing argument, `CaseIIBasic.shift`, and the count of lattice points near the boundary
   of the box) with `T_{(1)}(η)/N(𝔡𝔠)`, where `T_{(1)}(η) = ∑_{y ∈ 𝔞 ∩ 𝔅(Y)} e(⟨η,y⟩)` plays the
   role of `J(η, Y)/covol(𝔞)`, and `nc:eq:J` is proved for this lattice sum (`archSum`), again
   by differencing. No integral over a cell is computed. In particular the numerical bound
   `sup √x |J₁(x)| ≤ 0.825` for the Bessel function, used for `cm:eq:J` in Part III
   (`part3.tex`, about line 1905), is not needed for `nc:eq:J`, which has exponent `1`.
2. **`𝒬''`.** The paper takes `𝒬'' = {𝔭 ∈ 𝒬 : 𝔭 ∣ M}`; here `𝒬''` is the smaller set of the `𝔭`
   with a prime of `K` above `𝔭` dividing `𝔣`. What is used is only that the ideals `𝔠` of the
   sieve (products of primes above `𝒬'`) are prime to `𝔣` and to `𝔔`, and `N𝔔 ≤ N𝔣²`
   (the paper: `N𝔔 ≤ M^{2g}`). Both choices work; `SplitPair` (each `𝔭 ∈ 𝒬` has exactly two
   primes of `K` above it) is used for `V_𝒬 = V_{𝒬'} ∏(1 - 1/N𝔓)` and `N𝔔 ≤ N𝔣²`.
3. **The Ramanujan constant.** `RamanujanSum` is proved with `C = 2^{m/2}`, `m` the number of
   primes of `K` of norm `2` (the paper: `2^g`, from `m ≤ 2g`); any constant serves.
4. **Constants in item 6.** `ArchSum` has a constant `C(K, 𝔞, c)` (the paper: `|J| ≤ vol 𝔅`,
   `|J| ≤ vol 𝔅/(|η_σ| Y_σ)` up to an absolute factor). It enters only `Q₁` and `𝒦₁`:
   `Q₁ = max(1, (32 C₆ C₇ covol 𝔞/(ε₁ vol 𝔅(1)))²)`, `𝒦₁ = max(1, 32 C₆ covol 𝔞/(ε₁ vol 𝔅(1)))`.
5. **The term `y = 0`.** `ρ_𝒬(0) = 0`, while `T_𝔠` contains `y = 0`; the paper's
   "`+ 𝓎^{1/9} M^{2g}`" is here the `- 1` in `theta_indR_sum`, bounded with the remainder.
6. **Level, `γ₁`.** As in `LemRMinor.lean`: level `D₀ 𝓎^{1/(8g)}`, `γ₁ = γ_b` of `LemR.gam`,
   `c_g = 1/(8 · 2g · (8C_g + 18))`; uniformity in `𝒬` and `φ` holds because `N𝔣 ≤ H²` and
   `N𝔔 ≤ H⁴` are powers of `log 𝓎`.
-/
import ArithmeticRigidity.PartIV.CaseIIConcl
import ArithmeticRigidity.PartIV.LemRParams

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace CaseII

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K : CField}

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

theorem cls_aux {C5 a H2 X u : ℝ} (hC5 : 0 ≤ C5) (ha0 : 0 ≤ a) (ha : a ≤ H2) (h1 : 1 ≤ H2)
    (hX : 1 ≤ X) (hu0 : 0 ≤ u) (hu : u ≤ X) : C5 * a * (1 + u) + 1 ≤ (2 * C5 + 1) * H2 * X := by
  have h2 : C5 * a * (1 + u) ≤ C5 * H2 * (2 * X) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha hC5) (by linarith) (by linarith)
      (mul_nonneg hC5 (by linarith))
  have h3 : 1 ≤ H2 * X := one_le_mul_of_one_le_of_one_le h1 hX
  have e : (2 * C5 + 1) * H2 * X = C5 * H2 * (2 * X) + H2 * X := by ring
  rw [e]
  linarith

theorem size_aux {C5 Nf H r D₀ xq xk ϱ : ℝ} (hC5 : 0 ≤ C5) (hNf0 : 0 ≤ Nf) (hNf : Nf ≤ H ^ 2)
    (hH : 1 ≤ H) (hr0 : 0 ≤ r) (hr : r ≤ H ^ 4 * (D₀ * xq)) (hD : 0 ≤ D₀) (hxq : 0 ≤ xq)
    (hk : C5 * D₀ * H ^ 7 ≤ xk) (hϱ : xk * xq = ϱ) : C5 * Nf * H * r ≤ ϱ := by
  have hH0 : 0 ≤ H := by linarith
  calc C5 * Nf * H * r ≤ C5 * H ^ 2 * H * (H ^ 4 * (D₀ * xq)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNf hC5) hH0) hr hr0
          (mul_nonneg (mul_nonneg hC5 (by positivity)) hH0)
    _ = (C5 * D₀ * H ^ 7) * xq := by ring
    _ ≤ xk * xq := mul_le_mul_of_nonneg_right hk hxq
    _ = ϱ := hϱ

set_option maxHeartbeats 800000 in
/-- **Case (II) of `nc:eq:R2`, from items 5, 6, 7.** -/
theorem caseII_of_items {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hSP : SplitPair K) (hS : SplitSieve K 𝔞)
    (hV : VLower K) (h5 : ClassSums K 𝔞 c) (h6 : ArchSum K 𝔞 c) (h7 : RamanujanSum K) :
    LemR.CaseII K 𝔞 c := by
  obtain ⟨D₀, Cg, ε, hD₀, hCg, hb, hsieve⟩ := hS
  obtain ⟨Ce, hCe, herr⟩ := level_error K h𝔞 c hD₀
  obtain ⟨Cτ, hCτ, hτ⟩ := ideal_count_le K
  obtain ⟨C5, hC5, h5⟩ := h5
  obtain ⟨C6, hC6, h6⟩ := h6
  obtain ⟨C7, hC7, h7⟩ := h7
  have hd0 : (0 : ℝ) < K.degree := by exact_mod_cast degree_pos K
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast degree_pos K
  have hC50 : 0 < C5 := by linarith
  have hC60 : 0 < C6 := by linarith
  have hC70 : 0 < C7 := by linarith
  have hD₀0 : 0 < D₀ := by linarith
  refine ⟨1 / (8 * (K.degree : ℝ) * (8 * Cg + 18)), by positivity, fun ε₁ hε₁ hε₁1 => ?_⟩
  obtain ⟨b, hb2, hbe, hbC, hbε⟩ := hb (ε₁ / 2) (by positivity) (by linarith)
  have hcov := Geo.covolA_pos K h𝔞
  have hV₁ := Geo.volBox_one_pos K
  set m₀ : ℝ := volBox K (fun _ => 1) / covolA K 𝔞 with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  set q : ℝ := 32 * C6 * C7 / (ε₁ * m₀) with hq
  set k : ℝ := 32 * C6 / (ε₁ * m₀) with hk
  have hq0 : 0 < q := by positivity
  have hk0 : 0 < k := by positivity
  obtain ⟨Ya, hYa3, hsa⟩ := small_error_log hV h𝔞 ((2 * K.degree + 1) * 4) hCe
    (by positivity : 0 < ε₁ / 8)
  obtain ⟨Yb, hYb3, hsb⟩ := small_error_log hV h𝔞 ((2 * K.degree + 1) * 6)
    (by positivity : 0 < Cτ * D₀ * (2 * C5 + 1)) (by positivity : 0 < ε₁ / 8)
  obtain ⟨Yc, hYc3, hpc⟩ := polylog_le (kap_pos K) ((2 * K.degree + 1) * 7)
    (by positivity : 0 < C5 * D₀)
  obtain ⟨Yd, hYd3, hpd⟩ := polylog_le (by positivity : (0 : ℝ) < 1 / (K.degree : ℝ))
    (2 * K.degree + 1) hC60
  refine ⟨max 1 (q ^ 2), max 1 k, gam K b, max (max Ya Yb) (max Yc Yd), le_max_left _ _,
    le_max_left _ _, gam_pos K b, lt_of_le_of_lt (gam_le K b) (by norm_num),
    gam_ge K hCg hε₁ hε₁1 hbC, fun Y z 𝒬 hY hbal hx hz hzx h𝒬 φ hφ hTwo => ?_⟩
  have hxa : Ya ≤ xR K Y := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxb : Yb ≤ xR K Y := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxc : Yc ≤ xR K Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxd : Yd ≤ xR K Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx3 : (3 : ℝ) ≤ xR K Y := hYa3.trans hxa
  have hx1 : 1 ≤ xR K Y := by linarith
  have hzx' : z ≤ xR K Y := le_self_of_le_rpow hx1 (by linarith [gam_le K b]) hzx
  have h𝒬z : ∀ 𝔭 ∈ 𝒬, (qv K 𝔭 : ℝ) ≤ z := fun 𝔭 h𝔭 => (h𝒬 𝔭 h𝔭).2
  replace hsa := hsa Y hY hxa z 𝒬 hz hzx' h𝒬z
  replace hsb := hsb Y hY hxb z 𝒬 hz hzx' h𝒬z
  replace hpc := hpc _ hxc
  replace hpd := hpd _ hxd
  obtain ⟨t, hNf, hη⟩ := hTwo
  have hL1 := one_le_log_of_three_le hx3
  unfold R2Concl
  rw [modelSetK_eq_top, finsum_eq_sum_nz h𝔞 (top_ne_bot' K) hY _ (by simp)]
  set x := xR K Y with hxdef
  have hx0 : 0 < x := by linarith
  set H := Hpar K x with hH
  have hHdef : H = Real.log x ^ (2 * K.degree + 1) := by rw [hH, Hpar]
  have hH1 : 1 ≤ H := by rw [hHdef]; exact one_le_pow₀ hL1
  have hH0 : 0 ≤ H := by linarith
  have hH21 : 1 ≤ H ^ 2 := one_le_pow₀ hH1
  have hHH2 : H ≤ H ^ 2 := by nlinarith
  set 𝔣 := condIdeal K 𝔞 t with h𝔣def
  have h𝔣 : 𝔣 ≠ ⊥ := Lim.condIdeal_ne_bot h𝔞 t
  have hNf1 : (1 : ℝ) ≤ Ideal.absNorm 𝔣 := one_le_absNorm h𝔣
  obtain ⟨𝒬', PP, hsub, hcop𝔣, hiff, hPP, hVeq, hprod⟩ :=
    exists_split hSP (fun 𝔭 h => (h𝒬 𝔭 h).1) h𝔣
  obtain ⟨aP, aE, hs⟩ := hsieve z 𝒬' b hz (fun 𝔭 h => h𝒬 𝔭 (hsub h)) hb2 hbe
  obtain ⟨ha, hsupp, hii, hiiiP, hiiiE⟩ := hs
  have hlev : D₀ * z ^ (4 * b + 12) ≤ D₀ * x ^ (1 / (4 * (K.degree : ℝ))) :=
    mul_le_mul_of_nonneg_left (level_le K hx1 hz b hzx) (by linarith)
  have hxq0 : 0 < x ^ (1 / (4 * (K.degree : ℝ))) := Real.rpow_pos_of_pos hx0 _
  have hxp : 1 ≤ x ^ (1 / (4 * (K.degree : ℝ))) := Real.one_le_rpow hx1 (by positivity)
  set Δ := D₀ * x ^ (1 / (4 * (K.degree : ℝ))) with hΔ
  have hΔ1 : 1 ≤ Δ := by nlinarith
  have hΔ0 : 0 ≤ Δ := by linarith
  set T := (idealsLe K Δ).filter (fun 𝔠 => aP 𝔠 ≠ 0) with hT
  have hTmem : ∀ 𝔠, aP 𝔠 ≠ 0 → 𝔠 ∈ T := fun 𝔠 h𝔠 =>
    Finset.mem_filter.2 ⟨(mem_idealsLe hΔ0).2 ((hsupp 𝔠 (Or.inl h𝔠)).2.2.trans hlev), h𝔠⟩
  have hTprop : ∀ 𝔠 ∈ T, 𝔠 ≠ ⊥ ∧
      (∀ 𝔓 : PrimeK K, 𝔠 ≤ 𝔓.asIdeal → ∃ 𝔭 ∈ 𝒬', LiesOver K 𝔓 𝔭) ∧
      (Ideal.absNorm 𝔠 : ℝ) ≤ Δ := fun 𝔠 h𝔠 => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h𝔠
    obtain ⟨h3, h4, h5⟩ := hsupp 𝔠 (Or.inl h2)
    exact ⟨h3, h4, h5.trans hlev⟩
  -- the primes of `𝔔`
  have hw1 : ∀ 𝔓 : PrimeK K, (1 : ℝ) ≤ wP 𝔓 := fun 𝔓 => by linarith [two_le_wP 𝔓]
  have hPPH : ∏ 𝔓 ∈ PP, wP 𝔓 ≤ H ^ 4 := by
    refine hprod.trans ?_
    calc (Ideal.absNorm 𝔣 : ℝ) ^ 2 ≤ (H ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hNf 2
      _ = H ^ 4 := by ring
  have h2PP : (2 : ℝ) ^ PP.card ≤ H ^ 4 := by
    refine le_trans ?_ hPPH
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun 𝔓 _ => two_le_wP 𝔓
  have hNS : ∀ S ∈ PP.powerset, (Ideal.absNorm (LemR.idl S) : ℝ) ≤ H ^ 4 := fun S hS => by
    rw [absNorm_idl']
    exact (prod_le_of_subset hw1 (Finset.mem_powerset.1 hS)).trans hPPH
  have hSnot : ∀ S ∈ PP.powerset, ∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬', LiesOver K 𝔓 𝔭) →
      ¬ LemR.idl S ≤ 𝔓.asIdeal := fun S hS 𝔓 h𝔓 hle =>
    hPP 𝔓 (Finset.mem_powerset.1 hS (mem_of_idl_le hle)) h𝔓
  set W := ∏ 𝔓 ∈ PP, (1 - 1 / wP 𝔓) with hW
  have hW0 : 0 ≤ W := Finset.prod_nonneg fun 𝔓 _ => by
    have := two_le_wP 𝔓
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  set M := volBox K Y / covolA K 𝔞 with hM
  have hMx : M = m₀ * x := by rw [hM, Geo.volBox_eq K Y, hm₀, ← hxdef]; ring
  have hM0 : 0 ≤ M := by rw [hMx]; positivity
  have hV'0 := sieveV_nonneg K 𝒬'
  have hV0 := sieveV_nonneg K 𝒬
  have hVM0 : 0 ≤ sieveV K 𝒬 * M := mul_nonneg hV0 hM0
  set E := (nzPts_finite h𝔞 (top_ne_bot' K) hY).toFinset with hE
  have hmemE : ∀ y ∈ E, y ∈ 𝔞 ∧ y ≠ 0 := by
    intro y hy
    rw [hE, Set.Finite.mem_toFinset] at hy
    exact ⟨mem_of_mem_mul hy.1, hy.2.2⟩
  set e : K.K → ℂ := fun y => eC (pairing K φ (mixedEmbedding K.K y)) with he
  show ‖∑ y ∈ E, (sieveInd K 𝔞 𝒬 y : ℂ) * e y‖ ≤ ε₁ * sieveV K 𝒬 * M
  have hsplit : ∑ y ∈ E, (sieveInd K 𝔞 𝒬 y : ℂ) * e y
      = ∑ y ∈ E, ((theta K 𝔞 aP y * indR 𝔞 PP y : ℝ) : ℂ) * e y
        - ∑ y ∈ E, (((theta K 𝔞 aP y - sieveInd K 𝔞 𝒬' y) * indR 𝔞 PP y : ℝ) : ℂ) * e y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [sieveInd_eq_mul h𝔞 hiff (hmemE y hy).1]
    push_cast
    ring
  -- the remainder `ϑ⁺ - ρ_{𝒬'}`
  have hrem : ‖∑ y ∈ E, (((theta K 𝔞 aP y - sieveInd K 𝔞 𝒬' y) * indR 𝔞 PP y : ℝ) : ℂ) * e y‖
      ≤ ∑ y ∈ E, theta K 𝔞 aE y * indR 𝔞 PP y := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    obtain ⟨hy1, hy0⟩ := hmemE y hy
    obtain ⟨h1, h2⟩ := hii y hy1 hy0
    obtain ⟨h3, h4⟩ := indR_mem h𝔞 PP hy1
    rw [norm_mul, he, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 h1) h3)]
    exact mul_le_mul_of_nonneg_right h2 h3
  have hxk0 : 0 ≤ x ^ (1 - kap K) := Real.rpow_nonneg hx0.le _
  set AE := ∑ᶠ 𝔠 : Ideal (𝓞 K.K), aE 𝔠 / (Ideal.absNorm 𝔠 : ℝ) with hAE
  have herrS : ∀ S ∈ PP.powerset,
      |∑ y ∈ (nzPts_finite h𝔞 (idl_ne_bot S) hY).toFinset, theta K 𝔞 aE y
        - volBox K Y / ((Ideal.absNorm (LemR.idl S) : ℝ) * covolA K 𝔞) * AE|
        ≤ Ce * x ^ (1 - kap K) := fun S hS =>
    herr Y hY hbal hx1 𝒬' (LemR.idl S) (idl_ne_bot S) (hSnot S hS) aE (fun 𝔠 => (ha 𝔠).2)
      (fun 𝔠 h𝔠 => by
        obtain ⟨h1, h2, h3⟩ := hsupp 𝔠 (Or.inr h𝔠)
        exact ⟨h1, h2, h3.trans hlev⟩)
  have hE1 : |∑ y ∈ E, theta K 𝔞 aE y * indR 𝔞 PP y - M * AE * W|
      ≤ 2 ^ PP.card * (Ce * x ^ (1 - kap K)) := err_part h𝔞 hY PP aE herrS
  have hEbound : ∑ y ∈ E, theta K 𝔞 aE y * indR 𝔞 PP y
      ≤ ε₁ / 2 * (sieveV K 𝒬 * M) + ε₁ / 8 * (sieveV K 𝒬 * M) := by
    have h1 := (abs_le.1 hE1).2
    have h2 : M * AE * W ≤ ε₁ / 2 * (sieveV K 𝒬 * M) := by
      have h3 : AE ≤ ε₁ / 2 * sieveV K 𝒬' :=
        hiiiE.2.trans (mul_le_mul_of_nonneg_right hbε hV'0)
      calc M * AE * W ≤ M * (ε₁ / 2 * sieveV K 𝒬') * W :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hM0) hW0
        _ = ε₁ / 2 * (sieveV K 𝒬 * M) := by rw [hVeq]; ring
    have h4 : 2 ^ PP.card * (Ce * x ^ (1 - kap K)) ≤ ε₁ / 8 * (sieveV K 𝒬 * M) := by
      refine le_trans ?_ hsa
      have e4 : H ^ 4 = Real.log x ^ ((2 * K.degree + 1) * 4) := by rw [hHdef, ← pow_mul]
      rw [← e4]
      calc 2 ^ PP.card * (Ce * x ^ (1 - kap K)) ≤ H ^ 4 * (Ce * x ^ (1 - kap K)) :=
            mul_le_mul_of_nonneg_right h2PP (mul_nonneg hCe.le hxk0)
        _ = Ce * H ^ 4 * x ^ (1 - kap K) := by ring
    linarith
  -- the main part
  set η := φ - mixedEmbedding K.K t with hηdef
  have hφ' : mixedEmbedding K.K t + η = φ := by rw [hηdef]; abel
  set T₁ := typeISum K 𝔞 ⊤ Y η with hT₁
  set s : ℝ := 1 - 1 / (K.degree : ℝ) with hs
  have hs0 : 0 ≤ s := by rw [hs, sub_nonneg, div_le_one hd0]; exact hd1
  set X := x ^ s with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hx1 hs0
  set B := (2 * C5 + 1) * H ^ 2 * X with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hcopT : ∀ 𝔠 ∈ T, ∀ S ∈ PP.powerset, 𝔠 ≠ ⊥ ∧ IsCoprime (LemR.idl S) 𝔠 :=
    fun 𝔠 h𝔠 S hS => by
      obtain ⟨h1, h2, -⟩ := hTprop 𝔠 h𝔠
      exact ⟨h1, isCoprime_of_primes (hSnot S hS) h1 h2⟩
  have hmainEq : ∑ y ∈ E, ((theta K 𝔞 aP y * indR 𝔞 PP y : ℝ) : ℂ) * e y
      = ∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset, ((aP 𝔠 * (-1 : ℝ) ^ S.card : ℝ) : ℂ)
          * (typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ - 1) :=
    theta_indR_sum h𝔞 hY hTmem PP hcopT φ
  have hϱ : x ^ kap K * x ^ (1 / (4 * (K.degree : ℝ))) = rho K Y := by
    show _ = x ^ (1 / (K.degree : ℝ))
    rw [← Real.rpow_add hx0]
    congr 1
    unfold kap
    field_simp
    ring
  have e7 : H ^ 7 = Real.log x ^ ((2 * K.degree + 1) * 7) := by rw [hHdef, ← pow_mul]
  have hcls : ∀ 𝔠 ∈ T, ∀ S ∈ PP.powerset,
      ‖typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ - 1 - (if LemR.idl S ≤ 𝔣
          then T₁ / (((Ideal.absNorm (LemR.idl S) : ℝ) : ℂ) * ((Ideal.absNorm 𝔠 : ℝ) : ℂ))
          else 0)‖ ≤ B := by
    intro 𝔠 h𝔠 S hS
    obtain ⟨h𝔠0, h𝔠Q, h𝔠Δ⟩ := hTprop 𝔠 h𝔠
    have hne : LemR.idl S * 𝔠 ≠ ⊥ := mul_ne_zero (idl_ne_bot S) h𝔠0
    have hNe : (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ)
        = (Ideal.absNorm (LemR.idl S) : ℝ) * (Ideal.absNorm 𝔠 : ℝ) := by
      rw [map_mul]; push_cast; rfl
    have hNe1 : (1 : ℝ) ≤ Ideal.absNorm (LemR.idl S * 𝔠) := one_le_absNorm hne
    have hNeU : (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ) ≤ H ^ 4 * Δ := by
      rw [hNe]
      exact mul_le_mul (hNS S hS) h𝔠Δ (Nat.cast_nonneg _) (by positivity)
    have hsize : C5 * (Ideal.absNorm 𝔣 : ℝ) * H
        * (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ) ^ (1 / (K.degree : ℝ)) ≤ rho K Y := by
      have h1 : (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ) ^ (1 / (K.degree : ℝ)) ≤ H ^ 4 * Δ := by
        refine le_trans ?_ hNeU
        calc (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ) ^ (1 / (K.degree : ℝ))
            ≤ (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hNe1 (by rw [div_le_one hd0]; exact hd1)
          _ = _ := Real.rpow_one _
      refine size_aux hC50.le (by linarith) hNf hH1 (Real.rpow_nonneg (by linarith) _) h1
        hD₀0.le hxq0.le ?_ hϱ
      rw [e7]
      exact hpc
    obtain ⟨hno, hyes⟩ := h5 Y hY hbal _ hne t η H hH1 hη hsize
    rw [hφ'] at hno hyes
    have hu0 : 0 ≤ (x / (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ)) ^ s :=
      Real.rpow_nonneg (div_nonneg hx0.le (by linarith)) _
    have hu : (x / (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ)) ^ s ≤ X :=
      Real.rpow_le_rpow (div_nonneg hx0.le (by linarith)) (div_le_self hx0.le hNe1) hs0
    have hc𝔣 : IsCoprime 𝔣 𝔠 := isCoprime_of_primes hcop𝔣 h𝔠0 h𝔠Q
    by_cases hle : LemR.idl S ≤ 𝔣
    · rw [if_pos hle]
      have h1 : ‖typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ
            - T₁ / ((Ideal.absNorm (LemR.idl S * 𝔠) : ℝ) : ℂ)‖
          ≤ C5 * H * (1 + (x / (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ)) ^ s) :=
        hyes (Ideal.mul_le_left.trans hle)
      have hNeC : (((Ideal.absNorm (LemR.idl S * 𝔠) : ℝ)) : ℂ)
          = ((Ideal.absNorm (LemR.idl S) : ℝ) : ℂ) * ((Ideal.absNorm 𝔠 : ℝ) : ℂ) := by
        rw [hNe, Complex.ofReal_mul]
      rw [hNeC] at h1
      have h2 : typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ - 1
            - T₁ / (((Ideal.absNorm (LemR.idl S) : ℝ) : ℂ) * ((Ideal.absNorm 𝔠 : ℝ) : ℂ))
          = (typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ
            - T₁ / (((Ideal.absNorm (LemR.idl S) : ℝ) : ℂ) * ((Ideal.absNorm 𝔠 : ℝ) : ℂ))) - 1 := by
        ring
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      refine le_trans ?_ (cls_aux hC50.le hH0 hHH2 hH21 hX1 hu0 hu)
      linarith
    · rw [if_neg hle, sub_zero]
      have hnle : ¬ LemR.idl S * 𝔠 ≤ 𝔣 := fun h =>
        hle (Ideal.dvd_iff_le.1 (hc𝔣.dvd_of_dvd_mul_right (Ideal.dvd_iff_le.2 h)))
      have h1 : ‖typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ‖
          ≤ C5 * (Ideal.absNorm 𝔣 : ℝ) * (1 + (x / (Ideal.absNorm (LemR.idl S * 𝔠) : ℝ)) ^ s) :=
        hno hnle
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      refine le_trans ?_ (cls_aux hC50.le (by linarith) hNf hH21 hX1 hu0 hu)
      linarith
  set AP := ∑ 𝔠 ∈ T, aP 𝔠 / (Ideal.absNorm 𝔠 : ℝ) with hAP
  have hAPeq : ∑ᶠ 𝔠 : Ideal (𝓞 K.K), aP 𝔠 / (Ideal.absNorm 𝔠 : ℝ) = AP :=
    finsum_div_eq_sum hTmem
  set Ram := ∑ S ∈ PP.powerset.filter (fun S => LemR.idl S ≤ 𝔣),
    (-1 : ℝ) ^ S.card / (Ideal.absNorm (LemR.idl S) : ℝ) with hRam
  have hmp : ‖∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset, ((aP 𝔠 * (-1 : ℝ) ^ S.card : ℝ) : ℂ)
        * (typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ - 1) - T₁ * (AP : ℂ) * (Ram : ℂ)‖
      ≤ T.card * 2 ^ PP.card * B :=
    main_part T PP 𝔣 aP (fun 𝔠 => (ha 𝔠).1)
      (fun 𝔠 S => typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ) T₁ hcls
  have hRbound : (T.card : ℝ) * 2 ^ PP.card * B ≤ ε₁ / 8 * (sieveV K 𝒬 * M) := by
    have hcard : (T.card : ℝ) ≤ Cτ * Δ :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (hτ Δ hΔ1)
    refine le_trans ?_ hsb
    have e6 : H ^ 6 = Real.log x ^ ((2 * K.degree + 1) * 6) := by rw [hHdef, ← pow_mul]
    have exx : x ^ (1 / (4 * (K.degree : ℝ))) * X = x ^ (1 - kap K) := by
      rw [hX, ← Real.rpow_add hx0]
      congr 1
      rw [hs]
      unfold kap
      field_simp
      ring
    rw [← e6, ← exx]
    calc (T.card : ℝ) * 2 ^ PP.card * B ≤ (Cτ * Δ) * H ^ 4 * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcard h2PP (by positivity) (mul_nonneg hCτ.le hΔ0)) hB0
      _ = Cτ * D₀ * (2 * C5 + 1) * H ^ 6 * (x ^ (1 / (4 * (K.degree : ℝ))) * X) := by
          rw [hB, hΔ]; ring
  have hAP1 : |AP| ≤ 2 * sieveV K 𝒬' := by
    rw [← hAPeq]
    have h1 := hiiiP.1
    have h2 := hiiiP.2
    rw [abs_of_nonneg (hV'0.trans h1)]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hV'0)
    linarith
  have hRam1 : |Ram| ≤ W * min 1 (C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ)) := h7 PP 𝔣 h𝔣
  have hkey : ‖T₁‖ * min 1 (C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ)) ≤ ε₁ * m₀ * x / 32 := by
    obtain ⟨h6a, h6b⟩ := h6 Y hY hbal hx1 η
    by_cases hQ : (Ideal.absNorm 𝔣 : ℝ) ≤ max 1 (q ^ 2)
    · have hw : ∃ w : InfinitePlace K.K, max 1 k / Y w.embedding < normAtPlace w η := by
        by_contra hcon
        push Not at hcon
        exact hφ ⟨t, hQ, hcon⟩
      obtain ⟨w, hw⟩ := hw
      have hYw : 0 < Y w.embedding := hY.1 _
      have h1 : k < normAtPlace w η * Y w.embedding := by
        rw [div_lt_iff₀ hYw] at hw
        exact lt_of_le_of_lt (le_max_right _ _) hw
      have h2 := h6b H hH1 hη hpd w
      have h3 : ‖T₁‖ * k ≤ C6 * x :=
        le_trans (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)) h2
      have h4 : ‖T₁‖ ≤ ε₁ * m₀ * x / 32 := by
        have e : C6 * x = (ε₁ * m₀ * x / 32) * k := by rw [hk]; field_simp
        rw [e] at h3
        exact le_of_mul_le_mul_right h3 hk0
      calc ‖T₁‖ * min 1 (C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ)) ≤ ‖T₁‖ * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
        _ ≤ ε₁ * m₀ * x / 32 := by rw [mul_one]; exact h4
    · push Not at hQ
      have hq2 : q ^ 2 < (Ideal.absNorm 𝔣 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQ
      have hsq : q ≤ Real.sqrt (Ideal.absNorm 𝔣 : ℝ) := (Real.le_sqrt' hq0).2 hq2.le
      have h1 : C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ) ≤ C7 / q :=
        div_le_div_of_nonneg_left hC70.le hq0 hsq
      calc ‖T₁‖ * min 1 (C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ)) ≤ (C6 * x) * (C7 / q) :=
            mul_le_mul h6a ((min_le_right _ _).trans h1)
              (le_min zero_le_one (div_nonneg hC70.le (Real.sqrt_nonneg _))) (by positivity)
        _ = ε₁ * m₀ * x / 32 := by rw [hq]; field_simp
  have hmainB : ‖T₁ * (AP : ℂ) * (Ram : ℂ)‖ ≤ ε₁ / 16 * (sieveV K 𝒬 * M) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hmn0 : 0 ≤ min 1 (C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ)) :=
      le_min zero_le_one (div_nonneg hC70.le (Real.sqrt_nonneg _))
    calc ‖T₁‖ * |AP| * |Ram|
        ≤ ‖T₁‖ * (2 * sieveV K 𝒬') * (W * min 1 (C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAP1 (norm_nonneg _)) hRam1 (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hV'0))
      _ = 2 * (sieveV K 𝒬' * W) * (‖T₁‖ * min 1 (C7 / Real.sqrt (Ideal.absNorm 𝔣 : ℝ))) := by
          ring
      _ ≤ 2 * (sieveV K 𝒬' * W) * (ε₁ * m₀ * x / 32) :=
          mul_le_mul_of_nonneg_left hkey
            (mul_nonneg (by norm_num) (mul_nonneg hV'0 hW0))
      _ = ε₁ / 16 * (sieveV K 𝒬 * M) := by rw [hVeq, hMx]; ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hmain' : ‖∑ y ∈ E, ((theta K 𝔞 aP y * indR 𝔞 PP y : ℝ) : ℂ) * e y‖
      ≤ ε₁ / 8 * (sieveV K 𝒬 * M) + ε₁ / 16 * (sieveV K 𝒬 * M) := by
    rw [hmainEq]
    have h1 := norm_add_le
      (∑ 𝔠 ∈ T, ∑ S ∈ PP.powerset, ((aP 𝔠 * (-1 : ℝ) ^ S.card : ℝ) : ℂ)
        * (typeISum K 𝔞 (LemR.idl S * 𝔠) Y φ - 1) - T₁ * (AP : ℂ) * (Ram : ℂ))
      (T₁ * (AP : ℂ) * (Ram : ℂ))
    rw [sub_add_cancel] at h1
    linarith
  have efin : ε₁ * sieveV K 𝒬 * M = ε₁ / 8 * (sieveV K 𝒬 * M) + ε₁ / 16 * (sieveV K 𝒬 * M)
      + (ε₁ / 2 * (sieveV K 𝒬 * M) + ε₁ / 8 * (sieveV K 𝒬 * M))
      + 3 * ε₁ / 16 * (sieveV K 𝒬 * M) := by ring
  have hpos : 0 ≤ 3 * ε₁ / 16 * (sieveV K 𝒬 * M) := mul_nonneg (by positivity) hVM0
  rw [efin]
  linarith

/-- **Case (II) of the proof of `nc:eq:R2`** (items 5, 6, 7 of the proof of `nc:lem:R`), from
(P) `SplitPair`, (P) `SplitSieve` and (L) `VLower`. -/
theorem caseII {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hSP : SplitPair K) (hS : SplitSieve K 𝔞)
    (hV : VLower K) : LemR.CaseII K 𝔞 c :=
  caseII_of_items h𝔞 c hSP hS hV (classSums K h𝔞 c) (archSum K h𝔞 c) (ramanujanSum K)

/-- **Lemma `nc:lem:R` for balanced radii**, from (P) `SplitPair`, `Dichotomy` and (L)
`BlockMertens`, `VLower`. -/
theorem lemmaRBalanced_of_dichotomy {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hSP : SplitPair K)
    (hM : BlockMertens K) (hV : VLower K) (hD : Dichotomy K 𝔞 c) : LemmaRBalanced K 𝔞 c :=
  lemmaRBalanced_of_blocks K h𝔞 c hSP hM hV hD
    (caseII h𝔞 c hSP (splitSieve_of K hSP hM h𝔞) hV)

/-- **Lemma `nc:lem:R`** (`LemmaR` of `SettingStatements.lean`), from (P) `SplitPair`,
`Dichotomy` (Lemma `cm:lem:dich`) and (L) `BlockMertens`, `VLower`. -/
theorem lemmaR_of_dichotomy {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (hSP : SplitPair K) (hM : BlockMertens K)
    (hV : VLower K) (hD : Dichotomy K 𝔞 (balConst K)) : LemmaR K 𝔞 :=
  lemmaR_of_blocks K h𝔞 hSP hM hV hD
    (caseII h𝔞 (balConst K) hSP (splitSieve_of K hSP hM h𝔞) hV)

end

end CaseII
end PartIV
end ArithmeticRigidity
