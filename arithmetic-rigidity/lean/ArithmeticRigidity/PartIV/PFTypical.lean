/-
# Part IV, Proposition `nc:prop:F`, Steps 1-6: the chain of statements, and the combination

Paper: `hexagon/part4.tex`, lines 2541-2761.

## What is proved here

* `PF.propFTypical_of_steps :
    WithinPattern K 𝔞 → PatternCount K 𝔞 → PatternAverage K 𝔞 → FibF.PropFTypical K 𝔞`
  (the combination at the end of Step 6, lines 2755-2760), and
* `PF.propositionF_of_steps : … → FibreMajorant K 𝔞 CG → SplitMertens K → LemmaR K 𝔞 →
    PropositionF K 𝔞` (with Step 7 from `PFExceptional.lean`).
* The elementary ingredients: `combine` (the weighted-average estimate), `fibre_sum_split`
  (the fibre sum over the infinite fibre, which has finitely many nonzero terms, split by
  patterns), `rStar_split` (`r_*(ν) = ∑_π |Φ^π_ν/U¹|`), `finite_pats`, `pat_unit_mul`
  (`U¹` preserves patterns), `Typical.mono`.

## Definitions

* `pat K M d`: the pattern of `d` (exponents of `(d)` at the primes of `K` above `M`);
  `fibPat` (`Φ^π_ν`), `nOrb` (`|Φ^π_ν/U¹|`), `pats` (the patterns that occur in `Φ_ν`).
* `orbitSigma`, `orbitInt` (`I_π`): the integral of `H` against `σ_{∞,t}` times the invariant
  probability measures of the local orbits of `d_π` (in the adelic model of
  `SettingAdelic.lean`: `orbitMeasureP` of `orbitP (diagAP d)`, for every rational prime `p`;
  `toProb` makes the factors probability measures, as in `sigmaP`).
* `Typical K 𝔞 Ps k₁ ν`.

## The three remaining statements (all (P); the (L) inputs sit inside the first two)

| `Prop` | paper | content |
|---|---|---|
| `WithinPattern K 𝔞` | Steps 1, 3, 4, 5 (`nc:eq:xiavg`), 6 (lines 2729-2743) | for typical `ν` and each pattern `π`: `|(1/|Φ^π_ν/U¹|) ∑_{d ∈ Φ^π_ν} H(d/R, d) - I_π| ≤ ε` |
| `PatternCount K 𝔞` | Steps 2, 3, 5 (`nc:eq:patterns`) | for typical `ν`: `| |Φ^π_ν/U¹|/r_*(ν) - 1/n_π | ≤ η/n_π` |
| `PatternAverage K 𝔞` | Step 6 (lines 2745-2754) | `I_π` depends only on `π`, `|I_π| ≤ Λ`, and the average of the `I_π` is `Ψ_H(t_R(ν), ν)` |

Inside `WithinPattern`: (L) Hecke's theorem (H) for the Grössencharacters `ψ'` with arbitrary
infinity type, giving `nc:eq:Ppsi` (Step 3); (L) weak approximation (WA) and Hilbert 90 at the
places of `Σ_M` (density of `κ`, Step 1); (L) Pontryagin (P), Stone-Weierstrass (SW) (Step 4);
(P) `nc:eq:unfold`, `nc:eq:orth`, `nc:eq:approx`, `nc:eq:xiavg`. Inside `PatternCount`: (L) (H)
for the characters `χ` of `𝒢^{(M)}`, (P) Step 2 (from Lemma `nc:lem:fibre`(a), (b):
`PFHilbert.lean`) and `nc:eq:orth`. `PatternAverage` is a statement about the fibre measures
only (Definition `nc:def:fibre`, Lemma `cm:lem:local`(e), `nc:eq:sigmabox`), plus "every pattern
of the box occurs" (from `nc:eq:patterns`).

Not formalised as separate statements: the group `Γ_nc = Γ⁺/κ(U¹)`, its characters, the
periodisation `h_x` and the Hecke characters. They need `K_v`, `𝒪¹_{K,v}` for the primes `v ∣ M`
of `F`, which the adelic model of `SettingAdelic.lean` (grouped by rational primes, in
`ℤ`-basis coordinates) does not have; see ISSUE 3.

## ISSUES

1. **Critical reading of Steps 1-6 (lines 2541-2761): no step fails.** Checked in detail:
   * Step 1 (2545-2583): `𝖣 × Γ_f` is a fundamental domain of `κ(U¹)` because `U¹ → K¹_ℝ` is
     injective; `nc:eq:unfold` is used in Step 6 for `h₀(γ) = H((d_π/R)γ_∞, d_π γ_f)`, which has
     compact support because `t = t_R(ν) ∈ F_ℝ^∘` (`ν ≠ 0`), as the paper notes at line 2747.
     Density of `κ`: the image of a dense subgroup under the continuous surjection
     `u ↦ τu/u`, intersected with the open subgroup `𝖳₀`.
   * Step 2 (2585-2610): the class `g_π` exists for every pattern `π` of the box (not only for
     those that occur): with `d₀ ∈ Φ_ν` and `s_π ∈ K¹` of valuations `π_𝔭 - i_𝔭(d₀)` at the split
     `𝔭 ∣ M` (second claim of Step 1), `g_π = [(s_π)^{(M)} 𝔍'(i'(d₀))]`, where `(s_π)^{(M)}` is
     the part of `(s_π)` prime to `M`. `nc:eq:orth` is orthogonality on the finite group
     `𝒢^{(M)}` and the product formula `∑_{i' ∈ Box'} ψ(𝔍'(i')) = |Box'| ∏ E_𝔭(ψ)`.
   * Step 3 (2612-2636): `|E_𝔭(ψ)| ≤ √3/2` for `𝔭 ∈ 𝒫_ψ`, `e_𝔭 ≥ 1`: for `e_𝔭 = 1` it is
     `|1+z|/2 = √((1+Re z)/2) ≤ √3/2`; for `e_𝔭 ≥ 2`, `|1 - z| ≥ 1` gives `≤ 2/(e_𝔭+1) ≤ 2/3`.
     The constant `1/7`: `Re ψ(τ𝔓/𝔓)` has mean `0` over the split primes, so the density of
     `𝒫_ψ` among them is `≥ 1/3`, and `∑_{𝒫_ψ, N𝔭 ≤ y} 1/N𝔭 ≥ (1/6 - o(1)) log log y`.
   * Step 4 (2638-2701): `Z₀` is closed because "reduced" is the closed condition
     `‖p(w)‖_∞ ≤ C_Λ` and `|t_ρ| ≥ η₀` keeps `p` defined; `U₀` is finite because on `𝒦𝖣` the
     coordinates `|w_σ|` at the places that are not Euclidean are bounded below.
   * Step 5 (2703-2722): `r_*(ν) = ∑_π |Φ^π_ν/U¹|` over all `n_π` patterns of the box gives
     `|(1+ϑ_π η)/(1+ϑη) - 1| ≤ 2η/(1-η) ≤ 4η`.
   * Step 6 (2724-2761): the weights `|Φ^π_ν/U¹|/r_*(ν)` sum to `1`; this is `combine` here.
2. **`n_π`.** The paper's `n_π = ∏_{𝔭 ∣ M split}(e_𝔭+1)` is the number of patterns of the box.
   `PatternCount` and `PatternAverage` use the number of patterns that occur in `Φ_ν`
   (`(pats K 𝔞 M ν).ncard`); for typical `ν` the two are equal (line 2715). Likewise `pat`
   records the exponents at all primes above `M`, split or not, of `(d)` instead of
   `(d)𝔞⁻¹`: the same equivalence relation on `Φ_ν`.
3. **The adelic model.** `orbitInt` and `Psi` are defined through `haarOne`, `orbitMeasureP`,
   `sigmaP`, which are characterised, not constructed (`SettingAdelic.lean`); `WithinPattern`
   and `PatternAverage` are statements about these objects and need the facts about the model
   that the `Fib*` packages list as open (`HaarOneNeZero`, `SigmaLocMap`, …), and the
   decomposition of `𝔞 ⊗ ℤ_p` over the primes `v ∣ p` of `F`.
4. In `WithinPattern` the bound is `ε` (the paper: `ε/2 + 2η|Ξ₀|C_H`, then `k₁` large); in
   `PatternCount` it is `η/n_π` for an arbitrary `η > 0` (the paper: `4η/n_π` with
   `η = |𝒢^{(M)}|(√3/2)^{k₁}`).

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFHilbert
import ArithmeticRigidity.PartIV.PFExceptional
import ArithmeticRigidity.PartIV.GeoStep0Count

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace PF

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

/-! ## The combination at the end of Step 6, abstractly -/

/-- The estimate at the end of Step 6: weights `N_π/r` within `η/n` of `1/n`, pattern averages
`S_π/N_π` within `ε/2` of `J_π`, `|J_π| ≤ Λ`, and `∑ J_π = nΨ` give `|T/r - Ψ| ≤ ε`. -/
theorem combine {ι : Type*} (Pt : Finset ι) (S N J : ι → ℝ) {T r Ψ ε η Λ : ℝ} (hPt : Pt.Nonempty)
    (hT : T = ∑ π ∈ Pt, S π) (hr : r = ∑ π ∈ Pt, N π) (hN : ∀ π ∈ Pt, 0 ≤ N π)
    (h1 : ∀ π ∈ Pt, |S π / N π - J π| ≤ ε / 2)
    (h2 : ∀ π ∈ Pt, |N π / r - 1 / (Pt.card : ℝ)| ≤ η / (Pt.card : ℝ))
    (hη : 0 < η) (hη' : η ≤ 1 / 2) (hηΛ : η * Λ ≤ ε / 2) (hJ : ∀ π ∈ Pt, |J π| ≤ Λ)
    (h3 : ∑ π ∈ Pt, J π = (Pt.card : ℝ) * Ψ) : |T / r - Ψ| ≤ ε := by
  set n : ℝ := (Pt.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hPt.card_pos
  have hw : ∀ π ∈ Pt, 0 < N π / r := by
    intro π hπ
    have h := (abs_le.1 (h2 π hπ)).1
    have : 0 < 1 / n - η / n := by
      rw [← sub_div]; exact div_pos (by linarith) hn0
    linarith
  obtain ⟨π₀, hπ₀⟩ := hPt
  have hr0 : 0 < r := by
    by_contra hcon
    have := div_nonpos_of_nonneg_of_nonpos (hN π₀ hπ₀) (not_lt.1 hcon)
    linarith [hw π₀ hπ₀]
  have hNpos : ∀ π ∈ Pt, 0 < N π := by
    intro π hπ
    have := hw π hπ
    rcases (hN π hπ).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_div] at this; exact absurd this (lt_irrefl _)
  have hsumw : ∑ π ∈ Pt, N π / r = 1 := by
    rw [← Finset.sum_div, ← hr, div_self hr0.ne']
  have hdecomp : T / r - Ψ = ∑ π ∈ Pt, N π / r * (S π / N π - J π)
      + ∑ π ∈ Pt, (N π / r - 1 / n) * J π := by
    have e1 : ∑ π ∈ Pt, N π / r * (S π / N π - J π)
        = T / r - ∑ π ∈ Pt, N π / r * J π := by
      rw [hT, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have := (hNpos π hπ).ne'
      field_simp
    have e2 : ∑ π ∈ Pt, (N π / r - 1 / n) * J π = ∑ π ∈ Pt, N π / r * J π - Ψ := by
      have : ∑ π ∈ Pt, (N π / r - 1 / n) * J π
          = ∑ π ∈ Pt, N π / r * J π - 1 / n * ∑ π ∈ Pt, J π := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun π _ => by ring
      rw [this, h3]
      field_simp
    rw [e1, e2]; ring
  rw [hdecomp]
  have b1 : |∑ π ∈ Pt, N π / r * (S π / N π - J π)| ≤ ε / 2 := by
    calc |∑ π ∈ Pt, N π / r * (S π / N π - J π)|
        ≤ ∑ π ∈ Pt, |N π / r * (S π / N π - J π)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ π ∈ Pt, N π / r * (ε / 2) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          rw [abs_mul, abs_of_pos (hw π hπ)]
          exact mul_le_mul_of_nonneg_left (h1 π hπ) (hw π hπ).le
      _ = ε / 2 := by rw [← Finset.sum_mul, hsumw, one_mul]
  have b2 : |∑ π ∈ Pt, (N π / r - 1 / n) * J π| ≤ ε / 2 := by
    calc |∑ π ∈ Pt, (N π / r - 1 / n) * J π|
        ≤ ∑ π ∈ Pt, |(N π / r - 1 / n) * J π| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _π ∈ Pt, η / n * Λ := by
          refine Finset.sum_le_sum fun π hπ => ?_
          rw [abs_mul]
          exact mul_le_mul (h2 π hπ) (hJ π hπ) (abs_nonneg _) (div_nonneg hη.le hn0.le)
      _ = η * Λ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hn]
          field_simp
      _ ≤ ε / 2 := hηΛ
  calc |_ + _| ≤ _ := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add b1 b2
    _ = ε := by ring


/-! ## Patterns -/

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The **pattern** of `d` (Step 2): the exponents of the ideal `(d)` at the primes of `K`
dividing `M`. (The paper records the exponent of `τ𝔓` in `(d)𝔞⁻¹` at the split `𝔭 ∣ M`; this
differs by the constants `v_𝔓(𝔞)`, and at the primes that do not split the exponent is the same
for all `d ∈ Φ_ν`. So two elements of `Φ_ν` have the same pattern in the paper's sense iff they
have the same `pat`.) -/
def pat (M : ℕ) (d : K.K) : PrimeK K → ℤ := fun 𝔓 =>
  if ((M : ℕ) : 𝓞 K.K) ∈ 𝔓.asIdeal then
    FractionalIdeal.count K.K 𝔓 (FractionalIdeal.spanSingleton (𝓞 K.K)⁰ d) else 0

theorem spanSingleton_unit_mul (u : (𝓞 K.K)ˣ) (d : K.K) :
    FractionalIdeal.spanSingleton (𝓞 K.K)⁰ (((u : 𝓞 K.K) : K.K) * d)
      = FractionalIdeal.spanSingleton (𝓞 K.K)⁰ d := by
  have h1 : FractionalIdeal.spanSingleton (𝓞 K.K)⁰ (((u : 𝓞 K.K) : K.K)) = 1 := by
    have := FractionalIdeal.coeIdeal_span_singleton (S := (𝓞 K.K)⁰) (P := K.K) (u : 𝓞 K.K)
    rw [Ideal.span_singleton_eq_top.2 u.isUnit, FractionalIdeal.coeIdeal_top] at this
    exact this.symm
  rw [map_mul, h1, one_mul]

/-- `U¹` (indeed `𝒪_K^×`) preserves patterns. -/
theorem pat_unit_mul (M : ℕ) (u : (𝓞 K.K)ˣ) (d : K.K) :
    pat K M (((u : 𝓞 K.K) : K.K) * d) = pat K M d := by
  unfold pat; rw [spanSingleton_unit_mul]

theorem pat_eq_of_orbit_eq (M : ℕ) {d d' : K.K} (h : orbitU1 K d = orbitU1 K d') :
    pat K M d = pat K M d' := by
  have : d ∈ orbitU1 K d' := h ▸ (⟨1, (U1 K).one_mem, by simp⟩ : d ∈ orbitU1 K d)
  obtain ⟨u, -, rfl⟩ := this
  exact pat_unit_mul K M u d'

/-- `Φ^π_ν`, as a subset of the subtype `𝔞`. -/
def fibPat (M : ℕ) (ν : K.F) (π : PrimeK K → ℤ) :=
  {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν ∧ pat K M (d : K.K) = π}

/-- `|Φ^π_ν / U¹|`. -/
def nOrb (M : ℕ) (ν : K.F) (π : PrimeK K → ℤ) : ℕ :=
  Set.ncard {o : Set K.K | ∃ d ∈ fibre K 𝔞 ν, pat K M d = π ∧ o = orbitU1 K d}

/-- The patterns that occur in `Φ_ν`. -/
def pats (M : ℕ) (ν : K.F) : Set (PrimeK K → ℤ) := pat K M '' fibre K 𝔞 ν

/-- The product of `σ_{∞,t}`, `t = t_R(N d)`, and of the invariant probability measures of the
orbits `d 𝒪¹_{K,p}` (Step 6: the measure whose integral is `I_π`, for `d = d_π`). -/
def orbitSigma (R : (K.K →+* ℂ) → ℝ) (d : 𝔞) : Measure (G K 𝔞) :=
  (sigmaInf K (typeAt K R (relNorm K (d : K.K)))).prod
    (Measure.infinitePi fun p : Nat.Primes =>
      toProb (orbitMeasureP K 𝔞 p (orbitP K 𝔞 p (diagAP K 𝔞 p d))))

/-- `I_π = ∫ H d(σ_{∞,t} × ∏_v (orbit measure of d_π at v))` (Step 6). -/
def orbitInt (H : G K 𝔞 → ℝ) (R : (K.K →+* ℂ) → ℝ) (d : 𝔞) : ℝ :=
  ∫ y, H y ∂(orbitSigma K 𝔞 R d)

/-- `ν` is typical for the thick sets `Ps` and `k₁`. -/
def Typical (Ps : Finset (Set (PrimeF K))) (k₁ : ℕ) (ν : K.F) : Prop :=
  ∀ P ∈ Ps, ν ∉ FibF.fewDiv K 𝔞 P k₁

variable {K 𝔞}

theorem fewDiv_mono (P : Set (PrimeF K)) {k k' : ℕ} (h : k' ≤ k) :
    FibF.fewDiv K 𝔞 P k' ⊆ FibF.fewDiv K 𝔞 P k :=
  fun _ hν => ⟨hν.1, fun ⟨T, hT, hT'⟩ => hν.2 ⟨T, h.trans hT, hT'⟩⟩

theorem Typical.mono {Ps Ps' : Finset (Set (PrimeF K))} {k k' : ℕ} {ν : K.F}
    (h : Typical K 𝔞 Ps k ν) (hP : Ps' ⊆ Ps) (hk : k' ≤ k) : Typical K 𝔞 Ps' k' ν :=
  fun P hP' hν => h P (hP hP') (fewDiv_mono P hk hν)

/-! ## The three statements -/

variable (K 𝔞)

/-- **(P) Steps 1, 3, 4, 5 (`nc:eq:xiavg`) and the first half of Step 6** of the proof of
Proposition `nc:prop:F`: equidistribution in `Γ_nc` of the orbits of one pattern. For
`M, H, ε, η₀` there are finitely many thick sets and `k₁` such that for all radii `R`, all
typical `ν` with `t_R(ν) ∈ 𝔗_9^{η₀}` and every `d₀ ∈ Φ_ν` with pattern `π`:
`|(1/|Φ^π_ν/U¹|) ∑_{d ∈ Φ^π_ν} H(d/R, d) - I_π| ≤ ε`.
(Paper: the bound is `ε/2 + 2η|Ξ₀|C_H`; inputs: the group `Γ_nc` and `nc:eq:unfold` (Step 1),
Hecke's theorem for the Grössencharacters `ψ'` and `nc:eq:Ppsi` (Step 3, (L)), the compactness
of `{h_x : x ∈ Z₀}` and Stone-Weierstrass (`nc:eq:approx`, Step 4), `nc:eq:orth` and
`nc:eq:xiavg` (Steps 2, 5).) -/
def WithinPattern : Prop :=
  ∀ (M : ℕ) (H : G K 𝔞 → ℝ) (ε η₀ : ℝ), 1 ≤ M → Continuous H → LevelFn K 𝔞 M H →
    SuppInBox K 𝔞 3 H → 0 < ε → 0 < η₀ → η₀ < 1 →
    ∃ (Ps : Finset (Set (PrimeF K))) (k₁ : ℕ), (∀ P ∈ Ps, FibF.IsThick K P) ∧
      ∀ (R : (K.K →+* ℂ) → ℝ) (ν : n0 K 𝔞), IsRadii K.K R → (ν : K.F) ∈ normSetA K 𝔞 →
        Typical K 𝔞 Ps k₁ ν → typeAt K R ν ∈ typeBoxAway K 9 η₀ →
        ∀ d₀ : 𝔞, (d₀ : K.K) ∈ fibre K 𝔞 ν →
          |(∑ᶠ d ∈ fibPat K 𝔞 M ν (pat K M (d₀ : K.K)), H (emb K 𝔞 R d))
              / nOrb K 𝔞 M ν (pat K M (d₀ : K.K)) - orbitInt K 𝔞 H R d₀| ≤ ε

/-- **(P) `nc:eq:patterns`** (Steps 2, 3 and 5): for `M ≥ 1` and `η > 0` there are finitely
many thick sets and `k₁` such that for every typical `ν ∈ 𝒩_𝔞` and every pattern `π` that occurs,
`| |Φ^π_ν/U¹| / r_*(ν) - 1/n_π | ≤ η/n_π`, where `n_π` is the number of patterns that occur.
(Paper: `4η/n_π` with `η = |𝒢^{(M)}|(√3/2)^{k₁}`, and `n_π = ∏_{𝔭 ∣ M split}(e_𝔭+1)`, the number
of all patterns in the box; by `nc:eq:patterns` itself every pattern of the box occurs when
`η ≤ 1/2`, so the two numbers agree for typical `ν`.) -/
def PatternCount : Prop :=
  ∀ (M : ℕ) (η : ℝ), 1 ≤ M → 0 < η →
    ∃ (Ps : Finset (Set (PrimeF K))) (k₁ : ℕ), (∀ P ∈ Ps, FibF.IsThick K P) ∧
      ∀ ν : K.F, ν ∈ normSetA K 𝔞 → Typical K 𝔞 Ps k₁ ν → ∀ π ∈ pats K 𝔞 M ν,
        |(nOrb K 𝔞 M ν π : ℝ) / rStar K 𝔞 ν - 1 / ((pats K 𝔞 M ν).ncard : ℝ)|
          ≤ η / ((pats K 𝔞 M ν).ncard : ℝ)

/-- **(P) Step 6, second half**: the integral `I_π` depends only on the pattern, is bounded by
`Λ_3(η₀) ‖H‖_∞` (`nc:eq:sigmabox`), and the average of the `I_π` over all patterns is
`Ψ_H(t_R(ν), ν)` (Definition `nc:def:fibre`: `σ_{v,δ_v}` is the equal-weight average over the
orbits of `𝒪¹_{K,v}`, and the patterns correspond to the choices of one orbit at each split
`v ∣ M`). Typicality enters only through "every pattern of the box occurs in `Φ_ν`". -/
def PatternAverage : Prop :=
  ∀ (M : ℕ) (H : G K 𝔞 → ℝ) (η₀ : ℝ), 1 ≤ M → Continuous H → LevelFn K 𝔞 M H →
    SuppInBox K 𝔞 3 H → 0 < η₀ → η₀ < 1 →
    ∃ (Λ : ℝ) (Ps : Finset (Set (PrimeF K))) (k₁ : ℕ), 0 ≤ Λ ∧ (∀ P ∈ Ps, FibF.IsThick K P) ∧
      ∀ (R : (K.K →+* ℂ) → ℝ) (ν : n0 K 𝔞), IsRadii K.K R → (ν : K.F) ∈ normSetA K 𝔞 →
        Typical K 𝔞 Ps k₁ ν → typeAt K R ν ∈ typeBoxAway K 9 η₀ →
        ∃ J : (PrimeK K → ℤ) → ℝ,
          (∀ d₀ : 𝔞, (d₀ : K.K) ∈ fibre K 𝔞 ν → orbitInt K 𝔞 H R d₀ = J (pat K M (d₀ : K.K))) ∧
          (∀ π, |J π| ≤ Λ) ∧
          ∑ᶠ π ∈ pats K 𝔞 M ν, J π
            = ((pats K 𝔞 M ν).ncard : ℝ) * Psi K 𝔞 H (typeOf K 𝔞 R ν)


/-! ## The elementary link: the three statements give `PropFTypical` -/

variable {K 𝔞}

/-- The fibre sum has finitely many nonzero terms (`H` vanishes outside `𝔅_3 × 𝔞̂`). -/
theorem finite_support_fibre {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {H : G K 𝔞 → ℝ}
    (hsupp : SuppInBox K 𝔞 3 H) (p : 𝔞 → Prop) :
    ({d : 𝔞 | p d} ∩ Function.support fun d : 𝔞 => H (emb K 𝔞 R d)).Finite := by
  have h := Sieve.finite_modelSetK K 𝔞 (fun σ => 3 * R σ)
  refine (h.preimage (Subtype.val_injective.injOn)).subset ?_
  rintro d ⟨-, hd⟩
  by_contra hcon
  apply hd
  apply hsupp
  intro hbox
  apply hcon
  refine ⟨d.2, fun w => ?_⟩
  have h2 : normAtPlace w (divR K R (mixedEmbedding K.K (d : K.K))) ≤ 3 := hbox w
  rwa [Geo.normAtPlace_divR hR, div_le_iff₀ (hR.1 _)] at h2

/-- The fibre sum, split by patterns. -/
theorem fibre_sum_split {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {H : G K 𝔞 → ℝ}
    (hsupp : SuppInBox K 𝔞 3 H) (M : ℕ) (ν : K.F) (Pt : Finset (PrimeK K → ℤ))
    (hPt : ∀ d ∈ fibre K 𝔞 ν, pat K M d ∈ Pt) :
    ∑ᶠ d ∈ {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν}, H (emb K 𝔞 R d)
      = ∑ π ∈ Pt, ∑ᶠ d ∈ fibPat K 𝔞 M ν π, H (emb K 𝔞 R d) := by
  set f : 𝔞 → ℝ := fun d => H (emb K 𝔞 R d) with hf
  set A := {d : 𝔞 | (d : K.K) ∈ fibre K 𝔞 ν} with hA
  have hfin : (A ∩ Function.support f).Finite :=
    finite_support_fibre hR hsupp fun d : 𝔞 => (d : K.K) ∈ fibre K 𝔞 ν
  set F := hfin.toFinset with hF
  have e1 : ∑ᶠ d ∈ A, f d = ∑ d ∈ F, f d := by
    refine finsum_mem_eq_sum_of_inter_support_eq f ?_
    ext d
    simp only [hF, Set.Finite.coe_toFinset, Set.mem_inter_iff]
    tauto
  have e2 : ∀ π, ∑ᶠ d ∈ fibPat K 𝔞 M ν π, f d
      = ∑ d ∈ F.filter (fun d : 𝔞 => pat K M (d : K.K) = π), f d := by
    intro π
    refine finsum_mem_eq_sum_of_inter_support_eq f ?_
    ext d
    simp only [hF, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨⟨a, c⟩, b⟩, c⟩, fun ⟨⟨⟨a, _⟩, b⟩, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  rw [e1, Finset.sum_congr rfl fun π _ => e2 π]
  exact (Finset.sum_fiberwise_of_maps_to (g := fun d : 𝔞 => pat K M (d : K.K))
    (fun d hd => hPt _ ((hfin.mem_toFinset.1 hd).1)) f).symm

/-- `r_*(ν) = ∑_π |Φ^π_ν/U¹|`. -/
theorem rStar_split (M : ℕ) (ν : K.F) (Pt : Finset (PrimeK K → ℤ))
    (hPt : ∀ d ∈ fibre K 𝔞 ν, pat K M d ∈ Pt) :
    rStar K 𝔞 ν = ∑ π ∈ Pt, nOrb K 𝔞 M ν π := by
  have hO : {o : Set K.K | ∃ d ∈ fibre K 𝔞 ν, o = orbitU1 K d}.Finite := Geo.fibreFinite K 𝔞 ν
  set O := hO.toFinset with hOdef
  set Q : (PrimeK K → ℤ) → Finset (Set K.K) := fun π =>
    O.filter (fun o => ∃ d ∈ fibre K 𝔞 ν, pat K M d = π ∧ o = orbitU1 K d) with hQ
  have hn : ∀ π, nOrb K 𝔞 M ν π = (Q π).card := by
    intro π
    unfold nOrb
    rw [← Set.ncard_coe_finset]
    congr 1
    ext o
    simp only [hQ, hOdef, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd, hπ, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, d, hd, hπ, rfl⟩
    · rintro ⟨-, h⟩
      exact h
  have hunion : O = Pt.biUnion Q := by
    ext o
    simp only [hQ, hOdef, Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨pat K M d, hPt d hd, ⟨d, hd, rfl⟩, d, hd, rfl, rfl⟩
    · rintro ⟨π, -, h, -⟩
      exact h
  have hdisj : (Pt : Set (PrimeK K → ℤ)).PairwiseDisjoint Q := by
    intro π _ π' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro o ho ho'
    obtain ⟨-, d, -, hπ, rfl⟩ := Finset.mem_filter.1 ho
    obtain ⟨-, d', -, hπ', h⟩ := Finset.mem_filter.1 ho'
    exact hne (by rw [← hπ, ← hπ', pat_eq_of_orbit_eq K M h])
  unfold rStar
  rw [Set.ncard_eq_toFinset_card _ hO, ← hOdef, hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun π _ => (hn π).symm

theorem finite_pats (M : ℕ) (ν : K.F) : (pats K 𝔞 M ν).Finite := by
  have hO : {o : Set K.K | ∃ d ∈ fibre K 𝔞 ν, o = orbitU1 K d}.Finite := Geo.fibreFinite K 𝔞 ν
  set q : Set K.K → (PrimeK K → ℤ) := fun o =>
    if h : ∃ d, o = orbitU1 K d then pat K M h.choose else 0 with hq
  refine (hO.image q).subset ?_
  rintro _ ⟨d, hd, rfl⟩
  refine ⟨orbitU1 K d, ⟨d, hd, rfl⟩, ?_⟩
  have h : ∃ d', orbitU1 K d = orbitU1 K d' := ⟨d, rfl⟩
  simp only [hq, dite_true, h]
  exact (pat_eq_of_orbit_eq K M h.choose_spec).symm

variable (K 𝔞)

/-- **Steps 1-6 of the proof of Proposition `nc:prop:F`** from the three statements
`WithinPattern`, `PatternCount`, `PatternAverage`: the combination at the end of Step 6. -/
theorem propFTypical_of_steps (hW : WithinPattern K 𝔞) (hC : PatternCount K 𝔞)
    (hA : PatternAverage K 𝔞) : FibF.PropFTypical K 𝔞 := by
  intro M H ε η₀ hM hH hlev hsupp hε hη hη1
  obtain ⟨Λ, Ps₃, k₃, hΛ, hth₃, h3⟩ := hA M H η₀ hM hH hlev hsupp hη hη1
  obtain ⟨Ps₁, k₁, hth₁, h1⟩ := hW M H (ε / 2) η₀ hM hH hlev hsupp (half_pos hε) hη hη1
  set η : ℝ := min (1 / 2) (ε / (2 * (Λ + 1))) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1 / 2 := min_le_left _ _
  have hηΛ : η * Λ ≤ ε / 2 := by
    have h : η ≤ ε / (2 * (Λ + 1)) := min_le_right _ _
    calc η * Λ ≤ ε / (2 * (Λ + 1)) * Λ := mul_le_mul_of_nonneg_right h hΛ
      _ = ε / 2 * (Λ / (Λ + 1)) := by field_simp
      _ ≤ ε / 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = ε / 2 := mul_one _
  obtain ⟨Ps₂, k₂, hth₂, h2⟩ := hC M η hM hη0
  refine ⟨Ps₁ ∪ Ps₂ ∪ Ps₃, max k₁ (max k₂ k₃), ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_union.1 hP with hP | hP
    · rcases Finset.mem_union.1 hP with hP | hP
      · exact hth₁ P hP
      · exact hth₂ P hP
    · exact hth₃ P hP
  intro R ν hR hν htyp htype
  have htyp' : Typical K 𝔞 (Ps₁ ∪ Ps₂ ∪ Ps₃) (max k₁ (max k₂ k₃)) (ν : K.F) := htyp
  have typ1 : Typical K 𝔞 Ps₁ k₁ (ν : K.F) :=
    htyp'.mono (Finset.subset_union_left.trans Finset.subset_union_left) (le_max_left _ _)
  have typ2 : Typical K 𝔞 Ps₂ k₂ (ν : K.F) :=
    htyp'.mono (Finset.subset_union_right.trans Finset.subset_union_left)
      ((le_max_left _ _).trans (le_max_right _ _))
  have typ3 : Typical K 𝔞 Ps₃ k₃ (ν : K.F) :=
    htyp'.mono Finset.subset_union_right ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := h3 R ν hR hν typ3 htype
  have hfin := finite_pats (𝔞 := 𝔞) M (ν : K.F)
  set Pt := hfin.toFinset with hPt
  have hmem : ∀ d ∈ fibre K 𝔞 (ν : K.F), pat K M d ∈ Pt := fun d hd =>
    hfin.mem_toFinset.2 ⟨d, hd, rfl⟩
  have hcard : ((pats K 𝔞 M (ν : K.F)).ncard : ℝ) = (Pt.card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  refine combine Pt (fun π => ∑ᶠ d ∈ fibPat K 𝔞 M (ν : K.F) π, H (emb K 𝔞 R d))
    (fun π => (nOrb K 𝔞 M (ν : K.F) π : ℝ)) J ?_ (fibre_sum_split hR hsupp M _ Pt hmem) ?_
    (fun π _ => Nat.cast_nonneg _) ?_ ?_ hη0 hη' hηΛ (fun π _ => hJ2 π) ?_
  · obtain ⟨y, hy, -, hyν⟩ := hν
    exact ⟨_, hmem y ⟨hy, hyν⟩⟩
  · rw [rStar_split M (ν : K.F) Pt hmem]; push_cast; rfl
  · intro π hπ
    obtain ⟨d, hd, rfl⟩ := hfin.mem_toFinset.1 hπ
    have := h1 R ν hR hν typ1 htype ⟨d, hd.1⟩ hd
    rwa [hJ1 ⟨d, hd.1⟩ hd] at this
  · intro π hπ
    have := h2 (ν : K.F) hν typ2 π (hfin.mem_toFinset.1 hπ)
    rwa [hcard] at this
  · rw [← hcard, ← hJ3, finsum_mem_eq_finite_toFinset_sum _ hfin]


/-- **Proposition `nc:prop:F`** from the three statements of Steps 1-6 and the hypotheses of the
sieve section (Step 7 is proved in `PFExceptional.lean`). -/
theorem propositionF_of_steps {CG : ℝ} (hCG : 0 ≤ CG) (hW : WithinPattern K 𝔞)
    (hC : PatternCount K 𝔞) (hA : PatternAverage K 𝔞) (hMaj : Sieve.FibreMajorant K 𝔞 CG)
    (hM : Sieve.SplitMertens K) (hLR : LemmaR K 𝔞) : PropositionF K 𝔞 :=
  FibF.propositionF_of K 𝔞 (propFTypical_of_steps K 𝔞 hW hC hA)
    (propFExceptional hCG hMaj hM hLR)

end
end PF
end PartIV
end ArithmeticRigidity
