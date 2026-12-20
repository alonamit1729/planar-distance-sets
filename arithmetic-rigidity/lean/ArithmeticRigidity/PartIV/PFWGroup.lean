/-
# Part IV, Proposition `nc:prop:F`: the group `Γ⁺`, the map `κ`, and the statements of
Steps 1, 3, 4, 5, completion-free (in the `ℤ_p`-model)

Paper: `hexagon/part4.tex`, lines 2541-2722.

## Definitions

* `GamF K 𝔞 M hM = ∏_{p ∣ M} 𝒪¹_{K,p}` (`Loc.GU`, compact), `GamP = K¹_ℝ × GamF` (`Γ⁺`;
  `HaarOne.G1` is `K¹_ℝ`). The paper's `Γ_f` is the finite quotient of `GamF` modulo
  `1 + M𝒪_{K,v}`; functions of level `M` and the characters of the paper's `Γ⁺` are functions
  and characters of `GamP`, so nothing is lost (see ISSUES 1).
* `K1M K M` (`K^{1,(M)}`), `UnitAt p s`.
* `kap K 𝔞 M hM : K → Γ⁺` (`κ`): `kapInf` (the embeddings; `1` if `N s ≠ 1`) and `kapP`
  (multiplication by `s` on `𝔞_p` as an element of `GU`; `1` if there is none). For
  `s ∈ K^{1,(M)}` these are the intended values: `PFW.kapP_spec`, `PFW.kapInf_coe`
  (`PFWWithin.lean`).
* `NcChar`: the continuous characters of `Γ⁺` trivial on `κ(U¹)` (the characters of `Γ_nc`).
* `haarG1` (`Haar¹` on the group `K¹_ℝ`), `gamPlus` (`γ⁺`), `domU1` (`𝖣`), `intNc`
  (`∫_{Γ_nc} h := ∫_{𝖣 × Γ_f} h dγ⁺`, as in the paper's description of the Haar measure of
  `Γ_nc`), `h0`, `hper` (`h_𝗑`).

## Statements (`def … : Prop`)

| `Prop` | kind | paper |
|---|---|---|
| `HeckeThick K 𝔞` | (L) | Hecke's theorem (H) in the form `nc:eq:Ppsi`, first inequality (Step 3) |
| `XiAvg K 𝔞`, `XiAvgStep K 𝔞 := HeckeThick → XiAvg` | (P) | `nc:eq:xiavg` (Step 5; uses `nc:eq:orth`, the bounds on `E_𝔭`, the extension `ξ̃`, density of `κ`) |
| `Unfold K 𝔞` | (P) | `nc:eq:unfold` (Step 1) |
| `Approx K 𝔞` | (P) | `nc:eq:approx` (Step 4; inputs (L): Pontryagin, Stone-Weierstrass) |

## ISSUES

1. `Γ_f` is not reduced modulo `M` here, so `NcChar` contains characters of conductor `M^k`.
   The statements remain true: a continuous character of the profinite group `GamF` factors
   through a finite quotient, `ψ'` of Step 3 is then a Grössencharacter modulo `M^k`, and "prime
   to `M`" and "prime to `M^k`" are the same; the density of `κ(K^{1,(M)})` (Step 1) is proved
   in the paper for `𝖳₀ = K¹_ℝ × ∏_v 𝒪¹_{K,v}`, which is this `Γ⁺`.
2. `Approx` is stated for all `𝗑 = (w, c)` with `𝐍(w) ∈ 𝔗_9^{η₀}`, not only for reduced `w`
   (the paper's `Z₀`). Since `h_{𝗑u} = h_𝗑` for `u ∈ U¹` and every `w` has a reduced translate,
   it is the same family of functions. This avoids choosing `d_π` with `d_π/R` reduced in
   Step 6.
3. In `HeckeThick` the character `ψ` is defined on all invertible fractional ideals (a
   character of `𝒥^{(M)}` extends); only its restriction to `𝒥^{(M)}` enters.
4. Critical reading of Steps 1, 3, 4, 5: no step fails (see also `PFTypical.lean`, ISSUES 1).
-/
import ArithmeticRigidity.PartIV.PFWAverage

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal

namespace ArithmeticRigidity
namespace PartIV
namespace PFW

open PartIII PF FibP FibM Loc PartII.Fibres HaarOne

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## The group `Γ⁺` and the map `κ` (Step 1), in the `ℤ_p`-model -/

/-- `Γ_f`, without the reduction modulo `M`: the product over `p ∣ M` of the compact groups
`𝒪¹_{K,p} = ∏_{v ∣ p} 𝒪¹_{K,v}` (`Loc.GU`). -/
abbrev GamF (M : ℕ) (hM : 1 ≤ M) : Type :=
  ∀ p : primesDvd M hM, GU K 𝔞 (p : Nat.Primes)

/-- `Γ⁺ = K¹_ℝ × Γ_f`. -/
abbrev GamP (M : ℕ) (hM : 1 ≤ M) : Type := G1 K × GamF K 𝔞 M hM

variable {K 𝔞}

/-- `s` is a unit at all primes of `K` above the rational prime `p`. -/
def UnitAt (p : ℕ) (s : K.K) : Prop :=
  ∀ v : PrimeK K, ((p : ℕ) : 𝓞 K.K) ∈ v.asIdeal →
    FractionalIdeal.count K.K v (FractionalIdeal.spanSingleton (𝓞 K.K)⁰ s) = 0

/-- `K^{1,(M)}`: the elements of `K` of relative norm `1` that are units at the primes above
`M`. -/
def K1M (K : CField) (M : ℕ) : Set K.K :=
  {s | relNorm K s = 1 ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ M → UnitAt (K := K) q s}

variable (K 𝔞)

/-- The archimedean component of `κ`: `s ↦ (σ s)_σ ∈ K¹_ℝ` (`1` if `N s ≠ 1`). -/
def kapInf (s : K.K) : G1 K :=
  if h : relNorm K s = 1 then
    ⟨mixedEmbedding K.K s, by
      show normInf K _ = 1
      rw [normInf_mixedEmbedding, h, map_one]⟩
  else 1

/-- The component at `p` of `κ`: multiplication by `s` on `𝔞_p`, as an element of the group
`𝒪¹_{K,p}` (`1` if multiplication by `s` is not given by an element of this group). -/
def kapP (p : ℕ) [Fact p.Prime] (s : K.K) : GU K 𝔞 p :=
  if h : ∃ g : GU K 𝔞 p, ∀ y y' : 𝔞, (y' : K.K) = s * y →
      actGU K 𝔞 p (diagAP K 𝔞 p y) g = diagAP K 𝔞 p y'
  then h.choose else 1

/-- `κ : K^{1,(M)} → Γ⁺` (Step 1), extended by junk values to `K`. -/
def kap (M : ℕ) (hM : 1 ≤ M) (s : K.K) : GamP K 𝔞 M hM :=
  (kapInf K s, fun p => kapP K 𝔞 (p : Nat.Primes) s)

/-- The continuous characters of `Γ⁺` that are trivial on `κ(U¹)`: the characters of
`Γ_nc = Γ⁺/κ(U¹)`. -/
def NcChar (M : ℕ) (hM : 1 ≤ M) : Type :=
  {ξ : ContinuousMonoidHom (GamP K 𝔞 M hM) Circle //
    ∀ u ∈ U1 K, ξ (kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) = 1}

/-- The trivial character. -/
def ncOne (M : ℕ) (hM : 1 ≤ M) : NcChar K 𝔞 M hM := ⟨1, fun _ _ => rfl⟩

/-! ## The measure `γ⁺` and the integral over `Γ_nc` -/

/-- `Haar¹` as a measure on the group `K¹_ℝ`. -/
def haarG1 : Measure (G1 K) := (haarOne K).comap Subtype.val

/-- `γ⁺ = Haar¹ × ∏_{p ∣ M} Haar(𝒪¹_{K,p})` on `Γ⁺`. -/
def gamPlus (M : ℕ) (hM : 1 ≤ M) : Measure (GamP K 𝔞 M hM) :=
  (haarG1 K).prod (Measure.pi fun p : primesDvd M hM => haarGU K 𝔞 (p : Nat.Primes))

/-- A measurable fundamental domain `𝖣` of `U¹` in `K¹_ℝ` (`HaarOne.exists_exactDomain`). -/
def domU1 : Set (G1 K) := (exists_exactDomain K).choose_spec.choose

/-- `∫_{Γ_nc} h` for a function `h` on `Γ⁺` that is invariant under `κ(U¹)`: the integral
over the fundamental domain `𝖣 × Γ_f` with respect to `γ⁺` (Step 1: "the Haar probability
measure of `Γ_nc` is the image of the restriction of `γ⁺` to `𝖣 × Γ_f`"). -/
def intNc (M : ℕ) (hM : 1 ≤ M) (h : GamP K 𝔞 M hM → ℝ) : ℝ :=
  ∫ γ in (domU1 K) ×ˢ (Set.univ : Set (GamF K 𝔞 M hM)), h γ ∂(gamPlus K 𝔞 M hM)

variable {K 𝔞}

/-- `h₀(γ) = H(w γ_∞, c γ_f)` for `𝗑 = (w, c)` (Steps 4, 6). -/
def h0 {M : ℕ} (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (w : mixedSpace K.K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) (γ : GamP K 𝔞 M hM) : ℝ :=
  H (w * γ.1.1, extI (primesDvd M hM) fun p => actGU K 𝔞 (p : Nat.Primes) (c p) (γ.2 p))

/-- The periodisation `h_𝗑(γ) = ∑_{u ∈ U¹} H(w γ_∞ u, c γ_f u)` (Step 4). -/
def hper {M : ℕ} (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (w : mixedSpace K.K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) (γ : GamP K 𝔞 M hM) : ℝ :=
  ∑ᶠ u : U1 K, h0 hM H w c (γ * kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K))

/-! ## The statements of Steps 1, 3, 4, 5 -/

variable (K 𝔞)

/-- The set of orbits of `U¹` in `Φ^π_ν` (its cardinality is `PF.nOrb`). -/
def orbSet (M : ℕ) (ν : K.F) (π : PrimeK K → ℤ) : Set (Set K.K) :=
  {o | ∃ d ∈ fibre K 𝔞 ν, pat K M d = π ∧ o = orbitU1 K d}

/-- A representative of an orbit. -/
def orbRep (o : Set K.K) : K.K := if h : o.Nonempty then h.some else 0

/-- A prime of `K` as an invertible fractional ideal. -/
def primeU (v : PrimeK K) : (FI K)ˣ :=
  Units.mk0 (v.asIdeal : FI K) (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)

/-- The principal fractional ideal `(s)` (`1` for `s = 0`). -/
def principalU (s : K.K) : (FI K)ˣ :=
  if h : s = 0 then 1
  else Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K.K)⁰ s)
    (FractionalIdeal.spanSingleton_ne_zero_iff.2 h)

/-- `𝒥^{(M)}`: the fractional ideals `𝔍` with `𝔍 · τ𝔍 = (1)` that are prime to `M`. -/
def IsJM (M : ℕ) (I : (FI K)ˣ) : Prop :=
  I ∈ JGrp K ∧ ∀ v : PrimeK K, ((M : ℕ) : 𝓞 K.K) ∈ v.asIdeal →
    FractionalIdeal.count K.K v (I : FI K) = 0

/-- `𝒫_ψ`: the split primes `𝔭 ∤ M` of `F` with `Re ψ(τ𝔓/𝔓) ≤ 1/2` (Step 3). -/
def heckeSet (M : ℕ) (ψ : (FI K)ˣ →* Circle) : Set (PrimeF K) :=
  {𝔭 | IsSplitPrime K 𝔭 ∧ ((M : ℕ) : 𝓞 K.F) ∉ 𝔭.asIdeal ∧
    ∀ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 →
      ((ψ (primeU K (tauPrime K 𝔓) / primeU K 𝔓) : Circle) : ℂ).re ≤ 1 / 2}

/-- **(L) Hecke's theorem, in the form `nc:eq:Ppsi`** (Step 3, lines 2612-2636; Hecke's prime
ideal theorem (H) for Grössencharacters with arbitrary infinity type): let `ψ` be a character
of the group of fractional ideals whose restriction to `𝒥^{(M)}` is not trivial and for which
there is a continuous character `ξ` of `Γ⁺` with `ψ((s)) = ξ(κ(s))` for all `s ∈ K^{1,(M)}`.
Then the set `𝒫_ψ` of split primes `𝔭 ∤ M` with `Re ψ(τ𝔓/𝔓) ≤ 1/2` is thick:
`∑_{𝔭 ∈ 𝒫_ψ, N𝔭 ≤ y} 1/N𝔭 ≥ (1/7) log log y - C_ψ`. -/
def HeckeThick : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (ψ : (FI K)ˣ →* Circle)
    (ξ : ContinuousMonoidHom (GamP K 𝔞 M hM) Circle),
    (∀ s ∈ K1M K M, ψ (principalU K s) = ξ (kap K 𝔞 M hM s)) →
    (∃ I : (FI K)ˣ, IsJM K M I ∧ ψ I ≠ 1) → FibF.IsThick K (heckeSet K M ψ)

/-- **(P) `nc:eq:xiavg`** (Step 5, with Steps 2, 3, 4 behind it): for finitely many
characters `ξ` of `Γ_nc` and `η > 0` there are finitely many thick sets and `k₁` such that for
every typical `ν`, every `d₀ ∈ Φ_ν` with pattern `π` and every `ξ ≠ 1` of the given ones
`|∑_{d U¹ ∈ Φ^π_ν/U¹} ξ(κ(d/d₀))| ≤ η |Φ^π_ν/U¹|`.
(Paper: `η/(1-η) ≤ 2η` with `η = |𝒢^{(M)}|(√3/2)^{k₁}`, and the thick sets are the `𝒫_ψ`,
`ψ = χ ξ̃`.) -/
def XiAvg : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (Ξ : Finset (NcChar K 𝔞 M hM)) (η : ℝ), 0 < η →
    ∃ (Ps : Finset (Set (PrimeF K))) (k₁ : ℕ), (∀ P ∈ Ps, FibF.IsThick K P) ∧
      ∀ ν : n0 K 𝔞, (ν : K.F) ∈ normSetA K 𝔞 → Typical K 𝔞 Ps k₁ ν →
        ∀ d₀ : 𝔞, (d₀ : K.K) ∈ fibre K 𝔞 ν → ∀ ξ ∈ Ξ, ξ ≠ ncOne K 𝔞 M hM →
          ‖∑ᶠ o ∈ orbSet K 𝔞 M ν (pat K M (d₀ : K.K)),
              ((ξ.1 (kap K 𝔞 M hM (orbRep K o / (d₀ : K.K))) : Circle) : ℂ)‖
            ≤ η * nOrb K 𝔞 M ν (pat K M (d₀ : K.K))

/-- **(P) Steps 2-5 from Hecke's theorem**: `nc:eq:xiavg` follows from `nc:eq:Ppsi`
(`nc:eq:orth`, the bounds `|E_𝔭(ψ)| ≤ √3/2`, the extension `ξ̃` of `ξ ∘ κ` to `𝒥^{(M)}`, the
density of `κ`). -/
def XiAvgStep : Prop := HeckeThick K 𝔞 → XiAvg K 𝔞

/-- **(P) `nc:eq:unfold`** (Step 1, lines 2545-2567): for `h₀` continuous with compact
support on `Γ⁺` and `h(γ) = ∑_{u ∈ U¹} h₀(γ κ(u))`: `∫_{Γ_nc} h = ∫_{Γ⁺} h₀ dγ⁺`. -/
def Unfold : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (f : GamP K 𝔞 M hM → ℝ), Continuous f → HasCompactSupport f →
    intNc K 𝔞 M hM (fun γ => ∑ᶠ u : U1 K,
        f (γ * kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)))
      = ∫ γ, f γ ∂(gamPlus K 𝔞 M hM)

/-- **(P) `nc:eq:approx`** (Step 4, lines 2638-2686; inputs (L): Pontryagin duality and the
Stone-Weierstrass theorem for the compact abelian group `Γ_nc`): for `M, H, ε, η₀` there are a
finite set `Ξ₀ ∋ 1` of characters of `Γ_nc` and `C_H` such that for every `𝗑 = (w, c)` with
`𝐍(w) ∈ 𝔗_9^{η₀}` there is `q = ∑_{ξ ∈ Ξ₀} c_ξ ξ` with `‖h_𝗑 - q‖_∞ ≤ ε/4`, `|c_ξ| ≤ C_H`,
`|c_1 - ∫_{Γ_nc} h_𝗑| ≤ ε/4`.
(The paper takes `w` reduced; `h_𝗑` does not change when `𝗑` is multiplied by `u ∈ U¹`, so
this is the same family of functions.) -/
def Approx : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (ε η₀ : ℝ), Continuous H → LevelFn K 𝔞 M H →
    SuppInBox K 𝔞 3 H → 0 < ε → 0 < η₀ → η₀ < 1 →
    ∃ (Ξ₀ : Finset (NcChar K 𝔞 M hM)) (CH : ℝ), ncOne K 𝔞 M hM ∈ Ξ₀ ∧ 0 ≤ CH ∧
      ∀ (w : mixedSpace K.K) (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)),
        normInf K w ∈ typeBoxAway K 9 η₀ →
        ∃ coef : NcChar K 𝔞 M hM → ℂ,
          (∀ γ : GamP K 𝔞 M hM,
            ‖(hper hM H w c γ : ℂ) - ∑ ξ ∈ Ξ₀, coef ξ * ((ξ.1 γ : Circle) : ℂ)‖ ≤ ε / 4) ∧
          (∀ ξ ∈ Ξ₀, ‖coef ξ‖ ≤ CH) ∧
          ‖coef (ncOne K 𝔞 M hM) - (intNc K 𝔞 M hM (hper hM H w c) : ℂ)‖ ≤ ε / 4

end
end PFW
end PartIV
end ArithmeticRigidity
