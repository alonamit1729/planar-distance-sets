/-
# Part IV, Proposition `nc:prop:F`, Steps 3-4: `κ` on `K^{1,(M)}`, the extension `ξ̃`, and the
thick sets `𝒫_ψ`, `ψ = χ ξ̃`

Paper: `hexagon/part4.tex`, lines 2612-2636 (Step 3), 2690-2699 (Step 4, the characters).

## Proved (axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`kapP_mul`, `kap_mul`**: `κ(st) = κ(s) κ(t)` for `s, t ∈ K^{1,(M)}` (`PFW.kap` is defined by a
  choice; the group `Loc.GU` acts faithfully on `𝔞_p`, and the action of `κ_p(s)` is known on the
  dense set `m𝔞`, `m` prime to `p` a common denominator).
* `P1M K M` (`𝒫^{1,(M)} = 𝒫¹ ∩ 𝒥^{(M)}`), `exists_gen`, `principalU_mem`: its elements are the
  `(s)`, `s ∈ K^{1,(M)}`.
* **`xi_congr`**: for a character `ξ` of `Γ_nc`, `ξ(κ(s))` depends only on the ideal `(s)`
  (`K^{1,(M)}/U¹ ≅ 𝒫^{1,(M)}`); `psi0` (the character of `𝒫^{1,(M)}`), **`psiExt`** (`ξ̃`, an
  extension to the group of all fractional ideals, by `PFX.exists_extension`),
  **`psiExt_principal`: `ξ̃((s)) = ξ(κ(s))`** for `s ∈ K^{1,(M)}`.
* `chiC`, `chiExt`, `chiExt_spec`, `chiExt_principal`: a character `χ` of `𝒢^{(M)}` as a character
  of the group of fractional ideals, trivial on `𝒫^{1,(M)}`.
* **`thick_chi`, `thick_chi_psi`**: from `PFW.HeckeThick`, the sets `𝒫_χ` (`χ ≠ 1`) and
  `𝒫_{χ ξ̃}` (`ξ ≠ 1`, every `χ`) are thick. The second needs `KapSep`.

## Hypothesis (P)

* `KapSep K 𝔞`: a continuous character of `Γ⁺` trivial on `κ(K^{1,(M)})` is trivial. This is what
  line 2697 uses of the first claim of Step 1, `KapDense K 𝔞` (`κ` has dense image);
  `kapSep_of_kapDense`. Neither is part of `PFW.Unfold` or of any other statement of `PFW*`.

## ISSUES

1. **`PFW.XiAvgStep` (`HeckeThick → XiAvg`) cannot be proved as stated**: `XiAvg` for a character
   `ξ ≠ 1` of `Γ_nc` with `ξ ∘ κ = 1` on `K^{1,(M)}` would say `|Φ^π_ν/U¹| ≤ η |Φ^π_ν/U¹|`. That
   there is no such `ξ` is the density of `κ(K^{1,(M)})` in `Γ⁺` (Step 1, lines 2572-2582: (WA)
   and (H90) at the places above `M` and at infinity), which the paper does use here (line 2697).
   So the result is `xiAvgStep_of_kapSep : KapSep → XiAvgStep` (`PFXMain.lean`); the paper is
   correct, the Lean list of hypotheses was one short.
2. Line 2693: "`ξ ∘ κ` factors through `K^{1,(M)}/U¹ ≅ 𝒫^{1,(M)}`" uses that `κ` is a
   homomorphism on `K^{1,(M)}`; obvious in the paper, `kap_mul` here.
3. In `HeckeThick` the character `ψ` lives on all fractional ideals; `χ` and `ξ̃` are extended
   that far (two more applications of (P)); only the values on `𝒥^{(M)}` enter.
-/
import ArithmeticRigidity.PartIV.PFXChar
import ArithmeticRigidity.PartIV.PFWWithin
import ArithmeticRigidity.PartIV.PFCMain

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal

set_option linter.deprecated false

namespace ArithmeticRigidity
namespace PartIV
namespace PFX

open PartIII PF FibP FibM Loc PartII.Fibres HaarOne PFW PFC
open IsDedekindDomain HeightOneSpectrum FractionalIdeal

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## `κ` is a homomorphism on `K^{1,(M)}` -/

theorem ne_zero_of_relNorm {s : K.K} (hs : relNorm K s = 1) : s ≠ 0 := by
  rintro rfl
  rw [relNorm_zero] at hs
  exact zero_ne_one hs

theorem unitAt_mul {p : ℕ} {s t : K.K} (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hs : UnitAt (K := K) p s)
    (ht : UnitAt (K := K) p t) : UnitAt (K := K) p (s * t) := by
  intro v hv
  rw [PFC.count_span_mul hs0 ht0, hs v hv, ht v hv, add_zero]

theorem K1M_mul {M : ℕ} {s t : K.K} (hs : s ∈ K1M K M) (ht : t ∈ K1M K M) : s * t ∈ K1M K M :=
  ⟨by rw [relNorm_mul, hs.1, ht.1, mul_one], fun q hq =>
    unitAt_mul (ne_zero_of_relNorm hs.1) (ne_zero_of_relNorm ht.1) (hs.2 q hq) (ht.2 q hq)⟩

theorem kapInf_mul {s t : K.K} (hs : relNorm K s = 1) (ht : relNorm K t = 1) :
    kapInf K (s * t) = kapInf K s * kapInf K t := by
  apply Subtype.ext
  rw [HaarOne.coe_mul, kapInf_coe hs, kapInf_coe ht,
    kapInf_coe (by rw [relNorm_mul, hs, ht, mul_one]), map_mul]

/-- `κ_p(st) = κ_p(s) κ_p(t)` for `s, t ∈ K¹` that are units at the primes above `p`. -/
theorem kapP_mul (p : ℕ) [hp : Fact p.Prime] {s t : K.K} (hs1 : relNorm K s = 1)
    (hs : UnitAt (K := K) p s) (ht1 : relNorm K t = 1) (ht : UnitAt (K := K) p t) :
    kapP K 𝔞 p (s * t) = kapP K 𝔞 p s * kapP K 𝔞 p t := by
  have hs0 := ne_zero_of_relNorm hs1
  have ht0 := ne_zero_of_relNorm ht1
  have hst1 : relNorm K (s * t) = 1 := by rw [relNorm_mul, hs1, ht1, mul_one]
  have hst := unitAt_mul hs0 ht0 hs ht
  obtain ⟨m₁, α₁, hm₁, hα₁⟩ := exists_nat_mul_mem K hp.out ht0 ht
  obtain ⟨m₂, α₂, hm₂, hα₂⟩ := exists_nat_mul_mem K hp.out (mul_ne_zero hs0 ht0) hst
  have hm : ((m₁ * m₂ : ℕ) : ℤ_[p]) ≠ 0 := by
    have h1 : ¬ p ∣ m₁ * m₂ := fun h => (hp.out.dvd_mul.1 h).elim hm₁ hm₂
    intro h0
    have := (PadicInt.norm_natCast_eq_one_iff (p := p) (n := m₁ * m₂)).2
      ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h1)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have key : (fun x : AHatP K 𝔞 p => actGU K 𝔞 p x (kapP K 𝔞 p (s * t)))
      = fun x : AHatP K 𝔞 p => actGU K 𝔞 p x (kapP K 𝔞 p s * kapP K 𝔞 p t) := by
    refine ext_dense₁ p (basisA K 𝔞) (actGU_mem_U1P _).1 (actGU_mem_U1P _).1 fun y => ?_
    -- the three elements of `𝔞`
    set y₁ : (𝔞 : Submodule (𝓞 K.K) K.K) := ((m₁ * m₂ : ℕ) : ℤ) • y with hy₁
    have hy₁c : ((y₁ : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) = ((m₁ * m₂ : ℕ) : K.K) * (y : K.K) := by
      rw [hy₁]; push_cast; simp
    set y₂ : (𝔞 : Submodule (𝓞 K.K) K.K) := ((m₂ : 𝓞 K.K) * α₁) • y with hy₂
    have hy₂c : ((y₂ : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) = t * (y₁ : K.K) := by
      rw [hy₁c, hy₂, Submodule.coe_smul, Algebra.smul_def, map_mul, map_natCast]
      show (m₂ : K.K) * (α₁ : K.K) * (y : K.K) = _
      rw [hα₁]; push_cast; ring
    set y₃ : (𝔞 : Submodule (𝓞 K.K) K.K) := ((m₁ : 𝓞 K.K) * α₂) • y with hy₃
    have hy₃c : ((y₃ : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) = s * t * (y₁ : K.K) := by
      rw [hy₁c, hy₃, Submodule.coe_smul, Algebra.smul_def, map_mul, map_natCast]
      show (m₁ : K.K) * (α₂ : K.K) * (y : K.K) = _
      rw [hα₂]; push_cast; ring
    have hA : actGU K 𝔞 p (dg p (basisA K 𝔞) y₁) (kapP K 𝔞 p (s * t))
        = actGU K 𝔞 p (dg p (basisA K 𝔞) y₁) (kapP K 𝔞 p s * kapP K 𝔞 p t) := by
      rw [actGU_mul]
      have e1 := kapP_spec (𝔞 := 𝔞) p hst1 hst y₁ y₃ hy₃c
      have e2 := kapP_spec (𝔞 := 𝔞) p ht1 ht y₁ y₂ hy₂c
      have e3 := kapP_spec (𝔞 := 𝔞) p hs1 hs y₂ y₃ (by rw [hy₃c, hy₂c]; ring)
      exact e1.trans (by rw [← e3, ← e2]; rfl)
    rw [hy₁, dg_zsmul] at hA
    unfold actGU at hA ⊢
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul] at hA
    exact smul_right_injective _ (by exact_mod_cast hm) hA
  apply Subtype.ext
  apply Units.ext
  apply Matrix.mulVec_injective
  exact key

theorem kap_mul {M : ℕ} (hM : 1 ≤ M) {s t : K.K} (hs : s ∈ K1M K M) (ht : t ∈ K1M K M) :
    kap K 𝔞 M hM (s * t) = kap K 𝔞 M hM s * kap K 𝔞 M hM t := by
  refine Prod.ext (kapInf_mul hs.1 ht.1) (funext fun p => ?_)
  have hp : ((p : Nat.Primes) : ℕ) ∣ M := (mem_primesDvd hM p).1 p.2
  exact kapP_mul (p : Nat.Primes) hs.1 (hs.2 p hp) ht.1 (ht.2 p hp)

/-! ## The character `ξ ∘ κ` on the principal ideals `𝒫^{1,(M)}` -/

variable (K) in
/-- `𝒫^{1,(M)} = 𝒫¹ ∩ 𝒥^{(M)}`, as a subgroup of the group of fractional ideals. -/
def P1M (M : ℕ) : Subgroup (FI K)ˣ := P1 K ⊓ JM K M

theorem principalU_of_ne {s : K.K} (h : s ≠ 0) :
    ((principalU K s : (FI K)ˣ) : FI K) = spanSingleton (𝓞 K.K)⁰ s := by
  unfold principalU
  rw [dif_neg h]
  rfl

theorem principalU_mul {s t : K.K} (hs : s ≠ 0) (ht : t ≠ 0) :
    principalU K (s * t) = principalU K s * principalU K t := by
  apply Units.ext
  rw [Units.val_mul, principalU_of_ne hs, principalU_of_ne ht, principalU_of_ne (mul_ne_zero hs ht),
    map_mul]

theorem principalU_mem {M : ℕ} (hM : 1 ≤ M) {s : K.K} (hs : s ∈ K1M K M) :
    principalU K s ∈ P1M K M := by
  have hs0 := ne_zero_of_relNorm hs.1
  have h1 : principalU K s ∈ P1 K := mem_P1_of_gen hs.1 (principalU_of_ne hs0).symm
  refine ⟨h1, P1_le_JGrp K h1, fun 𝔓 h𝔓 => ?_⟩
  obtain ⟨q, hq, hqv⟩ := (natCast_mem_iff K 𝔓 M hM).1 h𝔓
  rw [principalU_of_ne hs0]
  exact hs.2 q hq 𝔓 hqv

theorem exists_gen {M : ℕ} {J : (FI K)ˣ} (h : J ∈ P1M K M) :
    ∃ s ∈ K1M K M, principalU K s = J := by
  obtain ⟨s, hs1, hsp⟩ := exists_gen_of_mem_P1 h.1
  have hs0 := ne_zero_of_relNorm hs1
  refine ⟨s, ⟨hs1, fun q hq v hv => ?_⟩, Units.ext ((principalU_of_ne hs0).trans hsp)⟩
  rw [hsp]
  refine h.2.2 v ?_
  obtain ⟨k, rfl⟩ := hq
  show (((q : ℕ) * k : ℕ) : 𝓞 K.K) ∈ v.asIdeal
  rw [Nat.cast_mul]
  exact v.asIdeal.mul_mem_right _ hv

/-- A generator in `K^{1,(M)}` of an ideal of `𝒫^{1,(M)}`. -/
def genM {M : ℕ} (J : P1M K M) : K.K := (exists_gen J.2).choose

theorem genM_spec {M : ℕ} (J : P1M K M) :
    genM J ∈ K1M K M ∧ principalU K (genM J) = (J : (FI K)ˣ) := (exists_gen J.2).choose_spec

/-- For a character `ξ` of `Γ_nc`, `ξ(κ(s))` depends only on the ideal `(s)`
(`K^{1,(M)}/U¹ ≅ 𝒫^{1,(M)}`). -/
theorem xi_congr {M : ℕ} (hM : 1 ≤ M) (ξ : NcChar K 𝔞 M hM) {s s' : K.K} (hs : s ∈ K1M K M)
    (hs' : s' ∈ K1M K M) (h : principalU K s = principalU K s') :
    ξ.1 (kap K 𝔞 M hM s) = ξ.1 (kap K 𝔞 M hM s') := by
  have hs0 := ne_zero_of_relNorm hs.1
  have hs0' := ne_zero_of_relNorm hs'.1
  have hsp : spanSingleton (𝓞 K.K)⁰ s = spanSingleton (𝓞 K.K)⁰ s' := by
    rw [← principalU_of_ne hs0, ← principalU_of_ne hs0', h]
  obtain ⟨u, hu, rfl⟩ := FibAlg.mem_orbitU1_of_span_eq K hs0 (by rw [hs'.1, hs.1]) hsp
  rw [kap_mul hM (unit_mem_K1M M hu) hs, map_mul, ξ.2 u hu, one_mul]

/-- The character of `𝒫^{1,(M)}` induced by `ξ ∘ κ`. -/
def psi0 {M : ℕ} (hM : 1 ≤ M) (ξ : NcChar K 𝔞 M hM) : P1M K M →* Circle where
  toFun J := ξ.1 (kap K 𝔞 M hM (genM J))
  map_one' := by
    have h1 : (1 : K.K) ∈ K1M K M := by
      have := unit_mem_K1M (K := K) M (one_mem (U1 K))
      simpa using this
    have hP1 : principalU K (1 : K.K) = 1 := by
      apply Units.ext
      rw [principalU_of_ne (one_ne_zero : (1 : K.K) ≠ 0), spanSingleton_one, Units.val_one]
    have h2 := xi_congr hM ξ (genM_spec (1 : P1M K M)).1 h1
      ((genM_spec (1 : P1M K M)).2.trans hP1.symm)
    rw [h2]
    have := ξ.2 1 (one_mem _)
    simpa using this
  map_mul' J J' := by
    have h := genM_spec J
    have h' := genM_spec J'
    rw [← map_mul, ← kap_mul hM h.1 h'.1]
    refine xi_congr hM ξ (genM_spec (J * J')).1 (K1M_mul h.1 h'.1) ?_
    rw [principalU_mul (ne_zero_of_relNorm h.1.1) (ne_zero_of_relNorm h'.1.1), h.2, h'.2,
      (genM_spec (J * J')).2]
    rfl

theorem psi0_apply {M : ℕ} (hM : 1 ≤ M) (ξ : NcChar K 𝔞 M hM) {s : K.K} (hs : s ∈ K1M K M) :
    psi0 hM ξ ⟨principalU K s, principalU_mem hM hs⟩ = ξ.1 (kap K 𝔞 M hM s) :=
  xi_congr hM ξ (genM_spec _).1 hs (genM_spec _).2

/-- The extension `ξ̃` of `ξ ∘ κ` from `𝒫^{1,(M)}` to the group of fractional ideals (Step 4). -/
def psiExt {M : ℕ} (hM : 1 ≤ M) (ξ : NcChar K 𝔞 M hM) : (FI K)ˣ →* Circle :=
  (exists_extension (P1M K M) (psi0 hM ξ)).choose

/-- `ξ̃((s)) = ξ(κ(s))` for `s ∈ K^{1,(M)}`. -/
theorem psiExt_principal {M : ℕ} (hM : 1 ≤ M) (ξ : NcChar K 𝔞 M hM) {s : K.K}
    (hs : s ∈ K1M K M) : psiExt hM ξ (principalU K s) = ξ.1 (kap K 𝔞 M hM s) :=
  ((exists_extension (P1M K M) (psi0 hM ξ)).choose_spec ⟨_, principalU_mem hM hs⟩).trans
    (psi0_apply hM ξ hs)

/-! ## The characters of `𝒢^{(M)}` as characters of the ideal group -/

/-- A character of a finite abelian group has values on the unit circle. -/
def chiC {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) : G →* Circle where
  toFun g := ⟨((χ g : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.2 (norm_char χ g)⟩
  map_one' := by
    apply Circle.ext
    show ((χ 1 : ℂˣ) : ℂ) = 1
    rw [map_one, Units.val_one]
  map_mul' a b := by
    apply Circle.ext
    show ((χ (a * b) : ℂˣ) : ℂ) = ((χ a : ℂˣ) : ℂ) * ((χ b : ℂˣ) : ℂ)
    rw [map_mul, Units.val_mul]

/-- An extension of the character `χ` of `𝒢^{(M)} = 𝒥^{(M)}/𝒫^{1,(M)}` to the group of fractional
ideals. -/
def chiExt (M : ℕ) (χ : GM K M →* ℂˣ) : (FI K)ˣ →* Circle :=
  (exists_extension (JM K M) ((chiC χ).comp (QuotientGroup.mk' _))).choose

theorem chiExt_spec {M : ℕ} (χ : GM K M →* ℂˣ) (J : JM K M) :
    ((chiExt M χ (J : (FI K)ˣ) : Circle) : ℂ) = ((χ (QuotientGroup.mk J) : ℂˣ) : ℂ) :=
  congrArg (fun z : Circle => (z : ℂ))
    ((exists_extension (JM K M) ((chiC χ).comp (QuotientGroup.mk' _))).choose_spec J)

theorem chiExt_principal {M : ℕ} (hM : 1 ≤ M) (χ : GM K M →* ℂˣ) {s : K.K} (hs : s ∈ K1M K M) :
    chiExt M χ (principalU K s) = 1 := by
  have h := principalU_mem hM hs
  have h1 := chiExt_spec χ ⟨principalU K s, h.2⟩
  have h2 : (QuotientGroup.mk (⟨principalU K s, h.2⟩ : JM K M) : GM K M) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 h.1)
  rw [h2, map_one, Units.val_one] at h1
  exact Subtype.ext h1

/-! ## The thick sets -/

variable (K 𝔞) in
/-- **(P) Step 1, first claim** (lines 2572-2582): `κ(K^{1,(M)})` is dense in `Γ⁺`. (Paper:
`u ↦ τu/u` maps `K_ℝ^× × ∏_{v ∣ M} K_v^×` onto `𝖳 = K¹_ℝ × ∏ K¹_v` by (H90) at each place, `K^×`
is dense in the source by (WA), and `𝖳₀ = K¹_ℝ × ∏ 𝒪¹_{K,v}`, which is this `Γ⁺`, is open in
`𝖳`.) -/
def KapDense : Prop := ∀ (M : ℕ) (hM : 1 ≤ M), Dense (kap K 𝔞 M hM '' K1M K M)

variable (K 𝔞) in
/-- **(P) What Step 4 uses of the first claim of Step 1** (line 2697): a continuous character of
`Γ⁺` that is trivial on `κ(K^{1,(M)})` is trivial. It follows from `KapDense`
(`kapSep_of_kapDense`); by Pontryagin duality it is equivalent to it. -/
def KapSep : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (ξ : ContinuousMonoidHom (GamP K 𝔞 M hM) Circle),
    (∀ s ∈ K1M K M, ξ (kap K 𝔞 M hM s) = 1) → ξ = 1

theorem kapSep_of_kapDense (hD : KapDense K 𝔞) : KapSep K 𝔞 := by
  intro M hM ξ hξ
  have hcl : IsClosed {γ : GamP K 𝔞 M hM | ξ γ = 1} := isClosed_eq ξ.continuous continuous_const
  have hsub : kap K 𝔞 M hM '' K1M K M ⊆ {γ : GamP K 𝔞 M hM | ξ γ = 1} := by
    rintro _ ⟨s, hs, rfl⟩
    exact hξ s hs
  have huniv := (hD M hM).closure_eq ▸ closure_minimal hsub hcl
  ext γ
  exact congrArg (fun z : Circle => (z : ℂ)) (huniv (Set.mem_univ γ))

/-- A nontrivial character of `Γ_nc` is not trivial on `κ(K^{1,(M)})` (Step 4, line 2697). -/
theorem exists_kap_ne (hD : KapSep K 𝔞) {M : ℕ} (hM : 1 ≤ M) {ξ : NcChar K 𝔞 M hM}
    (hξ : ξ ≠ ncOne K 𝔞 M hM) : ∃ s ∈ K1M K M, ξ.1 (kap K 𝔞 M hM s) ≠ 1 := by
  by_contra hcon
  push Not at hcon
  exact hξ (Subtype.ext (hD M hM ξ.1 hcon))

/-- The sets `𝒫_ψ`, `ψ = χ` a nontrivial character of `𝒢^{(M)}`, are thick. -/
theorem thick_chi (hH : HeckeThick K 𝔞) {M : ℕ} (hM : 1 ≤ M) {χ : GM K M →* ℂˣ} (hχ : χ ≠ 1) :
    FibF.IsThick K (heckeSet K M (chiExt M χ)) := by
  refine hH M hM (chiExt M χ) 1 (fun s hs => chiExt_principal hM χ hs) ?_
  by_contra hcon
  push Not at hcon
  apply hχ
  refine MonoidHom.ext fun g => Units.ext ?_
  induction g using QuotientGroup.induction_on with
  | H J =>
    rw [← chiExt_spec χ J, hcon J.1 J.2]
    rfl

/-- The sets `𝒫_ψ`, `ψ = χ ξ̃` with `ξ ≠ 1`, are thick. -/
theorem thick_chi_psi (hH : HeckeThick K 𝔞) (hD : KapSep K 𝔞) {M : ℕ} (hM : 1 ≤ M)
    (χ : GM K M →* ℂˣ) {ξ : NcChar K 𝔞 M hM} (hξ : ξ ≠ ncOne K 𝔞 M hM) :
    FibF.IsThick K (heckeSet K M (chiExt M χ * psiExt hM ξ)) := by
  refine hH M hM _ ξ.1 (fun s hs => ?_) ?_
  · rw [MonoidHom.mul_apply, chiExt_principal hM χ hs, one_mul, psiExt_principal hM ξ hs]
  · obtain ⟨s, hs, hne⟩ := exists_kap_ne hD hM hξ
    refine ⟨principalU K s, (principalU_mem hM hs).2, ?_⟩
    rw [MonoidHom.mul_apply, chiExt_principal hM χ hs, one_mul, psiExt_principal hM ξ hs]
    exact hne

end
end PFX
end PartIV
end ArithmeticRigidity
