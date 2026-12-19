import ArithmeticRigidity.PartII.Reduction
import ArithmeticRigidity.PartII.NormKneser
import ArithmeticRigidity.PartII.Equality
import ArithmeticRigidity.PartII.Classical
import ArithmeticRigidity.Constants

/-!
# Part II, Section 4: which residue classes represent a norm, and periodic sets

Formalization of `\section{Which residue classes represent a norm, and periodic sets}` (label
`ds:sec:LG`) of `hexagon/part2.tex`, for `𝒪 = ℤ[i]`. The paper writes the section for the nine
imaginary quadratic fields of class number one; `ℤ[ω]` and the other seven are not done here (the
definitions below depend on the field only through `gaussFactor`, `locMap`, the norm form
`a² + b²` and the unit group `unitsO`).

## ISSUES

No statement of Section 4 was found to be false. Points that had to be made precise, and one
expectation that does not hold (see also 7–9, added with the proofs of the algebraic lemmas):

1. The examples of Section `ds:sec:examples` are not finite computations. `μ_m(A - A)` is the
   `ν_m`-measure of a compact subset of `∏ ℤ_p`, the infimum over all levels `p^{k+j}`; at the
   nonsplit primes the infimum is not attained (first row: `2, 1, 1, 7/8, 13/16, 25/32, …`). The
   values of the table were confirmed numerically at the levels `j ≤ 5`; their proofs need the
   number of norms modulo `p^K` for all `K` (`LocalFactor.lem_local_a`, open in `NormKneser.lean`)
   and are left as `sorry`.
2. `T_p(d)`, `R_p(n)` are defined level by level (`typeSetL`, `Rloc`): `t ∈ T(d)` if and only if
   for every `j` a class of level `k + j` above `d` has norm `≡ t`. This is equivalent to the
   paper's definition because `d + m Ô_m` is compact. Compactness of `T(d)` is then immediate
   (`typeSetL_closed`).
3. `Ū_m = U_m⁺/𝒪^×` is the set of cosets `u 𝒪^×`, `u ∈ U_m` (`Ubar`), and "for every `g ∈ Ū_m`" in
   Definition `ds:def:typical` is "for every `u ∈ U_m`". `g(ϖ)` is the coset of `ϖ̄/ϖ mod m`.
4. `O_m(…)` in `ds:thm:LG`(b) is stated for `X ≥ 3`; `o_m(1)` in (c), (d) and in `ds:thm:P` as
   the convergence of the quotient by `𝒩(X)`.
5. `ds:thm:P`: the hypothesis `A ≠ ∅` is needed only for `μ_m(A - A) ≥ |A|/m²`. In the proof the
   covering radius `ρ = 1/√2` is replaced by `1`.
6. `ν_M(c + M Ẑ_M)` in (c) is `nuNorm` of `{z mod M : N(z) ≡ c}` (`nuClass`): the class meets
   `N(Ô_M)` in the compact set `N` of the corresponding open set.

7. Lemma `ds:lem:Tboundary` holds in a uniform form (`typeSetL_of_congr`): the radius of the
   neighbourhood of `t` inside `T(d)` depends only on the valuations of the `t_p` (and on `k_p`).
   The proof here is not the paper's (open mapping on shells) but shorter: `t' = s² t` with
   `s ∈ ℤ_p`, `s ≡ 1 (mod p^{k_p})` (Hensel), and `N(s x) = s² N(x)`. The uniform form is what the
   proof of `ds:thm:LG`(d) needs in the level-by-level model.
8. Lemma `ds:lem:units` (`lem_units`) is proved with Hilbert's Theorem 90 made explicit
   (`w = 1 + t̄` or `i(1 - t̄)`; at `p = 2`, `w = (1 + ε⁻¹ t̄)/2`, two extra `2`-adic digits). It
   also holds when some `k_p = 0`.
9. Theorem `ds:thm:LG`(a) does not make any of the examples a finite computation (`μ_m` is still
   an infimum over all levels). The two rows with `μ = 1` are proved without counting (the set of
   norms is everything at every level); rows 2, 4, 5 and `ds:ex:sqrt2` need the exact number of
   norms of a non-ideal subgroup at every level and are open.
10. Theorem `ds:thm:LG`(a) is proved in full. Local side: the paper's patterns `ζ` and the
   classification of the Gaussian primes are not needed; `gcd(ξ, p^e)` has norm `p^e` when
   `v_p(N ξ) = e`, which gives `z` with `N(z) = n` and `p^e ∣ ξ z̄` at all `p ∣ m`, and then
   `ξ/z` is a local element of norm `1`. The class of `ξ/z` modulo `m` and `z` are fixed for all
   levels by a compactness (pigeonhole) argument, which the paper leaves implicit. Global side:
   the paper orients a base point `z₀'`; for the given `z` (the one the local side produced) the
   statement `z U_m⁺ ⊂ R(n)` needs in addition that `z ∈ z₀' U_m⁺` and that `U_m⁺` is a group;
   `exists_oriented` does this by induction. The condition `q ≡ 1 (mod 4)` of `SplitExact` is
   not used (a prime `q = a² + b²` with `q ∤ m`, `q ∥ n` suffices; for `q = 2` the exchange is
   trivial).

## Classical hypotheses

The classical theorems that the analytic statements need are stated once, as `Prop`s, in
`Classical.lean` (`LandauTheorem`, `PracharTheorem`, `DelangeTauberianHalf`,
`HeckeMertensRayClasses`, `LatticePointsInClasses`), together with `HalberstamRichertLemma`
(`Reduction.lean`). Each remaining analytic `sorry` below is tagged
`PART-II: <label>, CLASSICAL: <names>` and preceded by the chain of intermediate statements of its
deduction. Proved from hypotheses, with no `sorry`: `sqrtLittleO_of_landau`,
`thm_P_asymptotic_of`, `thm_P_asymptotic_of_landau`.

## Model

* `𝒪/m𝒪 = (ℤ/m)²` (`Modulus.Om`), the class of `a + bi` being `(a, b)`; `m = ∏ p_i^{k_i}` with
  distinct primes is a `Modulus r` (every `M ≥ 1` is one: `exists_modulus`).
* The local factor of `ℤ[i]` at `p` is `gaussFactor p` (`θ² = -1` for `p = 2` and `p ≡ 3 mod 4`,
  split for `p ≡ 1 mod 4`); it is `Valid` (`gaussFactor_valid`).
* **CRT**: `Modulus.crt ρ : 𝒪/m ≃+ Lam L k`, where `ρ : Modulus.Roots` is a choice of `√-1 ∈ ℤ_p`
  for every split prime (it exists: `exists_sqrt_neg_one`, Hensel; `Modulus.exists_roots`); at a
  split prime `(a, b) ↦ (a + ιb, a - ιb)`. It carries the norm `a² + b²` to the product of the
  local norms (`normL_crt`). `μ_m(B)` is `mu ρ B = nuNorm L k (crt ρ '' B)`.

## Statements (paper label → Lean name)

* "`n ∈ 𝒩` iff every inert prime divides it to an even power" → `mem_normSet_gauss_iff_even`
  (proved). Local conditions for a class to be a norm modulo `m` → `Modulus.exists_normOm_eq_iff`
  (proved).
* "`R(n) ⊂ ∏ R_p(n)`" → `crt_mem_Rloc`, `image_Rglob_subset` (proved).
* `ds:lem:Tboundary` → `typeSetL_closed`, `lem_Tboundary`, `typeSetL_of_congr` (all proved).
* `ds:lem:units` → `lem_units` (proved: `Uplus_subset_Rloc`, `Rloc_subset_Uplus`).
* `ds:def:typical` → `Typical`; `U_m`, `U_m⁺`, `Ū_m`, `u_m` → `Um`, `Uplus`, `Ubar`, `uBar`.
* `ds:thm:LG` → `thm_LG_a` (proved: `⊂` is `image_Rglob_subset`; `⊃` from the two halves of the
  paper's proof, `LG_a_local` and `LG_a_global`, both proved, see ISSUES 10),
  `thm_LG_b` (sorry, analytic), `thm_LG_c` (sorry, analytic), `thm_LG_d` (sorry, from (a), (b),
  (c), `typeSetL_of_congr`).
* `ds:lem:normsAP` → `lem_normsAP` (= `thm_LG_c`).
* `ds:thm:P` → `thm_P_asymptotic` (proved from `thm_LG_d` and the classical input `SqrtLittleO`,
  `√X = o(𝒩(X))`: `D_periodic_le`, `countN_le_D_periodic`, `thm_P_asymptotic_of`, no `sorry` of
  their own), `thm_P_ge` (proved from `cor_NK`, so it inherits the open local counts of
  `NormKneser.lean`), `thm_P_lower`, `thm_P_ratio` (sorry, analytic).
* Section `ds:sec:examples` → `ex_Z_add_2iZ`, `ex_not_one_add_i`, `ex_3Z_add_iZ`, `ex_5Z_add_iZ`,
  `ex_two_classes_mod_two_add_i`, `ex_sqrt2` (rows 3 and 6, the two with `μ = 1`, are proved:
  `ex_not_one_add_i` because `A - A` is everything (`Modulus.mu_univ`), and
  `ex_two_classes_mod_two_add_i` because `A - A` contains the classes `≡ 1` modulo a prime above
  `5`, whose norms are all of `ℤ_5`; the other four are sorry, see ISSUES 1).
-/

open Finset

namespace ArithmeticRigidity.PartII.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser

noncomputable section

/-! ## The local factors of `ℤ[i]` -/

/-- The kind of the rational prime `p` in `ℤ[i]`. -/
def gaussKind (p : ℕ) : Kind :=
  if p % 4 = 1 then .split else if p = 2 then .ramified else .inert

/-- The local factor `𝒪_p = ℤ[i] ⊗ ℤ_p` of `𝒪 = ℤ[i]`: `ℤ_p[θ]` with `θ² = -1`
(`N(a + bθ) = a² + b²`) for `p = 2` and `p ≡ 3 (mod 4)`, and `ℤ_p × ℤ_p` for `p ≡ 1 (mod 4)`. -/
abbrev gaussFactor (p : ℕ) [Fact p.Prime] : LocalFactor := ⟨p, gaussKind p, 0, 1⟩

theorem gaussFactor_valid (p : ℕ) [hp : Fact p.Prime] : (gaussFactor p).Valid := by
  unfold LocalFactor.Valid
  by_cases h1 : p % 4 = 1
  · have : (gaussFactor p).kind = .split := by simp [gaussKind, h1]
    rw [this]; trivial
  by_cases h2 : p = 2
  · have : (gaussFactor p).kind = .ramified := by simp [gaussKind, h2]
    rw [this]
    subst h2
    exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · have : (gaussFactor p).kind = .inert := by simp [gaussKind, h1, h2]
    rw [this]
    intro x hx
    have h3 : p % 4 = 3 := by
      have := hp.out.eq_two_or_odd
      omega
    have hsq : IsSquare (-1 : ZMod p) := ⟨x, by
      have : x ^ 2 + 1 = 0 := by simpa using hx
      linear_combination -this⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h3

/-- The norm of `(gaussFactor p)` at level `K` after the change of coordinates `locMap`. -/
def locMap (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) (K : ℕ) (z : ZMod (p ^ K) × ZMod (p ^ K)) :
    ZMod (p ^ K) × ZMod (p ^ K) :=
  if p % 4 = 1 then (z.1 + PadicInt.toZModPow K ι * z.2, z.1 - PadicInt.toZModPow K ι * z.2) else z

/-- The inverse of `locMap`. -/
def locInv (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) (K : ℕ) (x : ZMod (p ^ K) × ZMod (p ^ K)) :
    ZMod (p ^ K) × ZMod (p ^ K) :=
  if p % 4 = 1 then
    ((x.1 + x.2) * (2 : ZMod (p ^ K))⁻¹, (x.2 - x.1) * (2 : ZMod (p ^ K))⁻¹ * PadicInt.toZModPow K ι)
  else x

theorem two_mul_inv (p : ℕ) [hp : Fact p.Prime] (h : p % 4 = 1) (K : ℕ) :
    (2 : ZMod (p ^ K)) * (2 : ZMod (p ^ K))⁻¹ = 1 := by
  have hc : Nat.Coprime 2 (p ^ K) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_primes Nat.prime_two hp.out]
    omega
  have := ZMod.coe_mul_inv_eq_one 2 hc
  simpa using this

theorem locInv_locMap (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) (hι : p % 4 = 1 → ι ^ 2 = -1) (K : ℕ)
    (z : ZMod (p ^ K) × ZMod (p ^ K)) : locInv p ι K (locMap p ι K z) = z := by
  unfold locInv locMap
  by_cases h : p % 4 = 1
  · simp only [h, ite_true]
    have h2 := two_mul_inv p h K
    have hi : PadicInt.toZModPow K ι ^ 2 = -1 := by rw [← map_pow, hι h]; simp
    ext
    · show (z.1 + PadicInt.toZModPow K ι * z.2 + (z.1 - PadicInt.toZModPow K ι * z.2)) * 2⁻¹ = z.1
      linear_combination z.1 * h2
    · show (z.1 - PadicInt.toZModPow K ι * z.2 - (z.1 + PadicInt.toZModPow K ι * z.2)) * 2⁻¹
        * PadicInt.toZModPow K ι = z.2
      linear_combination (-z.2 * PadicInt.toZModPow K ι ^ 2) * h2 - z.2 * hi
  · simp [h]

theorem locMap_locInv (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) (hι : p % 4 = 1 → ι ^ 2 = -1) (K : ℕ)
    (x : ZMod (p ^ K) × ZMod (p ^ K)) : locMap p ι K (locInv p ι K x) = x := by
  unfold locInv locMap
  by_cases h : p % 4 = 1
  · simp only [h, ite_true]
    have h2 := two_mul_inv p h K
    have hi : PadicInt.toZModPow K ι ^ 2 = -1 := by rw [← map_pow, hι h]; simp
    ext
    · show (x.1 + x.2) * 2⁻¹ + PadicInt.toZModPow K ι * ((x.2 - x.1) * 2⁻¹ * PadicInt.toZModPow K ι)
        = x.1
      linear_combination x.1 * h2 + (x.2 - x.1) * 2⁻¹ * hi
    · show (x.1 + x.2) * 2⁻¹ - PadicInt.toZModPow K ι * ((x.2 - x.1) * 2⁻¹ * PadicInt.toZModPow K ι)
        = x.2
      linear_combination x.2 * h2 - (x.2 - x.1) * 2⁻¹ * hi
  · simp [h]

theorem locMap_add (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) (K : ℕ) (z w : ZMod (p ^ K) × ZMod (p ^ K)) :
    locMap p ι K (z + w) = locMap p ι K z + locMap p ι K w := by
  unfold locMap
  by_cases h : p % 4 = 1
  · simp only [h, ite_true]
    ext
    · show z.1 + w.1 + PadicInt.toZModPow K ι * (z.2 + w.2) = _
      simp only [Prod.fst_add]; ring
    · show z.1 + w.1 - PadicInt.toZModPow K ι * (z.2 + w.2) = _
      simp only [Prod.snd_add]; ring
  · simp [h]

/-- In the coordinates `locMap` the norm of the local factor is `a² + b²`. -/
theorem norm_locMap (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) (hι : p % 4 = 1 → ι ^ 2 = -1) (K : ℕ)
    (z : ZMod (p ^ K) × ZMod (p ^ K)) :
    (gaussFactor p).norm K (locMap p ι K z) = z.1 ^ 2 + z.2 ^ 2 := by
  unfold LocalFactor.norm locMap
  by_cases h : p % 4 = 1
  · have hk : (gaussFactor p).kind = .split := by simp [gaussKind, h]
    have hi : PadicInt.toZModPow K ι ^ 2 = -1 := by rw [← map_pow, hι h]; simp
    rw [hk]
    simp only [h, ite_true]
    linear_combination (-z.2 ^ 2) * hi
  · by_cases h2 : p = 2
    · have hk : (gaussFactor p).kind = .ramified := by simp [gaussKind, h2]
      rw [hk]; simp [h]
    · have hk : (gaussFactor p).kind = .inert := by simp [gaussKind, h, h2]
      rw [hk]; simp [h]

/-- Reduction modulo a smaller power of `p` commutes with `locMap`. -/
theorem cast_locMap (p : ℕ) [Fact p.Prime] (ι : ℤ_[p]) {K K' : ℕ} (hK : K ≤ K')
    (z : ZMod (p ^ K') × ZMod (p ^ K')) :
    (ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ K)) (locMap p ι K' z).1,
      ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ K)) (locMap p ι K' z).2)
    = locMap p ι K (ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ K)) z.1,
        ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ K)) z.2) := by
  have hc : ZMod.castHom (pow_dvd_pow p hK) (ZMod (p ^ K)) (PadicInt.toZModPow K' ι)
      = PadicInt.toZModPow K ι := by
    rw [← PadicInt.zmod_cast_comp_toZModPow K K' hK]; rfl
  unfold locMap
  by_cases h : p % 4 = 1
  · simp only [h, ite_true, map_add, map_sub, map_mul, hc]
  · simp [h]

/-! ## Moduli and the Chinese remainder theorem -/

/-- A modulus `m = ∏ p_i^{k_i}` with distinct primes `p_i`. -/
structure Modulus (r : ℕ) where
  p : Fin r → ℕ
  hp : ∀ i, Fact (p i).Prime
  inj : Function.Injective p
  k : Fin r → ℕ

attribute [instance] Modulus.hp

namespace Modulus

variable {r : ℕ} (Md : Modulus r)

/-- The modulus `m`. -/
abbrev m : ℕ := ∏ i, Md.p i ^ Md.k i

instance : NeZero Md.m := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Md.hp i).out.ne_zero⟩

/-- The local factors `𝒪_{p_i}` of `ℤ[i]`. -/
abbrev L (i : Fin r) : LocalFactor := gaussFactor (Md.p i)

theorem valid (i : Fin r) : (Md.L i).Valid := gaussFactor_valid (Md.p i)

open scoped Function in
theorem coprime : Pairwise (Nat.Coprime on fun i => Md.p i ^ Md.k i) := fun i j hij =>
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (Md.hp i).out (Md.hp j).out).mpr fun h => hij (Md.inj h))

/-- A choice, for every split prime `p_i ≡ 1 (mod 4)`, of a square root of `-1` in `ℤ_{p_i}`:
an identification of `𝒪_{p_i}` with `ℤ_{p_i} × ℤ_{p_i}`. -/
structure Roots where
  ι : ∀ i, ℤ_[Md.p i]
  sq : ∀ i, Md.p i % 4 = 1 → ι i ^ 2 = -1

/-- `𝒪/m𝒪` for `𝒪 = ℤ[i]`: the class of `a + bi` is `(a, b)`. -/
abbrev Om : Type := ZMod Md.m × ZMod Md.m

/-- The Chinese remainder theorem for `ZMod m`. -/
def e : ZMod Md.m ≃+* ∀ i, ZMod (Md.p i ^ Md.k i) := ZMod.prodEquivPi _ Md.coprime

theorem e_apply (a : ZMod Md.m) (i : Fin r) :
    Md.e a i = ZMod.castHom (Finset.dvd_prod_of_mem (fun i => Md.p i ^ Md.k i) (Finset.mem_univ i)) _ a :=
  ZMod.prodEquivPi_apply _ Md.coprime a i

variable {Md}

/-- **The CRT identification** `𝒪/m𝒪 ≃ ∏_i 𝒪_{p_i}/p_i^{k_i}` of `ℤ[i]/m` with the product
`Lam L k` of the local levels of `NormKneser.lean`. -/
def crt (ρ : Md.Roots) : Md.Om ≃+ Lam Md.L Md.k where
  toFun z := fun i => locMap (Md.p i) (ρ.ι i) (Md.k i) (Md.e z.1 i, Md.e z.2 i)
  invFun x := (Md.e.symm fun i => (locInv (Md.p i) (ρ.ι i) (Md.k i) (x i)).1,
    Md.e.symm fun i => (locInv (Md.p i) (ρ.ι i) (Md.k i) (x i)).2)
  left_inv z := by
    ext
    · apply Md.e.injective
      rw [RingEquiv.apply_symm_apply]
      funext i
      rw [locInv_locMap _ _ (ρ.sq i)]
    · apply Md.e.injective
      rw [RingEquiv.apply_symm_apply]
      funext i
      rw [locInv_locMap _ _ (ρ.sq i)]
  right_inv x := by
    funext i
    simp only [RingEquiv.apply_symm_apply]
    exact locMap_locInv _ _ (ρ.sq i) _ _
  map_add' z w := by
    funext i
    show locMap _ _ _ (Md.e (z.1 + w.1) i, Md.e (z.2 + w.2) i) = _
    rw [map_add, map_add]
    exact locMap_add _ _ _ (Md.e z.1 i, Md.e z.2 i) (Md.e w.1 i, Md.e w.2 i)

theorem crt_apply (ρ : Md.Roots) (z : Md.Om) (i : Fin r) :
    crt ρ z i = locMap (Md.p i) (ρ.ι i) (Md.k i) (Md.e z.1 i, Md.e z.2 i) := rfl

/-- The norm of `𝒪/m`, with values in `ℤ/m`. -/
def normOm (z : Md.Om) : ZMod Md.m := z.1 ^ 2 + z.2 ^ 2

/-- The CRT identification carries the norm `a² + b²` of `ℤ[i]/m` to the product of the local
norms. -/
theorem normL_crt (ρ : Md.Roots) (z : Md.Om) : normL Md.L Md.k (crt ρ z) = Md.e (normOm z) := by
  funext i
  show (gaussFactor (Md.p i)).norm (Md.k i) (crt ρ z i) = _
  rw [crt_apply, norm_locMap _ _ (ρ.sq i)]
  simp [normOm]


/-! ## Type sets (Section `ds:sec:LG`, "Type sets") -/

/-- The type set of a class `d` of `∏_i 𝒪_{p_i}/p_i^{k_i}`: `T(d) = N(d + m Ô_m) ⊂ ∏_i ℤ_{p_i}`.
The coset `d + m Ô_m` is compact and `N` is continuous, so `t ∈ T(d)` if and only if for every
`j` some class `x` of level `k + j` above `d` has `N(x) ≡ t` modulo `p_i^{k_i + j}` for all `i`;
this is the definition used here. -/
def typeSetL (Md : Modulus r) (d : Lam Md.L Md.k) : Set (∀ i, ℤ_[Md.p i]) :=
  {t | ∀ j : ℕ, ∃ x : Lam Md.L (fun i => Md.k i + j), red Md.L Md.k j x = d ∧
      normL Md.L (fun i => Md.k i + j) x = fun i => PadicInt.toZModPow (Md.k i + j) (t i)}

/-- The type set `T(d)` of `d ∈ 𝒪/m`. -/
def typeSet (ρ : Md.Roots) (d : Md.Om) : Set (∀ i, ℤ_[Md.p i]) := typeSetL Md (crt ρ d)

/-- The image of an integer in `∏_i ℤ_{p_i}`. -/
def diag (Md : Modulus r) (n : ℤ) : ∀ i, ℤ_[Md.p i] := fun _ => (n : ℤ_[_])

/-- `∏_{p ∣ m} R_p(n)`: the classes `d` that represent `n` locally, `n ∈ T(d)`. (The condition
is a conjunction of conditions on the coordinates `d i`, so this set is the product of the
sets `R_p(n)` of the paper.) -/
def Rloc (Md : Modulus r) (n : ℤ) : Set (Lam Md.L Md.k) := {d | diag Md n ∈ typeSetL Md d}

/-- `R(n) = {z mod m : z ∈ ℤ[i], N(z) = n}`. -/
def Rglob (Md : Modulus r) (n : ℤ) : Set Md.Om :=
  {d | ∃ a b : ℤ, a ^ 2 + b ^ 2 = n ∧ d = ((a : ZMod Md.m), (b : ZMod Md.m))}

/-- `R(n) ⊂ ∏_{p ∣ m} R_p(n)` ("Clearly", after the definition of `R_p(n)`). -/
theorem crt_mem_Rloc (ρ : Md.Roots) {n : ℤ} {d : Md.Om} (h : d ∈ Rglob Md n) :
    crt ρ d ∈ Rloc Md n := by
  obtain ⟨a, b, hab, rfl⟩ := h
  intro j
  refine ⟨fun i => locMap (Md.p i) (ρ.ι i) (Md.k i + j)
    ((a : ZMod (Md.p i ^ (Md.k i + j))), (b : ZMod (Md.p i ^ (Md.k i + j)))), ?_, ?_⟩
  · funext i
    show (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (locMap (Md.p i) (ρ.ι i) (Md.k i + j) _).1,
      ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (locMap (Md.p i) (ρ.ι i) (Md.k i + j) _).2) = crt ρ _ i
    rw [cast_locMap _ _ (Nat.le_add_right _ _), crt_apply]
    simp [e_apply]
  · funext i
    show (gaussFactor (Md.p i)).norm _ (locMap _ _ _ _) = PadicInt.toZModPow _ ((n : ℤ_[Md.p i]))
    rw [norm_locMap _ _ (ρ.sq i), ← hab]
    simp

theorem image_Rglob_subset (ρ : Md.Roots) (n : ℤ) : crt ρ '' Rglob Md n ⊆ Rloc Md n := by
  rintro _ ⟨d, hd, rfl⟩
  exact crt_mem_Rloc ρ hd

/-- `μ_m(B) = ν_m(⋃_{d ∈ B} T(d)) = ν_m(N(B̃))` for `B ⊂ 𝒪/m`, through the CRT identification
and the level-by-level measure `nuNorm` of `NormKneser.lean`. -/
def mu (ρ : Md.Roots) (B : Finset Md.Om) : ℝ := nuNorm Md.L Md.k (B.image (crt ρ))

theorem card_Lam (ρ : Md.Roots) : Fintype.card (Lam Md.L Md.k) = Md.m ^ 2 := by
  rw [← Fintype.card_congr (crt ρ).toEquiv, Fintype.card_prod, ZMod.card, sq]

theorem haarL_image_crt (ρ : Md.Roots) (A : Finset Md.Om) :
    haarL Md.L Md.k (A.image (crt ρ)) = (A.card : ℝ) / (Md.m : ℝ) ^ 2 := by
  unfold haarL
  rw [Finset.card_image_of_injective _ (crt ρ).injective, card_Lam ρ]
  push_cast
  rfl

open scoped Pointwise in
/-- Corollary `ds:cor:NK` for `𝒪 = ℤ[i]` in the form used in Theorem `ds:thm:P`:
`μ_m(A - A) ≥ |A| / m²` for nonempty `A ⊂ 𝒪/m`. -/
theorem mu_sub_ge (ρ : Md.Roots) (A : Finset Md.Om) (hA : A.Nonempty) :
    (A.card : ℝ) / (Md.m : ℝ) ^ 2 ≤ mu ρ (A - A) := by
  have h := cor_NK Md.L Md.valid Md.k (A.image (crt ρ)) (hA.image _)
  rw [haarL_image_crt] at h
  unfold mu
  have hi : (A - A).image (crt ρ) = A.image (crt ρ) - A.image (crt ρ) :=
    Finset.image_image₂_distrib (map_sub (crt ρ))
  rwa [hi]

end Modulus

/-! ## Existence of the data -/

/-- `-1` is a square in `ℤ_p` for `p ≡ 1 (mod 4)` (Hensel's lemma). -/
theorem exists_sqrt_neg_one (p : ℕ) [hp : Fact p.Prime] (h : p % 4 = 1) :
    ∃ ι : ℤ_[p], ι ^ 2 = -1 := by
  obtain ⟨y, hy⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  have hdiv : (p : ℤ) ∣ a ^ 2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination -hy
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hnd : ¬ (p : ℤ) ∣ 2 * a := by
    intro hd
    rcases hpr.dvd_or_dvd hd with h2 | ha
    · have h2' : p ∣ 2 := by exact_mod_cast h2
      have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2'
      omega
    · have h3 : (p : ℤ) ∣ a ^ 2 := dvd_pow ha two_ne_zero
      exact hpr.not_dvd_one ((dvd_add_right h3).mp hdiv)
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 + 1
  have h1 : Polynomial.aeval ((a : ℤ) : ℤ_[p]) F = ((a ^ 2 + 1 : ℤ) : ℤ_[p]) := by simp [F]
  have h2 : Polynomial.aeval ((a : ℤ) : ℤ_[p]) (Polynomial.derivative F)
      = ((2 * a : ℤ) : ℤ_[p]) := by simp [F, one_add_one_eq_two]
  have hn2 : ‖((2 * a : ℤ) : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp fun hlt => hnd ((PadicInt.norm_int_lt_one_iff_dvd _).mp hlt))
  have hn : ‖Polynomial.aeval ((a : ℤ) : ℤ_[p]) F‖
      < ‖Polynomial.aeval ((a : ℤ) : ℤ_[p]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [h1, h2, hn2, one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hdiv
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  refine ⟨z, ?_⟩
  have : z ^ 2 + 1 = 0 := by simpa [F] using hz
  linear_combination this

/-- Every modulus has a choice of roots: the CRT identification `Modulus.crt` exists. -/
theorem Modulus.exists_roots {r : ℕ} (Md : Modulus r) : Nonempty Md.Roots :=
  ⟨⟨fun i => if h : Md.p i % 4 = 1 then (exists_sqrt_neg_one (Md.p i) h).choose else 0,
    fun i h => by simp only [h, ↓reduceDIte]; exact (exists_sqrt_neg_one (Md.p i) h).choose_spec⟩⟩

/-- Every integer `M ≥ 1` is the modulus of a `Modulus`. -/
theorem exists_modulus (M : ℕ) (hM : M ≠ 0) : ∃ (r : ℕ) (Md : Modulus r), Md.m = M := by
  let e := M.primeFactors.equivFin
  refine ⟨M.primeFactors.card, ⟨fun i => (e.symm i : ℕ),
    fun i => ⟨Nat.prime_of_mem_primeFactors (e.symm i).2⟩,
    fun i j h => e.symm.injective (Subtype.ext h), fun i => M.factorization (e.symm i)⟩, ?_⟩
  show ∏ i, ((e.symm i : ℕ)) ^ M.factorization (e.symm i) = M
  rw [Equiv.prod_comp e.symm (fun q : M.primeFactors => (q : ℕ) ^ M.factorization q),
    Finset.prod_coe_sort M.primeFactors (fun q => q ^ M.factorization q),
    ← Nat.prod_factorization_eq_prod_primeFactors (fun q k => q ^ k)]
  exact Nat.prod_factorization_pow_eq_self hM

/-! ## Hensel's lemma for squares, and scaling of the norm -/

theorem two_norm_ge (p : ℕ) [hp : Fact p.Prime] : (p : ℝ)⁻¹ ≤ ‖((2 : ℤ) : ℤ_[p])‖ := by
  by_cases h : p = 2
  · subst h
    have : ((2 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
    rw [this, PadicInt.norm_p]
  · have h1 : ‖((2 : ℤ) : ℤ_[p])‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _)
        (not_lt.mp fun hlt => by
          have hd := (PadicInt.norm_int_lt_one_iff_dvd _).mp hlt
          have h2' : p ∣ 2 := by exact_mod_cast hd
          exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2'))
    rw [h1]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)

theorem hensel_quad (p : ℕ) [hp : Fact p.Prime] (A c : ℤ_[p]) (hc : ‖c‖ ≤ (p : ℝ) ^ (-(3 : ℤ))) :
    ∃ y : ℤ_[p], A * y ^ 2 + 2 * y - c = 0 := by
  let F : Polynomial ℤ_[p] := Polynomial.C A * Polynomial.X ^ 2
    + Polynomial.C ((2 : ℤ) : ℤ_[p]) * Polynomial.X - Polynomial.C c
  have h1 : Polynomial.aeval (0 : ℤ_[p]) F = -c := by simp [F]
  have h2 : Polynomial.aeval (0 : ℤ_[p]) (Polynomial.derivative F) = ((2 : ℤ) : ℤ_[p]) := by
    simp [F]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hn : ‖Polynomial.aeval (0 : ℤ_[p]) F‖
      < ‖Polynomial.aeval (0 : ℤ_[p]) (Polynomial.derivative F)‖ ^ 2 := by
    rw [h1, h2, norm_neg]
    have hb := two_norm_ge p
    have hi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hi0 : 0 < (p : ℝ)⁻¹ := by positivity
    have hd : (p : ℝ) ^ (-(3 : ℤ)) < ((p : ℝ)⁻¹) ^ 2 := by
      have e1 : (p : ℝ) ^ (-(3 : ℤ)) = ((p : ℝ)⁻¹) ^ 3 := by
        rw [zpow_neg, inv_pow]; norm_cast
      rw [e1, show ((p : ℝ)⁻¹) ^ 3 = ((p : ℝ)⁻¹) ^ 2 * (p : ℝ)⁻¹ by ring]
      exact mul_lt_of_lt_one_right (pow_pos hi0 2) hi
    have he : ((p : ℝ)⁻¹) ^ 2 ≤ ‖((2 : ℤ) : ℤ_[p])‖ ^ 2 :=
      pow_le_pow_left₀ hi0.le hb 2
    exact lt_of_le_of_lt hc (lt_of_lt_of_le hd he)
  obtain ⟨y, hy, -⟩ := hensels_lemma hn
  refine ⟨y, ?_⟩
  have : ((2 : ℤ) : ℤ_[p]) = 2 := by norm_num
  simpa [F, this] using hy

/-- Hensel: a `p`-adic unit `≡ 1` modulo `p^{2k+4}` is the square of some `s ≡ 1` modulo `p^k`. -/
theorem exists_sq_eq (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (e : ℤ_[p]) :
    ∃ s : ℤ_[p], PadicInt.toZModPow k s = 1 ∧ s ^ 2 = 1 + (p : ℤ_[p]) ^ (2 * k + 4) * e := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hc : ‖(p : ℤ_[p]) ^ (k + 3) * e‖ ≤ (p : ℝ) ^ (-(3 : ℤ)) := by
    rw [norm_mul, PadicInt.norm_p_pow]
    have ha : ‖e‖ ≤ 1 := PadicInt.norm_le_one e
    have hc : (p : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(3 : ℤ)) :=
      zpow_le_zpow_right₀ hp1.le (by push_cast; omega)
    have hf : (p : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) * ‖e‖ ≤ (p : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) :=
      mul_le_of_le_one_right (by positivity) ha
    linarith
  obtain ⟨y, hy'⟩ := hensel_quad p ((p : ℤ_[p]) ^ (k + 1)) _ hc
  refine ⟨1 + (p : ℤ_[p]) ^ (k + 1) * y, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, map_one]
    have : PadicInt.toZModPow k ((p : ℤ_[p])) ^ (k + 1) = 0 := by
      rw [map_natCast, pow_succ]
      have : ((p : ZMod (p ^ k))) ^ k = 0 := by
        rw [← Nat.cast_pow]; exact ZMod.natCast_self _
      rw [this, zero_mul]
    rw [this, zero_mul, add_zero]
  · linear_combination (p : ℤ_[p]) ^ (k + 1) * hy'

/-- If `t ≢ 0` modulo `p^V` and `t' ≡ t` modulo `p^{V + 2k + 4}`, then `t' = s² t` with
`s ≡ 1` modulo `p^k`. -/
theorem exists_sq_mul_eq (p : ℕ) [hp : Fact p.Prime] (k V : ℕ) (t t' : ℤ_[p])
    (hV : PadicInt.toZModPow V t ≠ 0)
    (h : PadicInt.toZModPow (V + 2 * k + 4) t' = PadicInt.toZModPow (V + 2 * k + 4) t) :
    ∃ s : ℤ_[p], PadicInt.toZModPow k s = 1 ∧ t' = s ^ 2 * t := by
  have ht0 : t ≠ 0 := by rintro rfl; exact hV (map_zero _)
  have hspec := PadicInt.unitCoeff_spec ht0
  obtain ⟨v, hvdef⟩ : ∃ v, t.valuation = v := ⟨_, rfl⟩
  rw [hvdef] at hspec
  set u := PadicInt.unitCoeff ht0 with hu
  have hv : v < V := by
    by_contra hlt
    apply hV
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, hspec]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (not_lt.mp hlt)) _
  have hmem : t' - t ∈ Ideal.span {(p : ℤ_[p]) ^ (V + 2 * k + 4)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨s, hs1, hs2⟩ := exists_sq_eq p k
    ((p : ℤ_[p]) ^ (V - v) * c * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  refine ⟨s, hs1, ?_⟩
  have hpow : (p : ℤ_[p]) ^ (V + 2 * k + 4)
      = (p : ℤ_[p]) ^ (2 * k + 4) * (p : ℤ_[p]) ^ (V - v) * (p : ℤ_[p]) ^ v := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have huu : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hut : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * t = (p : ℤ_[p]) ^ v := by
    calc ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * t = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ v) := by
          rw [← hspec]
      _ = (p : ℤ_[p]) ^ v := by rw [← mul_assoc, huu, one_mul]
  have e1 : t' = t + (p : ℤ_[p]) ^ (V + 2 * k + 4) * c := by rw [← hc]; ring
  rw [hs2, e1, hpow]
  linear_combination (-(p : ℤ_[p]) ^ (2 * k + 4) * (p : ℤ_[p]) ^ (V - v) * c) * hut

theorem norm_scal (L : LocalFactor) (K : ℕ) (σ a b : ZMod (L.p ^ K)) :
    L.norm K (σ * a, σ * b) = σ ^ 2 * L.norm K (a, b) := by
  unfold LocalFactor.norm
  cases L.kind <;> simp only <;> ring

/-! ## Compactness of the type sets (Lemma `ds:lem:Tboundary`) -/

namespace Modulus

variable {r : ℕ} {Md : Modulus r}

/-- Lemma `ds:lem:Tboundary`, first assertion: `T(d)` is compact, that is, closed in
`∏ ℤ_{p_i}`: a point all of whose neighbourhoods `t + ∏ p_i^J ℤ_{p_i}` meet `T(d)` is in `T(d)`.
(In the level-by-level model this is immediate from the definition.) -/
theorem typeSetL_closed (d : Lam Md.L Md.k) (t : ∀ i, ℤ_[Md.p i])
    (h : ∀ J : ℕ, ∃ t' ∈ typeSetL Md d,
      ∀ i, PadicInt.toZModPow J (t' i) = PadicInt.toZModPow J (t i)) : t ∈ typeSetL Md d := by
  intro j
  obtain ⟨t', ht', hJ⟩ := h ((∑ i, Md.k i) + j)
  obtain ⟨x, hx, hN⟩ := ht' j
  refine ⟨x, hx, ?_⟩
  rw [hN]
  funext i
  have hle : Md.k i + j ≤ (∑ i, Md.k i) + j :=
    Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) j
  rw [← PadicInt.zmod_cast_comp_toZModPow _ _ hle]
  simp only [RingHom.comp_apply, hJ i]

/-- Lemma `ds:lem:Tboundary`, second assertion, in a uniform form: if `t ∈ T(d)`, `t_i ≢ 0` modulo
`p_i^{V_i}` and `t' ≡ t` modulo `p_i^{V_i + 2k_i + 4}` for all `i`, then `t' ∈ T(d)`. (`t'_i = s_i² t_i`
with `s_i ≡ 1` modulo `p_i^{k_i}` by Hensel's lemma, and `N(s x) = s² N(x)`.) -/
theorem typeSetL_of_congr (d : Lam Md.L Md.k) (t t' : ∀ i, ℤ_[Md.p i]) (ht : t ∈ typeSetL Md d)
    (V : Fin r → ℕ) (hV : ∀ i, PadicInt.toZModPow (V i) (t i) ≠ 0)
    (h : ∀ i, PadicInt.toZModPow (V i + 2 * Md.k i + 4) (t' i)
      = PadicInt.toZModPow (V i + 2 * Md.k i + 4) (t i)) : t' ∈ typeSetL Md d := by
  have hs : ∀ i, ∃ s : ℤ_[Md.p i], PadicInt.toZModPow (Md.k i) s = 1 ∧ t' i = s ^ 2 * t i :=
    fun i => exists_sq_mul_eq (Md.p i) (Md.k i) (V i) (t i) (t' i) (hV i) (h i)
  choose s hs1 hs2 using hs
  intro j
  obtain ⟨x, hx, hN⟩ := ht j
  refine ⟨fun i => (PadicInt.toZModPow (Md.k i + j) (s i) * (x i).1,
    PadicInt.toZModPow (Md.k i + j) (s i) * (x i).2), ?_, ?_⟩
  · rw [← hx]
    funext i
    have hc : ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j))
        (ZMod (Md.p i ^ Md.k i)) (PadicInt.toZModPow (Md.k i + j) (s i)) = 1 := by
      rw [← hs1 i, ← PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_add_right (Md.k i) j)]; rfl
    show (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (PadicInt.toZModPow (Md.k i + j) (s i) * (x i).1),
      ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (PadicInt.toZModPow (Md.k i + j) (s i) * (x i).2)) = _
    rw [map_mul, map_mul, hc, one_mul, one_mul]
    rfl
  · funext i
    have hNi := congrFun hN i
    show (Md.L i).norm (Md.k i + j) _ = _
    rw [norm_scal (Md.L i) (Md.k i + j) (PadicInt.toZModPow (Md.k i + j) (s i)) (x i).1 (x i).2]
    show _ * (Md.L i).norm (Md.k i + j) (x i) = _
    have : (Md.L i).norm (Md.k i + j) (x i) = PadicInt.toZModPow (Md.k i + j) (t i) := hNi
    rw [this, hs2 i, map_mul, map_pow]

theorem toZModPow_ne_zero_mono {p : ℕ} [Fact p.Prime] {a b : ℕ} (hab : a ≤ b) (t : ℤ_[p])
    (h : PadicInt.toZModPow a t ≠ 0) : PadicInt.toZModPow b t ≠ 0 := by
  intro hb
  apply h
  rw [← PadicInt.zmod_cast_comp_toZModPow _ _ hab, RingHom.comp_apply, hb, map_zero]

theorem toZModPow_eq_mono {p : ℕ} [Fact p.Prime] {a b : ℕ} (hab : a ≤ b) (t t' : ℤ_[p])
    (h : PadicInt.toZModPow b t' = PadicInt.toZModPow b t) :
    PadicInt.toZModPow a t' = PadicInt.toZModPow a t := by
  rw [← PadicInt.zmod_cast_comp_toZModPow _ _ hab, RingHom.comp_apply, RingHom.comp_apply, h]

/-- Lemma `ds:lem:Tboundary`, second assertion: `T(d) ∖ {t : t_p = 0 for some p}` is open. (With
the first assertion: the boundary of `N(B̃) = ⋃_{d ∈ B} T(d)` is contained in the `ν_m`-null set
`{t : t_p = 0 for some p ∣ m}`.) -/
theorem lem_Tboundary (d : Lam Md.L Md.k) (t : ∀ i, ℤ_[Md.p i]) (ht : t ∈ typeSetL Md d)
    (h0 : ∀ i, t i ≠ 0) :
    ∃ J : ℕ, ∀ t' : ∀ i, ℤ_[Md.p i],
      (∀ i, PadicInt.toZModPow J (t' i) = PadicInt.toZModPow J (t i)) → t' ∈ typeSetL Md d := by
  have hV : ∀ i, ∃ V : ℕ, PadicInt.toZModPow V (t i) ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    exact h0 i (PadicInt.ext_of_toZModPow.mp fun n => by rw [hcon n, map_zero])
  choose V hV using hV
  refine ⟨∑ i, (V i + 2 * Md.k i + 4), fun t' ht' => typeSetL_of_congr d t t' ht V hV fun i => ?_⟩
  exact toZModPow_eq_mono (Finset.single_le_sum (f := fun i => V i + 2 * Md.k i + 4)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _ _ (ht' i)

end Modulus

/-! ## The groups `U_m`, `U_m⁺`, `Ū_m` and `m`-typical norms -/

section Units

variable (m : ℕ) [NeZero m]

/-- Multiplication of `𝒪/m = (ℤ/m)[i]` in the coordinates `(a, b) = a + bi`. -/
def gmul (z w : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The norm `𝒪/m → ℤ/m`. -/
def gnorm (z : ZMod m × ZMod m) : ZMod m := z.1 ^ 2 + z.2 ^ 2

/-- `w̄ / w = w̄² / N(w)` for a unit `w` of `𝒪/m`. -/
def ratio (w : ZMod m × ZMod m) : ZMod m × ZMod m :=
  ((w.1 ^ 2 - w.2 ^ 2) * (gnorm m w)⁻¹, (-2 * w.1 * w.2) * (gnorm m w)⁻¹)

/-- The image of `𝒪^× = {±1, ±i}` in `𝒪/m`. -/
def unitsO : Finset (ZMod m × ZMod m) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- `U_m = {w̄/w : w ∈ (𝒪/m)^×}`. (`w` is a unit of `𝒪/m` if and only if `N(w)` is a unit of
`ℤ/m`, written here as `N(w) · N(w)⁻¹ = 1`.) -/
def Um : Finset (ZMod m × ZMod m) :=
  (univ.filter fun w => gnorm m w * (gnorm m w)⁻¹ = 1).image (ratio m)

/-- The coset `u 𝒪^×`. -/
def orbit (u : ZMod m × ZMod m) : Finset (ZMod m × ZMod m) := (unitsO m).image fun ε => gmul m ε u

/-- `U_m⁺ = U_m · 𝒪^×`. -/
def Uplus : Finset (ZMod m × ZMod m) := (Um m).biUnion (orbit m)

/-- `Ū_m = U_m⁺ / 𝒪^×`, as the set of cosets of `𝒪^×` in `U_m⁺`. -/
def Ubar : Finset (Finset (ZMod m × ZMod m)) := (Um m).image (orbit m)

/-- `u_m`, the order of `Ū_m`. -/
def uBar : ℕ := (Ubar m).card

/-- `q` is a split prime not dividing `m` that divides `n` exactly once, and a prime `ϖ = a + bi`
above `q` has `g(ϖ) = u 𝒪^×` in `Ū_m`. -/
def SplitExact (n q : ℕ) (u : ZMod m × ZMod m) : Prop :=
  q.Prime ∧ q % 4 = 1 ∧ ¬ q ∣ m ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = q ∧ ratio m ((a : ZMod m), (b : ZMod m)) ∈ orbit m u

/-- Definition `ds:def:typical`: `n` is `m`-typical. -/
def Typical (n : ℕ) : Prop :=
  ∀ u ∈ Um m, ∃ q q' : ℕ, q ≠ q' ∧ SplitExact m n q u ∧ SplitExact m n q' u

end Units

/-! ## Elements of norm one and quotients `w̄/w` (for Lemma `ds:lem:units`)

Hilbert's Theorem 90 in explicit form: if `N(t) = 1` then `t = w̄/w` with `w = 1 + t̄` or
`w = i(1 - t̄)`; one of the two is a unit at an odd prime. At `p = 2`, `t = ε w̄/w` with
`ε ∈ {±1, ±i}` and `w = (1 + ε⁻¹t̄)/2`, which costs two `2`-adic digits. -/

theorem zmod_inv_eq {n : ℕ} (x v : ZMod n) (h : x * v = 1) : x⁻¹ = v := by
  have hu : IsUnit x := IsUnit.of_mul_eq_one v h
  calc x⁻¹ = x⁻¹ * (x * v) := by rw [h, mul_one]
    _ = v := by rw [← mul_assoc, ZMod.inv_mul_of_unit x hu, one_mul]

section Hom
variable {n n' : ℕ} (f : ZMod n →+* ZMod n')

/-- A ring homomorphism `ℤ/n → ℤ/n'` applied to both coordinates. -/
def pmap (z : ZMod n × ZMod n) : ZMod n' × ZMod n' := (f z.1, f z.2)

theorem gnorm_pmap [NeZero n] [NeZero n'] (z : ZMod n × ZMod n) : gnorm n' (pmap f z) = f (gnorm n z) := by
  simp [gnorm, pmap]

theorem gmul_pmap [NeZero n] [NeZero n'] (z w : ZMod n × ZMod n) :
    gmul n' (pmap f z) (pmap f w) = pmap f (gmul n z w) := by
  simp [gmul, pmap]

theorem unit_pmap [NeZero n] [NeZero n'] (w : ZMod n × ZMod n) (h : gnorm n w * (gnorm n w)⁻¹ = 1) :
    gnorm n' (pmap f w) * (gnorm n' (pmap f w))⁻¹ = 1 := by
  rw [gnorm_pmap]
  exact ZMod.mul_inv_of_unit _ ((IsUnit.of_mul_eq_one _ h).map f)

theorem ratio_pmap [NeZero n] [NeZero n'] (w : ZMod n × ZMod n) (h : gnorm n w * (gnorm n w)⁻¹ = 1) :
    ratio n' (pmap f w) = pmap f (ratio n w) := by
  have hi : (gnorm n' (pmap f w))⁻¹ = f ((gnorm n w)⁻¹) :=
    zmod_inv_eq _ _ (by rw [gnorm_pmap, ← map_mul, h, map_one])
  unfold ratio
  rw [hi]
  ext <;> simp [pmap, map_ofNat]

end Hom

theorem gnorm_gmul (n : ℕ) [NeZero n] (z w : ZMod n × ZMod n) :
    gnorm n (gmul n z w) = gnorm n z * gnorm n w := by
  simp only [gnorm, gmul]; ring

theorem gnorm_ratio (n : ℕ) [NeZero n] (w : ZMod n × ZMod n) (h : gnorm n w * (gnorm n w)⁻¹ = 1) :
    gnorm n (ratio n w) = 1 := by
  have e : gnorm n (ratio n w) = (gnorm n w * (gnorm n w)⁻¹) ^ 2 := by
    simp only [gnorm, ratio]; ring
  rw [e, h, one_pow]

theorem ratio_eq_of {n : ℕ} [NeZero n] (w t : ZMod n × ZMod n) (v : ZMod n)
    (hv : gnorm n w * v = 1) (h1 : w.1 ^ 2 - w.2 ^ 2 = t.1 * gnorm n w)
    (h2 : -2 * w.1 * w.2 = t.2 * gnorm n w) :
    gnorm n w * (gnorm n w)⁻¹ = 1 ∧ ratio n w = t := by
  have hi := zmod_inv_eq _ _ hv
  refine ⟨by rw [hi]; exact hv, ?_⟩
  unfold ratio
  rw [hi, h1, h2]
  ext
  · show t.1 * gnorm n w * v = t.1
    rw [mul_assoc, hv, mul_one]
  · show t.2 * gnorm n w * v = t.2
    rw [mul_assoc, hv, mul_one]

theorem isUnit_of_cast {p : ℕ} [hp : Fact p.Prime] {k K : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K)
    (x : ZMod (p ^ K))
    (h : IsUnit (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k)) x)) : IsUnit x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.isUnit_iff_coprime] at h
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) h)

/-- Lifting an element `ε · w̄/w` of `U⁺` modulo `p^k` to an element of norm `1` modulo `p^K`. -/
theorem exists_norm_one_lift {p : ℕ} [hp : Fact p.Prime] {k K : ℕ} (hkK : k ≤ K)
    (c : ZMod (p ^ k) × ZMod (p ^ k)) (hc : gnorm (p ^ k) c * (gnorm (p ^ k) c)⁻¹ = 1)
    (E : ℤ × ℤ) (hE : E.1 ^ 2 + E.2 ^ 2 = 1) :
    ∃ z : ZMod (p ^ K) × ZMod (p ^ K), z.1 ^ 2 + z.2 ^ 2 = 1 ∧
      pmap (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k))) z
        = gmul (p ^ k) ((E.1 : ZMod (p ^ k)), (E.2 : ZMod (p ^ k))) (ratio (p ^ k) c) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨(1, 0), by simp, Subsingleton.elim _ _⟩
  · obtain ⟨a, ha⟩ := ZMod.castHom_surjective (pow_dvd_pow p hkK) c.1
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective (pow_dvd_pow p hkK) c.2
    have hfab : pmap (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k))) (a, b) = c := Prod.ext ha hb
    have hu : IsUnit (gnorm (p ^ K) (a, b)) := by
      apply isUnit_of_cast hk hkK
      rw [← gnorm_pmap, hfab]
      exact IsUnit.of_mul_eq_one _ hc
    have hN := ZMod.mul_inv_of_unit _ hu
    have hEK : gnorm (p ^ K) ((E.1 : ZMod (p ^ K)), (E.2 : ZMod (p ^ K))) = 1 := by
      simp only [gnorm]; exact_mod_cast congrArg (Int.cast : ℤ → ZMod (p ^ K)) hE
    refine ⟨gmul (p ^ K) ((E.1 : ZMod (p ^ K)), (E.2 : ZMod (p ^ K))) (ratio (p ^ K) (a, b)), ?_, ?_⟩
    · show gnorm (p ^ K) _ = 1
      rw [gnorm_gmul, gnorm_ratio _ _ hN, hEK, mul_one]
    · rw [← gmul_pmap, ← ratio_pmap _ _ hN, hfab]
      congr 1
      simp [pmap]

theorem exists_ratio_eq_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ)
    (t : ZMod (p ^ k) × ZMod (p ^ k)) (ht : t.1 ^ 2 + t.2 ^ 2 = 1) :
    ∃ w, gnorm (p ^ k) w * (gnorm (p ^ k) w)⁻¹ = 1 ∧ ratio (p ^ k) w = t := by
  obtain _ | k := k
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨(1, 0), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have h4 : IsUnit ((2 + 2 * t.1) + (2 - 2 * t.1) : ZMod (p ^ (k + 1))) := by
      have : (2 + 2 * t.1) + (2 - 2 * t.1) = ((2 ^ 2 : ℕ) : ZMod (p ^ (k + 1))) := by
        push_cast; ring
      rw [this, ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h4 with h | h
    · have hg : gnorm (p ^ (k + 1)) (1 + t.1, -t.2) = 2 + 2 * t.1 := by
        simp only [gnorm]; linear_combination ht
      refine ⟨(1 + t.1, -t.2), ratio_eq_of _ t (2 + 2 * t.1)⁻¹ ?_ ?_ ?_⟩
      · rw [hg]; exact ZMod.mul_inv_of_unit _ h
      · rw [hg]; show (1 + t.1) ^ 2 - (-t.2) ^ 2 = _; linear_combination -ht
      · rw [hg]; show -2 * (1 + t.1) * (-t.2) = _; ring
    · have hg : gnorm (p ^ (k + 1)) (-t.2, 1 - t.1) = 2 - 2 * t.1 := by
        simp only [gnorm]; linear_combination ht
      refine ⟨(-t.2, 1 - t.1), ratio_eq_of _ t (2 - 2 * t.1)⁻¹ ?_ ?_ ?_⟩
      · rw [hg]; exact ZMod.mul_inv_of_unit _ h
      · rw [hg]; show (-t.2) ^ 2 - (1 - t.1) ^ 2 = _; linear_combination ht
      · rw [hg]; show -2 * (-t.2) * (1 - t.1) = _; ring

theorem two_core (k : ℕ) (A B c : ℤ) (hA : A % 4 = 1) (h : A ^ 2 + B ^ 2 = 1 + 2 ^ (k + 2) * c) :
    ∃ w, gnorm (2 ^ k) w * (gnorm (2 ^ k) w)⁻¹ = 1 ∧
      ratio (2 ^ k) w = ((A : ZMod (2 ^ k)), (B : ZMod (2 ^ k))) := by
  obtain ⟨s, rfl⟩ : ∃ s, A = 1 + 4 * s := ⟨A / 4, by omega⟩
  have hB : B % 2 = 0 := by
    by_contra hodd
    obtain ⟨y, rfl⟩ : ∃ y, B = 2 * y + 1 := ⟨B / 2, by omega⟩
    obtain ⟨X, hX⟩ : ∃ X : ℤ, (1 + 4 * s) ^ 2 + (2 * y + 1) ^ 2 = 2 + 4 * X :=
      ⟨4 * s ^ 2 + 2 * s + y ^ 2 + y, by ring⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℤ, (2 : ℤ) ^ (k + 2) * c = 4 * Y := ⟨2 ^ k * c, by ring⟩
    omega
  obtain ⟨y, rfl⟩ : ∃ y, B = 2 * y := ⟨B / 2, by omega⟩
  have hQ : (2 : ℤ) ^ k * c = 2 * s + 4 * s ^ 2 + y ^ 2 := by
    have h4 : 4 * ((2 : ℤ) ^ k * c) = 4 * (2 * s + 4 * s ^ 2 + y ^ 2) := by
      linear_combination (-1 : ℤ) * h
    exact mul_left_cancel₀ (by norm_num) h4
  have h2k : (2 : ZMod (2 ^ k)) ^ k = 0 := by
    have := ZMod.natCast_self (2 ^ k)
    push_cast at this
    exact this
  have hQz : (2 * (s : ZMod (2 ^ k)) + 4 * (s : ZMod (2 ^ k)) ^ 2 + (y : ZMod (2 ^ k)) ^ 2) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod (2 ^ k)) hQ
    push_cast at this
    rw [← this, h2k, zero_mul]
  have hg : gnorm (2 ^ k) ((1 + 2 * s : ℤ), ((-y : ℤ) : ZMod (2 ^ k))) = 1 + 2 * (s : ZMod (2 ^ k)) := by
    simp only [gnorm]; push_cast; linear_combination hQz
  have hu : IsUnit (1 + 2 * (s : ZMod (2 ^ k))) := by
    apply IsNilpotent.isUnit_one_add
    exact ⟨k, by rw [mul_pow, h2k, zero_mul]⟩
  refine ⟨((1 + 2 * s : ℤ), ((-y : ℤ) : ZMod (2 ^ k))),
    ratio_eq_of _ _ (1 + 2 * (s : ZMod (2 ^ k)))⁻¹ ?_ ?_ ?_⟩
  · rw [hg]; exact ZMod.mul_inv_of_unit _ hu
  · rw [hg]
    show (((1 + 2 * s : ℤ) : ZMod (2 ^ k))) ^ 2 - (((-y : ℤ) : ZMod (2 ^ k))) ^ 2
      = ((1 + 4 * s : ℤ) : ZMod (2 ^ k)) * _
    push_cast
    linear_combination -hQz
  · rw [hg]
    show -2 * (((1 + 2 * s : ℤ) : ZMod (2 ^ k))) * (((-y : ℤ) : ZMod (2 ^ k)))
      = ((2 * y : ℤ) : ZMod (2 ^ k)) * _
    push_cast
    ring

/-- The four units of `ℤ[i]`, as pairs of integers. -/
def units4 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

theorem exists_ratio_eq_two (k : ℕ) (z : ZMod (2 ^ (k + 2)) × ZMod (2 ^ (k + 2)))
    (h : z.1 ^ 2 + z.2 ^ 2 = 1) :
    ∃ E ∈ units4, ∃ w : ZMod (2 ^ k) × ZMod (2 ^ k), gnorm (2 ^ k) w * (gnorm (2 ^ k) w)⁻¹ = 1 ∧
      gmul (2 ^ k) ((E.1 : ZMod (2 ^ k)), (E.2 : ZMod (2 ^ k))) (ratio (2 ^ k) w)
        = pmap (ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k 2)) (ZMod (2 ^ k))) z := by
  obtain ⟨α, β⟩ := z
  obtain ⟨A, rfl⟩ := ZMod.intCast_surjective α
  obtain ⟨B, rfl⟩ := ZMod.intCast_surjective β
  have hd : (((2 ^ (k + 2) : ℕ) : ℤ)) ∣ A ^ 2 + B ^ 2 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination h
  obtain ⟨c, hc⟩ := hd
  have hc' : A ^ 2 + B ^ 2 = 1 + 2 ^ (k + 2) * c := by
    push_cast at hc; linarith
  have hpm : pmap (ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k 2)) (ZMod (2 ^ k)))
      ((A : ZMod (2 ^ (k + 2))), (B : ZMod (2 ^ (k + 2))))
      = ((A : ZMod (2 ^ k)), (B : ZMod (2 ^ k))) := by simp [pmap]
  rw [hpm]
  have hcases : A % 4 = 1 ∨ A % 4 = 3 ∨ B % 4 = 1 ∨ B % 4 = 3 := by
    by_contra hcon
    obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by omega⟩
    obtain ⟨X, hX⟩ : ∃ X : ℤ, (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * X := ⟨a ^ 2 + b ^ 2, by ring⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℤ, (2 : ℤ) ^ (k + 2) * c = 4 * Y := ⟨2 ^ k * c, by ring⟩
    omega
  rcases hcases with h1 | h1 | h1 | h1
  · obtain ⟨w, hw, hr⟩ := two_core k A B c h1 hc'
    exact ⟨(1, 0), by simp [units4], w, hw, by rw [hr]; simp [gmul]⟩
  · obtain ⟨w, hw, hr⟩ := two_core k (-A) (-B) c (by omega) (by rw [← hc']; ring)
    exact ⟨(-1, 0), by simp [units4], w, hw, by rw [hr]; simp [gmul]⟩
  · obtain ⟨w, hw, hr⟩ := two_core k B (-A) c h1 (by rw [← hc']; ring)
    exact ⟨(0, 1), by simp [units4], w, hw, by rw [hr]; simp [gmul]⟩
  · obtain ⟨w, hw, hr⟩ := two_core k (-B) A c (by omega) (by rw [← hc']; ring)
    exact ⟨(0, -1), by simp [units4], w, hw, by rw [hr]; simp [gmul]⟩

theorem exists_ratio_eq_two' {p : ℕ} [Fact p.Prime] (hp : p = 2) (k : ℕ)
    (z : ZMod (p ^ (k + 2)) × ZMod (p ^ (k + 2))) (h : z.1 ^ 2 + z.2 ^ 2 = 1) :
    ∃ E ∈ units4, ∃ w : ZMod (p ^ k) × ZMod (p ^ k), gnorm (p ^ k) w * (gnorm (p ^ k) w)⁻¹ = 1 ∧
      gmul (p ^ k) ((E.1 : ZMod (p ^ k)), (E.2 : ZMod (p ^ k))) (ratio (p ^ k) w)
        = pmap (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right k 2)) (ZMod (p ^ k))) z := by
  subst hp
  exact exists_ratio_eq_two k z h

theorem units4_norm {E : ℤ × ℤ} (hE : E ∈ units4) : E.1 ^ 2 + E.2 ^ 2 = 1 := by
  simp only [units4, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl <;> norm_num

theorem unitsO_eq (m : ℕ) [NeZero m] (ε : ZMod m × ZMod m) :
    ε ∈ unitsO m ↔ ∃ E ∈ units4, ε = ((E.1 : ZMod m), (E.2 : ZMod m)) := by
  simp [unitsO, units4]

theorem gmul_conj_cancel (n : ℕ) [NeZero n] (e1 e2 : ZMod n) (h : e1 ^ 2 + e2 ^ 2 = 1)
    (c : ZMod n × ZMod n) : gmul n (e1, e2) (gmul n (e1, -e2) c) = c := by
  ext
  · simp only [gmul]; linear_combination c.1 * h
  · simp only [gmul]; linear_combination c.2 * h

/-! ## Gaussian integers modulo `m` (for Theorem `ds:thm:LG`(a))

`gred m z` is the class of `z ∈ ℤ[i]` in `𝒪/m = (ℤ/m)²`; `gπ m` is the quotient map to the ring
`ℤ[i]/m`, in which the congruences of the proof of `ds:thm:LG`(a) are computed.

**Local side.** No classification of the Gaussian primes is needed: if `N(ξ) = P s` with
`gcd(s, P) = 1` then `g = gcd(ξ, P)` has norm `P` (`exists_dvd_norm_eq`). This replaces the
"patterns" of the paper: `exists_adjust` changes `z` at one prime so that `p^e ∣ ξ z̄`, and then
`η = c ξ z̄ / p^e` has norm `≡ 1` and `η z ≡ ξ` (`exists_eta`).

**Global side.** `Good1 m n z x`: a single exchange `ϖ → ϖ̄` at a prime `ϖ ∣ z` multiplies `z` by
`ε x̄/x` modulo `m`. If `n` is typical, finitely many exchanges turn `z` into an *oriented* `z₀`
for which every class is obtained by a single exchange (`exists_oriented`, induction on the
number of classes not yet obtained; this is the paper's choice of orientation), and `z ∈ z₀ U_m⁺`. -/

/-- Reduction of a Gaussian integer modulo `m`. -/
def gred (m : ℕ) (z : GaussianInt) : ZMod m × ZMod m := ((z.re : ZMod m), (z.im : ZMod m))

theorem gint_norm (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem gred_mul (m : ℕ) [NeZero m] (x y : GaussianInt) :
    gred m (x * y) = gmul m (gred m x) (gred m y) := by
  ext <;> simp [gred, gmul]; ring

theorem gred_eq_iff (m : ℕ) (x y : GaussianInt) :
    gred m x = gred m y ↔ ((m : ℤ) : GaussianInt) ∣ x - y := by
  rw [Zsqrtd.intCast_dvd]
  simp only [gred, Prod.mk.injEq, Zsqrtd.re_sub, Zsqrtd.im_sub]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub,
    dvd_sub_comm, dvd_sub_comm (b := y.im)]

theorem exists_dvd_norm_eq (ξ : GaussianInt) (P s : ℤ) (hP : 0 ≤ P) (h : ξ.norm = P * s)
    (hs : IsCoprime s P) : ∃ g : GaussianInt, g ∣ ξ ∧ g.norm = P := by
  obtain ⟨g, hg⟩ : ∃ g, g = EuclideanDomain.gcd ξ (P : GaussianInt) := ⟨_, rfl⟩
  have hd1 : g ∣ ξ := hg ▸ EuclideanDomain.gcd_dvd_left _ _
  have hd2 : g ∣ (P : GaussianInt) := hg ▸ EuclideanDomain.gcd_dvd_right _ _
  refine ⟨g, hd1, ?_⟩
  have h1 : g.norm ∣ P := by
    obtain ⟨t, ht⟩ := hd1
    obtain ⟨t', ht'⟩ := hd2
    have a1 : g.norm ∣ P * s := by rw [← h, ht, Zsqrtd.norm_mul]; exact dvd_mul_right _ _
    have a2 : g.norm ∣ P * P := by
      have := congrArg Zsqrtd.norm ht'
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at this
      rw [this]; exact dvd_mul_right _ _
    obtain ⟨a, b, hab⟩ := hs
    have : P = a * (P * s) + b * (P * P) := by linear_combination -P * hab
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right a1 _) (dvd_mul_of_dvd_right a2 _)
  have h2 : P ∣ g.norm := by
    have e := EuclideanDomain.gcd_eq_gcd_ab ξ (P : GaussianInt)
    rw [← hg] at e
    have hx : ((P * s : ℤ) : GaussianInt) = ξ * star ξ := by rw [← h]; exact Zsqrtd.norm_eq_mul_conj ξ
    have : ((P : ℤ) : GaussianInt) ∣ ((g.norm : ℤ) : GaussianInt) := by
      rw [Zsqrtd.norm_eq_mul_conj]
      set A := EuclideanDomain.gcdA ξ (P : GaussianInt)
      set B := EuclideanDomain.gcdB ξ (P : GaussianInt)
      refine ⟨(s : GaussianInt) * A * star A + ξ * A * star B + star ξ * star A * B
        + P * B * star B, ?_⟩
      have hsP : star (P : GaussianInt) = P := by simp
      rw [e, star_add, star_mul', star_mul', hsP]
      push_cast at hx
      linear_combination (-A * star A) * hx
    exact (Zsqrtd.intCast_dvd_intCast _ _).mp this
  exact Int.dvd_antisymm (Zsqrtd.norm_nonneg (by norm_num) _) hP h1 h2

theorem exists_adjust (z ξ : GaussianInt) (P n' s : ℤ) (hP : 0 < P) (hz : z.norm = P * n')
    (hn' : IsCoprime n' P) (hξ : ξ.norm = P * s) (hs : IsCoprime s P) :
    ∃ z' : GaussianInt, z'.norm = z.norm ∧ (P : GaussianInt) ∣ ξ * star z' ∧
      ∀ (Q : ℤ) (ξ' : GaussianInt), IsCoprime Q P → (Q : GaussianInt) ∣ ξ' * star z →
        (Q : GaussianInt) ∣ ξ' * star z' := by
  obtain ⟨g, ⟨ξ1, hξ1⟩, hg⟩ := exists_dvd_norm_eq ξ P s hP.le hξ hs
  obtain ⟨g0, ⟨t, ht⟩, hg0⟩ := exists_dvd_norm_eq z P n' hP.le hz hn'
  have hgg : g * star g = (P : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hg]
  have hgg0 : g0 * star g0 = (P : GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj, hg0]
  refine ⟨g * t, ?_, ?_, ?_⟩
  · rw [ht, Zsqrtd.norm_mul, Zsqrtd.norm_mul, hg, hg0]
  · refine ⟨ξ1 * star t, ?_⟩
    rw [hξ1, star_mul']
    linear_combination (ξ1 * star t) * hgg
  · rintro Q ξ' ⟨a, b, hab⟩ ⟨w, hw⟩
    rw [ht, star_mul'] at hw
    refine ⟨(a : GaussianInt) * (ξ' * star (g * t)) + b * w * star g * g0, ?_⟩
    have hab' : (a : GaussianInt) * Q + b * P = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → GaussianInt) hab
    rw [star_mul']
    linear_combination (-(ξ' * (star g * star t))) * hab' - (b * (ξ' * (star g * star t))) * hgg0
      + (b * star g * g0) * hw

theorem exists_eta (z ξ : GaussianInt) (P Q n' c u s : ℤ) (hP : P ≠ 0)
    (hz : z.norm = P * n') (hc : c * n' = 1 + Q * u) (hξ : ξ.norm = P * n' + P * Q * s)
    (hd : (P : GaussianInt) ∣ ξ * star z) :
    ∃ η : GaussianInt, Q ∣ η.norm - 1 ∧ (Q : GaussianInt) ∣ η * z - ξ := by
  obtain ⟨w, hw⟩ := hd
  refine ⟨c * w, ?_, ?_⟩
  · have hNw : P * P * w.norm = (P * n' + P * Q * s) * (P * n') := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_conj, Zsqrtd.norm_intCast, hξ, hz] at this
      linarith
    have hNw' : w.norm = (n' + Q * s) * n' := by
      have hPP : P * P ≠ 0 := mul_ne_zero hP hP
      apply mul_left_cancel₀ hPP
      rw [hNw]; ring
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast, hNw']
    refine ⟨2 * u + Q * u ^ 2 + c ^ 2 * n' * s, ?_⟩
    linear_combination (c * n' + 1 + Q * u) * hc
  · have hzz : (z.norm : GaussianInt) = z * star z := Zsqrtd.norm_eq_mul_conj z
    rw [hz] at hzz
    push_cast at hzz
    have hP' : (P : GaussianInt) ≠ 0 := by exact_mod_cast hP
    have hc' : (c : GaussianInt) * n' = 1 + Q * u := by
      exact_mod_cast congrArg (Int.cast : ℤ → GaussianInt) hc
    refine ⟨u * ξ, ?_⟩
    apply mul_left_cancel₀ hP'
    linear_combination (-(c : GaussianInt) * z) * hw - (c * ξ) * hzz + (P * ξ) * hc'

theorem exists_forall_of_antitone {α : Type*} [Finite α] (S : ℕ → α → Prop)
    (anti : ∀ j j' t, j ≤ j' → S j' t → S j t) (h : ∀ j, ∃ t, S j t) : ∃ t, ∀ j, S j t := by
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  cases nonempty_fintype α
  obtain ⟨t, ht⟩ := h (Finset.univ.sup f)
  exact hf t (anti _ _ t (Finset.le_sup (Finset.mem_univ t)) ht)

/-- The ideal `m ℤ[i]`. -/
abbrev gI (m : ℕ) : Ideal GaussianInt := Ideal.span {((m : ℤ) : GaussianInt)}

/-- The quotient map `ℤ[i] → ℤ[i]/m`. -/
abbrev gπ (m : ℕ) : GaussianInt →+* GaussianInt ⧸ gI m := Ideal.Quotient.mk _

theorem gπ_eq_iff (m : ℕ) (x y : GaussianInt) : gπ m x = gπ m y ↔ gred m x = gred m y := by
  rw [gred_eq_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- Conjugation on pairs. -/
def cj {m : ℕ} (p : ZMod m × ZMod m) : ZMod m × ZMod m := (p.1, -p.2)

theorem gred_star (m : ℕ) (x : GaussianInt) : gred m (star x) = cj (gred m x) := by
  simp [gred, cj]

theorem gπ_star (m : ℕ) {x y : GaussianInt} (h : gπ m x = gπ m y) :
    gπ m (star x) = gπ m (star y) := by
  rw [gπ_eq_iff] at h ⊢
  rw [gred_star, gred_star, h]

theorem gnorm_gred (m : ℕ) [NeZero m] (x : GaussianInt) :
    gnorm m (gred m x) = ((x.norm : ℤ) : ZMod m) := by
  simp [gnorm, gred, gint_norm]

/-- A lift of a class modulo `m` to `ℤ[i]`. -/
def glift (m : ℕ) (p : ZMod m × ZMod m) : GaussianInt := ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩

theorem gred_glift (m : ℕ) [NeZero m] (p : ZMod m × ZMod m) : gred m (glift m p) = p := by
  simp [gred, glift]

/-- `x` is a unit modulo `m`. -/
def gunit (m : ℕ) (x : GaussianInt) : Prop := IsUnit ((x.norm : ℤ) : ZMod m)

theorem gunit_one (m : ℕ) : gunit m 1 := by simp [gunit]

theorem gunit_mul (m : ℕ) {x y : GaussianInt} (hx : gunit m x) (hy : gunit m y) :
    gunit m (x * y) := by
  unfold gunit at *
  rw [Zsqrtd.norm_mul]; push_cast; exact hx.mul hy

theorem gunit_star (m : ℕ) {x : GaussianInt} (hx : gunit m x) : gunit m (star x) := by
  unfold gunit at *
  rwa [Zsqrtd.norm_conj]

theorem gunit_of_norm_prime (m : ℕ) {ϖ : GaussianInt} {q : ℕ} (hN : ϖ.norm = q) (hq : q.Prime)
    (hqm : ¬ q ∣ m) : gunit m ϖ := by
  unfold gunit
  rw [hN]
  exact_mod_cast (ZMod.isUnit_iff_coprime q m).mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm)

theorem gπ_intCast_eq_zero (m : ℕ) {k : ℤ} (h : (m : ℤ) ∣ k) :
    gπ m ((k : ℤ) : GaussianInt) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by push_cast; rfl⟩

theorem isUnit_gπ (m : ℕ) [NeZero m] {x : GaussianInt} (hx : gunit m x) : IsUnit (gπ m x) := by
  obtain ⟨c, hc⟩ := hx.exists_right_inv
  obtain ⟨C, rfl⟩ := ZMod.intCast_surjective c
  have hd : (m : ℤ) ∣ x.norm * C - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination hc
  have h0 := gπ_intCast_eq_zero m hd
  have hn : (x.norm : GaussianInt) = x * star x := Zsqrtd.norm_eq_mul_conj x
  apply IsUnit.of_mul_eq_one (gπ m (star x * C))
  rw [← map_mul, ← sub_eq_zero, ← map_one (gπ m), ← map_sub, ← h0]
  congr 1
  push_cast
  rw [hn]; ring

theorem gπ_mul_star_of_norm_one (m : ℕ) {ε : GaussianInt} (h : ε.norm = 1) :
    gπ m ε * gπ m (star ε) = 1 := by
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, h]; simp

theorem gmul_ratio (m : ℕ) [NeZero m] (W : ZMod m × ZMod m)
    (h : gnorm m W * (gnorm m W)⁻¹ = 1) : gmul m (ratio m W) W = cj W := by
  ext
  · simp only [gmul, ratio, cj, gnorm] at h ⊢; linear_combination W.1 * h
  · simp only [gmul, ratio, cj, gnorm] at h ⊢; linear_combination (-W.2) * h

theorem pair_rel (m : ℕ) [NeZero m] (X Pw E : ZMod m × ZMod m)
    (hX : gnorm m X * (gnorm m X)⁻¹ = 1) (hP : gnorm m Pw * (gnorm m Pw)⁻¹ = 1)
    (h : gmul m E (ratio m X) = ratio m Pw) :
    gmul m (cj Pw) X = gmul m (gmul m E (cj X)) Pw := by
  rw [← gmul_ratio m X hX, ← gmul_ratio m Pw hP, ← h]
  ext <;> simp only [gmul] <;> ring

theorem gmul_right_cancel (m : ℕ) [NeZero m] (A B W : ZMod m × ZMod m)
    (hW : gnorm m W * (gnorm m W)⁻¹ = 1) (h : gmul m A W = gmul m B W) : A = B := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [gmul, gnorm] at h1 h2 hW
  ext
  · linear_combination ((W.1 ^ 2 + W.2 ^ 2)⁻¹ * W.1) * h1 + ((W.1 ^ 2 + W.2 ^ 2)⁻¹ * W.2) * h2 - (A.1 - B.1) * hW
  · linear_combination ((W.1 ^ 2 + W.2 ^ 2)⁻¹ * W.1) * h2 - ((W.1 ^ 2 + W.2 ^ 2)⁻¹ * W.2) * h1 - (A.2 - B.2) * hW

/-- `ϖ` is a prime of `ℤ[i]` above a prime `q ∤ m`, `q² ∤ n`, dividing `z`. -/
def FlipAt (m n : ℕ) (z ϖ : GaussianInt) : Prop :=
  ∃ q : ℕ, q.Prime ∧ ¬ q ∣ m ∧ ¬ q ^ 2 ∣ n ∧ ϖ.norm = q ∧ ϖ ∣ z

/-- `ϖ̄/ϖ ≡ ε x̄/x` modulo `m` for a unit `ε` of `ℤ[i]`. -/
def SameCls (m : ℕ) (ϖ x : GaussianInt) : Prop :=
  ∃ ε : GaussianInt, ε.norm = 1 ∧ gπ m (star ϖ) * gπ m x = gπ m ε * gπ m (star x) * gπ m ϖ

/-- Some exchange `ϖ → ϖ̄` in `z` multiplies `z` by the class of `x̄/x`. -/
def Good1 (m n : ℕ) (z x : GaussianInt) : Prop := ∃ ϖ, FlipAt m n z ϖ ∧ SameCls m ϖ x

theorem Good1_congr (m n : ℕ) {z x x' : GaussianInt} (h : gπ m x = gπ m x')
    (hG : Good1 m n z x) : Good1 m n z x' := by
  obtain ⟨ϖ, hF, ε, hε, hC⟩ := hG
  exact ⟨ϖ, hF, ε, hε, by rw [← h, ← gπ_star m h]; exact hC⟩

theorem sameCls_of_splitExact (m n q : ℕ) [NeZero m] (x : GaussianInt) (hx : gunit m x)
    (h : SplitExact m n q (ratio m (gred m x))) :
    q.Prime ∧ ¬ q ∣ m ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ ∃ ϖ : GaussianInt, ϖ.norm = q ∧ SameCls m ϖ x := by
  obtain ⟨hq, -, hqm, hqn, hq2, a, b, hab, hor⟩ := h
  refine ⟨hq, hqm, hqn, hq2, ⟨a, b⟩, by rw [gint_norm]; exact hab, ?_⟩
  rw [orbit, Finset.mem_image] at hor
  obtain ⟨ε, hε, hεr⟩ := hor
  obtain ⟨E, hE, rfl⟩ := (unitsO_eq m ε).mp hε
  refine ⟨⟨E.1, E.2⟩, by rw [gint_norm]; exact units4_norm hE, ?_⟩
  rw [← map_mul, ← map_mul, ← map_mul, gπ_eq_iff, gred_mul, gred_mul, gred_mul, gred_star,
    gred_star]
  have hX : gnorm m (gred m x) * (gnorm m (gred m x))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (by rw [gnorm_gred]; exact hx)
  have hP : gnorm m ((a : ZMod m), (b : ZMod m)) * (gnorm m ((a : ZMod m), (b : ZMod m)))⁻¹ = 1 := by
    apply ZMod.mul_inv_of_unit
    have : gnorm m ((a : ZMod m), (b : ZMod m)) = ((q : ℕ) : ZMod m) := by
      simp only [gnorm]; exact_mod_cast congrArg (Int.cast : ℤ → ZMod m) hab
    rw [this]
    exact (ZMod.isUnit_iff_coprime q m).mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqm)
  exact pair_rel m (gred m x) ((a : ZMod m), (b : ZMod m)) _ hX hP hεr

theorem prime_of_norm_prime {ϖ : GaussianInt} {q : ℕ} (hN : ϖ.norm = q) (hq : q.Prime) :
    Prime ϖ := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hN] at this
    simp only [Int.natAbs_natCast] at this
    exact hq.ne_one this
  · have h := congrArg Zsqrtd.norm hab
    rw [hN, Zsqrtd.norm_mul] at h
    have h' : q = a.norm.natAbs * b.norm.natAbs := by
      rw [← Int.natAbs_mul, ← h]; simp
    rcases (Nat.prime_mul_iff.mp (h' ▸ hq)) with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h1)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)

theorem dvd_or_star_dvd {n q : ℕ} {z ϖ : GaussianInt} (hz : z.norm = n) (hN : ϖ.norm = q)
    (hq : q.Prime) (hqn : q ∣ n) : ϖ ∣ z ∨ star ϖ ∣ z := by
  have hP := prime_of_norm_prime hN hq
  have h1 : ϖ ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hz]
    obtain ⟨c, rfl⟩ := hqn
    refine ⟨star ϖ * c, ?_⟩
    have := Zsqrtd.norm_eq_mul_conj ϖ
    rw [hN] at this
    push_cast at this ⊢
    rw [this]; ring
  rcases hP.dvd_or_dvd h1 with h | ⟨c, hc⟩
  · exact Or.inl h
  · refine Or.inr ⟨star c, ?_⟩
    have := congrArg star hc
    simpa using this

theorem sameCls_transfer (m : ℕ) [NeZero m] (ϖ ϖ' ϖy η x y : GaussianInt)
    (hη : star ϖ = ϖy * η) (hη1 : η.norm = 1) (hC : SameCls m ϖ x) (hC' : SameCls m ϖ' x)
    (hCy : SameCls m ϖy y) (hux : gunit m x) (huy : gunit m ϖy) : SameCls m (star ϖ') y := by
  obtain ⟨ε1, h1n, h1⟩ := hC
  obtain ⟨ε2, h2n, h2⟩ := hC'
  obtain ⟨εy, hyn, hy⟩ := hCy
  have hϖ : ϖ = star ϖy * star η := by
    have := congrArg star hη
    simpa using this
  rw [hη, hϖ] at h1
  simp only [map_mul] at h1
  have hH := gπ_mul_star_of_norm_one m hη1
  have hE2 := gπ_mul_star_of_norm_one m h2n
  refine ⟨star ε2 * ε1 * εy * star η * star η, by
    simp [Zsqrtd.norm_mul, Zsqrtd.norm_conj, h1n, h2n, hyn, hη1], ?_⟩
  rw [star_star]
  simp only [map_mul]
  have hU : IsUnit (gπ m ϖy * gπ m η * gπ m (star ϖy) * gπ m (star x)) :=
    (((isUnit_gπ m huy).mul (IsUnit.of_mul_eq_one _ hH)).mul
      (isUnit_gπ m (gunit_star m huy))).mul (isUnit_gπ m (gunit_star m hux))
  have key : (gπ m ϖ' * gπ m y - gπ m (star ε2) * gπ m ε1 * gπ m εy * gπ m (star η)
      * gπ m (star η) * gπ m (star y) * gπ m (star ϖ'))
      * (gπ m ϖy * gπ m η * gπ m (star ϖy) * gπ m (star x)) = 0 := by
    linear_combination (gπ m ϖ' * gπ m ϖy * gπ m η * gπ m (star x)) * hy
      + (gπ m (star ε2) * gπ m εy * gπ m (star η) * gπ m (star y) * gπ m (star ϖ') * gπ m ϖy
        * gπ m η) * h1
      - (gπ m (star ε2) * gπ m εy * gπ m (star η) * gπ m (star y) * gπ m ϖy * gπ m η * gπ m ϖy
        * gπ m η) * h2
      - (gπ m η * gπ m (star η) * (gπ m εy * gπ m (star y) * gπ m ϖy * gπ m ϖy * gπ m η
        * gπ m (star x) * gπ m ϖ')) * hE2
      - (gπ m εy * gπ m (star y) * gπ m ϖy * gπ m ϖy * gπ m η * gπ m (star x) * gπ m ϖ') * hH
  exact sub_eq_zero.mp ((hU.mul_left_eq_zero).mp key)

/-- The classes of `x̄/x` that no single exchange in `z` produces. -/
def Bad (m n : ℕ) (z : GaussianInt) : Set (ZMod m × ZMod m) :=
  {p | gunit m (glift m p) ∧ ¬ Good1 m n z (glift m p)}

theorem gπ_glift_gred (m : ℕ) [NeZero m] (x : GaussianInt) :
    gπ m (glift m (gred m x)) = gπ m x := by
  rw [gπ_eq_iff, gred_glift]

theorem gunit_glift_gred (m : ℕ) [NeZero m] {x : GaussianInt} :
    gunit m (glift m (gred m x)) ↔ gunit m x := by
  unfold gunit
  rw [← gnorm_gred, ← gnorm_gred, gred_glift]

theorem flip_step (m n : ℕ) [NeZero m] (ht : Typical m n) (z : GaussianInt) (hz : z.norm = n)
    (x : GaussianInt) (hx : gunit m x) (hxG : ¬ Good1 m n z x) :
    ∃ z1 ϖ : GaussianInt, z1.norm = n ∧ gunit m ϖ ∧
      gπ m z * gπ m ϖ = gπ m (star ϖ) * gπ m z1 ∧
      Good1 m n z1 x ∧ ∀ y, Good1 m n z y → Good1 m n z1 y := by
  have hu : ratio m (gred m x) ∈ Um m := by
    rw [Um]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ZMod.mul_inv_of_unit _ (by rw [gnorm_gred]; exact hx)⟩)
  obtain ⟨q, q', hqq, hs, hs'⟩ := ht _ hu
  obtain ⟨hq, hqm, hqn, hq2, ϖ, hN, hC⟩ := sameCls_of_splitExact m n q x hx hs
  obtain ⟨hq', hqm', hqn', hq2', ϖ', hN', hC'⟩ := sameCls_of_splitExact m n q' x hx hs'
  have hnd : ¬ ϖ ∣ z := fun h => hxG ⟨ϖ, ⟨q, hq, hqm, hq2, hN, h⟩, hC⟩
  have hnd' : ¬ ϖ' ∣ z := fun h => hxG ⟨ϖ', ⟨q', hq', hqm', hq2', hN', h⟩, hC'⟩
  obtain ⟨t, ht⟩ : star ϖ ∣ z := (dvd_or_star_dvd hz hN hq hqn).resolve_left hnd
  have hd' : star ϖ' ∣ z := (dvd_or_star_dvd hz hN' hq' hqn').resolve_left hnd'
  have hNs' : (star ϖ').norm = q' := by rw [Zsqrtd.norm_conj]; exact hN'
  have hPs : Prime (star ϖ') := prime_of_norm_prime hNs' hq'
  have hd't : star ϖ' ∣ t := by
    rw [ht] at hd'
    refine (hPs.dvd_or_dvd hd').resolve_left ?_
    rintro ⟨c, hc⟩
    have h := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_conj, hN, Zsqrtd.norm_mul, hNs'] at h
    have hdv : q' ∣ q := by
      have : (q' : ℤ) ∣ (q : ℤ) := ⟨_, h⟩
      exact_mod_cast this
    exact hqq ((Nat.prime_dvd_prime_iff_eq hq' hq).mp hdv).symm
  refine ⟨ϖ * t, ϖ, ?_, gunit_of_norm_prime m hN hq hqm, ?_,
    ⟨ϖ, ⟨q, hq, hqm, hq2, hN, dvd_mul_right _ _⟩, hC⟩, ?_⟩
  · rw [← hz, ht, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  · rw [ht]; simp only [map_mul]; ring
  · rintro y ⟨ϖy, ⟨qy, hqy, hqym, hqy2, hNy, hdy⟩, hCy⟩
    have hPy := prime_of_norm_prime hNy hqy
    rw [ht] at hdy
    rcases hPy.dvd_or_dvd hdy with h | h
    · obtain ⟨η, hη⟩ := h
      have hnorm : (q : ℤ) = qy * η.norm := by
        have := congrArg Zsqrtd.norm hη
        rwa [Zsqrtd.norm_conj, hN, Zsqrtd.norm_mul, hNy] at this
      have hqe : qy = q := by
        have hdv : qy ∣ q := by
          have : (qy : ℤ) ∣ (q : ℤ) := ⟨_, hnorm⟩
          exact_mod_cast this
        exact (Nat.prime_dvd_prime_iff_eq hqy hq).mp hdv
      subst hqe
      have hη1 : η.norm = 1 := by
        have h0 : (qy : ℤ) ≠ 0 := by exact_mod_cast hqy.ne_zero
        have : (qy : ℤ) * η.norm = qy * 1 := by linarith
        exact mul_left_cancel₀ h0 this
      exact ⟨star ϖ', ⟨q', hq', hqm', hq2', hNs', dvd_mul_of_dvd_right hd't _⟩,
        sameCls_transfer m ϖ ϖ' ϖy η x y hη hη1 hC hC' hCy hx
          (gunit_of_norm_prime m hNy hqy hqym)⟩
    · exact ⟨ϖy, ⟨qy, hqy, hqym, hqy2, hNy, dvd_mul_of_dvd_right h _⟩, hCy⟩

theorem exists_oriented (m n : ℕ) [NeZero m] (ht : Typical m n) :
    ∀ (k : ℕ) (z : GaussianInt), z.norm = n → (Bad m n z).ncard ≤ k →
      ∃ z0 v ε : GaussianInt, z0.norm = n ∧ gunit m v ∧ ε.norm = 1 ∧
        gπ m z * gπ m v = gπ m ε * gπ m (star v) * gπ m z0 ∧
        ∀ x, gunit m x → Good1 m n z0 x := by
  have step : ∀ z : GaussianInt, z.norm = n → (¬ ∀ x, gunit m x → Good1 m n z x) →
      ∃ z1 ϖ : GaussianInt, z1.norm = n ∧ gunit m ϖ ∧
        gπ m z * gπ m ϖ = gπ m (star ϖ) * gπ m z1 ∧ (Bad m n z1).ncard < (Bad m n z).ncard := by
    intro z hz hall
    push Not at hall
    obtain ⟨x, hx, hxG⟩ := hall
    obtain ⟨z1, ϖ, hz1, hϖ, hrel, hG1, hmono⟩ := flip_step m n ht z hz x hx hxG
    refine ⟨z1, ϖ, hz1, hϖ, hrel, Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)⟩
    · rintro p ⟨hp1, hp2⟩
      exact ⟨hp1, fun h => hp2 (hmono _ h)⟩
    · intro hsub
      have hmem : gred m x ∈ Bad m n z :=
        ⟨gunit_glift_gred m |>.mpr hx, fun h => hxG (Good1_congr m n (gπ_glift_gred m x) h)⟩
      exact (hsub hmem).2 (Good1_congr m n (gπ_glift_gred m x).symm hG1)
  intro k
  induction k with
  | zero =>
    intro z hz hk
    by_cases hall : ∀ x, gunit m x → Good1 m n z x
    · exact ⟨z, 1, 1, hz, gunit_one m, by simp, by simp, hall⟩
    · obtain ⟨z1, ϖ, -, -, -, hlt⟩ := step z hz hall
      omega
  | succ k ih =>
    intro z hz hk
    by_cases hall : ∀ x, gunit m x → Good1 m n z x
    · exact ⟨z, 1, 1, hz, gunit_one m, by simp, by simp, hall⟩
    · obtain ⟨z1, ϖ, hz1, hϖ, hrel, hlt⟩ := step z hz hall
      obtain ⟨z0, v, ε, hz0, hv, hε, hrel', hgood⟩ := ih z1 hz1 (by omega)
      refine ⟨z0, ϖ * v, ε, hz0, gunit_mul m hϖ hv, hε, ?_, hgood⟩
      simp only [map_mul, star_mul']
      linear_combination (gπ m v) * hrel + (gπ m (star ϖ)) * hrel'

/-! ## The local-global theorem (Theorem `ds:thm:LG`) -/

/-- The number of norms `n ≤ X` of `ℤ[i]` with the property `P`. -/
def countN (P : ℕ → Prop) (X : ℝ) : ℕ :=
  {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ P n}.ncard

namespace Modulus

variable {r : ℕ} {Md : Modulus r}

/-- Reduction `ℤ/m → ℤ/p_i^{k_i}`. -/
def fi (Md : Modulus r) (i : Fin r) : ZMod Md.m →+* ZMod (Md.p i ^ Md.k i) :=
  (Pi.evalRingHom _ i).comp Md.e.toRingHom

theorem crt_apply' (ρ : Md.Roots) (z : Md.Om) (i : Fin r) :
    crt ρ z i = locMap (Md.p i) (ρ.ι i) (Md.k i) (pmap (Md.fi i) z) := rfl

theorem pmap_fi_injective {a b : Md.Om} (h : ∀ i, pmap (Md.fi i) a = pmap (Md.fi i) b) : a = b := by
  ext
  · apply Md.e.injective
    funext i
    exact congrArg Prod.fst (h i)
  · apply Md.e.injective
    funext i
    exact congrArg Prod.snd (h i)

theorem Uplus_subset_Rloc (ρ : Md.Roots) : crt ρ '' (Uplus Md.m : Set Md.Om) ⊆ Rloc Md 1 := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Finset.mem_coe, Uplus, Finset.mem_biUnion] at hy
  obtain ⟨u, hu, hy⟩ := hy
  rw [orbit, Finset.mem_image] at hy
  obtain ⟨ε, hε, rfl⟩ := hy
  rw [Um, Finset.mem_image] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  have hw' : gnorm Md.m w * (gnorm Md.m w)⁻¹ = 1 := (Finset.mem_filter.mp hw).2
  obtain ⟨E, hE, rfl⟩ := (unitsO_eq Md.m ε).mp hε
  intro j
  have hx : ∀ i, ∃ z : ZMod (Md.p i ^ (Md.k i + j)) × ZMod (Md.p i ^ (Md.k i + j)),
      z.1 ^ 2 + z.2 ^ 2 = 1 ∧
      pmap (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j))
        (ZMod (Md.p i ^ Md.k i))) z
        = gmul (Md.p i ^ Md.k i) ((E.1 : ZMod (Md.p i ^ Md.k i)), (E.2 : ZMod (Md.p i ^ Md.k i)))
          (ratio (Md.p i ^ Md.k i) (pmap (Md.fi i) w)) := fun i =>
    exists_norm_one_lift (Nat.le_add_right (Md.k i) j) (pmap (Md.fi i) w) (unit_pmap _ _ hw') E
      (units4_norm hE)
  choose z hz1 hz2 using hx
  refine ⟨fun i => locMap (Md.p i) (ρ.ι i) (Md.k i + j) (z i), ?_, ?_⟩
  · funext i
    show (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (locMap (Md.p i) (ρ.ι i) (Md.k i + j) _).1,
      ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (locMap (Md.p i) (ρ.ι i) (Md.k i + j) _).2) = crt ρ _ i
    rw [cast_locMap _ _ (Nat.le_add_right _ _), crt_apply']
    congr 1
    rw [← gmul_pmap, ← ratio_pmap _ _ hw']
    have e : pmap (Md.fi i) ((E.1 : ZMod Md.m), (E.2 : ZMod Md.m))
        = ((E.1 : ZMod (Md.p i ^ Md.k i)), (E.2 : ZMod (Md.p i ^ Md.k i))) := by simp [pmap]
    rw [e]
    exact hz2 i
  · funext i
    show (gaussFactor (Md.p i)).norm _ (locMap _ _ _ _)
      = PadicInt.toZModPow _ (((1 : ℤ) : ℤ_[Md.p i]))
    rw [norm_locMap _ _ (ρ.sq i), hz1 i]
    simp

theorem Rloc_subset_Uplus (ρ : Md.Roots) : Rloc Md 1 ⊆ crt ρ '' (Uplus Md.m : Set Md.Om) := by
  intro d hd
  obtain ⟨x, hx, hN⟩ := hd 2
  obtain ⟨y, hy⟩ : ∃ y, y = (crt ρ).symm d := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ∀ i, ZMod (Md.p i ^ (Md.k i + 2)) × ZMod (Md.p i ^ (Md.k i + 2)),
      z = fun i => locInv (Md.p i) (ρ.ι i) (Md.k i + 2) (x i) := ⟨_, rfl⟩
  have hxz : ∀ i, x i = locMap (Md.p i) (ρ.ι i) (Md.k i + 2) (z i) := fun i => by
    rw [hz, locMap_locInv _ _ (ρ.sq i)]
  have hz1 : ∀ i, (z i).1 ^ 2 + (z i).2 ^ 2 = 1 := by
    intro i
    have h := congrFun hN i
    change (gaussFactor (Md.p i)).norm _ (x i) = PadicInt.toZModPow _ ((1 : ℤ) : ℤ_[Md.p i]) at h
    rw [hxz i, norm_locMap _ _ (ρ.sq i)] at h
    simpa using h
  have hz2 : ∀ i, pmap (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) 2))
      (ZMod (Md.p i ^ Md.k i))) (z i) = pmap (Md.fi i) y := by
    intro i
    have h1 : crt ρ y i = d i := by rw [hy, AddEquiv.apply_symm_apply]
    have h2 : d i = locMap (Md.p i) (ρ.ι i) (Md.k i)
        (pmap (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) 2))
          (ZMod (Md.p i ^ Md.k i))) (z i)) := by
      rw [← hx]
      have h := cast_locMap (Md.p i) (ρ.ι i) (Nat.le_add_right (Md.k i) 2) (z i)
      rw [← hxz i] at h
      exact h
    have h3 := congrArg (locInv (Md.p i) (ρ.ι i) (Md.k i)) (h1.trans h2).symm
    rw [crt_apply', locInv_locMap _ _ (ρ.sq i), locInv_locMap _ _ (ρ.sq i)] at h3
    exact h3
  have hone : ∀ i, gnorm (Md.p i ^ Md.k i) (pmap (Md.fi i) y) = 1 := by
    intro i
    rw [← hz2 i, gnorm_pmap]
    show ZMod.castHom _ _ ((z i).1 ^ 2 + (z i).2 ^ 2) = 1
    rw [hz1 i, map_one]
  have hodd : ∀ E ∈ units4, ∀ i, Md.p i ≠ 2 → ∃ w : ZMod (Md.p i ^ Md.k i) × ZMod (Md.p i ^ Md.k i),
      gnorm (Md.p i ^ Md.k i) w * (gnorm (Md.p i ^ Md.k i) w)⁻¹ = 1 ∧
      gmul (Md.p i ^ Md.k i) ((E.1 : ZMod (Md.p i ^ Md.k i)), (E.2 : ZMod (Md.p i ^ Md.k i)))
        (ratio (Md.p i ^ Md.k i) w) = pmap (Md.fi i) y := by
    intro E hE i hpi
    have hEz : (E.1 : ZMod (Md.p i ^ Md.k i)) ^ 2 + (E.2 : ZMod (Md.p i ^ Md.k i)) ^ 2 = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod (Md.p i ^ Md.k i)) (units4_norm hE)
    have ht : gnorm (Md.p i ^ Md.k i) (gmul (Md.p i ^ Md.k i)
        ((E.1 : ZMod (Md.p i ^ Md.k i)), -(E.2 : ZMod (Md.p i ^ Md.k i))) (pmap (Md.fi i) y)) = 1 := by
      rw [gnorm_gmul, hone i, mul_one]
      simp only [gnorm]
      linear_combination hEz
    obtain ⟨w, hw1, hw2⟩ := exists_ratio_eq_odd hpi (Md.k i) _ ht
    exact ⟨w, hw1, by rw [hw2, gmul_conj_cancel _ _ _ hEz]⟩
  obtain ⟨E, hE, hw⟩ : ∃ E ∈ units4, ∀ i, ∃ w : ZMod (Md.p i ^ Md.k i) × ZMod (Md.p i ^ Md.k i),
      gnorm (Md.p i ^ Md.k i) w * (gnorm (Md.p i ^ Md.k i) w)⁻¹ = 1 ∧
      gmul (Md.p i ^ Md.k i) ((E.1 : ZMod (Md.p i ^ Md.k i)), (E.2 : ZMod (Md.p i ^ Md.k i)))
        (ratio (Md.p i ^ Md.k i) w) = pmap (Md.fi i) y := by
    by_cases h2 : ∃ i0, Md.p i0 = 2
    · obtain ⟨i0, hi0⟩ := h2
      obtain ⟨E, hE, w0, hw0, hr0⟩ := exists_ratio_eq_two' hi0 (Md.k i0) (z i0) (hz1 i0)
      refine ⟨E, hE, fun i => ?_⟩
      by_cases hi : i = i0
      · subst hi
        exact ⟨w0, hw0, by rw [hr0, hz2]⟩
      · exact hodd E hE i (fun h => hi (Md.inj (h.trans hi0.symm)))
    · push Not at h2
      exact ⟨(1, 0), by simp [units4], fun i => hodd _ (by simp [units4]) i (h2 i)⟩
  choose w hw1 hw2 using hw
  obtain ⟨W, hW⟩ : ∃ W : Md.Om, W = (Md.e.symm fun i => (w i).1, Md.e.symm fun i => (w i).2) :=
    ⟨_, rfl⟩
  have hWi : ∀ i, pmap (Md.fi i) W = w i := by
    intro i
    rw [hW]
    ext
    · show Md.e (Md.e.symm fun i => (w i).1) i = _
      rw [RingEquiv.apply_symm_apply]
    · show Md.e (Md.e.symm fun i => (w i).2) i = _
      rw [RingEquiv.apply_symm_apply]
  have hWu : gnorm Md.m W * (gnorm Md.m W)⁻¹ = 1 := by
    apply ZMod.mul_inv_of_unit
    rw [← MulEquiv.isUnit_map Md.e, Pi.isUnit_iff]
    intro i
    have : Md.e (gnorm Md.m W) i = gnorm _ (w i) := by
      rw [← hWi i, gnorm_pmap]; rfl
    rw [this]
    exact IsUnit.of_mul_eq_one _ (hw1 i)
  have hyE : y = gmul Md.m ((E.1 : ZMod Md.m), (E.2 : ZMod Md.m)) (ratio Md.m W) := by
    apply pmap_fi_injective
    intro i
    rw [← gmul_pmap, ← ratio_pmap _ _ hWu, hWi, ← hw2 i]
    congr 1
    simp [pmap]
  refine ⟨y, ?_, by rw [hy, AddEquiv.apply_symm_apply]⟩
  rw [hyE, Finset.mem_coe, Uplus, Finset.mem_biUnion]
  exact ⟨ratio Md.m W,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWu⟩),
    Finset.mem_image.mpr ⟨_, (unitsO_eq _ _).mpr ⟨E, hE, rfl⟩, rfl⟩⟩

/-- Lemma `ds:lem:units`: `U_m⁺ = ∏_{p ∣ m} (𝒪_p¹ mod p^{k_p})`. The right-hand side, the image
modulo `m` of the elements of norm `1` of `Ô_m`, is `Rloc Md 1`. -/
theorem lem_units (ρ : Md.Roots) : crt ρ '' (Uplus Md.m : Set Md.Om) = Rloc Md 1 :=
  Set.Subset.antisymm (Uplus_subset_Rloc ρ) (Rloc_subset_Uplus ρ)

/-- `Rloc` in terms of Gaussian integers: a class that represents `N` locally is, at every prime
and every level, the class of a `ξ ∈ ℤ[i]` with `N(ξ) ≡ N`. -/
theorem Rloc_int (ρ : Md.Roots) {N : ℤ} {d : Lam Md.L Md.k} (hd : d ∈ Rloc Md N) (j : ℕ)
    (i : Fin r) :
    ∃ ξ : GaussianInt, ((Md.p i ^ (Md.k i + j) : ℕ) : ℤ) ∣ ξ.norm - N ∧
      gred (Md.p i ^ Md.k i) ξ = pmap (Md.fi i) ((crt ρ).symm d) := by
  obtain ⟨x, hx, hN⟩ := hd j
  obtain ⟨z, hz⟩ : ∃ z, z = locInv (Md.p i) (ρ.ι i) (Md.k i + j) (x i) := ⟨_, rfl⟩
  have hxz : x i = locMap (Md.p i) (ρ.ι i) (Md.k i + j) z := by
    rw [hz, locMap_locInv _ _ (ρ.sq i)]
  have hz1 : z.1 ^ 2 + z.2 ^ 2 = (N : ZMod (Md.p i ^ (Md.k i + j))) := by
    have h := congrFun hN i
    change (gaussFactor (Md.p i)).norm _ (x i) = PadicInt.toZModPow _ ((N : ℤ) : ℤ_[Md.p i]) at h
    rw [hxz, norm_locMap _ _ (ρ.sq i)] at h
    simpa using h
  have hz2 : pmap (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j))
      (ZMod (Md.p i ^ Md.k i))) z = pmap (Md.fi i) ((crt ρ).symm d) := by
    have h1 : crt ρ ((crt ρ).symm d) i = d i := by rw [AddEquiv.apply_symm_apply]
    have h2 : d i = locMap (Md.p i) (ρ.ι i) (Md.k i)
        (pmap (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j))
          (ZMod (Md.p i ^ Md.k i))) z) := by
      rw [← hx]
      have h := cast_locMap (Md.p i) (ρ.ι i) (Nat.le_add_right (Md.k i) j) z
      rw [← hxz] at h
      exact h
    have h3 := congrArg (locInv (Md.p i) (ρ.ι i) (Md.k i)) (h1.trans h2).symm
    rw [crt_apply', locInv_locMap _ _ (ρ.sq i), locInv_locMap _ _ (ρ.sq i)] at h3
    exact h3
  obtain ⟨α, β⟩ := z
  obtain ⟨A, rfl⟩ := ZMod.intCast_surjective α
  obtain ⟨B, rfl⟩ := ZMod.intCast_surjective β
  refine ⟨⟨A, B⟩, ?_, ?_⟩
  · rw [gint_norm, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    linear_combination -hz1
  · rw [← hz2]
    simp [gred, pmap]

/-- The converse of `Rloc_int` for `N = 1`. -/
theorem mem_Rloc_one_of_int (ρ : Md.Roots) (Y : Md.Om)
    (h : ∀ j i, ∃ η : GaussianInt, ((Md.p i ^ (Md.k i + j) : ℕ) : ℤ) ∣ η.norm - 1 ∧
      gred (Md.p i ^ Md.k i) η = pmap (Md.fi i) Y) : crt ρ Y ∈ Rloc Md 1 := by
  intro j
  choose η h1 h2 using h j
  refine ⟨fun i => locMap (Md.p i) (ρ.ι i) (Md.k i + j) (gred (Md.p i ^ (Md.k i + j)) (η i)),
    ?_, ?_⟩
  · funext i
    show (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (locMap (Md.p i) (ρ.ι i) (Md.k i + j) _).1,
      ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) j)) (ZMod (Md.p i ^ Md.k i))
        (locMap (Md.p i) (ρ.ι i) (Md.k i + j) _).2) = crt ρ _ i
    rw [cast_locMap _ _ (Nat.le_add_right _ _), crt_apply', ← h2 i]
    simp [gred]
  · funext i
    show (gaussFactor (Md.p i)).norm _ (locMap _ _ _ _)
      = PadicInt.toZModPow _ (((1 : ℤ) : ℤ_[Md.p i]))
    rw [norm_locMap _ _ (ρ.sq i)]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (h1 i)
    rw [gint_norm] at this
    push_cast at this
    simp only [gred, Int.cast_one, map_one]
    exact this.symm

/-- Proof of Theorem `ds:thm:LG`(a), **the local side** (`ds:eq:localfibre`): for `n ∈ 𝒩`,
`∏_{p ∣ m} R_p(n) = ⋃_ζ ζ z₀' U_m⁺`. In the form used: every class that represents `n` locally is
`u · z mod m` for some `z ∈ ℤ[i]` of norm `n` and some `u ∈ U_m⁺`. (By unique factorisation `z`
can be chosen with the same valuations as the local solution at the primes above `m`; then the
quotient is a local unit of norm `1`, and Lemma `ds:lem:units` applies.) -/
theorem LG_a_local (ρ : Md.Roots) {n : ℕ} (hn : n ∈ normSet gaussLattice) {d : Lam Md.L Md.k}
    (hd : d ∈ Rloc Md n) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = n ∧ ∃ u ∈ Uplus Md.m,
      (crt ρ).symm d = gmul Md.m u ((a : ZMod Md.m), (b : ZMod Md.m)) := by
  obtain ⟨hn1, a0, b0, hab0⟩ := mem_normSet_gauss.mp hn
  have hn0 : n ≠ 0 := by omega
  have hfac : ∀ i, ∃ e n' : ℕ, ¬ Md.p i ∣ n' ∧ n = Md.p i ^ e * n' := fun i =>
    Nat.exists_eq_pow_mul_and_not_dvd hn0 (Md.p i) (Md.hp i).out.ne_one
  choose e n' hn' hne using hfac
  have hppos : ∀ i, (0 : ℤ) < (Md.p i : ℤ) := fun i => by exact_mod_cast (Md.hp i).out.pos
  have he : ∀ i, e i < n := fun i => by
    have h1 : e i < Md.p i ^ e i := Nat.lt_pow_self (Md.hp i).out.one_lt
    have h2 : Md.p i ^ e i ≤ Md.p i ^ e i * n' i :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hn' i (h ▸ dvd_zero _))
    have h3 := hne i
    omega
  have hnn : ∀ i, (n : ℤ) = (Md.p i : ℤ) ^ e i * n' i := fun i => by exact_mod_cast hne i
  obtain ⟨D, hD⟩ : ∃ D, D = (crt ρ).symm d := ⟨_, rfl⟩
  rw [← hD]
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → Md.Om × Md.Om → Prop, S = fun j t =>
    (∃ z : GaussianInt, z.norm = n ∧ gred Md.m z = t.1) ∧ D = gmul Md.m t.2 t.1 ∧
      ∀ i, ∃ η : GaussianInt, ((Md.p i ^ (Md.k i + j) : ℕ) : ℤ) ∣ η.norm - 1 ∧
        gred (Md.p i ^ Md.k i) η = pmap (Md.fi i) t.2 := ⟨_, rfl⟩
  have hS : ∀ j, ∃ t, S j t := by
    intro j
    have hξ : ∀ i, ∃ ξ : GaussianInt,
        ((Md.p i ^ (Md.k i + (j + n)) : ℕ) : ℤ) ∣ ξ.norm - (n : ℤ) ∧
        gred (Md.p i ^ Md.k i) ξ = pmap (Md.fi i) D := fun i => hD ▸ Rloc_int ρ hd (j + n) i
    choose ξ hξ1 hξ2 using hξ
    have hξ3 : ∀ i, ∃ s : ℤ, (ξ i).norm = (Md.p i : ℤ) ^ e i * n' i
        + (Md.p i : ℤ) ^ e i * (Md.p i : ℤ) ^ (Md.k i + j) * ((Md.p i : ℤ) * s) := by
      intro i
      obtain ⟨c, hc⟩ := hξ1 i
      refine ⟨(Md.p i : ℤ) ^ (n - e i - 1) * c, ?_⟩
      have hpow : ((Md.p i ^ (Md.k i + (j + n)) : ℕ) : ℤ) = (Md.p i : ℤ) ^ e i
          * (Md.p i : ℤ) ^ (Md.k i + j) * ((Md.p i : ℤ) * (Md.p i : ℤ) ^ (n - e i - 1)) := by
        push_cast
        rw [← pow_succ', ← pow_add, ← pow_add]
        congr 1
        have := he i
        omega
      rw [hpow] at hc
      linear_combination hc + hnn i
    choose s hs using hξ3
    have hcop : ∀ i, IsCoprime (n' i : ℤ) (Md.p i : ℤ) := fun i =>
      (Nat.isCoprime_iff_coprime.mpr
        ((Nat.Prime.coprime_iff_not_dvd (Md.hp i).out).mpr (hn' i))).symm
    have hz : ∀ T : Finset (Fin r), ∃ z : GaussianInt, z.norm = n ∧
        ∀ i ∈ T, (((Md.p i : ℤ) ^ e i : ℤ) : GaussianInt) ∣ ξ i * star z := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        exact ⟨⟨a0, b0⟩, by rw [gint_norm]; exact hab0.symm, by simp⟩
      | insert i0 T hi0 ih =>
        obtain ⟨z, hz1, hz2⟩ := ih
        obtain ⟨z', hz'1, hz'2, hz'3⟩ := exists_adjust z (ξ i0) ((Md.p i0 : ℤ) ^ e i0) (n' i0)
          ((n' i0 : ℤ) + (Md.p i0 : ℤ) * ((Md.p i0 : ℤ) ^ (Md.k i0 + j) * s i0))
          (pow_pos (hppos i0) _) (by rw [hz1]; exact hnn i0) ((hcop i0).pow_right)
          (by rw [hs i0]; ring) ((hcop i0).add_mul_left_left _).pow_right
        refine ⟨z', hz'1.trans hz1, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hz'2
        · have hne' : Md.p i ≠ Md.p i0 := fun h => hi0 (Md.inj h ▸ hi)
          have hc : IsCoprime ((Md.p i : ℤ) ^ e i) ((Md.p i0 : ℤ) ^ e i0) :=
            (Nat.isCoprime_iff_coprime.mpr
              ((Nat.coprime_primes (Md.hp i).out (Md.hp i0).out).mpr hne')).pow
          exact hz'3 _ _ hc (hz2 i hi)
    obtain ⟨z, hz1, hz2⟩ := hz Finset.univ
    have hη : ∀ i, ∃ η : GaussianInt, ((Md.p i : ℤ) ^ (Md.k i + j)) ∣ η.norm - 1 ∧
        (((Md.p i : ℤ) ^ (Md.k i + j) : ℤ) : GaussianInt) ∣ η * z - ξ i := by
      intro i
      obtain ⟨c, b, hcb⟩ : IsCoprime (n' i : ℤ) ((Md.p i : ℤ) ^ (Md.k i + j)) :=
        (hcop i).pow_right
      exact exists_eta z (ξ i) ((Md.p i : ℤ) ^ e i) _ (n' i) c (-b) ((Md.p i : ℤ) * s i)
        (pow_ne_zero _ (hppos i).ne') (by rw [hz1]; exact hnn i) (by linear_combination hcb)
        (hs i) (hz2 i (Finset.mem_univ i))
    choose η hη1 hη2 using hη
    obtain ⟨Y, hY⟩ : ∃ Y : Md.Om, Y = (Md.e.symm fun i => ((η i).re : ZMod (Md.p i ^ Md.k i)),
      Md.e.symm fun i => ((η i).im : ZMod (Md.p i ^ Md.k i))) := ⟨_, rfl⟩
    have hYi : ∀ i, pmap (Md.fi i) Y = gred (Md.p i ^ Md.k i) (η i) := by
      intro i
      rw [hY]
      ext
      · show Md.e (Md.e.symm fun i => ((η i).re : ZMod (Md.p i ^ Md.k i))) i = _
        rw [RingEquiv.apply_symm_apply]; rfl
      · show Md.e (Md.e.symm fun i => ((η i).im : ZMod (Md.p i ^ Md.k i))) i = _
        rw [RingEquiv.apply_symm_apply]; rfl
    refine ⟨(gred Md.m z, Y), ?_⟩
    rw [hSdef]
    refine ⟨⟨z, hz1, rfl⟩, ?_, fun i => ⟨η i, ?_, (hYi i).symm⟩⟩
    · apply pmap_fi_injective
      intro i
      have hzi : pmap (Md.fi i) (gred Md.m z) = gred (Md.p i ^ Md.k i) z := by simp [pmap, gred]
      show pmap (Md.fi i) D = pmap (Md.fi i) (gmul Md.m Y (gred Md.m z))
      rw [← gmul_pmap, hYi, ← hξ2 i, hzi, ← gred_mul, eq_comm, gred_eq_iff]
      refine dvd_trans ⟨(((Md.p i : ℤ) ^ j : ℤ) : GaussianInt), ?_⟩ (hη2 i)
      push_cast
      ring
    · exact_mod_cast hη1 i
  have anti : ∀ j j' t, j ≤ j' → S j' t → S j t := by
    intro j j' t hjj
    rw [hSdef]
    rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    obtain ⟨η, hη1, hη2⟩ := h3 i
    exact ⟨η, dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow (Md.p i) (by omega))) hη1, hη2⟩
  obtain ⟨⟨Z, Y⟩, hZY⟩ := exists_forall_of_antitone S anti hS
  rw [hSdef] at hZY
  obtain ⟨⟨z, hz1, hz2⟩, hDY, -⟩ := hZY 0
  have hY : crt ρ Y ∈ Rloc Md 1 := mem_Rloc_one_of_int ρ Y fun j i => (hZY j).2.2 i
  obtain ⟨Y', hY', hYY⟩ := Rloc_subset_Uplus ρ hY
  have hYe : Y' = Y := (crt ρ).injective hYY
  subst hYe
  refine ⟨z.re, z.im, by rw [← gint_norm]; exact hz1, Y', hY', ?_⟩
  rw [hDY, ← hz2]
  rfl

/-- Proof of Theorem `ds:thm:LG`(a), **the global side**: if `n` is `m`-typical and `N(z) = n`,
then `R(n) ⊃ z U_m⁺`: for every `u ∈ U_m⁺` there is `z'` with `N(z') = n` and `z' ≡ u z` modulo `m`.
(`z'` is obtained from `z` by exchanging `ϖ` and `ϖ̄` at split primes `q ∥ n`, `q ∤ m`; the
exchanges generate `U_m⁺/𝒪^×` from a suitably oriented base point, by the definition of typical, and
`U_m⁺` is a group.) -/
theorem LG_a_global (m : ℕ) [NeZero m] {n : ℕ} (ht : Typical m n) {a b : ℤ}
    (h : a ^ 2 + b ^ 2 = n) {u : ZMod m × ZMod m} (hu : u ∈ Uplus m) :
    ∃ a' b' : ℤ, a' ^ 2 + b' ^ 2 = n ∧
      ((a' : ZMod m), (b' : ZMod m)) = gmul m u ((a : ZMod m), (b : ZMod m)) := by
  rw [Uplus, Finset.mem_biUnion] at hu
  obtain ⟨u0, hu0, hu⟩ := hu
  rw [orbit, Finset.mem_image] at hu
  obtain ⟨E, hE, rfl⟩ := hu
  rw [Um, Finset.mem_image] at hu0
  obtain ⟨W, hW, rfl⟩ := hu0
  have hW' : gnorm m W * (gnorm m W)⁻¹ = 1 := (Finset.mem_filter.mp hW).2
  obtain ⟨E', hE', rfl⟩ := (unitsO_eq m E).mp hE
  obtain ⟨z, hzdef⟩ : ∃ z : GaussianInt, z = ⟨a, b⟩ := ⟨_, rfl⟩
  have hz : z.norm = n := by rw [hzdef, gint_norm]; exact h
  obtain ⟨x, hxdef⟩ : ∃ x : GaussianInt, x = glift m W := ⟨_, rfl⟩
  have hxW : gred m x = W := by rw [hxdef, gred_glift]
  have hx : gunit m x := by
    unfold gunit
    rw [← gnorm_gred, hxW]
    exact IsUnit.of_mul_eq_one _ hW'
  obtain ⟨z0, v, ε0, hz0, hv, hε0, hrel, hgood⟩ := exists_oriented m n ht _ z hz le_rfl
  obtain ⟨ϖ, ⟨q, hq, hqm, hq2, hN, ⟨t, ht'⟩⟩, ε1, hε1, hC⟩ := hgood (x * v) (gunit_mul m hx hv)
  obtain ⟨εg, hεg⟩ : ∃ εg : GaussianInt, εg = ⟨E'.1, E'.2⟩ := ⟨_, rfl⟩
  have hεgn : εg.norm = 1 := by rw [hεg, gint_norm]; exact units4_norm hE'
  obtain ⟨z2, hz2def⟩ : ∃ z2 : GaussianInt, z2 = εg * ε0 * star ε1 * (star ϖ * t) := ⟨_, rfl⟩
  have hz2 : z2.norm = n := by
    rw [hz2def, ← hz0, ht']
    simp [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hεgn, hε0, hε1]
  have hrel2 : gπ m z2 * gπ m x = gπ m εg * gπ m (star x) * gπ m z := by
    have hE1 := gπ_mul_star_of_norm_one m hε1
    have hU : IsUnit (gπ m v * gπ m ϖ) :=
      (isUnit_gπ m hv).mul (isUnit_gπ m (gunit_of_norm_prime m hN hq hqm))
    rw [ht'] at hrel
    simp only [map_mul, star_mul'] at hrel hC
    have key : (gπ m z2 * gπ m x - gπ m εg * gπ m (star x) * gπ m z) * (gπ m v * gπ m ϖ) = 0 := by
      rw [hz2def]
      simp only [map_mul]
      linear_combination (gπ m εg * gπ m ε0 * gπ m (star ε1) * gπ m t * gπ m ϖ) * hC
        + (gπ m εg * gπ m ε0 * gπ m t * gπ m ϖ * gπ m (star x) * gπ m (star v) * gπ m ϖ) * hE1
        - (gπ m εg * gπ m (star x) * gπ m ϖ) * hrel
    exact sub_eq_zero.mp ((hU.mul_left_eq_zero).mp key)
  refine ⟨z2.re, z2.im, by rw [← gint_norm]; exact hz2, ?_⟩
  rw [← map_mul, ← map_mul, ← map_mul, gπ_eq_iff, gred_mul, gred_mul, gred_mul, gred_star, hxW]
    at hrel2
  apply gmul_right_cancel m _ _ W hW'
  have e1 : gred m z2 = ((z2.re : ZMod m), (z2.im : ZMod m)) := rfl
  have e2 : gred m z = ((a : ZMod m), (b : ZMod m)) := by rw [hzdef]; rfl
  have e3 : gred m εg = ((E'.1 : ZMod m), (E'.2 : ZMod m)) := by rw [hεg]; rfl
  rw [← e1, ← e2, ← e3, hrel2, ← gmul_ratio m W hW']
  ext <;> simp only [gmul] <;> ring

/-- **Theorem `ds:thm:LG`(a)**: if `n ∈ 𝒩` is `m`-typical then `R(n) = ∏_{p ∣ m} R_p(n)`. The
inclusion `⊂` is `image_Rglob_subset` (proved, for every `n`); the inclusion `⊃` is proved here
from the two halves `LG_a_local`, `LG_a_global` of the paper's proof. -/
theorem thm_LG_a (ρ : Md.Roots) {n : ℕ} (hn : n ∈ normSet gaussLattice) (ht : Typical Md.m n) :
    crt ρ '' Rglob Md n = Rloc Md n := by
  refine Set.Subset.antisymm (image_Rglob_subset ρ n) ?_
  intro d hd
  obtain ⟨a, b, hab, u, hu, hdu⟩ := LG_a_local ρ hn hd
  obtain ⟨a', b', hab', he⟩ := LG_a_global Md.m ht hab hu
  refine ⟨((a' : ZMod Md.m), (b' : ZMod Md.m)), ⟨a', b', hab', rfl⟩, ?_⟩
  rw [he, ← hdu, AddEquiv.apply_symm_apply]

end Modulus

/-- **Theorem `ds:thm:LG`(b)**: the number of norms `n ≤ X` that are not `m`-typical is
`O_m(𝒩(X) (log X)^{-1/(5 u_m)})`. -/
theorem thm_LG_b (m : ℕ) [NeZero m] : ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    (countN (fun n => ¬ Typical m n) X : ℝ)
      ≤ C * normCount gaussLattice X * Real.log X ^ (-(1 / (5 * (uBar m : ℝ)))) := by
  -- Chain of the deduction from the classical hypotheses (not formalized):
  -- 1. `w ↦ w̄/w · 𝒪^×` is a homomorphism of `(𝒪/m)^×` onto `Ū_m`; its fibres have `φ/u_m` elements.
  -- 2. For `u ∈ U_m` let `𝒫_u = {q : ∃ a b, a² + b² = q, ratio (a, b) ∈ orbit u}` (split primes
  --    `q ∤ m`). At most `8` pairs `(a, b)` lie above `q`, so by `HeckeMertensRayClasses` and 1,
  --    `∑_{q ∈ 𝒫_u, q ≤ x} 1/q ≥ (1/(2 u_m)) log log x - C_m`.
  -- 3. `∏_{q ∈ 𝒫_u, q ≤ X} (1 - 1/(2q) + 1/(2q²)) ≤ C_m (log X)^{-1/(4 u_m)}`.
  -- 4. If `n` is not typical then `ω*_{𝒫_u}(n) ≤ 1` for some `u ∈ U_m`, and
  --    `1[ω* ≤ 1] ≤ 2 · 2^{-ω*}`; `HalberstamRichertLemma`, 3, and the sum over `u ∈ U_m`.
  sorry -- PART-II: ds:thm:LG (b), CLASSICAL: HeckeMertensRayClasses, HalberstamRichertLemma

namespace Modulus

variable {r : ℕ} (Md : Modulus r)

/-- `ν_M(c + M Ẑ_M)`: the `ν`-measure of a residue class modulo `M = ∏ p_i^{k_i}`. The class meets
`N(Ô_M)` in the compact set `N(X̃)`, `X = {z mod M : N(z) ≡ c}`, so this is `nuNorm` of `X`. -/
def nuClass (c : ℤ) : ℝ :=
  nuNorm Md.L Md.k (univ.filter fun z => normL Md.L Md.k z = fun _ => ((c : ℤ) : ZMod _))

/-- **Theorem `ds:thm:LG`(c)** (norms in residue classes): for every `M ≥ 1` and `c ∈ ℤ`,
`#{n ≤ X : n ∈ 𝒩, n ≡ c (mod M)} = (ν_M(c + M Ẑ_M) + o_M(1)) 𝒩(X)`. -/
theorem thm_LG_c (c : ℤ) :
    Filter.Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
      / normCount gaussLattice X) Filter.atTop (nhds (Md.nuClass c)) := by
  -- The paper's proof applies Delange's Tauberian theorem (`DelangeTauberianHalf`) to
  -- `∑_{n ∈ 𝒩} ψ(n) n^{-s} = (L(s,ψ) L(s,ψχ))^{1/2} H_ψ(s)`, with the non-vanishing of Dirichlet
  -- `L`-functions on `Re s ≥ 1` (in Mathlib). Chain of the deduction (not formalized):
  -- 1. classes prime to `M`: `PracharTheorem` (itself: Delange + non-vanishing + orthogonality);
  -- 2. `𝒩(X/n₀) ∼ 𝒩(X)/n₀` for fixed `n₀`, from `LandauTheorem`;
  -- 3. classes with `v_p(c) < v_p(M)` for all `p ∣ M`: `n = n₀ n₁`, `n₁ ≡ c/n₀ (mod M/n₀)`, by 1, 2;
  -- 4. classes with `p^k ∥ M`, `p^k ∣ c`: complement in the class modulo `M/p^k` (induction);
  -- 5. the constant of 1–4 is `nuClass c`: needs the number of norms modulo `p^K` for all `K`
  --    (`lem_local_a`, `lem_local_b`, `lem_local_c` of `NormKneser.lean`).
  sorry -- PART-II: ds:thm:LG (c) = ds:lem:normsAP, CLASSICAL: PracharTheorem (or DelangeTauberianHalf), LandauTheorem

/-- **Lemma `ds:lem:normsAP`** (norms in residue classes): Theorem `ds:thm:LG`(c) holds. -/
theorem lem_normsAP (c : ℤ) :
    Filter.Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
      / normCount gaussLattice X) Filter.atTop (nhds (Md.nuClass c)) :=
  Md.thm_LG_c c

variable {Md}

/-- **Theorem `ds:thm:LG`(d)**: for every `B ⊂ 𝒪/m`,
`#{n ≤ X : n ∈ 𝒩, R(n) ∩ B ≠ ∅} = (μ_m(B) + o_m(1)) 𝒩(X)`. -/
theorem thm_LG_d (ρ : Md.Roots) (B : Finset Md.Om) :
    Filter.Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ B, d ∈ Rglob Md n) X : ℝ)
      / normCount gaussLattice X) Filter.atTop (nhds (mu ρ B)) := by
  -- No classical theorem beyond those of (b), (c). Chain of the deduction from `thm_LG_a`,
  -- `thm_LG_b`, `thm_LG_c` (for the moduli `∏ p_i^{k_i + j}`) and `typeSetL_of_congr` (not
  -- formalized). Let `E_j` be the set of classes `N(x)` modulo `p_i^{k_i + j}`, `x` above `B`.
  -- 1. Upper bound: `R(n) ∩ B ≠ ∅` implies `n mod ∏ p_i^{k_i+j} ∈ E_j` (`crt_mem_Rloc`); by (c)
  --    and `nuClass ≤ weight`, `limsup ≤ |E_j| · weight` for every `j`, so `limsup ≤ μ_m(B)`.
  -- 2. `j ↦ |E_j| · weight (k + j)` is nonincreasing, and `∑_c nuClass c = 1` (`lem_local_a`).
  -- 3. Lower bound: fix `V`. By `typeSetL_of_congr`, a class modulo `p_i^{J}`, `J = V + 2k_i + 4`,
  --    that contains some `t ∈ T(d)` with `t_i ≢ 0 (mod p_i^V)` is contained in `T(d)`. For such a
  --    class and `n` typical, `R(n) ∩ B ≠ ∅` by (a). By (b), (c) and 2,
  --    `liminf ≥ μ_m(B) - ∑_i p_i^{-V} ∏_i λ(N(𝒪_{p_i}))⁻¹`; let `V → ∞`.
  sorry -- PART-II: ds:thm:LG (d), CLASSICAL: those of thm_LG_b and thm_LG_c

/-! ## Periodic sets (Theorem `ds:thm:P`) -/

/-- `S_R = {z ∈ ℤ[i] : |z| ≤ R, z mod m ∈ A}`. -/
def periodicSet (Md : Modulus r) (A : Finset Md.Om) (R : ℝ) : Set ℂ :=
  {z | ∃ a b : ℤ, z = a + b * Complex.I ∧ ‖z‖ ≤ R ∧ ((a : ZMod Md.m), (b : ZMod Md.m)) ∈ A}

theorem periodicSet_finite (A : Finset Md.Om) (R : ℝ) : (periodicSet Md A R).Finite :=
  (latticeDisc_gauss_finite R).subset fun _ ⟨a, b, hz, hR, _⟩ => ⟨⟨a, b, hz⟩, hR⟩

/-- `S_R` as a finite set. -/
def periodicFinset (Md : Modulus r) (A : Finset Md.Om) (R : ℝ) : Finset ℂ :=
  (periodicSet_finite A R).toFinset

/-- The lattice disc `ℤ[i] ∩ {|z| ≤ R}` as a finite set. -/
def discFinset (R : ℝ) : Finset ℂ := (latticeDisc_gauss_finite R).toFinset

theorem periodicFinset_subset_gauss (A : Finset Md.Om) (R : ℝ) :
    (periodicFinset Md A R : Set ℂ) ⊆ gaussLattice := by
  intro z hz
  obtain ⟨a, b, hz, -, -⟩ := (Set.Finite.mem_toFinset _).mp (Finset.mem_coe.mp hz)
  exact ⟨a, b, hz⟩

theorem periodicFinset_subset_disc (A : Finset Md.Om) (R : ℝ) :
    (periodicFinset Md A R : Set ℂ) ⊆ latticeDisc gaussLattice R := by
  intro z hz
  obtain ⟨a, b, hz, hR, -⟩ := (Set.Finite.mem_toFinset _).mp (Finset.mem_coe.mp hz)
  exact ⟨⟨a, b, hz⟩, hR⟩

open scoped Pointwise in
/-- Proof of Theorem `ds:thm:P`, first step: a squared distance `n` of `S_R` is a norm
`n ≤ 4R²` with `R(n) ∩ (A - A) ≠ ∅`. -/
theorem D_periodic_le (A : Finset Md.Om) (R : ℝ) :
    D (periodicFinset Md A R) ≤ countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) (4 * R ^ 2) := by
  rw [D_eq_ncard_normDiffs_gauss (periodicFinset_subset_gauss A R)]
  refine Set.ncard_le_ncard ?_ ((finite_norms_le gaussLattice (4 * R ^ 2)).subset
    fun n hn => ⟨hn.1, hn.2.1⟩)
  intro n hn
  obtain ⟨h1, h2⟩ := normDiffs_subset sub_mem_gaussLattice (periodicFinset_subset_disc A R) hn
  refine ⟨h1, h2, ?_⟩
  obtain ⟨-, x, hx, y, hy, hN⟩ := mem_normDiffs.mp hn
  obtain ⟨a, b, rfl, -, hA⟩ := (Set.Finite.mem_toFinset _).mp hx
  obtain ⟨a', b', rfl, -, hA'⟩ := (Set.Finite.mem_toFinset _).mp hy
  refine ⟨_, Finset.sub_mem_sub hA hA', a - a', b - b', ?_, ?_⟩
  · have h : N (((a - a' : ℤ) : ℂ) + ((b - b' : ℤ) : ℂ) * Complex.I) = n := by
      rw [← hN]; congr 1; push_cast; ring
    rw [N_gauss] at h
    exact_mod_cast h
  · ext <;> simp

open scoped Pointwise in
/-- Proof of Theorem `ds:thm:P`, second step: a norm `n ≤ (2R - 2m)²` with
`R(n) ∩ (A - A) ≠ ∅` is a squared distance of `S_R` (the covering radius `ρ = 1/√2` of `ℤ[i]` is
replaced by `1`). -/
theorem countN_le_D_periodic (A : Finset Md.Om) {R : ℝ} (hR : (Md.m : ℝ) ≤ R) :
    countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) ((2 * R - 2 * Md.m) ^ 2)
      ≤ D (periodicFinset Md A R) := by
  rw [D_eq_ncard_normDiffs_gauss (periodicFinset_subset_gauss A R)]
  refine Set.ncard_le_ncard ?_ ((finite_norms_le gaussLattice (4 * R ^ 2)).subset
    (normDiffs_subset sub_mem_gaussLattice (periodicFinset_subset_disc A R)))
  rintro n ⟨hn, hnX, d, hd, u, v, huv, rfl⟩
  obtain ⟨α, hα, α', hα', hdiff⟩ := Finset.mem_sub.mp hd
  obtain ⟨s, hs⟩ := ZMod.intCast_surjective α.1
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective α.2
  have hm : (0 : ℝ) < Md.m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Md.m)
  set x : ℤ := round (((u : ℝ) / 2 - s) / Md.m) with hx
  set y : ℤ := round (((v : ℝ) / 2 - t) / Md.m) with hy
  -- the half-difference and the two error terms
  have hax : |(s : ℝ) + Md.m * x - u / 2| ≤ Md.m / 2 := by
    have h := abs_sub_round (((u : ℝ) / 2 - s) / Md.m)
    have e : (s : ℝ) + Md.m * x - u / 2 = -(Md.m * ((((u : ℝ) / 2 - s) / Md.m) - x)) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hm]
    nlinarith
  have hay : |(t : ℝ) + Md.m * y - v / 2| ≤ Md.m / 2 := by
    have h := abs_sub_round (((v : ℝ) / 2 - t) / Md.m)
    have e : (t : ℝ) + Md.m * y - v / 2 = -(Md.m * ((((v : ℝ) / 2 - t) / Md.m) - y)) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hm]
    nlinarith
  set w : ℂ := (((s : ℝ) + Md.m * x - u / 2 : ℝ) : ℂ) + (((t : ℝ) + Md.m * y - v / 2 : ℝ) : ℂ)
    * Complex.I with hw
  have hwn : ‖w‖ ≤ Md.m := by
    calc ‖w‖ ≤ ‖(((s : ℝ) + Md.m * x - u / 2 : ℝ) : ℂ)‖
          + ‖(((t : ℝ) + Md.m * y - v / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(s : ℝ) + Md.m * x - u / 2| + |(t : ℝ) + Md.m * y - v / 2| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ Md.m := by linarith
  set δ : ℂ := (u : ℂ) + v * Complex.I with hδ
  have hNδ : N δ = n := by
    rw [hδ, N_gauss]
    exact_mod_cast huv
  have h0 : (0 : ℝ) ≤ 2 * R - 2 * Md.m := by linarith
  have hδn : ‖δ‖ ≤ 2 * R - 2 * Md.m := by
    have h2 : ‖δ‖ ^ 2 ≤ (2 * R - 2 * Md.m) ^ 2 := by rw [← N_eq, hNδ]; exact hnX
    exact (abs_le_of_sq_le_sq' h2 h0).2
  have hz1 : ‖w + δ / 2‖ ≤ R := by
    calc ‖w + δ / 2‖ ≤ ‖w‖ + ‖δ / 2‖ := norm_add_le _ _
      _ ≤ R := by rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
  have hz2 : ‖w - δ / 2‖ ≤ R := by
    calc ‖w - δ / 2‖ ≤ ‖w‖ + ‖δ / 2‖ := norm_sub_le _ _
      _ ≤ R := by rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
  have hmz : ((Md.m : ℕ) : ZMod Md.m) = 0 := ZMod.natCast_self _
  have hn1 : 1 ≤ n := (mem_normSet_gauss.mp hn).1
  refine mem_normDiffs.mpr ⟨hn1, w + δ / 2, ?_, w - δ / 2, ?_, ?_⟩
  · refine (Set.Finite.mem_toFinset _).mpr ⟨s + Md.m * x, t + Md.m * y, ?_, hz1, ?_⟩
    · rw [hw, hδ]; push_cast; ring
    · have : (((s + Md.m * x : ℤ) : ZMod Md.m), ((t + Md.m * y : ℤ) : ZMod Md.m)) = α := by
        ext
        · show ((s + (Md.m : ℤ) * x : ℤ) : ZMod Md.m) = α.1
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, hmz, zero_mul, add_zero, hs]
        · show ((t + (Md.m : ℤ) * y : ℤ) : ZMod Md.m) = α.2
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, hmz, zero_mul, add_zero, ht]
      rw [this]; exact hα
  · refine (Set.Finite.mem_toFinset _).mpr ⟨s + Md.m * x - u, t + Md.m * y - v, ?_, hz2, ?_⟩
    · rw [hw, hδ]; push_cast; ring
    · have : (((s + Md.m * x - u : ℤ) : ZMod Md.m), ((t + Md.m * y - v : ℤ) : ZMod Md.m)) = α' := by
        have h1 := congrArg Prod.fst hdiff
        have h2 := congrArg Prod.snd hdiff
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        ext
        · show ((s + (Md.m : ℤ) * x - u : ℤ) : ZMod Md.m) = α'.1
          rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hmz, zero_mul, add_zero,
            hs]
          linear_combination h1
        · show ((t + (Md.m : ℤ) * y - v : ℤ) : ZMod Md.m) = α'.2
          rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hmz, zero_mul, add_zero,
            ht]
          linear_combination h2
      rw [this]; exact hα'
  · rw [← hNδ]; congr 1; ring

/-- The classical input of Theorem `ds:thm:P`: `√X = o(𝒩(X))`, a weak consequence of Landau's
theorem `𝒩(X) ∼ b X / √(log X)`. -/
def SqrtLittleO : Prop :=
  Filter.Tendsto (fun X : ℝ => Real.sqrt X / normCount gaussLattice X) Filter.atTop (nhds 0)

/-- `√X = o(𝒩(X))` follows from Landau's theorem. -/
theorem sqrtLittleO_of_landau (h : Classical.LandauTheorem) : SqrtLittleO := by
  have hb : 0 < Real.pi / 4 * cSq := by
    have := cTri_pos.trans cTri_lt_cSq
    positivity
  have h1 : Filter.Tendsto (fun X : ℝ => Real.sqrt (Real.log X / X)) Filter.atTop (nhds 0) := by
    have h0 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at this
    exact this
  have h2 := h1.div h hb.ne'
  rw [zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with X hX
  have hl : 0 < Real.log X := Real.log_pos hX
  have hx : 0 < X := by linarith
  have hs : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hx.le
  have hsl : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hl
  have hsx : 0 < Real.sqrt X := Real.sqrt_pos.mpr hx
  simp only [Pi.div_apply]
  rw [Real.sqrt_div hl.le]
  rcases eq_or_ne (normCount gaussLattice X : ℝ) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp
    nlinarith [hs]

theorem countN_le_add (P : ℕ → Prop) {X' X : ℝ} (h0 : 0 ≤ X') (h : X' ≤ X) :
    (countN P X : ℝ) ≤ countN P X' + (X - X' + 1) := by
  have hfin : ∀ Y, {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ Y ∧ P n}.Finite := fun Y =>
    (finite_norms_le gaussLattice Y).subset fun n hn => ⟨hn.1, hn.2.1⟩
  have hsub : {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ P n} ⊆
      {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X' ∧ P n} ∪ ↑(Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊) := by
    rintro n ⟨h1, h2, h3⟩
    by_cases hn : (n : ℝ) ≤ X'
    · exact Or.inl ⟨h1, hn, h3⟩
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
        ⟨(Nat.floor_lt h0).mpr (not_le.mp hn), Nat.le_floor h2⟩))
  have h1 := Set.ncard_le_ncard hsub ((hfin X').union (Finset.finite_toSet _))
  have h2 := Set.ncard_union_le {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X' ∧ P n}
    (↑(Finset.Ioc ⌊X'⌋₊ ⌊X⌋₊))
  rw [Set.ncard_coe_finset, Nat.card_Ioc] at h2
  have h3 : (countN P X : ℝ) ≤ countN P X' + ((⌊X⌋₊ - ⌊X'⌋₊ : ℕ) : ℝ) := by
    unfold countN
    exact_mod_cast h1.trans h2
  have h4 : ((⌊X⌋₊ - ⌊X'⌋₊ : ℕ) : ℝ) ≤ X - X' + 1 := by
    rw [Nat.cast_sub (Nat.floor_le_floor h)]
    have := Nat.floor_le (h0.trans h)
    have := Nat.lt_floor_add_one X'
    linarith
  linarith

open scoped Pointwise in
/-- Proof of Theorem `ds:thm:P`, first display: the asymptotic formula for `D(S_R)` follows from
the asymptotic formula of Theorem `ds:thm:LG`(d) for `B = A - A` and `√X = o(𝒩(X))`. -/
theorem thm_P_asymptotic_of (hL : SqrtLittleO) (A : Finset Md.Om) (μ : ℝ)
    (hd : Filter.Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) X : ℝ)
      / normCount gaussLattice X) Filter.atTop (nhds μ)) :
    Filter.Tendsto (fun R : ℝ => (D (periodicFinset Md A R) : ℝ)
      / normCount gaussLattice (4 * R ^ 2)) Filter.atTop (nhds μ) := by
  have h4 : Filter.Tendsto (fun R : ℝ => 4 * R ^ 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (Filter.tendsto_pow_atTop two_ne_zero)
  have hup := hd.comp h4
  have herr : Filter.Tendsto (fun R : ℝ => (4 * (Md.m : ℝ) + 1)
      * (Real.sqrt (4 * R ^ 2) / normCount gaussLattice (4 * R ^ 2))) Filter.atTop (nhds 0) := by
    have := (hL.comp h4).const_mul (4 * (Md.m : ℝ) + 1)
    rw [mul_zero] at this
    exact this
  have hlow := hup.sub herr
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max (Md.m : ℝ) 1)] with R hR
    have hRm : (Md.m : ℝ) ≤ R := le_trans (le_max_left _ _) hR
    have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_right _ _) hR
    have hN : (0 : ℝ) ≤ normCount gaussLattice (4 * R ^ 2) := Nat.cast_nonneg _
    have hs : Real.sqrt (4 * R ^ 2) = 2 * R := by
      rw [show 4 * R ^ 2 = (2 * R) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith)
    have hK := countN_le_add (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n)
      (sq_nonneg (2 * R - 2 * Md.m)) (by nlinarith : (2 * R - 2 * Md.m) ^ 2 ≤ 4 * R ^ 2)
    have hD : (countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) ((2 * R - 2 * Md.m) ^ 2) : ℝ)
        ≤ D (periodicFinset Md A R) := by exact_mod_cast countN_le_D_periodic A hRm
    have e : 4 * R ^ 2 - (2 * R - 2 * Md.m) ^ 2 + 1 ≤ (4 * (Md.m : ℝ) + 1) * (2 * R) := by
      nlinarith [sq_nonneg (Md.m : ℝ)]
    have key : (countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) (4 * R ^ 2) : ℝ)
        - (4 * (Md.m : ℝ) + 1) * (2 * R) ≤ D (periodicFinset Md A R) := by linarith
    simp only [Function.comp_apply]
    rw [hs, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right key hN
  · filter_upwards with R
    exact div_le_div_of_nonneg_right (by exact_mod_cast D_periodic_le A R) (Nat.cast_nonneg _)

open scoped Pointwise in
/-- **Theorem `ds:thm:P`**, first display, asymptotic formula:
`D(S_R) = (μ_m(A - A) + o_m(1)) 𝒩(4R²)`. Proved from Theorem `ds:thm:LG`(d) (`thm_LG_d`) and
the classical input `SqrtLittleO`. (The hypothesis `A ≠ ∅` of the paper is not needed here.) -/
theorem thm_P_asymptotic (hL : SqrtLittleO) (ρ : Md.Roots) (A : Finset Md.Om) :
    Filter.Tendsto (fun R : ℝ => (D (periodicFinset Md A R) : ℝ)
      / normCount gaussLattice (4 * R ^ 2)) Filter.atTop (nhds (mu ρ (A - A))) :=
  thm_P_asymptotic_of hL A _ (thm_LG_d ρ (A - A))

open scoped Pointwise in
/-- **Theorem `ds:thm:P`**, first display, from Landau's theorem and the conclusion of Theorem
`ds:thm:LG`(d) for `B = A - A` as hypotheses; no `sorry`. -/
theorem thm_P_asymptotic_of_landau (hL : Classical.LandauTheorem) (ρ : Md.Roots) (A : Finset Md.Om)
    (hd : Filter.Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) X : ℝ)
      / normCount gaussLattice X) Filter.atTop (nhds (mu ρ (A - A)))) :
    Filter.Tendsto (fun R : ℝ => (D (periodicFinset Md A R) : ℝ)
      / normCount gaussLattice (4 * R ^ 2)) Filter.atTop (nhds (mu ρ (A - A))) :=
  thm_P_asymptotic_of (sqrtLittleO_of_landau hL) A _ hd

open scoped Pointwise in
/-- **Theorem `ds:thm:P`**, first display, inequality: `μ_m(A - A) ≥ |A| / m²`. -/
theorem thm_P_ge (ρ : Md.Roots) (A : Finset Md.Om) (hA : A.Nonempty) :
    (A.card : ℝ) / (Md.m : ℝ) ^ 2 ≤ mu ρ (A - A) :=
  mu_sub_ge ρ A hA

/-- **Theorem `ds:thm:P`**, second display, first part:
`D(S_R) ≥ (1 - o_m(1)) c_□ |S_R| / √(log |S_R|)`. -/
theorem thm_P_lower (A : Finset Md.Om) (hA : A.Nonempty) : ∀ τ : ℝ, 0 < τ → ∃ R₀ : ℝ,
    ∀ R : ℝ, R₀ ≤ R → (1 - τ) * cSq * (periodicFinset Md A R).card
      / Real.sqrt (Real.log (periodicFinset Md A R).card) ≤ D (periodicFinset Md A R) := by
  -- Chain (not formalized): `thm_P_asymptotic` (with `sqrtLittleO_of_landau`), `thm_P_ge`,
  -- `|S_R| ∼ π R² |A| / m²` (`LatticePointsInClasses`, summed over `A`), `log |S_R| ∼ log (4R²)`,
  -- and `𝒩(4R²) ∼ (π/4) c_□ · 4R² / √(log 4R²)` (`LandauTheorem`).
  sorry -- PART-II: ds:thm:P, CLASSICAL: LandauTheorem, LatticePointsInClasses, and those of thm_LG_d

open scoped Pointwise in
/-- **Theorem `ds:thm:P`**, second display, second part: the ratio of `D(S_R)` to the number of
distances of the disc of `ℤ[i]` with the same number of points tends to
`μ_m(A - A) / (|A| / m²)` (which is `≥ 1` by `thm_P_ge`). -/
theorem thm_P_ratio (ρ : Md.Roots) (A : Finset Md.Om) (hA : A.Nonempty) :
    Filter.Tendsto (fun R : ℝ => (D (periodicFinset Md A R) : ℝ)
      / D (discFinset (R * Real.sqrt A.card / Md.m))) Filter.atTop
      (nhds (mu ρ (A - A) / ((A.card : ℝ) / (Md.m : ℝ) ^ 2))) := by
  -- Chain (not formalized): `thm_P_asymptotic` (with `sqrtLittleO_of_landau`) for `A`; for the
  -- disc of radius `R'`, `𝒩((2R' - 2)²) ≤ D ≤ 𝒩(4R'²)` (`countN_le_D_periodic` with `m = 1`,
  -- `D_le_normCount_gauss`), so `D ∼ 𝒩(4R'²)`; and `𝒩(cX) ∼ c 𝒩(X)` for `c = |A|/m²`
  -- (`LandauTheorem`).
  sorry -- PART-II: ds:thm:P, CLASSICAL: LandauTheorem, and those of thm_LG_d

end Modulus

/-! ## Which integers are norms, and which residue classes contain norms modulo `m` -/

/-- "An integer `n ≥ 1` is in `𝒩` if and only if every inert prime divides it to an even power",
for `𝒪 = ℤ[i]`. -/
theorem mem_normSet_gauss_iff_even {n : ℕ} :
    n ∈ normSet gaussLattice ↔
      1 ≤ n ∧ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
  rw [mem_normSet_gauss, ← Nat.eq_sq_add_sq_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, b, h⟩
    refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify
    rw [h]
    simp [sq_abs]
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by exact_mod_cast h⟩

/-- The local conditions: a class `c` modulo `m` is a norm of `𝒪/m` if and only if its image
modulo `p_i^{k_i}` is a norm of `𝒪_{p_i}/p_i^{k_i}` for every `i`. -/
theorem Modulus.exists_normOm_eq_iff {r : ℕ} (Md : Modulus r) (c : ZMod Md.m) :
    (∃ z : Md.Om, Modulus.normOm z = c) ↔
      ∀ i, ∃ x, (Md.L i).norm (Md.k i) x = Md.e c i := by
  obtain ⟨ρ⟩ := Md.exists_roots
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨Modulus.crt ρ z i, congrFun (Modulus.normL_crt ρ z) i⟩
  · intro h
    choose x hx using h
    refine ⟨(Modulus.crt ρ).symm x, ?_⟩
    apply Md.e.injective
    rw [← Modulus.normL_crt ρ, AddEquiv.apply_symm_apply]
    funext i
    exact hx i

/-! ## Examples (Section `ds:sec:examples`)

The values `μ_m(A - A)` of the table. They are not finite computations: `μ_m` is the infimum over
all levels `p^{k+j}`, and at the nonsplit primes the infimum is not attained (the values at the
levels `j = 0, 1, 2, …` are `2, 1, 1, 7/8, 13/16, 25/32, …` for the first row). Each value needs
the number of norms of `𝒪_p` modulo `p^K` for every `K` (`LocalFactor.lem_local_a`, open in
`NormKneser.lean`). The values were checked numerically at the levels `j ≤ 5` (`j ≤ 7` for
`p = 2`). The first row of the table (ideals) is `prop_equality_a_ideal` of `Equality.lean`.
Rows 3 and 6 (`μ = 1`) are proved; rows 2, 4, 5 and `ex_sqrt2` are open. -/

/-- The modulus `m = p^k`. -/
def Modulus.single (p : ℕ) [hp : Fact p.Prime] (k : ℕ) : Modulus 1 :=
  ⟨fun _ => p, fun _ => hp, fun _ _ _ => Subsingleton.elim _ _, fun _ => k⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

open scoped Pointwise

open Modulus

/-- `μ_m(𝒪/m) = 1`: the whole ring is an ideal (`prop_equality_a_ideal`). -/
theorem Modulus.mu_univ {r : ℕ} {Md : Modulus r} (ρ : Md.Roots) : mu ρ (univ : Finset Md.Om) = 1 := by
  unfold mu
  rw [Finset.image_univ_of_surjective (crt ρ).surjective]
  have h : Saturated Md.L Md.k univ := prop_equality_a_ideal Md.L Md.valid Md.k univ
    ⟨⟨mem_univ _, fun _ _ _ _ => mem_univ _⟩, fun _ _ _ => ⟨mem_univ _, mem_univ _⟩⟩
  rw [h]
  unfold haarL
  rw [Finset.card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- Table, row 2: `ℤ + 2iℤ`, `A = {0, 1}` modulo `2`: `μ_2(A - A) = 3/4`. -/
theorem ex_Z_add_2iZ (ρ : (single 2 1).Roots) :
    let A : Finset (single 2 1).Om := univ.filter fun z => z.2 = 0
    mu ρ (A - A) = 3 / 4 := by
  -- PART-II: ds:sec:examples, row 2; needs the norms of ℤ_2[i] modulo 2^K for all K
  sorry

/-- Table, row 3: `z ≢ 1 + i` modulo `2`, `A = {0, 1, i}`: `μ_2(A - A) = 1`. -/
theorem ex_not_one_add_i (ρ : (single 2 1).Roots) :
    let A : Finset (single 2 1).Om := univ.filter fun z => z ≠ (1, 1)
    mu ρ (A - A) = 1 := by
  intro A
  have hm : (single 2 1).m = 2 := by simp [Modulus.m, single]
  have h2 : ((2 : ℕ) : ZMod (single 2 1).m) = 0 := (ZMod.natCast_eq_zero_iff 2 _).mpr (by rw [hm])
  have : Fact (1 < (single 2 1).m) := ⟨by rw [hm]; norm_num⟩
  have h01 : ((0 : ZMod (single 2 1).m), (0 : ZMod (single 2 1).m)) ≠ (1, 1) := fun h =>
    zero_ne_one (congrArg Prod.fst h)
  have hAA : A - A = univ := by
    ext z
    simp only [mem_univ, iff_true]
    rw [Finset.mem_sub]
    by_cases hz : z = (1, 1)
    · refine ⟨(1, 0), ?_, (0, 1), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨mem_univ _, fun h => zero_ne_one (congrArg Prod.snd h)⟩
      · exact Finset.mem_filter.mpr ⟨mem_univ _, fun h => zero_ne_one (congrArg Prod.fst h)⟩
      · rw [hz]
        push_cast at h2
        ext
        · simp
        · show (0 : ZMod (single 2 1).m) - 1 = 1
          linear_combination -h2
    · exact ⟨z, Finset.mem_filter.mpr ⟨mem_univ _, hz⟩, 0, Finset.mem_filter.mpr ⟨mem_univ _, h01⟩,
        sub_zero z⟩
  rw [hAA]
  exact mu_univ ρ

/-- Table, row 4: `3ℤ + iℤ`, `A = {0, i, 2i}` modulo `3`: `μ_3(A - A) = 5/9`. -/
theorem ex_3Z_add_iZ (ρ : (single 3 1).Roots) :
    let A : Finset (single 3 1).Om := univ.filter fun z => z.1 = 0
    mu ρ (A - A) = 5 / 9 := by
  -- PART-II: ds:sec:examples, row 4; needs the norms of ℤ_3[i] modulo 3^K for all K
  sorry

/-- Table, row 5: `5ℤ + iℤ`, `A = {0, i, …, 4i}` modulo `5`: `μ_5(A - A) = 11/25`. -/
theorem ex_5Z_add_iZ (ρ : (single 5 1).Roots) :
    let A : Finset (single 5 1).Om := univ.filter fun z => z.1 = 0
    mu ρ (A - A) = 11 / 25 := by
  -- PART-II: ds:sec:examples, row 5; a count in (ℤ/5^K)² for all K (split prime), not done
  sorry

/-- Table, row 6: two classes modulo `2 + i`, `A = {z mod 5 : z ≡ 0, 1 (mod 2 + i)}`
(`a + bi ∈ (2 + i)` if and only if `a ≡ 2b (mod 5)`): `μ_5(A - A) = 1`. -/
theorem ex_two_classes_mod_two_add_i (ρ : (single 5 1).Roots) :
    let A : Finset (single 5 1).Om := univ.filter fun z => z.1 - 2 * z.2 = 0 ∨ z.1 - 2 * z.2 = 1
    mu ρ (A - A) = 1 := by
  intro A
  rw [← mu_univ ρ]
  unfold mu nuNorm
  refine iInf_congr fun j => ?_
  suffices himg : (lift (single 5 1).L (single 5 1).k j ((A - A).image (crt ρ))).image
      (normL (single 5 1).L _) = (lift (single 5 1).L (single 5 1).k j
        ((univ : Finset (single 5 1).Om).image (crt ρ))).image (normL (single 5 1).L _) by
    rw [himg]
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image fun x _ => (mem_lift _ _ _ _ _).mpr
      (Finset.mem_image.mpr ⟨(crt ρ).symm _, mem_univ _, AddEquiv.apply_symm_apply _ _⟩)
  · intro t _
    rw [Finset.mem_image]
    have hι : PadicInt.toZModPow 1 (ρ.ι 0) = 2 ∨ PadicInt.toZModPow 1 (ρ.ι 0) = 3 := by
      have h := congrArg (PadicInt.toZModPow 1) (ρ.sq 0 (by decide))
      rw [map_pow, map_neg, map_one] at h
      revert h
      generalize PadicInt.toZModPow 1 (ρ.ι 0) = y
      revert y
      change ∀ y : ZMod (5 ^ 1), y ^ 2 = -1 → y = 2 ∨ y = 3
      decide
    have hk : ∀ i, ((single 5 1).L i).kind = .split := fun i => by simp [gaussKind, single]
    -- it is enough to find `x` above a class `z` with `z.1 - 2 z.2 = 1` and with norm `t`
    suffices h : ∃ x : Lam (single 5 1).L (fun i => (single 5 1).k i + j),
        (∀ i, ((locInv 5 (ρ.ι i) 1 (red (single 5 1).L (single 5 1).k j x i)).1
          - 2 * (locInv 5 (ρ.ι i) 1 (red (single 5 1).L (single 5 1).k j x i)).2
            : ZMod (5 ^ 1)) = 1) ∧
        normL (single 5 1).L _ x = t by
      obtain ⟨x, hx1, hx2⟩ := h
      refine ⟨x, (mem_lift _ _ _ _ _).mpr ?_, hx2⟩
      rw [Finset.mem_image]
      refine ⟨(crt ρ).symm (red _ _ j x), ?_, AddEquiv.apply_symm_apply _ _⟩
      have h0 : (0 : (single 5 1).Om) ∈ A := Finset.mem_filter.mpr ⟨mem_univ _, Or.inl (by simp)⟩
      have hz : (crt ρ).symm (red _ _ j x) ∈ A := by
        refine Finset.mem_filter.mpr ⟨mem_univ _, Or.inr ?_⟩
        apply (single 5 1).e.injective
        funext i
        rw [map_sub, map_mul, map_one, map_ofNat]
        show (single 5 1).e ((single 5 1).e.symm _) i - 2 * (single 5 1).e ((single 5 1).e.symm _) i = 1
        rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        exact hx1 i
      have := Finset.sub_mem_sub hz h0
      rwa [sub_zero] at this
    rcases hι with hι | hι
    · refine ⟨fun i => (t i, 1), fun i => ?_, ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        show ((locInv 5 (ρ.ι 0) 1 (ZMod.castHom _ _ (t 0), ZMod.castHom _ _ 1)).1
          - 2 * (locInv 5 (ρ.ι 0) 1 (ZMod.castHom _ _ (t 0), ZMod.castHom _ _ 1)).2 : ZMod (5 ^ 1)) = 1
        unfold locInv
        simp only [show (5 : ℕ) % 4 = 1 from rfl, ite_true, map_one]
        have key : ∀ u y v : ZMod (5 ^ 1), v = 3 → y = 2 →
            (u + 1) * v - 2 * ((1 - u) * v * y) = 1 := by decide
        exact key _ _ _ (zmod_inv_eq 2 3 (by decide)) hι
      · funext i
        show ((single 5 1).L i).norm _ (t i, 1) = t i
        unfold LocalFactor.norm
        rw [hk i]
        simp
    · refine ⟨fun i => (1, t i), fun i => ?_, ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        show ((locInv 5 (ρ.ι 0) 1 (ZMod.castHom _ _ 1, ZMod.castHom _ _ (t 0))).1
          - 2 * (locInv 5 (ρ.ι 0) 1 (ZMod.castHom _ _ 1, ZMod.castHom _ _ (t 0))).2 : ZMod (5 ^ 1)) = 1
        unfold locInv
        simp only [show (5 : ℕ) % 4 = 1 from rfl, ite_true, map_one]
        have key : ∀ u y v : ZMod (5 ^ 1), v = 3 → y = 3 →
            (1 + u) * v - 2 * ((u - 1) * v * y) = 1 := by decide
        exact key _ _ _ (zmod_inv_eq 2 3 (by decide)) hι
      · funext i
        show ((single 5 1).L i).norm _ (1, t i) = t i
        unfold LocalFactor.norm
        rw [hk i]
        simp

/-- Example `ds:ex:sqrt2`: `𝒪 = ℤ[√-2]`, `m = 2`, `A = {0, 1}`: `μ_2(A - A) = 1/2 = |A| / m²`,
although `A` is not a coset of an ideal. (Compare `prop_equality_c_example` in
`NormKneser.lean`, the same subgroup at level `2`.) -/
theorem ex_sqrt2 :
    let L : Fin 1 → LocalFactor := fun _ => ⟨2, .ramified, 0, 2⟩
    let k : Fin 1 → ℕ := fun _ => 1
    let A : Finset (Lam L k) := univ.filter fun z => (z 0).2 = 0
    nuNorm L k (A - A) = 1 / 2 ∧ haarL L k A = 1 / 2 := by
  -- PART-II: ds:ex:sqrt2; needs the norms of ℤ_2[√-2] modulo 2^K for all K
  sorry

end

end ArithmeticRigidity.PartII.LocalGlobal
