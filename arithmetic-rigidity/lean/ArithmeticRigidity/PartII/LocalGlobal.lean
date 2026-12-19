import ArithmeticRigidity.PartII.Reduction
import ArithmeticRigidity.PartII.NormKneser

/-!
# Part II, Section 4: which residue classes represent a norm, and periodic sets

Formalization of `\section{Which residue classes represent a norm, and periodic sets}` (label
`ds:sec:LG`) of `hexagon/part2.tex`, for `𝒪 = ℤ[i]`. The paper writes the section for the nine
imaginary quadratic fields of class number one; `ℤ[ω]` and the other seven are not done here (the
definitions below depend on the field only through `gaussFactor`, `locMap`, the norm form
`a² + b²` and the unit group `unitsO`).

## ISSUES

No statement of Section 4 was found to be false. Points that had to be made precise, and one
expectation that does not hold:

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
* `ds:lem:Tboundary` → `typeSetL_closed` (proved), `lem_Tboundary` (sorry, algebraic).
* `ds:lem:units` → `lem_units` (sorry, algebraic: Hilbert 90).
* `ds:def:typical` → `Typical`; `U_m`, `U_m⁺`, `Ū_m`, `u_m` → `Um`, `Uplus`, `Ubar`, `uBar`.
* `ds:thm:LG` → `thm_LG_a` (`⊂` proved, `⊃` sorry, algebraic), `thm_LG_b` (sorry, analytic),
  `thm_LG_c` (sorry, analytic), `thm_LG_d` (sorry, from (a), (b), (c), `lem_Tboundary`).
* `ds:lem:normsAP` → `lem_normsAP` (= `thm_LG_c`).
* `ds:thm:P` → `thm_P_asymptotic` (proved from `thm_LG_d` and the classical input `SqrtLittleO`,
  `√X = o(𝒩(X))`: `D_periodic_le`, `countN_le_D_periodic`, `thm_P_asymptotic_of`, no `sorry` of
  their own), `thm_P_ge` (proved from `cor_NK`, so it inherits the open local counts of
  `NormKneser.lean`), `thm_P_lower`, `thm_P_ratio` (sorry, analytic).
* Section `ds:sec:examples` → `ex_Z_add_2iZ`, `ex_not_one_add_i`, `ex_3Z_add_iZ`, `ex_5Z_add_iZ`,
  `ex_two_classes_mod_two_add_i`, `ex_sqrt2` (all sorry, see ISSUES 1).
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

/-- Lemma `ds:lem:Tboundary`, second assertion: `T(d) ∖ {t : t_p = 0 for some p}` is open. (With
the first assertion: the boundary of `N(B̃) = ⋃_{d ∈ B} T(d)` is contained in the `ν_m`-null set
`{t : t_p = 0 for some p ∣ m}`.) -/
theorem lem_Tboundary (d : Lam Md.L Md.k) (t : ∀ i, ℤ_[Md.p i]) (ht : t ∈ typeSetL Md d)
    (h0 : ∀ i, t i ≠ 0) :
    ∃ J : ℕ, ∀ t' : ∀ i, ℤ_[Md.p i],
      (∀ i, PadicInt.toZModPow J (t' i) = PadicInt.toZModPow J (t i)) → t' ∈ typeSetL Md d := by
  -- PART-II: ds:lem:Tboundary, algebraic (the norm is an open map on `𝒪_p ∩ {N ≠ 0}`: Hensel's
  -- lemma for the norm form at each prime); not formalized
  sorry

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

/-! ## The local-global theorem (Theorem `ds:thm:LG`) -/

/-- The number of norms `n ≤ X` of `ℤ[i]` with the property `P`. -/
def countN (P : ℕ → Prop) (X : ℝ) : ℕ :=
  {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ P n}.ncard

namespace Modulus

variable {r : ℕ} {Md : Modulus r}

/-- Lemma `ds:lem:units`: `U_m⁺ = ∏_{p ∣ m} (𝒪_p¹ mod p^{k_p})`. The right-hand side, the image
modulo `m` of the elements of norm `1` of `Ô_m`, is `Rloc Md 1`. -/
theorem lem_units (ρ : Md.Roots) : crt ρ '' (Uplus Md.m : Set Md.Om) = Rloc Md 1 := by
  -- PART-II: ds:lem:units, algebraic (Hilbert's Theorem 90 for `𝒪_p`); not formalized
  sorry

/-- **Theorem `ds:thm:LG`(a)**: if `n ∈ 𝒩` is `m`-typical then `R(n) = ∏_{p ∣ m} R_p(n)`. The
inclusion `⊂` is `image_Rglob_subset` (proved, for every `n`). -/
theorem thm_LG_a (ρ : Md.Roots) {n : ℕ} (hn : n ∈ normSet gaussLattice) (ht : Typical Md.m n) :
    crt ρ '' Rglob Md n = Rloc Md n := by
  refine Set.Subset.antisymm (image_Rglob_subset ρ n) ?_
  -- PART-II: ds:thm:LG (a), algebraic (unique factorisation in ℤ[i], the parametrisation
  -- `ds:eq:fibreparam` of the fibre, Lemma `ds:lem:units`); not formalized
  sorry

end Modulus

/-- **Theorem `ds:thm:LG`(b)**: the number of norms `n ≤ X` that are not `m`-typical is
`O_m(𝒩(X) (log X)^{-1/(5 u_m)})`. -/
theorem thm_LG_b (m : ℕ) [NeZero m] : ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    (countN (fun n => ¬ Typical m n) X : ℝ)
      ≤ C * normCount gaussLattice X * Real.log X ^ (-(1 / (5 * (uBar m : ℝ)))) := by
  -- PART-II: ds:thm:LG (b), analytic: the prime ideal theorem in ray classes of ℤ[i] (Hecke),
  -- and Lemma ds:lem:HR (Halberstam–Richert, `HalberstamRichertLemma` in Reduction.lean)
  sorry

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
  -- PART-II: ds:thm:LG (c) = ds:lem:normsAP, analytic: Delange's Tauberian theorem for the
  -- Dirichlet series `∑_{n ∈ 𝒩} ψ(n) n^{-s} = (L(s,ψ) L(s,ψχ))^{1/2} H_ψ(s)`, with the
  -- non-vanishing of Dirichlet `L`-functions on `Re s ≥ 1` (classical: Prachar)
  sorry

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
  -- PART-II: ds:thm:LG (d), analytic: follows from (a), (b), (c) and Lemma ds:lem:Tboundary
  -- by weak convergence (portmanteau) in `Ẑ_m`; not formalized
  sorry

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
/-- **Theorem `ds:thm:P`**, first display, inequality: `μ_m(A - A) ≥ |A| / m²`. -/
theorem thm_P_ge (ρ : Md.Roots) (A : Finset Md.Om) (hA : A.Nonempty) :
    (A.card : ℝ) / (Md.m : ℝ) ^ 2 ≤ mu ρ (A - A) :=
  mu_sub_ge ρ A hA

/-- **Theorem `ds:thm:P`**, second display, first part:
`D(S_R) ≥ (1 - o_m(1)) c_□ |S_R| / √(log |S_R|)`. -/
theorem thm_P_lower (A : Finset Md.Om) (hA : A.Nonempty) : ∀ τ : ℝ, 0 < τ → ∃ R₀ : ℝ,
    ∀ R : ℝ, R₀ ≤ R → (1 - τ) * cSq * (periodicFinset Md A R).card
      / Real.sqrt (Real.log (periodicFinset Md A R).card) ≤ D (periodicFinset Md A R) := by
  -- PART-II: ds:thm:P, analytic: from `thm_P_asymptotic`, `thm_P_ge`, the lattice point count
  -- `|S_R| ∼ π R² |A| / m²` and Landau's theorem `𝒩(X) ∼ b X / √(log X)`
  sorry

open scoped Pointwise in
/-- **Theorem `ds:thm:P`**, second display, second part: the ratio of `D(S_R)` to the number of
distances of the disc of `ℤ[i]` with the same number of points tends to
`μ_m(A - A) / (|A| / m²)` (which is `≥ 1` by `thm_P_ge`). -/
theorem thm_P_ratio (ρ : Md.Roots) (A : Finset Md.Om) (hA : A.Nonempty) :
    Filter.Tendsto (fun R : ℝ => (D (periodicFinset Md A R) : ℝ)
      / D (discFinset (R * Real.sqrt A.card / Md.m))) Filter.atTop
      (nhds (mu ρ (A - A) / ((A.card : ℝ) / (Md.m : ℝ) ^ 2))) := by
  -- PART-II: ds:thm:P, analytic: from `thm_P_asymptotic` (also for `m = 1`) and Landau's
  -- theorem `𝒩(X) ∼ b X / √(log X)`
  sorry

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
`p = 2`). The first row of the table (ideals) is `prop_equality_a_ideal` of `NormKneser.lean`. -/

/-- The modulus `m = p^k`. -/
def Modulus.single (p : ℕ) [hp : Fact p.Prime] (k : ℕ) : Modulus 1 :=
  ⟨fun _ => p, fun _ => hp, fun _ _ _ => Subsingleton.elim _ _, fun _ => k⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

open scoped Pointwise

open Modulus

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
  -- PART-II: ds:sec:examples, row 3; needs the norms of ℤ_2[i] modulo 2^K for all K
  sorry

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
  -- PART-II: ds:sec:examples, row 6; a count in (ℤ/5^K)² for all K (split prime), not done
  sorry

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
