import ArithmeticRigidity.PartII.LocalGlobal
import ArithmeticRigidity.PartII.Classical
import ArithmeticRigidity.PartII.Equality
import ArithmeticRigidity.PartII.LocalGlobalHecke
import ArithmeticRigidity.PartII.GaussDensity
import ArithmeticRigidity.PartII.LocalDensityScale

/-!
# Part II, Section 4: the analytic statements, deduced from the classical theorems

The statements `thm_LG_b`, `thm_LG_c` (= `lem_normsAP`), `thm_LG_d`, `thm_P_lower`, `thm_P_ratio`
of `LocalGlobal.lean` (Theorem `ds:thm:LG`(b), (c), (d), Lemma `ds:lem:normsAP`, Theorem `ds:thm:P`
of `hexagon/part2.tex`), with the classical theorems of `Classical.lean` and `Reduction.lean` as
explicit hypotheses. No `axiom`. `LocalGlobal.lean` and `Classical.lean` are not changed.

| theorem | hypotheses | status |
|---|---|---|
| `thm_LG_d_of_bc` | conclusion of (c) for all moduli (`LGcStatement`), non-typical norms negligible | proved (uses `thm_LG_a`) |
| `thm_P_lower_of_d` | `LandauTheorem`, `LatticePointsInClasses`, conclusion of (d) for `A - A` | proved |
| `thm_P_ratio_of_d` | `LandauTheorem`, conclusion of (d) for `A - A` | proved |
| `thm_LG_b_of_mertens` | `SplitPrimesMertens m`, `HalberstamRichertLemma` | proved |
| `nonTypical_negligible` | conclusion of (b) | proved |
| `thm_LG_b_of` | `HeckeMertensRayClasses`, `HalberstamRichertLemma` | proved (`splitPrimesMertens_of_hecke`, in `LocalGlobalHecke.lean`) |
| `thm_LG_c_of` | `PracharTheorem`, `LandauTheorem` | proved (`nuClass_coprime`, `LGc_of_coprime`) |
| `thm_LG_d_of`, `thm_P_lower_of`, `thm_P_ratio_of` | the classical theorems | proved |

No `sorry` in this file or in the files it adds (`LocalGlobalHecke.lean`, `LocalDensity.lean`,
`GaussDensity.lean`, `LocalDensityScale.lean`); the `sorry`s it still depends on are those of
`LocalGlobal.lean`, `NormKneser.lean`, `Reduction.lean` and `Inputs.lean`.

* `splitPrimesMertens_of_hecke`: `HeckeMertensRayClasses → SplitPrimesMertens m`. The fibres of
  `w ↦ w̄/w 𝒪^×` on `(𝒪/m)^×` have at least `φ/u_m` elements, and a prime has at most `8`
  representations `a² + b²` (`LocalGlobalHecke.lean`).
* `nuClass_coprime`: `ν_M(c + M Ẑ_M)` equals Prachar's constant for `c` prime to `M`.
  `ν` of a residue class is the product of the local densities `locDens` (`LocalDensity.lean`),
  and the local density of a unit class is `gaussLocal` (`GaussDensity.lean`).
* `LGc_of_coprime`: the paper's reduction of a general class to classes prime to the modulus:
  inclusion-exclusion at the primes with `p^k ∣ c` (`LGc_step`), then `n = n₀ n₁` with
  `n₀ = gcd(c, M)` (`LGc_good`), with the local densities of `LocalDensityScale.lean`.

## New hypothesis

* `SplitPrimesMertens m` (a `def … : Prop`, not a classical theorem in a new form but the
  intermediate statement of the paper's proof of (b)): for `u ∈ U_m`,
  `∑_{q ∈ 𝒫_u, q ≤ x} 1/q ≥ (1/(2u_m)) log log x - C`. It follows from `HeckeMertensRayClasses`
  (`splitPrimesMertens_of_hecke`).

## ISSUES

1. (d), the paper's "weak convergence + null boundary" in the level-by-level model. Upper bound:
   `R(n) ∩ B ≠ ∅ ⟹ n mod ∏ p^{k+j} ∈ E_j`, and each class has limit proportion `≤ weight`.
   Lower bound: the proportions of all classes of a level sum to `1` (they partition `𝒩`), a class
   that is not a norm class has proportion `0`, and there are at most `(1 + ε_j)/weight` norm
   classes (`lem_local_a`); so the classes of `E_j` have total proportion `≥ |E_j| weight - ε_j`.
   No lower bound for the measure of a single class is needed. The Hensel step is used at a
   finite level (`mem_typeSetL_of_level`): a class of `E_j` with `n ≢ 0 (mod p_i^V)` and
   `j ≥ V + k_i + 4` consists of elements of `T(d)` for the same `d`; no compactness argument.
   The norms divisible by some `p_i^V` are bounded by (c) for the modulus `p_i^V`, class `0`.
2. (d) uses (b) only as "the non-typical norms have relative density `0`", which needs `u_m ≥ 1`
   (`uBar_pos`).
3. (b): the paper's `∑_{q ∈ 𝒫_g, q ≤ x} 1/q ≥ (2/(5u_m)) log log x - C_m` is used with the constant
   `1/(2u_m)`, which gives the exponent `1/(4u_m)`, and `(log X)^{-1/(4u_m)} ≤ (log X)^{-1/(5u_m)}`
   for `X ≥ 3`. The constant `C₁` of `HalberstamRichertLemma` is not assumed nonnegative (`|C₁|` is
   used). `∑ 1/(2p²)` is bounded by `½ ∑ 1/n²`.
4. `ds:thm:P`: the disc is the case `A = 𝒪/m` (any `m`), where the condition
   `R(n) ∩ (A - A) ≠ ∅` is empty; `thm_LG_d` is not needed for it.
5. `ds:lem:normsAP`: the formula `ν_M(c + M Ẑ_M) = ∏_p ν_p(p^{e_p}(c₁ + p^{j_p} ℤ_p))` leaves out
   the unit `n₀/p^{e_p}` at each `p`. It is harmless: at split and inert primes the density of a
   unit class does not depend on the unit, and at `p = 2` the unit is `≡ 1 (mod 4)` when all inert
   exponents of `n₀` are even (otherwise both sides vanish). The proof here carries the unit
   (`gaussLocal_congr`). A `Modulus` may have exponents `k_i = 0`; such a factor is `1`.
6. The classical hypotheses were compared with the literature statements; `PracharTheorem`'s
   constant was checked against `ν` for small moduli. No false hypothesis was found.
-/

open Finset Filter
open scoped Pointwise

namespace ArithmeticRigidity.PartII.LocalGlobal

open ArithmeticRigidity.PartII.NormKneser

noncomputable section

/-! ## Elementary limits -/

/-- `(u + L)/(v + L) → 1` if `u`, `v` converge and `L → ∞`. -/
theorem tendsto_ratio_one {ι : Type*} {l : Filter ι} {u v L : ι → ℝ} {a b : ℝ}
    (hu : Tendsto u l (nhds a)) (hv : Tendsto v l (nhds b)) (hL : Tendsto L l atTop) :
    Tendsto (fun x => (u x + L x) / (v x + L x)) l (nhds 1) := by
  have h1 : Tendsto (fun x => u x / L x) l (nhds 0) := hu.div_atTop hL
  have h2 : Tendsto (fun x => v x / L x) l (nhds 0) := hv.div_atTop hL
  have h3 : Tendsto (fun x => (u x / L x + 1) / (v x / L x + 1)) l (nhds ((0 + 1) / (0 + 1))) :=
    (h1.add_const 1).div (h2.add_const 1) (by norm_num)
  rw [show ((0 : ℝ) + 1) / (0 + 1) = 1 by norm_num] at h3
  refine h3.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with x hx
  rw [show u x / L x + 1 = (u x + L x) / L x by field_simp,
    show v x / L x + 1 = (v x + L x) / L x by field_simp, div_div_div_cancel_right₀ hx.ne']

theorem landau_const_pos : 0 < Real.pi / 4 * cSq := by
  have := cTri_pos.trans cTri_lt_cSq
  positivity

/-- From Landau's theorem: `𝒩(X) > 0` for large `X`. -/
theorem normCount_pos_of_landau (hL : Classical.LandauTheorem) :
    ∀ᶠ X : ℝ in atTop, (0 : ℝ) < normCount gaussLattice X := by
  have h := hL.eventually (lt_mem_nhds landau_const_pos)
  filter_upwards [h] with X hX
  rcases (Nat.cast_nonneg (normCount gaussLattice X) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
  · rw [← h0] at hX; simp at hX
  · exact h0

/-- From Landau's theorem: `𝒩(αX) ∼ α 𝒩(X)` for fixed `α > 0`. -/
theorem landau_scale (hL : Classical.LandauTheorem) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun X : ℝ => (normCount gaussLattice (α * X) : ℝ) / normCount gaussLattice X) atTop
      (nhds α) := by
  have hb := landau_const_pos
  have hαX : Tendsto (fun X : ℝ => α * X) atTop atTop := tendsto_id.const_mul_atTop hα
  have hg := hL.comp hαX
  have hq := hg.div hL hb.ne'
  rw [div_self hb.ne'] at hq
  have hlog : Tendsto (fun X : ℝ => (0 + Real.log X) / (Real.log α + Real.log X)) atTop (nhds 1) :=
    tendsto_ratio_one tendsto_const_nhds tendsto_const_nhds Real.tendsto_log_atTop
  have hsq := (Real.continuous_sqrt.tendsto 1).comp hlog
  rw [Real.sqrt_one] at hsq
  have hall := (hq.mul hsq).const_mul α
  rw [mul_one, mul_one] at hall
  refine hall.congr' ?_
  filter_upwards [normCount_pos_of_landau hL, eventually_gt_atTop 1,
    hαX.eventually_gt_atTop 1] with X hN hX hX'
  have hX0 : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos hX
  have hl' : 0 < Real.log (α * X) := Real.log_pos hX'
  have hs : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hl
  have hs' : 0 < Real.sqrt (Real.log (α * X)) := Real.sqrt_pos.mpr hl'
  simp only [Function.comp_apply, Pi.div_apply]
  rw [zero_add, ← Real.log_mul hα.ne' hX0.ne', Real.sqrt_div hl.le]
  field_simp

namespace Modulus

variable {r : ℕ} {Md : Modulus r}

/-! ## Theorem `ds:thm:P`, second display -/

/-- For `A = 𝒪/m` the condition `R(n) ∩ (A - A) ≠ ∅` is empty. -/
theorem countN_univ (X : ℝ) :
    countN (fun n => ∃ d ∈ (univ : Finset Md.Om) - univ, d ∈ Rglob Md n) X
      = normCount gaussLattice X := by
  unfold countN normCount
  congr 1
  ext n
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    obtain ⟨-, a, b, hab⟩ := mem_normSet_gauss.mp h1
    refine ⟨((a : ZMod Md.m), (b : ZMod Md.m)), ?_, a, b, hab.symm, rfl⟩
    have := Finset.sub_mem_sub (Finset.mem_univ ((a : ZMod Md.m), (b : ZMod Md.m)))
      (Finset.mem_univ (0 : Md.Om))
    rwa [sub_zero] at this

theorem periodicFinset_univ (R : ℝ) : periodicFinset Md univ R = discFinset R := by
  ext z
  simp only [periodicFinset, discFinset, Set.Finite.mem_toFinset, periodicSet, latticeDisc,
    gaussLattice, Set.mem_ofPred_eq, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨a, b, h1, h2⟩
    exact ⟨⟨a, b, h1⟩, h2⟩
  · rintro ⟨⟨a, b, h1⟩, h2⟩
    exact ⟨a, b, h1, h2⟩

/-- The disc: `D(𝒪 ∩ {|z| ≤ R}) ∼ 𝒩(4R²)` (the case `m = 1` of the first display). -/
theorem D_disc_asymptotic (hL : Classical.LandauTheorem) :
    Tendsto (fun R : ℝ => (D (discFinset R) : ℝ) / normCount gaussLattice (4 * R ^ 2)) atTop
      (nhds 1) := by
  obtain ⟨Md⟩ : Nonempty (Modulus 0) := ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, Fin.elim0⟩⟩
  have hd1 : Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ (univ : Finset Md.Om) - univ,
      d ∈ Rglob Md n) X : ℝ) / normCount gaussLattice X) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [normCount_pos_of_landau hL] with X hX
    rw [countN_univ, div_self hX.ne']
  have h := thm_P_asymptotic_of (sqrtLittleO_of_landau hL) (univ : Finset Md.Om) 1 hd1
  simpa only [periodicFinset_univ] using h

/-- **Theorem `ds:thm:P`**, second display, second part, from Landau's theorem and the conclusion
of Theorem `ds:thm:LG`(d) for `B = A - A`. -/
theorem thm_P_ratio_of_d (hL : Classical.LandauTheorem) (ρ : Md.Roots) (A : Finset Md.Om)
    (hA : A.Nonempty)
    (hd : Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (mu ρ (A - A)))) :
    Tendsto (fun R : ℝ => (D (periodicFinset Md A R) : ℝ)
      / D (discFinset (R * Real.sqrt A.card / Md.m))) atTop
      (nhds (mu ρ (A - A) / ((A.card : ℝ) / (Md.m : ℝ) ^ 2))) := by
  have hm : (0 : ℝ) < Md.m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Md.m)
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set α : ℝ := (A.card : ℝ) / (Md.m : ℝ) ^ 2 with hα
  have hα0 : 0 < α := by positivity
  have h4 : Tendsto (fun R : ℝ => 4 * R ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero)
  have hR' : Tendsto (fun R : ℝ => R * Real.sqrt A.card / Md.m) atTop atTop := by
    have : Tendsto (fun R : ℝ => (Real.sqrt A.card / Md.m) * R) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine this.congr fun R => by ring
  have h1 := thm_P_asymptotic_of_landau hL ρ A hd
  have h2 := (D_disc_asymptotic hL).comp hR'
  have h3 := (landau_scale hL hα0).comp h4
  have hall := h1.div (h2.mul h3) (by rw [one_mul]; exact hα0.ne')
  rw [one_mul] at hall
  refine hall.congr' ?_
  filter_upwards [h4.eventually (normCount_pos_of_landau hL),
    (h4.comp hR').eventually (normCount_pos_of_landau hL)] with R hN hN'
  have e : 4 * (R * Real.sqrt A.card / Md.m) ^ 2 = α * (4 * R ^ 2) := by
    rw [hα, div_pow, mul_pow, Real.sq_sqrt hc.le]; ring
  simp only [Function.comp_apply, Pi.div_apply] at hN' ⊢
  rw [e] at hN' ⊢
  generalize (normCount gaussLattice (α * (4 * R ^ 2)) : ℝ) = n2 at hN' ⊢
  generalize (normCount gaussLattice (4 * R ^ 2) : ℝ) = n1 at hN ⊢
  field_simp

/-! ## Theorem `ds:thm:P`, second display, first part -/

/-- `a + bi ↦ (a, b)` is injective. -/
theorem gauss_coord_injective :
    Function.Injective (fun z : ℤ × ℤ => ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) := by
  intro z w h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem norm_gauss_le_iff (a b : ℤ) {R : ℝ} (hR : 0 ≤ R) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ R ↔ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2 := by
  rw [← N_gauss, N_eq]
  exact (sq_le_sq₀ (norm_nonneg _) hR).symm

/-- `|S_R|` is the sum over `w ∈ A` of the numbers of lattice points of the class `w` in the
disc. -/
theorem card_periodicFinset (A : Finset Md.Om) {R : ℝ} (hR : 0 ≤ R) :
    (periodicFinset Md A R).card = ∑ w ∈ A,
      {z : ℤ × ℤ | ((z.1 : ℝ)) ^ 2 + (z.2 : ℝ) ^ 2 ≤ R ^ 2 ∧
        ((z.1 : ZMod Md.m), (z.2 : ZMod Md.m)) = w}.ncard := by
  classical
  set φ : ℤ × ℤ → ℂ := fun z => ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) with hφ
  have hfin : (φ ⁻¹' (periodicSet Md A R)).Finite :=
    (periodicSet_finite A R).preimage gauss_coord_injective.injOn
  have hmem : ∀ z : ℤ × ℤ, z ∈ hfin.toFinset ↔ ((z.1 : ℝ)) ^ 2 + (z.2 : ℝ) ^ 2 ≤ R ^ 2 ∧
      ((z.1 : ZMod Md.m), (z.2 : ZMod Md.m)) ∈ A := by
    intro z
    rw [Set.Finite.mem_toFinset, Set.mem_preimage]
    constructor
    · rintro ⟨a, b, h1, h2, h3⟩
      have : z = (a, b) := gauss_coord_injective h1
      subst this
      exact ⟨(norm_gauss_le_iff _ _ hR).mp h2, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨z.1, z.2, rfl, (norm_gauss_le_iff _ _ hR).mpr h1, h2⟩
  have himg : periodicFinset Md A R = hfin.toFinset.image φ := by
    ext z
    rw [periodicFinset, Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨a, b, h1, h2, h3⟩
      refine ⟨(a, b), ?_, h1.symm⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨a, b, rfl, by show ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ R; rw [← h1]; exact h2, h3⟩
    · rintro ⟨w, hw, rfl⟩
      exact (Set.Finite.mem_toFinset hfin).mp hw
  rw [himg, Finset.card_image_of_injective _ gauss_coord_injective,
    Finset.card_eq_sum_card_fiberwise (f := fun z : ℤ × ℤ => ((z.1 : ZMod Md.m), (z.2 : ZMod Md.m)))
      (t := A) (fun z hz => ((hmem z).mp hz).2)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, hmem]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3 ▸ hw⟩, h3⟩

/-- `|S_R| ∼ π R² |A| / m²`. -/
theorem card_periodicFinset_asymptotic (hLP : Classical.LatticePointsInClasses) (A : Finset Md.Om) :
    Tendsto (fun R : ℝ => ((periodicFinset Md A R).card : ℝ) / R ^ 2) atTop
      (nhds (Real.pi * ((A.card : ℝ) / (Md.m : ℝ) ^ 2))) := by
  have h : Tendsto (fun R : ℝ => ∑ w ∈ A,
      ({z : ℤ × ℤ | ((z.1 : ℝ)) ^ 2 + (z.2 : ℝ) ^ 2 ≤ R ^ 2 ∧
        ((z.1 : ZMod Md.m), (z.2 : ZMod Md.m)) = w}.ncard : ℝ) / R ^ 2) atTop
      (nhds (∑ _w ∈ A, Real.pi / (Md.m : ℝ) ^ 2)) :=
    tendsto_finsetSum _ fun w _ => hLP Md.m w
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have e : (A.card : ℝ) * (Real.pi / (Md.m : ℝ) ^ 2) = Real.pi * ((A.card : ℝ) / (Md.m : ℝ) ^ 2) := by
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [card_periodicFinset A hR, ← Finset.sum_div]
  push_cast
  rfl

/-- **Theorem `ds:thm:P`**, second display, first part, from Landau's theorem, the lattice point
count and the conclusion of Theorem `ds:thm:LG`(d) for `B = A - A`. -/
theorem thm_P_lower_of_d (hL : Classical.LandauTheorem) (hLP : Classical.LatticePointsInClasses)
    (ρ : Md.Roots) (A : Finset Md.Om) (hA : A.Nonempty)
    (hd : Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ A - A, d ∈ Rglob Md n) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (mu ρ (A - A)))) :
    ∀ τ : ℝ, 0 < τ → ∃ R₀ : ℝ,
    ∀ R : ℝ, R₀ ≤ R → (1 - τ) * cSq * (periodicFinset Md A R).card
      / Real.sqrt (Real.log (periodicFinset Md A R).card) ≤ D (periodicFinset Md A R) := by
  intro τ hτ
  have hm : (0 : ℝ) < Md.m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Md.m)
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcSq : 0 < cSq := cTri_pos.trans cTri_lt_cSq
  set α : ℝ := (A.card : ℝ) / (Md.m : ℝ) ^ 2 with hα
  have hα0 : 0 < α := by positivity
  have hπα : 0 < Real.pi * α := by positivity
  have hμ : α ≤ mu ρ (A - A) := thm_P_ge ρ A hA
  have h4 : Tendsto (fun R : ℝ => 4 * R ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero)
  have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h1 := thm_P_asymptotic_of_landau hL ρ A hd
  have h2 := hL.comp h4
  have h3 := card_periodicFinset_asymptotic hLP A
  -- `|S_R| → ∞`
  have hS : Tendsto (fun R : ℝ => ((periodicFinset Md A R).card : ℝ)) atTop atTop := by
    have := h3.pos_mul_atTop hπα hsq
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    field_simp
  -- `log |S_R| / log (4R²) → 1`
  have hlog : Tendsto (fun R : ℝ =>
      (Real.log (((periodicFinset Md A R).card : ℝ) / R ^ 2) + Real.log (R ^ 2))
        / (Real.log 4 + Real.log (R ^ 2))) atTop (nhds 1) :=
    tendsto_ratio_one ((Real.continuousAt_log hπα.ne').tendsto.comp h3) tendsto_const_nhds
      (Real.tendsto_log_atTop.comp hsq)
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hlog
  rw [Real.sqrt_one] at hsqrt
  have h3' : Tendsto (fun R : ℝ => 4 / (((periodicFinset Md A R).card : ℝ) / R ^ 2)) atTop
      (nhds (4 / (Real.pi * α))) := tendsto_const_nhds.div h3 hπα.ne'
  have hall := ((h1.mul h2).mul h3').mul hsqrt
  have hlim : (1 - τ) * cSq
      < mu ρ (A - A) * (Real.pi / 4 * cSq) * (4 / (Real.pi * α)) * 1 := by
    have e : mu ρ (A - A) * (Real.pi / 4 * cSq) * (4 / (Real.pi * α)) * 1
        = cSq * (mu ρ (A - A) / α) := by
      field_simp
    rw [e]
    have : 1 ≤ mu ρ (A - A) / α := (one_le_div hα0).mpr hμ
    nlinarith
  have hev := hall.eventually (lt_mem_nhds hlim)
  have hfin : ∀ᶠ R : ℝ in atTop, (1 - τ) * cSq * (periodicFinset Md A R).card
      / Real.sqrt (Real.log (periodicFinset Md A R).card) ≤ D (periodicFinset Md A R) := by
    filter_upwards [hev, hS.eventually_gt_atTop 1, eventually_gt_atTop 1,
      h4.eventually (normCount_pos_of_landau hL)] with R hR hS1 hR1 hN
    have hR0 : 0 < R := by linarith
    have hR2 : 0 < R ^ 2 := by positivity
    have hS0 : (0 : ℝ) < (periodicFinset Md A R).card := by linarith
    have h4R : 1 < 4 * R ^ 2 := by nlinarith
    have hl4 : 0 < Real.log (4 * R ^ 2) := Real.log_pos h4R
    have hlS : 0 < Real.log ((periodicFinset Md A R).card : ℝ) := Real.log_pos hS1
    have hs4 : 0 < Real.sqrt (Real.log (4 * R ^ 2)) := Real.sqrt_pos.mpr hl4
    have hsS : 0 < Real.sqrt (Real.log ((periodicFinset Md A R).card : ℝ)) := Real.sqrt_pos.mpr hlS
    have e1 : Real.log (((periodicFinset Md A R).card : ℝ) / R ^ 2) + Real.log (R ^ 2)
        = Real.log ((periodicFinset Md A R).card : ℝ) := by
      rw [← Real.log_mul (by positivity) hR2.ne']
      congr 1
      field_simp
    have e2 : Real.log 4 + Real.log (R ^ 2) = Real.log (4 * R ^ 2) :=
      (Real.log_mul (by norm_num) hR2.ne').symm
    simp only [Function.comp_apply] at hR
    rw [e1, e2, Real.sqrt_div hlS.le] at hR
    have e3 : (D (periodicFinset Md A R) : ℝ) / normCount gaussLattice (4 * R ^ 2)
          * ((normCount gaussLattice (4 * R ^ 2) : ℝ) * Real.sqrt (Real.log (4 * R ^ 2))
            / (4 * R ^ 2))
          * (4 / (((periodicFinset Md A R).card : ℝ) / R ^ 2))
          * (Real.sqrt (Real.log ((periodicFinset Md A R).card : ℝ))
            / Real.sqrt (Real.log (4 * R ^ 2)))
        = (D (periodicFinset Md A R) : ℝ) * Real.sqrt (Real.log ((periodicFinset Md A R).card : ℝ))
          / (periodicFinset Md A R).card := by
      field_simp
    rw [e3, lt_div_iff₀ hS0] at hR
    rw [div_le_iff₀ hsS]
    exact hR.le
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hfin
  exact ⟨R₀, hR₀⟩

end Modulus

/-! ## Theorem `ds:thm:LG`(d) from (a), (b), (c) -/

/-- `𝒩(X) ≥ 1` for `X ≥ 1` (no classical input). -/
theorem normCount_pos {X : ℝ} (hX : 1 ≤ X) : 0 < normCount gaussLattice X := by
  unfold normCount
  refine (Set.ncard_pos (finite_norms_le gaussLattice X)).mpr ⟨1, ?_, by simpa using hX⟩
  exact mem_normSet_gauss.mpr ⟨le_refl 1, 1, 0, by norm_num⟩

theorem countN_mono {P Q : ℕ → Prop} (h : ∀ n, n ∈ normSet gaussLattice → P n → Q n) (X : ℝ) :
    countN P X ≤ countN Q X :=
  Set.ncard_le_ncard (fun n hn => ⟨hn.1, hn.2.1, h n hn.1 hn.2.2⟩)
    ((finite_norms_le gaussLattice X).subset fun _ hn => ⟨hn.1, hn.2.1⟩)

theorem countN_eq_card (P : ℕ → Prop) [DecidablePred P] (X : ℝ) :
    countN P X = ((finite_norms_le gaussLattice X).toFinset.filter P).card := by
  unfold countN
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_assoc]

theorem countN_or_le (P Q : ℕ → Prop) (X : ℝ) :
    countN (fun n => P n ∨ Q n) X ≤ countN P X + countN Q X := by
  classical
  rw [countN_eq_card P, countN_eq_card Q, countN_eq_card (fun n => P n ∨ Q n), Finset.filter_or]
  exact Finset.card_union_le _ _

theorem countN_exists_le {ι : Type} [Fintype ι] (P : ι → ℕ → Prop) (X : ℝ) :
    countN (fun n => ∃ i, P i n) X ≤ ∑ i, countN (P i) X := by
  classical
  have e : ∀ i, countN (P i) X = ((finite_norms_le gaussLattice X).toFinset.filter (P i)).card :=
    fun i => countN_eq_card (P i) X
  rw [countN_eq_card (fun n => ∃ i, P i n), Finset.sum_congr rfl fun i _ => e i]
  have : (finite_norms_le gaussLattice X).toFinset.filter (fun n => ∃ i, P i n)
      ⊆ Finset.univ.biUnion fun i => (finite_norms_le gaussLattice X).toFinset.filter (P i) := by
    intro n hn
    obtain ⟨h1, i, hi⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨h1, hi⟩⟩
  exact (Finset.card_le_card this).trans Finset.card_biUnion_le

theorem countN_fiber {T : Type} [DecidableEq T] (f : ℕ → T) (E : Finset T) (X : ℝ) :
    countN (fun n => f n ∈ E) X = ∑ t ∈ E, countN (fun n => f n = t) X := by
  classical
  have e : ∀ t, countN (fun n => f n = t) X
      = ((finite_norms_le gaussLattice X).toFinset.filter (fun n => f n = t)).card :=
    fun t => countN_eq_card _ X
  rw [countN_eq_card (fun n => f n ∈ E), Finset.sum_congr rfl fun t _ => e t,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := E)
      (s := (finite_norms_le gaussLattice X).toFinset.filter (fun n => f n ∈ E))
      (fun n hn => (Finset.mem_filter.mp hn).2)]
  refine Finset.sum_congr rfl fun t ht => ?_
  congr 1
  ext n
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ ht⟩, h.2⟩⟩

theorem countN_true (X : ℝ) : countN (fun _ => True) X = normCount gaussLattice X := by
  unfold countN normCount
  congr 1
  ext n
  simp

theorem density_ge_half (L : LocalFactor) : 1 / 2 ≤ L.density := by
  have hp : (1 : ℝ) ≤ L.p := by exact_mod_cast L.hp.out.one_lt.le
  unfold LocalFactor.density
  split
  · norm_num
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · exact le_refl _

/-- The number of norm classes at level `K`, in `ν`-weight, is at most
`∏ (1 + 2 / (λ(N(Λ_i)) p_i^{K_i}))` (`lem_local_a`). -/
theorem norm_classes_bound {r : ℕ} (L : Fin r → LocalFactor) (hv : ∀ i, (L i).Valid)
    (K : Fin r → ℕ) :
    ((univ.image (normL L K)).card : ℝ) * weight L K
      ≤ ∏ i, (1 + 2 / ((L i).density * ((L i).p : ℝ) ^ K i)) := by
  have e : univ.image (normL L K)
      = Fintype.piFinset fun i => univ.image ((L i).norm (K i)) := by
    ext t
    simp only [Finset.mem_image, Fintype.mem_piFinset, mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩ i
      exact ⟨w i, rfl⟩
    · intro h
      choose w hw using h
      exact ⟨w, funext hw⟩
  rw [e, Fintype.card_piFinset]
  push_cast
  unfold weight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    have := (L i).density_pos
    have hp0 : (0 : ℝ) < (L i).p := by exact_mod_cast (L i).hp.out.pos
    positivity
  · intro i _
    have hd := (L i).density_pos
    have hp0 : (0 : ℝ) < (L i).p := by exact_mod_cast (L i).hp.out.pos
    have hpK : (0 : ℝ) < ((L i).p : ℝ) ^ K i := by positivity
    have h := ((L i).lem_local_a (hv i) (K i)).2
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have e2 : (1 + 2 / ((L i).density * ((L i).p : ℝ) ^ K i)) * ((L i).density * ((L i).p : ℝ) ^ K i)
        = (L i).density * ((L i).p : ℝ) ^ K i + 2 := by field_simp
    rw [e2]; exact h

theorem redLe_surjective {r : ℕ} (L : Fin r → LocalFactor) (k : Fin r → ℕ) {j j' : ℕ}
    (hjj : j ≤ j') : Function.Surjective (redLe L k hjj) := by
  intro y
  have h1 : ∀ i, ∃ a : ZMod ((L i).p ^ (k i + j')), ZMod.castHom
      (pow_dvd_pow (L i).p (Nat.add_le_add_left hjj (k i))) (ZMod ((L i).p ^ (k i + j))) a
        = (y i).1 := fun i => ZMod.ringHom_surjective _ _
  have h2 : ∀ i, ∃ a : ZMod ((L i).p ^ (k i + j')), ZMod.castHom
      (pow_dvd_pow (L i).p (Nat.add_le_add_left hjj (k i))) (ZMod ((L i).p ^ (k i + j))) a
        = (y i).2 := fun i => ZMod.ringHom_surjective _ _
  choose a ha using h1
  choose b hb using h2
  exact ⟨fun i => (a i, b i), funext fun i => Prod.ext (ha i) (hb i)⟩

namespace Modulus

variable {r : ℕ} {Md : Modulus r}

/-- The modulus `∏ p_i^{k_i + j}`. -/
def lev (Md : Modulus r) (j : ℕ) : Modulus r := ⟨Md.p, Md.hp, Md.inj, fun i => Md.k i + j⟩

/-- The image of an integer in `∏ ℤ/p_i^{k_i + j}`. -/
def resid (Md : Modulus r) (j : ℕ) (n : ℤ) : Tgt Md.L (fun i => Md.k i + j) :=
  fun i => PadicInt.toZModPow (Md.k i + j) ((n : ℤ) : ℤ_[Md.p i])

theorem resid_apply (j : ℕ) (n : ℤ) (i : Fin r) :
    resid Md j n i = ((n : ℤ) : ZMod (Md.p i ^ (Md.k i + j))) := map_intCast _ n

theorem lev_e_intCast (j : ℕ) (n : ℤ) :
    (Md.lev j).e ((n : ℤ) : ZMod (Md.lev j).m) = resid Md j n := by
  funext i
  rw [map_intCast, resid_apply]
  rfl

theorem resid_eq_iff (j : ℕ) (n c : ℤ) :
    ((n : ℤ) : ZMod (Md.lev j).m) = ((c : ℤ) : ZMod (Md.lev j).m) ↔ resid Md j n = resid Md j c := by
  rw [← lev_e_intCast, ← lev_e_intCast]
  exact (Md.lev j).e.injective.eq_iff.symm

theorem resid_surjective (j : ℕ) (t : Tgt Md.L (fun i => Md.k i + j)) : ∃ c : ℤ, resid Md j c = t := by
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective ((Md.lev j).e.symm t)
  refine ⟨c, ?_⟩
  rw [← lev_e_intCast, hc]
  exact (Md.lev j).e.apply_symm_apply t

/-- `ν_M(c + M Ẑ_M)` is at most the weight of one class. -/
theorem nuClass_le_weight (Md : Modulus r) (c : ℤ) : Md.nuClass c ≤ weight Md.L Md.k := by
  unfold nuClass nuNorm
  refine (ciInf_le (nuNorm_bddBelow Md.L Md.k _) 0).trans ?_
  have hw : weight Md.L (fun i => Md.k i + 0) = weight Md.L Md.k := rfl
  rw [hw]
  have hcard : ((lift Md.L Md.k 0 (univ.filter fun z => normL Md.L Md.k z
      = fun _ => ((c : ℤ) : ZMod _))).image (normL Md.L _)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hb
    rw [NormKneser.mem_lift, Finset.mem_filter] at hz1 hz2
    funext i
    have e1 := congrFun hz1.2 i
    have e2 := congrFun hz2.2 i
    have inj : Function.Injective (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) 0))
        (ZMod (Md.p i ^ Md.k i))) :=
      ZMod.castHom_injective (n := Md.p i ^ Md.k i) (ZMod (Md.p i ^ Md.k i))
    apply inj
    have n1 := (Md.L i).norm_castHom (Nat.le_add_right (Md.k i) 0) (z1 i)
    have n2 := (Md.L i).norm_castHom (Nat.le_add_right (Md.k i) 0) (z2 i)
    exact n1.symm.trans (e1.trans (e2.symm.trans n2))
  have hw0 := weight_nonneg Md.L Md.k
  calc _ ≤ (1 : ℝ) * weight Md.L Md.k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hw0
    _ = _ := one_mul _

/-- `ν_M(c + M Ẑ_M) = 0` if `c` is not a norm modulo `M`. -/
theorem nuClass_eq_zero (Md : Modulus r) (c : ℤ)
    (h : ∀ z : Lam Md.L Md.k, normL Md.L Md.k z ≠ fun _ => ((c : ℤ) : ZMod _)) :
    Md.nuClass c = 0 := by
  unfold nuClass
  have hZ : (univ.filter fun z => normL Md.L Md.k z = fun _ => ((c : ℤ) : ZMod _)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun z _ => h z
  rw [hZ]
  apply le_antisymm
  · refine (ciInf_le (nuNorm_bddBelow Md.L Md.k _) 0).trans ?_
    simp [lift]
  · exact le_ciInf fun j => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _)

/-- The conclusion of Theorem `ds:thm:LG`(c), for all moduli. -/
def LGcStatement : Prop :=
  ∀ {r : ℕ} (Md : Modulus r) (c : ℤ),
    Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (Md.nuClass c))

/-- (c) at the level `k + j`, for a class `t` of `∏ ℤ/p_i^{k_i+j}`: the proportion of norms in the
class has a limit `v ≤ weight`, and `v = 0` if the class is not a norm class. -/
theorem class_limit (HC : LGcStatement) (j : ℕ) (t : Tgt Md.L (fun i => Md.k i + j)) :
    ∃ v : ℝ, Tendsto (fun X : ℝ => (countN (fun n => resid Md j n = t) X : ℝ)
        / normCount gaussLattice X) atTop (nhds v) ∧
      v ≤ weight Md.L (fun i => Md.k i + j) ∧
      (t ∉ univ.image (normL Md.L (fun i => Md.k i + j)) → v = 0) := by
  obtain ⟨c, hc⟩ := resid_surjective j t
  refine ⟨(Md.lev j).nuClass c, ?_, nuClass_le_weight (Md.lev j) c, ?_⟩
  · refine (HC (Md.lev j) c).congr fun X => ?_
    have : (fun n : ℕ => ((n : ℤ) : ZMod (Md.lev j).m) = ((c : ℤ) : ZMod (Md.lev j).m))
        = fun n : ℕ => resid Md j n = t := by
      funext n
      rw [← hc]
      exact propext (resid_eq_iff j n c)
    rw [this]
  · intro ht
    apply nuClass_eq_zero
    intro z hz
    apply ht
    refine Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩
    rw [← hc]
    exact hz.trans (funext fun i => (resid_apply j c i).symm)

/-- `p^V ∣ n`, as a residue class condition for the modulus `p^V`. -/
def divP (p : ℕ) [Fact p.Prime] (V : ℕ) (n : ℕ) : Prop :=
  ((n : ℤ) : ZMod (Modulus.single p V).m) = ((0 : ℤ) : ZMod (Modulus.single p V).m)

theorem single_m (p : ℕ) [Fact p.Prime] (V : ℕ) : (Modulus.single p V).m = p ^ V := by
  simp [Modulus.single, Modulus.m]

theorem toZModPow_ne_zero_of_not_divP {p : ℕ} [hp : Fact p.Prime] {V n : ℕ} (h : ¬ divP p V n) :
    PadicInt.toZModPow V (((n : ℤ) : ℤ_[p])) ≠ 0 := by
  intro h0
  apply h
  have : NeZero (p ^ V) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  unfold divP
  rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, single_m]
  exact h0

/-- (c) for the class `0` modulo `p^V`: the proportion of norms divisible by `p^V` has a limit
`≤ 2 / 2^V`. -/
theorem divP_limit (HC : LGcStatement) (p : ℕ) [hp : Fact p.Prime] (V : ℕ) :
    ∃ β : ℝ, Tendsto (fun X : ℝ => (countN (divP p V) X : ℝ) / normCount gaussLattice X) atTop
      (nhds β) ∧ β ≤ 2 / 2 ^ V := by
  refine ⟨(Modulus.single p V).nuClass 0, HC (Modulus.single p V) 0, ?_⟩
  refine (nuClass_le_weight _ 0).trans ?_
  unfold weight
  rw [Fin.prod_univ_one]
  have hd := density_ge_half ((Modulus.single p V).L 0)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hpow : (2 : ℝ) ^ V ≤ (p : ℝ) ^ V := pow_le_pow_left₀ (by norm_num) hp2 V
  have h2V : (0 : ℝ) < 2 ^ V := by positivity
  show 1 / (((Modulus.single p V).L 0).density * (p : ℝ) ^ V) ≤ 2 / 2 ^ V
  rw [div_le_div_iff₀ (by have := ((Modulus.single p V).L 0).density_pos; positivity) h2V]
  nlinarith

/-- The Hensel step of Theorem `ds:thm:LG`(d): if `x` of level `k + j` lies above `d₀` and
`N(x) ≡ t'` modulo `p_i^{k_i + j}`, where `t'_i ≢ 0` modulo `p_i^V` and `k_i + j ≥ V + 2k_i + 4`,
then `t' ∈ T(d₀)`. (The finite-level form of `typeSetL_of_congr`.) -/
theorem mem_typeSetL_of_level (d0 : Lam Md.L Md.k) (j V : ℕ)
    (hj : ∀ i, V + 2 * Md.k i + 4 ≤ Md.k i + j)
    (x : Lam Md.L (fun i => Md.k i + j)) (hx : red Md.L Md.k j x = d0) (t' : ∀ i, ℤ_[Md.p i])
    (hN : normL Md.L (fun i => Md.k i + j) x = fun i => PadicInt.toZModPow (Md.k i + j) (t' i))
    (hV : ∀ i, PadicInt.toZModPow V (t' i) ≠ 0) : t' ∈ typeSetL Md d0 := by
  intro j''
  have hjJ : j ≤ max j j'' := le_max_left _ _
  have hj''J : j'' ≤ max j j'' := le_max_right _ _
  generalize max j j'' = J at hjJ hj''J
  obtain ⟨x', hx'⟩ := redLe_surjective Md.L Md.k hjJ x
  have ht : ∀ i, ∃ t : ℤ_[Md.p i], PadicInt.toZModPow (Md.k i + J) t = normL Md.L _ x' i :=
    fun i => ZMod.ringHom_surjective _ _
  choose t ht using ht
  have hs : ∀ i, ∃ s : ℤ_[Md.p i], PadicInt.toZModPow (Md.k i) s = 1 ∧ t' i = s ^ 2 * t i := by
    intro i
    have hcong : PadicInt.toZModPow (Md.k i + j) (t i) = PadicInt.toZModPow (Md.k i + j) (t' i) := by
      have h1 : PadicInt.toZModPow (Md.k i + j) (t i)
          = ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.add_le_add_left hjJ (Md.k i)))
            (ZMod (Md.p i ^ (Md.k i + j))) (PadicInt.toZModPow (Md.k i + J) (t i)) := by
        rw [← PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.add_le_add_left hjJ (Md.k i))]; rfl
      rw [h1, ht i]
      have := normL_redLe Md.L Md.k hjJ x' i
      rw [hx', hN] at this
      exact this.symm
    refine exists_sq_mul_eq (Md.p i) (Md.k i) V (t i) (t' i) ?_ ?_
    · rw [toZModPow_eq_mono (by have := hj i; omega : V ≤ Md.k i + j) (t' i) (t i) hcong]
      exact hV i
    · exact toZModPow_eq_mono (hj i) (t i) (t' i) hcong.symm
  choose s hs1 hs2 using hs
  set y : Lam Md.L (fun i => Md.k i + J) := fun i =>
    (PadicInt.toZModPow (Md.k i + J) (s i) * (x' i).1,
      PadicInt.toZModPow (Md.k i + J) (s i) * (x' i).2) with hy
  have hy1 : red Md.L Md.k J y = d0 := by
    rw [← hx, ← hx', red_redLe]
    funext i
    have hc : ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) J))
        (ZMod (Md.p i ^ Md.k i)) (PadicInt.toZModPow (Md.k i + J) (s i)) = 1 := by
      rw [← hs1 i, ← PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_add_right (Md.k i) J)]; rfl
    show (ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) J)) (ZMod (Md.p i ^ Md.k i))
        (PadicInt.toZModPow (Md.k i + J) (s i) * (x' i).1),
      ZMod.castHom (pow_dvd_pow (Md.p i) (Nat.le_add_right (Md.k i) J)) (ZMod (Md.p i ^ Md.k i))
        (PadicInt.toZModPow (Md.k i + J) (s i) * (x' i).2)) = _
    rw [map_mul, map_mul, hc, one_mul, one_mul]
    rfl
  have hy2 : normL Md.L (fun i => Md.k i + J) y
      = fun i => PadicInt.toZModPow (Md.k i + J) (t' i) := by
    funext i
    show (Md.L i).norm (Md.k i + J) _ = _
    rw [norm_scal (Md.L i) (Md.k i + J) (PadicInt.toZModPow (Md.k i + J) (s i)) (x' i).1 (x' i).2]
    show _ * (Md.L i).norm (Md.k i + J) (x' i) = _
    have : (Md.L i).norm (Md.k i + J) (x' i) = PadicInt.toZModPow (Md.k i + J) (t i) :=
      (ht i).symm
    rw [this, hs2 i, map_mul, map_pow]
  refine ⟨redLe Md.L Md.k hj''J y, ?_, ?_⟩
  · rw [red_redLe, hy1]
  · funext i
    rw [normL_redLe, hy2,
      ← PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.add_le_add_left hj''J (Md.k i))]
    rfl

/-- `E_j`: the classes `N(x)` modulo `p_i^{k_i + j}`, `x` above `B`. -/
def Elev (ρ : Md.Roots) (B : Finset Md.Om) (j : ℕ) : Finset (Tgt Md.L (fun i => Md.k i + j)) :=
  (lift Md.L Md.k j (B.image (crt ρ))).image (normL Md.L _)

/-- Upper bound: `R(n) ∩ B ≠ ∅` implies `n mod ∏ p_i^{k_i+j} ∈ E_j`. -/
theorem resid_mem_Elev (ρ : Md.Roots) (B : Finset Md.Om) (j : ℕ) {n : ℕ}
    (h : ∃ d ∈ B, d ∈ Rglob Md n) : resid Md j n ∈ Elev ρ B j := by
  obtain ⟨d, hdB, hd⟩ := h
  obtain ⟨x, hx, hN⟩ := crt_mem_Rloc ρ hd j
  exact Finset.mem_image.mpr ⟨x, (NormKneser.mem_lift _ _ _ _ _).mpr (hx ▸ Finset.mem_image_of_mem _ hdB), hN⟩

/-- Lower bound: for a typical norm `n` not divisible by any `p_i^V`, if `n mod ∏ p_i^{k_i+j}`
lies in `E_j` and `j ≥ V + k_i + 4`, then `R(n) ∩ B ≠ ∅` (by (a) and the Hensel step). -/
theorem exists_mem_Rglob_of_resid (ρ : Md.Roots) (B : Finset Md.Om) (j V : ℕ)
    (hj : ∀ i, V + 2 * Md.k i + 4 ≤ Md.k i + j) {n : ℕ} (hn : n ∈ normSet gaussLattice)
    (ht : Typical Md.m n) (hE : resid Md j n ∈ Elev ρ B j) (hV : ∀ i, ¬ divP (Md.p i) V n) :
    ∃ d ∈ B, d ∈ Rglob Md n := by
  obtain ⟨x, hx, hN⟩ := Finset.mem_image.mp hE
  obtain ⟨d, hdB, hd⟩ := Finset.mem_image.mp ((NormKneser.mem_lift _ _ _ _ _).mp hx)
  have hmem : diag Md n ∈ typeSetL Md (crt ρ d) :=
    mem_typeSetL_of_level (crt ρ d) j V hj x hd.symm (diag Md n) hN
      fun i => toZModPow_ne_zero_of_not_divP (hV i)
  have hR : crt ρ d ∈ Rloc Md n := hmem
  rw [← thm_LG_a ρ hn ht] at hR
  obtain ⟨d', hd', hdd⟩ := hR
  exact ⟨d, hdB, (crt ρ).injective hdd ▸ hd'⟩

/-- **Theorem `ds:thm:LG`(d)**, from (a) (`thm_LG_a`), the conclusion of (c) for all moduli, and
the consequence of (b) that is used: the norms that are not `m`-typical have relative density `0`. -/
theorem thm_LG_d_of_bc (HC : LGcStatement)
    (HB : Tendsto (fun X : ℝ => (countN (fun n => ¬ Typical Md.m n) X : ℝ)
      / normCount gaussLattice X) atTop (nhds 0))
    (ρ : Md.Roots) (B : Finset Md.Om) :
    Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ B, d ∈ Rglob Md n) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (mu ρ B)) := by
  classical
  set T : ℕ → ℝ := fun j => ((Elev ρ B j).card : ℝ) * weight Md.L (fun i => Md.k i + j) with hT
  have hmu : mu ρ B = ⨅ j, T j := rfl
  have hTlim : Tendsto T atTop (nhds (mu ρ B)) := by
    rw [hmu]
    exact tendsto_atTop_ciInf (fun a b hab => nuNorm_term_mono Md.L Md.k hab _)
      (nuNorm_bddBelow Md.L Md.k _)
  have hcl := fun (j : ℕ) (t : Tgt Md.L (fun i => Md.k i + j)) => class_limit (Md := Md) HC j t
  choose v hv1 hv2 hv3 using hcl
  set ε : ℕ → ℝ := fun j =>
    ∏ i, (1 + 2 / ((Md.L i).density * ((Md.L i).p : ℝ) ^ (Md.k i + j))) - 1 with hε
  have hεlim : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun j : ℕ =>
        ∏ i, (1 + 2 / ((Md.L i).density * ((Md.L i).p : ℝ) ^ (Md.k i + j)))) atTop
        (nhds (∏ _i : Fin r, (1 : ℝ))) := by
      refine tendsto_finsetProd _ fun i _ => ?_
      have hp1 : (1 : ℝ) < (Md.L i).p := by exact_mod_cast (Md.L i).hp.out.one_lt
      have h2 : Tendsto (fun j : ℕ => 2 / ((Md.L i).density * ((Md.L i).p : ℝ) ^ (Md.k i + j)))
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (Md.L i).density_pos
          ((tendsto_pow_atTop_atTop_of_one_lt hp1).comp
            (tendsto_atTop_mono (fun j => Nat.le_add_left j (Md.k i)) tendsto_id)))
      simpa using tendsto_const_nhds.add h2
    simpa using h1.sub_const 1
  -- the limits of the sums over classes
  have hsum : ∀ (j : ℕ) (E : Finset (Tgt Md.L (fun i => Md.k i + j))),
      Tendsto (fun X : ℝ => (countN (fun n => resid Md j n ∈ E) X : ℝ)
        / normCount gaussLattice X) atTop (nhds (∑ t ∈ E, v j t)) := by
    intro j E
    refine (tendsto_finsetSum E fun t _ => hv1 j t).congr fun X => ?_
    rw [countN_fiber, ← Finset.sum_div]
    push_cast
    rfl
  have hone : ∀ j, ∑ t, v j t = 1 := by
    intro j
    refine tendsto_nhds_unique (hsum j univ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with X hX
    have h0 : (0 : ℝ) < normCount gaussLattice X := by exact_mod_cast normCount_pos hX
    simp only [Finset.mem_univ]
    rw [countN_true, div_self h0.ne']
  set S : ℕ → ℝ := fun j => ∑ t ∈ Elev ρ B j, v j t with hS
  have hST : ∀ j, S j ≤ T j := by
    intro j
    have := Finset.sum_le_card_nsmul (Elev ρ B j) (v j) _ fun t _ => hv2 j t
    rwa [nsmul_eq_mul] at this
  have hTS : ∀ j, T j - ε j ≤ S j := by
    intro j
    set Nj := univ.image (normL Md.L (fun i => Md.k i + j)) with hNj
    have hEN : Elev ρ B j ⊆ Nj := fun t ht => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h1 : ∑ t ∈ Nj, v j t = 1 := by
      rw [← hone j]
      exact Finset.sum_subset (Finset.subset_univ _) fun t _ ht => hv3 j t ht
    have h2 := Finset.sum_sdiff (f := v j) hEN
    have h3 : ∑ t ∈ Nj \ Elev ρ B j, v j t
        ≤ ((Nj \ Elev ρ B j).card : ℝ) * weight Md.L (fun i => Md.k i + j) := by
      have := Finset.sum_le_card_nsmul (Nj \ Elev ρ B j) (v j) _ fun t _ => hv2 j t
      rwa [nsmul_eq_mul] at this
    have h4 : ((Nj \ Elev ρ B j).card : ℝ) = (Nj.card : ℝ) - (Elev ρ B j).card := by
      rw [Finset.card_sdiff_of_subset hEN, Nat.cast_sub (Finset.card_le_card hEN)]
    have h5 := norm_classes_bound Md.L Md.valid (fun i => Md.k i + j)
    rw [← hNj] at h5
    simp only [hT, hε, hS]
    rw [h4] at h3
    nlinarith
  rw [tendsto_order]
  constructor
  · -- lower bound
    intro a ha
    set δ : ℝ := mu ρ B - a with hδ
    have hδ0 : 0 < δ := by linarith
    obtain ⟨V, hV⟩ : ∃ V : ℕ, (r : ℝ) * (2 / 2 ^ V) < δ / 3 := by
      have h1 : Tendsto (fun V : ℕ => (r : ℝ) * (2 / 2 ^ V)) atTop (nhds ((r : ℝ) * 0)) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).const_mul _
      rw [mul_zero] at h1
      exact (h1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 3))).exists
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, V + 2 * (∑ i, Md.k i) + 4 ≤ j ∧ ε j < δ / 3 :=
      ((eventually_ge_atTop _).and
        (hεlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 3)))).exists
    have hj : ∀ i, V + 2 * Md.k i + 4 ≤ Md.k i + j := by
      intro i
      have := Finset.single_le_sum (f := fun i => Md.k i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    have hβ := fun i : Fin r => divP_limit HC (Md.p i) V
    choose β hβ1 hβ2 using hβ
    have hbad : Tendsto (fun X : ℝ => ∑ i, (countN (divP (Md.p i) V) X : ℝ)
        / normCount gaussLattice X) atTop (nhds (∑ i, β i)) :=
      tendsto_finsetSum _ fun i _ => hβ1 i
    have hlow := ((hsum j (Elev ρ B j)).sub hbad).sub HB
    have hβsum : ∑ i, β i ≤ (r : ℝ) * (2 / 2 ^ V) := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin r)) β _ fun i _ => hβ2 i
      simpa using this
    have hlim : a < S j - ∑ i, β i - 0 := by
      have := hTS j
      have := ciInf_le (nuNorm_bddBelow Md.L Md.k (B.image (crt ρ))) j
      have hTj : mu ρ B ≤ T j := this
      linarith
    filter_upwards [hlow.eventually (lt_mem_nhds hlim)] with X hX
    refine lt_of_lt_of_le hX ?_
    have hN0 : (0 : ℝ) ≤ normCount gaussLattice X := Nat.cast_nonneg _
    rw [← Finset.sum_div, ← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hN0
    have hcount : countN (fun n => resid Md j n ∈ Elev ρ B j) X
        ≤ countN (fun n => ∃ d ∈ B, d ∈ Rglob Md n) X
          + (∑ i, countN (divP (Md.p i) V) X + countN (fun n => ¬ Typical Md.m n) X) := by
      refine le_trans (countN_mono (Q := fun n => (∃ d ∈ B, d ∈ Rglob Md n)
        ∨ ((∃ i, divP (Md.p i) V n) ∨ ¬ Typical Md.m n)) ?_ X) ?_
      · intro n hn hE
        by_cases h1 : ∃ i, divP (Md.p i) V n
        · exact Or.inr (Or.inl h1)
        by_cases h2 : Typical Md.m n
        · exact Or.inl (exists_mem_Rglob_of_resid ρ B j V hj hn h2 hE (not_exists.mp h1))
        · exact Or.inr (Or.inr h2)
      · refine (countN_or_le _ _ X).trans (Nat.add_le_add_left ?_ _)
        exact (countN_or_le _ _ X).trans (Nat.add_le_add_right (countN_exists_le _ X) _)
    have hcount' : (countN (fun n => resid Md j n ∈ Elev ρ B j) X : ℝ)
        ≤ countN (fun n => ∃ d ∈ B, d ∈ Rglob Md n) X
          + (∑ i, (countN (divP (Md.p i) V) X : ℝ) + countN (fun n => ¬ Typical Md.m n) X) := by
      exact_mod_cast hcount
    linarith
  · -- upper bound
    intro a ha
    obtain ⟨j, hj⟩ := (hTlim.eventually (gt_mem_nhds ha)).exists
    have hlim : S j < a := lt_of_le_of_lt (hST j) hj
    filter_upwards [(hsum j (Elev ρ B j)).eventually (gt_mem_nhds hlim)] with X hX
    refine lt_of_le_of_lt ?_ hX
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast countN_mono (fun n _ h => resid_mem_Elev ρ B j h) X

end Modulus

/-! ## Theorem `ds:thm:LG`(b) from Hecke's theorem and the Halberstam–Richert lemma -/

section PartB

variable (m : ℕ) [NeZero m]

/-- `𝒫_u`: the split primes `q ∤ m` with a prime `ϖ ∣ q` such that `g(ϖ) = u 𝒪^×`. -/
def splitPrimes (u : ZMod m × ZMod m) : Set ℕ :=
  {q | q.Prime ∧ q % 4 = 1 ∧ ¬ q ∣ m ∧
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = q ∧ ratio m ((a : ZMod m), (b : ZMod m)) ∈ orbit m u}

open _root_.Classical in
/-- The form of the prime ideal theorem that the paper's proof of `ds:thm:LG`(b) uses ("`𝒫_g` has
density at least `1/(2u_m)` among the rational primes", in Mertens' form): for every `u ∈ U_m`,
`∑_{q ∈ 𝒫_u, q ≤ x} 1/q ≥ (1/(2u_m)) log log x - C`. It follows from `HeckeMertensRayClasses`:
the units `w` with `w̄/w ∈ u 𝒪^×` are a coset of the kernel of the homomorphism `w ↦ w̄/w 𝒪^×` of
`(𝒪/m)^×` onto `Ū_m`, so there are `φ/u_m` of them, and a prime `q` has at most `8` representations
`q = a² + b²`. -/
def SplitPrimesMertens : Prop :=
  ∀ u ∈ Um m, ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
    1 / (2 * (uBar m : ℝ)) * Real.log (Real.log x) - C
      ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q ∈ splitPrimes m u), 1 / (q : ℝ)

open _root_.Classical in
/-- Step 2 of the chain of `thm_LG_b`: `SplitPrimesMertens` from Hecke's theorem. -/
theorem splitPrimesMertens_of_hecke (hH : Classical.HeckeMertensRayClasses) :
    SplitPrimesMertens m := by
  intro u hu
  exact splitMertens_of_hecke m hH hu (fun q => q ∈ splitPrimes m u)
    (fun q h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)

variable {m}

/-- A norm that is not `m`-typical has `ω*_{𝒫_u}(n) ≤ 1` for some `u ∈ U_m`. -/
theorem exists_omegaStar_le_of_not_typical {n : ℕ} (hn : n ≠ 0) (h : ¬ Typical m n) :
    ∃ u ∈ Um m, omegaStarP (splitPrimes m u) n ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  apply h
  intro u hu
  obtain ⟨q, hq, q', hq', hne⟩ := Finset.one_lt_card.mp (hcon u hu)
  have key : ∀ q ∈ n.primeFactors.filter (fun p => p ∈ splitPrimes m u ∧ n.factorization p = 1),
      SplitExact m n q u := by
    intro q hq
    obtain ⟨h1, ⟨hp, h4, hm, hab⟩, h3⟩ := Finset.mem_filter.mp hq
    refine ⟨hp, h4, hm, Nat.dvd_of_mem_primeFactors h1, ?_, hab⟩
    intro h2
    have := (hp.pow_dvd_iff_le_factorization hn).mp h2
    omega
  exact ⟨q, q', hne, key q hq, key q' hq'⟩

theorem countN_le_sum (P : ℕ → Prop) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ n, n ∈ normSet gaussLattice → P n → 1 ≤ g n) {X : ℝ} (hX : 0 ≤ X) :
    (countN P X : ℝ) ≤ ∑ n ∈ normsUpTo gaussLattice X, g n := by
  classical
  have e : countN P X = ((normsUpTo gaussLattice X).filter P).card := by
    unfold countN
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [normsUpTo, Finset.coe_filter, Finset.mem_filter, Finset.mem_range,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by have := (Nat.le_floor_iff hX).mpr h2; omega, h1⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, (Nat.le_floor_iff hX).mp (by omega), h3⟩
  rw [e, Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun n hn => ?_
  split_ifs with hP
  · exact h n (Finset.mem_filter.mp hn).2 hP
  · exact hg n

open _root_.Classical in
/-- Steps 3 and 4 of the chain of `thm_LG_b`: from the Halberstam–Richert lemma,
`#{n ≤ X : n ∈ 𝒩, ω*_𝒫(n) ≤ 1} ≤ C 𝒩(X) exp(-½ ∑_{q ∈ 𝒫, q ≤ X} 1/q)`, uniformly in `𝒫`. -/
theorem count_omegaStar_le (hHR : HalberstamRichertLemma) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (P : Set ℕ) (X : ℝ), (∀ p ∈ P, p.Prime ∧ p % 4 = 1) → 2 ≤ X →
      (countN (fun n => omegaStarP P n ≤ 1) X : ℝ) ≤ C₁ * normCount gaussLattice X *
        Real.exp (-(1 / 2) * ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p ∈ P),
          1 / (p : ℝ)) := by
  obtain ⟨C, hC⟩ := hHR
  set c₂ : ℝ := 1 / 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hc₂
  refine ⟨2 * |C| * Real.exp c₂, by positivity, fun P X hP hX => ?_⟩
  have h := (hC P 1 X hP (by norm_num) (by norm_num) hX).2
  set F := (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p ∈ P) with hF
  have hN0 : (0 : ℝ) ≤ normCount gaussLattice X := Nat.cast_nonneg _
  -- the product
  have hfac0 : ∀ p : ℕ, 0 ≤ 1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2) := by
    intro p
    have e : 1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)
        = 1 - (1 / (p : ℝ)) / 2 + (1 / (p : ℝ)) ^ 2 / 2 := by ring
    rw [e]
    nlinarith [sq_nonneg (1 / (p : ℝ) - 1 / 2)]
  have hprod : ∏ p ∈ F, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))
      ≤ Real.exp (-(1 / 2) * ∑ p ∈ F, 1 / (p : ℝ) + c₂) := by
    calc ∏ p ∈ F, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))
        ≤ ∏ p ∈ F, Real.exp (-(1 / (2 * (p : ℝ))) + 1 / (2 * (p : ℝ) ^ 2)) := by
          apply Finset.prod_le_prod₀
          · exact fun p _ => hfac0 p
          · intro p _
            have := Real.add_one_le_exp (-(1 / (2 * (p : ℝ))) + 1 / (2 * (p : ℝ) ^ 2))
            linarith
      _ = Real.exp (∑ p ∈ F, (-(1 / (2 * (p : ℝ))) + 1 / (2 * (p : ℝ) ^ 2))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(1 / 2) * ∑ p ∈ F, 1 / (p : ℝ) + c₂) := by
          refine Real.exp_le_exp.mpr ?_
          have e : ∑ p ∈ F, (-(1 / (2 * (p : ℝ))) + 1 / (2 * (p : ℝ) ^ 2))
              = -(1 / 2) * ∑ p ∈ F, 1 / (p : ℝ) + 1 / 2 * ∑ p ∈ F, 1 / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
          have hts : ∑ p ∈ F, 1 / (p : ℝ) ^ 2 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 :=
            (Real.summable_one_div_nat_pow.mpr one_lt_two).sum_le_tsum F
              (fun _ _ => by positivity)
          rw [e, hc₂]
          linarith
  have hprod0 : 0 ≤ ∏ p ∈ F, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)) :=
    Finset.prod_nonneg fun p _ => hfac0 p
  have hcount : (countN (fun n => omegaStarP P n ≤ 1) X : ℝ)
      ≤ ∑ n ∈ normsUpTo gaussLattice X, 2 * (2 : ℝ)⁻¹ ^ omegaStarP P n := by
    refine countN_le_sum _ _ (fun n => by positivity) (fun n _ hn => ?_) (by linarith)
    have : omegaStarP P n = 0 ∨ omegaStarP P n = 1 := by omega
    rcases this with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  rw [← Finset.mul_sum] at hcount
  calc (countN (fun n => omegaStarP P n ≤ 1) X : ℝ)
      ≤ 2 * (C * normCount gaussLattice X
          * ∏ p ∈ F, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))) := by linarith
    _ ≤ 2 * (|C| * normCount gaussLattice X
          * ∏ p ∈ F, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hN0 hprod0)
        nlinarith
    _ ≤ 2 * (|C| * normCount gaussLattice X
          * Real.exp (-(1 / 2) * ∑ p ∈ F, 1 / (p : ℝ) + c₂)) := by
        have := mul_le_mul_of_nonneg_left hprod (mul_nonneg (abs_nonneg C) hN0)
        linarith
    _ = _ := by rw [Real.exp_add]; ring

/-- **Theorem `ds:thm:LG`(b)**, from the Mertens form of the prime ideal theorem for the sets
`𝒫_u` and the Halberstam–Richert lemma. -/
theorem thm_LG_b_of_mertens (hM : SplitPrimesMertens m) (hHR : HalberstamRichertLemma) :
    ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    (countN (fun n => ¬ Typical m n) X : ℝ)
      ≤ C * normCount gaussLattice X * Real.log X ^ (-(1 / (5 * (uBar m : ℝ)))) := by
  classical
  obtain ⟨C₁, hC0, hC₁⟩ := count_omegaStar_le hHR
  have hK : ∀ u : {u // u ∈ Um m}, ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      1 / (2 * (uBar m : ℝ)) * Real.log (Real.log x) - C
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q ∈ splitPrimes m u.1), 1 / (q : ℝ) :=
    fun u => hM u.1 u.2
  choose K hK using hK
  refine ⟨∑ u : {u // u ∈ Um m}, C₁ * Real.exp (K u / 2), fun X hX => ?_⟩
  have hN0 : (0 : ℝ) ≤ normCount gaussLattice X := Nat.cast_nonneg _
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlog1
  have hu : 1 / (5 * (uBar m : ℝ)) ≤ 1 / (2 * (uBar m : ℝ)) / 2 := by
    rcases Nat.eq_zero_or_pos (uBar m) with h0 | h0
    · simp [h0]
    · have : (0 : ℝ) < uBar m := by exact_mod_cast h0
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      linarith
  have h1 : countN (fun n => ¬ Typical m n) X
      ≤ ∑ u : {u // u ∈ Um m}, countN (fun n => omegaStarP (splitPrimes m u.1) n ≤ 1) X := by
    refine le_trans (countN_mono (Q := fun n => ∃ u : {u // u ∈ Um m},
      omegaStarP (splitPrimes m u.1) n ≤ 1) ?_ X) (countN_exists_le _ X)
    intro n hn hnt
    have hn0 : n ≠ 0 := by have := (mem_normSet_gauss.mp hn).1; omega
    obtain ⟨u, hu, h⟩ := exists_omegaStar_le_of_not_typical hn0 hnt
    exact ⟨⟨u, hu⟩, h⟩
  have h1' : (countN (fun n => ¬ Typical m n) X : ℝ)
      ≤ ∑ u : {u // u ∈ Um m},
        (countN (fun n => omegaStarP (splitPrimes m u.1) n ≤ 1) X : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  have h2 := hC₁ (splitPrimes m u.1) X (fun p hp => ⟨hp.1, hp.2.1⟩) (by linarith)
  refine h2.trans ?_
  have h3 := hK u X hX
  have hexp : Real.exp (-(1 / 2) * ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter
        (fun p => p ∈ splitPrimes m u.1), 1 / (p : ℝ))
      ≤ Real.exp (K u / 2) * Real.log X ^ (-(1 / (5 * (uBar m : ℝ)))) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc C₁ * normCount gaussLattice X * Real.exp (-(1 / 2) * ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter
        (fun p => p ∈ splitPrimes m u.1), 1 / (p : ℝ))
      ≤ C₁ * normCount gaussLattice X
        * (Real.exp (K u / 2) * Real.log X ^ (-(1 / (5 * (uBar m : ℝ))))) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hC0 hN0)
    _ = _ := by ring

variable (m)

theorem uBar_pos : 0 < uBar m := by
  unfold uBar Ubar
  refine Finset.card_pos.mpr (Finset.Nonempty.image ⟨ratio m (1, 0), ?_⟩ _)
  unfold Um
  refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  simp [gnorm]

/-- The consequence of (b) used in (d): the norms that are not `m`-typical have relative
density `0`. -/
theorem nonTypical_negligible (hb : ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    (countN (fun n => ¬ Typical m n) X : ℝ)
      ≤ C * normCount gaussLattice X * Real.log X ^ (-(1 / (5 * (uBar m : ℝ))))) :
    Tendsto (fun X : ℝ => (countN (fun n => ¬ Typical m n) X : ℝ)
      / normCount gaussLattice X) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hb
  have hpos : (0 : ℝ) < 1 / (5 * (uBar m : ℝ)) := by
    have : (0 : ℝ) < uBar m := by exact_mod_cast uBar_pos m
    positivity
  have h1 : Tendsto (fun X : ℝ => C * Real.log X ^ (-(1 / (5 * (uBar m : ℝ))))) atTop
      (nhds (C * 0)) :=
    ((tendsto_rpow_neg_atTop hpos).comp Real.tendsto_log_atTop).const_mul C
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 3] with X hX
    have h0 : (0 : ℝ) < normCount gaussLattice X := by
      exact_mod_cast normCount_pos (by linarith : (1 : ℝ) ≤ X)
    rw [div_le_iff₀ h0]
    have := hC X hX
    linarith

/-- **Theorem `ds:thm:LG`(b)** from Hecke's theorem and the Halberstam–Richert lemma. -/
theorem thm_LG_b_of (hH : Classical.HeckeMertensRayClasses) (hHR : HalberstamRichertLemma) :
    ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    (countN (fun n => ¬ Typical m n) X : ℝ)
      ≤ C * normCount gaussLattice X * Real.log X ^ (-(1 / (5 * (uBar m : ℝ)))) :=
  thm_LG_b_of_mertens (splitPrimesMertens_of_hecke m hH) hHR

end PartB

/-! ## Theorem `ds:thm:LG`(c) = Lemma `ds:lem:normsAP`, from Prachar's and Landau's theorems -/

/-- Prachar's constant: the relative density of the norms `≡ c (mod M)`, `c` prime to `M`. -/
def pracharDelta (M : ℕ) (c : ℤ) : ℝ :=
  if 4 ∣ M ∧ ¬ (4 : ℤ) ∣ c - 1 then 0 else
    (Nat.gcd 4 M : ℝ) / (Nat.gcd 2 M * M)
      * ∏ p ∈ M.primeFactors.filter (fun p => p % 4 = 3), (1 + 1 / (p : ℝ))

namespace Modulus

variable {r : ℕ}

/-- Step 1 of the chain of `thm_LG_c`: classes prime to the modulus, with Prachar's constant.
This is `PracharTheorem` itself. -/
theorem normsAP_coprime_of (hP : Classical.PracharTheorem) (Md : Modulus r) (c : ℤ)
    (hc : IsCoprime c (Md.m : ℤ)) :
    Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (pracharDelta Md.m c)) :=
  hP Md.m c (Nat.pos_of_ne_zero (NeZero.ne Md.m)) hc

/-- Step 5 of the chain of `thm_LG_c`, for classes prime to the modulus: `ν_M(c + M Ẑ_M)` is
Prachar's constant. (Checked numerically at the levels `j ≤ 3` for the moduli
`2, 4, 8, 3, 9, 5, 12, 15, 14` and with some `k_i = 0`.) -/
theorem nuClass_coprime (Md : Modulus r) (c : ℤ) (hc : IsCoprime c (Md.m : ℤ)) :
    Md.nuClass c = pracharDelta Md.m c := by
  unfold nuClass pracharDelta
  rw [nuNorm_normClass Md.L Md.valid Md.k, ← Md.prod_gaussLocal c]
  refine Finset.prod_congr rfl fun i _ => locDens_gauss (Md.p i) (Md.k i) c ?_
  intro hk hd
  have hpm : ((Md.p i : ℕ) : ℤ) ∣ (Md.m : ℤ) := by
    exact_mod_cast dvd_trans (dvd_pow_self (Md.p i) hk)
      (Finset.dvd_prod_of_mem (fun j => Md.p j ^ Md.k j) (Finset.mem_univ i))
  exact (Nat.prime_iff_prime_int.mp (Md.hp i).out).not_isUnit (hc.isUnit_of_dvd' hd hpm)

/-! ### Reduction of a general class to the classes prime to the modulus

The paper's proof of Lemma `ds:lem:normsAP`, first two paragraphs and the comparison of constants.
`LGc_step`: if `p^k ∥ M` and `p^k ∣ c`, the class of `c` modulo `M` is the class modulo `M/p^k`
minus the classes `c'` with `v_p(c') < k` (induction on the number of such primes, `badSet`).
`LGc_good`: if `v_p(c) < v_p(M)` for all `p ∣ M`, then `n = n₀ n₁` with `n₁ ≡ c/n₀ (mod M/n₀)`
prime to `M/n₀`. The measure `ν` is computed by `nuNorm_normClass` (product of local densities). -/

theorem countN_and_fiber {T : Type} [DecidableEq T] [Fintype T] (Q : ℕ → Prop) (f : ℕ → T)
    (X : ℝ) : countN Q X = ∑ t, countN (fun n => Q n ∧ f n = t) X := by
  classical
  rw [countN_eq_card Q, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [countN_eq_card, Finset.filter_filter]

theorem mem_normSet_iff_mult {n : ℕ} :
    n ∈ normSet gaussLattice ↔
      1 ≤ n ∧ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (multiplicity q n) := by
  rw [mem_normSet_gauss_iff_even]
  refine and_congr_right fun hn => ⟨fun h q hq h3 => ?_, fun h q hq h3 => ?_⟩
  · by_cases hd : q ∣ n
    · have := h q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩) h3
      rwa [Nat.padicValNat_def] at this
    · rw [multiplicity_eq_zero_of_not_dvd hd]
      exact ⟨0, rfl⟩
  · rw [Nat.padicValNat_def]
    exact h q (Nat.prime_of_mem_primeFactors hq) h3

theorem cls_iff (Md : Modulus r) (n c : ℤ) :
    ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m) ↔
      ∀ i, ((n : ℤ) : ZMod (Md.p i ^ Md.k i)) = ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) := by
  rw [← Md.e.injective.eq_iff]
  constructor
  · intro h i
    have := congrFun h i
    rw [map_intCast, map_intCast] at this
    exact this
  · intro h
    funext i
    rw [map_intCast, map_intCast]
    exact h i

theorem cls_iff' (Md : Modulus r) (n c : ℤ) :
    ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m) ↔ ∀ i, (Md.p i : ℤ) ^ Md.k i ∣ n - c := by
  rw [cls_iff]
  refine forall_congr' fun i => ?_
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rfl

theorem exists_int_resid (Md : Modulus r) (t : ∀ i, ZMod (Md.p i ^ Md.k i)) :
    ∃ c : ℤ, ∀ i, ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) = t i := by
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (Md.e.symm t)
  refine ⟨c, fun i => ?_⟩
  have := congrFun (congrArg Md.e hc) i
  rw [map_intCast, RingEquiv.apply_symm_apply] at this
  exact this

theorem nuClass_eq_prod (Md : Modulus r) (c : ℤ) :
    Md.nuClass c = ∏ i, locDens (Md.L i) (Md.k i) ((c : ℤ) : ZMod ((Md.L i).p ^ Md.k i)) :=
  nuNorm_normClass Md.L Md.valid Md.k _

theorem nuClass_congr (Md : Modulus r) {c c' : ℤ}
    (h : ∀ i, ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) = ((c' : ℤ) : ZMod (Md.p i ^ Md.k i))) :
    Md.nuClass c = Md.nuClass c' := by
  rw [nuClass_eq_prod, nuClass_eq_prod]
  exact Finset.prod_congr rfl fun i _ => congrArg _ (h i)

/-- The primes `p_i` with `k_i ≥ 1` and `p_i^{k_i} ∣ c`. -/
def badSet (Md : Modulus r) (c : ℤ) : Finset (Fin r) :=
  univ.filter fun i => Md.k i ≠ 0 ∧ ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) = 0

/-- The modulus `M / p_{i₀}^{k_{i₀}}`. -/
def dropAt (Md : Modulus r) (i0 : Fin r) : Modulus r :=
  ⟨Md.p, Md.hp, Md.inj, Function.update Md.k i0 0⟩

/-- The induction step: a prime with `p^k ∥ M`, `p^k ∣ c`. -/
theorem LGc_step (Md : Modulus r) (c : ℤ) (i0 : Fin r) (hi0 : i0 ∈ badSet Md c)
    (ih : ∀ (Md' : Modulus r) (c' : ℤ), (badSet Md' c').card < (badSet Md c).card →
      Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md'.m) = (c' : ZMod Md'.m)) X : ℝ)
        / normCount gaussLattice X) atTop (nhds (Md'.nuClass c'))) :
    Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (Md.nuClass c)) := by
  classical
  obtain ⟨hk0, hc0⟩ := (Finset.mem_filter.mp hi0).2
  have hrep : ∀ a : ZMod ((Md.L i0).p ^ Md.k i0), ∃ ca : ℤ, ∀ i,
      ((ca : ℤ) : ZMod (Md.p i ^ Md.k i))
        = Function.update (fun i => ((c : ℤ) : ZMod (Md.p i ^ Md.k i))) i0 a i :=
    fun a => exists_int_resid Md _
  choose ca hca using hrep
  have hca0 : ∀ a, ((ca a : ℤ) : ZMod (Md.p i0 ^ Md.k i0)) = a := fun a => by
    rw [hca a i0, Function.update_self]
  have hcane : ∀ a i, i ≠ i0 →
      ((ca a : ℤ) : ZMod (Md.p i ^ Md.k i)) = ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) := fun a i hi => by
    rw [hca a i, Function.update_of_ne hi]
  have hkne : ∀ i, i ≠ i0 → (Md.dropAt i0).k i = Md.k i := fun i hi =>
    Function.update_of_ne hi _ _
  have hk00 : (Md.dropAt i0).k i0 = 0 := Function.update_self _ _ _
  -- the class of `c` modulo `M / p^k`
  have hcls' : ∀ n : ℤ, ((n : ℤ) : ZMod (Md.dropAt i0).m) = (c : ZMod (Md.dropAt i0).m) ↔
      ∀ i, i ≠ i0 → ((n : ℤ) : ZMod (Md.p i ^ Md.k i)) = ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) := by
    intro n
    rw [cls_iff]
    constructor
    · intro h i hi
      exact (intCast_eq_congr_exp (Md.p i) (hkne i hi) n c).mp (h i)
    · intro h i
      by_cases hi : i = i0
      · have hsub : Subsingleton (ZMod (Md.p i ^ 0)) := subsingleton_zmod_pow_zero _
        exact (intCast_eq_congr_exp (Md.p i)
          (show (Md.dropAt i0).k i = 0 by rw [hi]; exact hk00) n c).mpr (Subsingleton.elim _ _)
      · exact (intCast_eq_congr_exp (Md.p i) (hkne i hi) n c).mpr (h i hi)
  have hcount : ∀ X : ℝ,
      countN (fun n => ((n : ℤ) : ZMod (Md.dropAt i0).m) = (c : ZMod (Md.dropAt i0).m)) X
        = ∑ a : ZMod ((Md.L i0).p ^ Md.k i0),
          countN (fun n => ((n : ℤ) : ZMod Md.m) = ((ca a : ℤ) : ZMod Md.m)) X := by
    intro X
    rw [countN_and_fiber _ (fun n : ℕ => (((n : ℤ)) : ZMod ((Md.L i0).p ^ Md.k i0)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg (fun P => countN P X) (funext fun n => propext ?_)
    rw [hcls', cls_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = i0
      · rw [hi, hca0]; exact h2
      · rw [hcane a i hi]; exact h1 i hi
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [← hcane a i hi]; exact h i
      · have := h i0
        rw [hca0] at this
        exact this
  -- the measures
  set PiR := ∏ i ∈ univ.erase i0, locDens (Md.L i) (Md.k i) ((c : ℤ) : ZMod ((Md.L i).p ^ Md.k i))
    with hPiR
  have hnu' : (Md.dropAt i0).nuClass c = PiR := by
    rw [nuClass_eq_prod, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i0)]
    have h1 : locDens ((Md.dropAt i0).L i0) ((Md.dropAt i0).k i0)
        ((c : ℤ) : ZMod (((Md.dropAt i0).L i0).p ^ (Md.dropAt i0).k i0)) = 1 :=
      (locDens_congr_exp (Md.L i0) hk00 c).trans (locDens_zero _ _)
    rw [h1, one_mul]
    exact Finset.prod_congr rfl fun i hi =>
      locDens_congr_exp (Md.L i) (hkne i (Finset.ne_of_mem_erase hi)) c
  have hnua : ∀ a : ZMod ((Md.L i0).p ^ Md.k i0),
      Md.nuClass (ca a) = locDens (Md.L i0) (Md.k i0) a * PiR := by
    intro a
    rw [nuClass_eq_prod, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i0)]
    congr 1
    · exact congrArg _ (hca0 a)
    · exact Finset.prod_congr rfl fun i hi =>
        congrArg _ (hcane a i (Finset.ne_of_mem_erase hi))
  have hsum1 : ∑ a : ZMod ((Md.L i0).p ^ Md.k i0), locDens (Md.L i0) (Md.k i0) a = 1 :=
    sum_locDens (Md.L i0) (Md.k i0)
  have hc_eq : ∀ i, ((c : ℤ) : ZMod (Md.p i ^ Md.k i)) = ((ca 0 : ℤ) : ZMod (Md.p i ^ Md.k i)) := by
    intro i
    by_cases hi : i = i0
    · rw [hi, hca0]; exact hc0
    · rw [hcane 0 i hi]
  -- the induction hypothesis applies
  have hbad' : (badSet (Md.dropAt i0) c).card < (badSet Md c).card := by
    refine (Finset.card_le_card ?_).trans_lt (Finset.card_erase_lt_of_mem hi0)
    intro i hi
    obtain ⟨hk, hc⟩ := (Finset.mem_filter.mp hi).2
    have hne : i ≠ i0 := by
      rintro rfl
      exact hk hk00
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [← hkne i hne]; exact hk
    · exact (intCast_eq_zero_congr_exp (Md.p i) (hkne i hne) c).mp hc
  have hbada : ∀ a : ZMod ((Md.L i0).p ^ Md.k i0), a ≠ 0 →
      (badSet Md (ca a)).card < (badSet Md c).card := by
    intro a ha
    refine (Finset.card_le_card ?_).trans_lt (Finset.card_erase_lt_of_mem hi0)
    intro i hi
    obtain ⟨hk, hc⟩ := (Finset.mem_filter.mp hi).2
    have hne : i ≠ i0 := by
      rintro rfl
      rw [hca0] at hc
      exact ha hc
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ?_⟩⟩
    rw [← hcane a i hne]; exact hc
  have hlim' := ih (Md.dropAt i0) c hbad'
  have hlimsum := tendsto_finsetSum (univ.erase (0 : ZMod ((Md.L i0).p ^ Md.k i0)))
    fun a ha => ih Md (ca a) (hbada a (Finset.ne_of_mem_erase ha))
  have hfinal := hlim'.sub hlimsum
  have hval : (Md.dropAt i0).nuClass c
      - ∑ a ∈ univ.erase (0 : ZMod ((Md.L i0).p ^ Md.k i0)), Md.nuClass (ca a) = Md.nuClass c := by
    rw [nuClass_congr Md hc_eq, hnu', hnua 0,
      Finset.sum_congr rfl fun a _ => hnua a, ← Finset.sum_mul]
    have h2 := Finset.add_sum_erase univ (fun a => locDens (Md.L i0) (Md.k i0) a)
      (Finset.mem_univ (0 : ZMod ((Md.L i0).p ^ Md.k i0)))
    rw [hsum1] at h2
    linear_combination (-PiR) * h2
  rw [hval] at hfinal
  refine hfinal.congr fun X => ?_
  have hthis : (fun n : ℕ => ((n : ℤ) : ZMod Md.m) = ((ca 0 : ℤ) : ZMod Md.m))
      = (fun n : ℕ => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) := by
    funext n
    refine propext ?_
    rw [cls_iff, cls_iff]
    exact forall_congr' fun i => by rw [hc_eq i]
  rw [hcount X, ← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : ZMod ((Md.L i0).p ^ Md.k i0))),
    hthis, ← Finset.sum_div]
  push_cast
  ring

theorem even_mult_prod (Md : Modulus r) (e : Fin r → ℕ)
    (hE : ∀ i, Md.p i % 4 = 3 → Even (e i)) (q : ℕ) (hq : q.Prime) (hq3 : q % 4 = 3)
    (s : Finset (Fin r)) : Even (multiplicity q (∏ i ∈ s, Md.p i ^ e i)) := by
  classical
  haveI := Fact.mk hq
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.multiplicity_mul (pow_ne_zero _ (Md.hp a).out.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Md.hp i).out.ne_zero)]
    refine Even.add ?_ ih
    rw [Nat.multiplicity_pow]
    by_cases h : Md.p a = q
    · exact (hE a (h ▸ hq3)).mul_right _
    · rw [multiplicity_primes (fun h' => h h'.symm)]
      simp

/-- Classes with `v_p(c) < v_p(M)` for all `p ∣ M`. -/
theorem LGc_good (hL : Classical.LandauTheorem)
    (h : ∀ {r : ℕ} (Md : Modulus r) (c : ℤ), IsCoprime c (Md.m : ℤ) →
      Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
        / normCount gaussLattice X) atTop (nhds (Md.nuClass c)))
    (Md : Modulus r) (c : ℤ) (hbad : badSet Md c = ∅) :
    Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (Md.nuClass c)) := by
  classical
  have hpp : ∀ i, Prime ((Md.p i : ℕ) : ℤ) := fun i => Nat.prime_iff_prime_int.mp (Md.hp i).out
  have hnd : ∀ i, Md.k i ≠ 0 → ¬ ((Md.p i : ℤ) ^ Md.k i) ∣ c := by
    intro i hk hd
    have : i ∈ badSet Md c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hd⟩
    rw [hbad] at this
    exact absurd this (Finset.notMem_empty _)
  -- the exponents `e_i = v_{p_i}(c)` (`0` if `k_i = 0`)
  have hex : ∀ i, ∃ e : ℕ, (Md.k i = 0 → e = 0) ∧ e ≤ Md.k i ∧ (Md.k i ≠ 0 → e < Md.k i) ∧
      ((Md.p i : ℤ) ^ e ∣ c) ∧ (Md.k i ≠ 0 → ¬ (Md.p i : ℤ) ^ (e + 1) ∣ c) := by
    intro i
    by_cases hk : Md.k i = 0
    · exact ⟨0, fun _ => rfl, Nat.zero_le _, fun h => absurd hk h, by simp, fun h => absurd hk h⟩
    · have hkk : ¬ (Md.p i : ℤ) ^ (Md.k i - 1 + 1) ∣ c := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]; exact hnd i hk
      have hex : ∃ e : ℕ, ¬ (Md.p i : ℤ) ^ (e + 1) ∣ c := ⟨Md.k i - 1, hkk⟩
      have hmin := Nat.find_min' hex hkk
      refine ⟨Nat.find hex, fun h => absurd h hk, by omega, fun _ => by omega, ?_,
        fun _ => Nat.find_spec hex⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, pow_zero]; exact one_dvd _
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h0] at this
        exact not_not.mp this
  choose e he0 hek hek' hdvd hndvd using hex
  set n0 : ℕ := ∏ i, Md.p i ^ e i with hn0
  have hn0pos : 0 < n0 := Finset.prod_pos fun i _ => pow_pos (Md.hp i).out.pos _
  have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0pos
  have hn0Z : (n0 : ℤ) = ∏ i, (Md.p i : ℤ) ^ e i := by rw [hn0]; push_cast; rfl
  have hcopij : ∀ i j, i ≠ j → ∀ a b : ℕ, IsCoprime ((Md.p i : ℤ) ^ a) ((Md.p j : ℤ) ^ b) := by
    intro i j hij a b
    apply IsCoprime.pow
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (Md.hp i).out (Md.hp j).out).mpr fun h => hij (Md.inj h))
  have hn0c : (n0 : ℤ) ∣ c := by
    rw [hn0Z]
    exact Finset.prod_dvd_of_coprime (fun i _ j _ hij => hcopij i j hij _ _) (fun i _ => hdvd i)
  obtain ⟨c1, hc1⟩ := hn0c
  have hpn0 : ∀ i, (Md.p i : ℤ) ^ e i ∣ (n0 : ℤ) := fun i => by
    rw [hn0Z]
    exact Finset.dvd_prod_of_mem (fun i => (Md.p i : ℤ) ^ e i) (Finset.mem_univ i)
  have hc1nd : ∀ i, Md.k i ≠ 0 → ¬ (Md.p i : ℤ) ∣ c1 := by
    intro i hk hd
    apply hndvd i hk
    rw [hc1, pow_succ]
    exact mul_dvd_mul (hpn0 i) hd
  -- the modulus `M / n₀`
  set Md2 : Modulus r := ⟨Md.p, Md.hp, Md.inj, fun i => Md.k i - e i⟩ with hMd2
  have hcop : IsCoprime c1 (Md2.m : ℤ) := by
    show IsCoprime c1 ((∏ i, Md.p i ^ (Md.k i - e i) : ℕ) : ℤ)
    push_cast
    refine IsCoprime.prod_right fun i _ => ?_
    by_cases hk : Md.k i = 0
    · have : Md.k i - e i = 0 := by omega
      rw [this, pow_zero]
      exact isCoprime_one_right
    · exact (((hpp i).irreducible.coprime_iff_not_dvd).2 (hc1nd i hk)).symm.pow_right
  -- `n₀ = p_i^{e_i} R_i`
  set Rf : Fin r → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, (Md.p j : ℤ) ^ e j with hRf
  have hR : ∀ i, (n0 : ℤ) = (Md.p i : ℤ) ^ e i * Rf i := fun i => by
    rw [hn0Z]
    exact (Finset.mul_prod_erase Finset.univ (fun j => (Md.p j : ℤ) ^ e j) (Finset.mem_univ i)).symm
  have hRc : ∀ i, IsCoprime ((Md.p i : ℤ)) (Rf i) := fun i => by
    refine IsCoprime.prod_right fun j hj => ?_
    have := hcopij i j (Finset.ne_of_mem_erase hj).symm 1 (e j)
    rwa [pow_one] at this
  -- `n ≡ c (M)` if and only if `n = n₀ n₁`, `n₁ ≡ c₁ (M/n₀)`
  have hK1 : ∀ n : ℕ, (((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) ↔
      ∃ n1 : ℕ, n = n0 * n1 ∧ ((n1 : ℤ) : ZMod Md2.m) = (c1 : ZMod Md2.m) := by
    intro n
    rw [cls_iff']
    constructor
    · intro hn
      have hn0n : (n0 : ℤ) ∣ (n : ℤ) := by
        rw [hn0Z]
        refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => hcopij i j hij _ _) (fun i _ => ?_)
        have h1 : (Md.p i : ℤ) ^ e i ∣ (n : ℤ) - c := dvd_trans (pow_dvd_pow _ (hek i)) (hn i)
        have := dvd_add h1 (hdvd i)
        simpa using this
      obtain ⟨n1, hn1⟩ := Int.natCast_dvd_natCast.mp hn0n
      refine ⟨n1, hn1, ?_⟩
      rw [cls_iff']
      intro i
      show (Md.p i : ℤ) ^ (Md.k i - e i) ∣ (n1 : ℤ) - c1
      have h2 : (Md.p i : ℤ) ^ e i * (Md.p i : ℤ) ^ (Md.k i - e i)
          ∣ (Md.p i : ℤ) ^ e i * (Rf i * ((n1 : ℤ) - c1)) := by
        have := hn i
        rw [← pow_add, Nat.add_sub_cancel' (hek i)]
        convert this using 1
        rw [hn1, hc1]
        push_cast
        rw [hR i]
        ring
      have h3 := (mul_dvd_mul_iff_left (pow_ne_zero _ (hpp i).ne_zero)).mp h2
      exact ((hRc i).pow_left).dvd_of_dvd_mul_left h3
    · rintro ⟨n1, rfl, hn1⟩
      rw [cls_iff'] at hn1
      intro i
      have h1 : (Md.p i : ℤ) ^ (Md.k i - e i) ∣ (n1 : ℤ) - c1 := hn1 i
      have := mul_dvd_mul (hpn0 i) h1
      rw [← pow_add, Nat.add_sub_cancel' (hek i)] at this
      convert this using 1
      rw [hc1]
      push_cast
      ring
  by_cases hEv : ∀ i, Md.p i % 4 = 3 → Even (e i)
  · -- `n₀` is a norm
    have hmult : ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (multiplicity q n0) := fun q hq hq3 =>
      even_mult_prod Md e hEv q hq hq3 Finset.univ
    have hK2 : ∀ n1 : ℕ, (n0 * n1 ∈ normSet gaussLattice ↔ n1 ∈ normSet gaussLattice) := by
      intro n1
      rw [mem_normSet_iff_mult, mem_normSet_iff_mult]
      rcases Nat.eq_zero_or_pos n1 with rfl | h1
      · simp
      · have h01 : 1 ≤ n0 * n1 := Nat.mul_pos hn0pos h1
        refine and_congr ⟨fun _ => h1, fun _ => h01⟩
          (forall_congr' fun q => forall_congr' fun hq => forall_congr' fun hq3 => ?_)
        haveI := Fact.mk hq
        rw [Nat.multiplicity_mul hn0pos.ne' h1.ne', Nat.even_add]
        exact ⟨fun h => h.mp (hmult q hq hq3), fun h => ⟨fun _ => h, fun _ => hmult q hq hq3⟩⟩
    have hcount : ∀ X : ℝ, countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X
        = countN (fun n => ((n : ℤ) : ZMod Md2.m) = (c1 : ZMod Md2.m)) (X / n0) := by
      intro X
      unfold countN
      have himg : {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X
            ∧ ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)}
          = (fun n1 : ℕ => n0 * n1) '' {n1 : ℕ | n1 ∈ normSet gaussLattice ∧ (n1 : ℝ) ≤ X / n0
            ∧ ((n1 : ℤ) : ZMod Md2.m) = (c1 : ZMod Md2.m)} := by
        ext n
        constructor
        · rintro ⟨h1, h2, h3⟩
          obtain ⟨n1, rfl, hn1⟩ := (hK1 n).mp h3
          refine ⟨n1, ⟨(hK2 n1).mp h1, ?_, hn1⟩, rfl⟩
          rw [le_div_iff₀ hn0R]
          push_cast at h2
          linarith
        · rintro ⟨n1, ⟨h1, h2, h3⟩, rfl⟩
          refine ⟨(hK2 n1).mpr h1, ?_, (hK1 _).mpr ⟨n1, rfl, h3⟩⟩
          rw [le_div_iff₀ hn0R] at h2
          push_cast
          linarith
      rw [himg, Set.ncard_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hn0pos hab)]
    -- `R_i ≡ 1 (mod 4)` at `p_i = 2`
    have hR4 : ∀ i, Md.p i = 2 → (4 : ℤ) ∣ Rf i - 1 := by
      intro i hp2
      have h1 : ((Rf i : ℤ) : ZMod 4) = 1 := by
        rw [hRf]
        push_cast
        refine Finset.prod_eq_one fun j hj => ?_
        have hj2 : Md.p j ≠ 2 := fun h =>
          (Finset.ne_of_mem_erase hj) (Md.inj (h.trans hp2.symm))
        have hodd := (Md.hp j).out.eq_two_or_odd
        have h4 : Md.p j % 4 = 1 ∨ Md.p j % 4 = 3 := by omega
        rw [← ZMod.natCast_mod (Md.p j) 4]
        rcases h4 with h | h
        · rw [h]; simp
        · obtain ⟨t, ht⟩ := hEv j h
          have h9 : ((3 : ℕ) : ZMod 4) ^ 2 = 1 := by decide
          rw [h, ht, ← two_mul, pow_mul, h9, one_pow]
      have h2 : ((1 : ℤ) : ZMod 4) = ((Rf i : ℤ) : ZMod 4) := by rw [h1]; simp
      exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (Rf i) 4).mp h2
    -- the local densities
    have hloc : ∀ i, locDens (Md.L i) (Md.k i) ((c : ℤ) : ZMod ((Md.L i).p ^ Md.k i))
        = locDens (Md2.L i) (Md2.k i) ((c1 : ℤ) : ZMod ((Md2.L i).p ^ Md2.k i))
          / (Md.p i : ℝ) ^ e i := by
      intro i
      have hcu : c = (Md.p i : ℤ) ^ e i * (Rf i * c1) := by rw [hc1, hR i]; ring
      have hu : Md.k i ≠ 0 → ¬ (Md.p i : ℤ) ∣ Rf i * c1 := by
        intro hk hd
        rcases (hpp i).dvd_or_dvd hd with h1 | h1
        · exact (hpp i).not_isUnit ((hRc i).isUnit_of_dvd' dvd_rfl h1)
        · exact hc1nd i hk h1
      have h1 := locDens_scale (Md.p i) (Md.k i) (e i) (Rf i * c1) (hek i) (hek' i) hu (hEv i)
      rw [← hcu] at h1
      have h2 : gaussLocal (Md.p i) (Md.k i - e i) (Rf i * c1)
          = gaussLocal (Md.p i) (Md.k i - e i) c1 := by
        refine gaussLocal_congr _ _ _ _ fun hp2 => ?_
        have e1 : Rf i * c1 - 1 = (Rf i - 1) * c1 + (c1 - 1) := by ring
        rw [e1]
        exact dvd_add_right (Dvd.dvd.mul_right (hR4 i hp2) c1)
      have h3 : locDens (Md2.L i) (Md2.k i) ((c1 : ℤ) : ZMod ((Md2.L i).p ^ Md2.k i))
          = gaussLocal (Md.p i) (Md.k i - e i) c1 :=
        locDens_gauss (Md.p i) (Md.k i - e i) c1 fun hk => hc1nd i (by omega)
      rw [h2, ← h3] at h1
      exact h1
    have hnu : Md.nuClass c = Md2.nuClass c1 / n0 := by
      rw [nuClass_eq_prod, nuClass_eq_prod, Finset.prod_congr rfl fun i _ => hloc i,
        Finset.prod_div_distrib]
      congr 1
      rw [hn0]
      push_cast
      rfl
    have hα : (0 : ℝ) < 1 / n0 := by positivity
    have hdiv : Tendsto (fun X : ℝ => X / n0) atTop atTop := tendsto_id.atTop_div_const hn0R
    have h1 := (h Md2 c1 hcop).comp hdiv
    have h2 := landau_scale hL hα
    have h3 := h1.mul h2
    rw [hnu, div_eq_mul_one_div]
    refine h3.congr' ?_
    filter_upwards [hdiv.eventually_ge_atTop 1] with X hX
    have hpos : (0 : ℝ) < normCount gaussLattice (X / n0) := by exact_mod_cast normCount_pos hX
    have hne := hpos.ne'
    simp only [Function.comp_apply]
    rw [hcount X, show 1 / (n0 : ℝ) * X = X / n0 by ring]
    generalize (countN (fun n => ((n : ℤ) : ZMod Md2.m) = (c1 : ZMod Md2.m)) (X / n0) : ℝ) = A
    generalize (normCount gaussLattice (X / n0) : ℝ) = B at hne
    generalize (normCount gaussLattice X : ℝ) = D
    by_cases hD : D = 0
    · simp [hD]
    · field_simp
  · -- an inert prime with odd exponent: no norm in the class
    push Not at hEv
    obtain ⟨i, hi3, hodd⟩ := hEv
    replace hodd : ¬ Even (e i) := Nat.not_even_iff_odd.mpr hodd
    have hk : Md.k i ≠ 0 := fun hk => hodd (by rw [he0 i hk]; exact ⟨0, rfl⟩)
    have hnone : ∀ n : ℕ, n ∈ normSet gaussLattice →
        ¬ (((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) := by
      intro n hn hcl
      rw [cls_iff'] at hcl
      have hki := hcl i
      have h1 : (Md.p i : ℤ) ^ e i ∣ (n : ℤ) := by
        have := dvd_add (dvd_trans (pow_dvd_pow _ (hek i)) hki) (hdvd i)
        simpa using this
      have h2 : ¬ (Md.p i : ℤ) ^ (e i + 1) ∣ (n : ℤ) := by
        intro h
        apply hndvd i hk
        have := dvd_sub h (dvd_trans (pow_dvd_pow _ (hek' i hk)) hki)
        simpa using this
      have hn1 := mem_normSet_iff_mult.mp hn
      have hne : n ≠ 0 := by omega
      have h1' : Md.p i ^ e i ∣ n := by exact_mod_cast h1
      have h2' : ¬ Md.p i ^ (e i + 1) ∣ n := fun h => h2 (by exact_mod_cast h)
      rw [multiplicity_dvd_iff_le hne] at h1' h2'
      have hme : multiplicity (Md.p i) n = e i := by omega
      exact hodd (hme ▸ hn1.2 (Md.p i) (Md.hp i).out hi3)
    have hzero : ∀ X : ℝ, countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X = 0 := by
      intro X
      unfold countN
      have : {n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X
          ∧ ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun n hn => hnone n hn.1 hn.2.2
      rw [this, Set.ncard_empty]
    have hnu : Md.nuClass c = 0 := by
      rw [nuClass_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (locDens_inert_odd (Md.p i) hi3 (Md.k i) (e i) c
        (hek' i hk) hodd (hdvd i) (hndvd i hk))
    rw [hnu]
    refine tendsto_const_nhds.congr fun X => ?_
    rw [hzero X]
    simp

theorem LGc_all (hgood : ∀ (Md : Modulus r) (c : ℤ), badSet Md c = ∅ →
      Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
        / normCount gaussLattice X) atTop (nhds (Md.nuClass c))) :
    ∀ (N : ℕ) (Md : Modulus r) (c : ℤ), (badSet Md c).card = N →
      Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
        / normCount gaussLattice X) atTop (nhds (Md.nuClass c)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Md c hN
    rcases Finset.eq_empty_or_nonempty (badSet Md c) with h0 | ⟨i0, hi0⟩
    · exact hgood Md c h0
    · exact LGc_step Md c i0 hi0 fun Md' c' hlt => ih _ (hN ▸ hlt) Md' c' rfl

/-- Steps 2–5 of the chain of `thm_LG_c`: the paper's reduction of an arbitrary class to the
classes prime to the modulus (first two paragraphs of the proof of `ds:lem:normsAP` and the
comparison of constants at the end). -/
theorem LGc_of_coprime (hL : Classical.LandauTheorem)
    (h : ∀ {r : ℕ} (Md : Modulus r) (c : ℤ), IsCoprime c (Md.m : ℤ) →
      Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
        / normCount gaussLattice X) atTop (nhds (Md.nuClass c))) :
    LGcStatement := fun Md c =>
  LGc_all (fun Md c hb => LGc_good hL @h Md c hb) _ Md c rfl

/-- **Theorem `ds:thm:LG`(c)** (= Lemma `ds:lem:normsAP`) from Prachar's and Landau's theorems. -/
theorem thm_LG_c_of (hP : Classical.PracharTheorem) (hL : Classical.LandauTheorem)
    (Md : Modulus r) (c : ℤ) :
    Tendsto (fun X : ℝ => (countN (fun n => ((n : ℤ) : ZMod Md.m) = (c : ZMod Md.m)) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (Md.nuClass c)) :=
  LGc_of_coprime hL (fun Md c hc => by
    rw [nuClass_coprime Md c hc]; exact normsAP_coprime_of hP Md c hc) Md c

variable {Md : Modulus r}

/-! ## The statements of `LocalGlobal.lean` from the classical theorems -/

/-- **Theorem `ds:thm:LG`(d)** from the classical theorems. -/
theorem thm_LG_d_of (hP : Classical.PracharTheorem) (hL : Classical.LandauTheorem)
    (hH : Classical.HeckeMertensRayClasses) (hHR : HalberstamRichertLemma)
    (ρ : Md.Roots) (B : Finset Md.Om) :
    Tendsto (fun X : ℝ => (countN (fun n => ∃ d ∈ B, d ∈ Rglob Md n) X : ℝ)
      / normCount gaussLattice X) atTop (nhds (mu ρ B)) :=
  thm_LG_d_of_bc (fun Md c => thm_LG_c_of hP hL Md c)
    (nonTypical_negligible Md.m (thm_LG_b_of Md.m hH hHR)) ρ B

/-- **Theorem `ds:thm:P`**, second display, first part, from the classical theorems. -/
theorem thm_P_lower_of (hP : Classical.PracharTheorem) (hL : Classical.LandauTheorem)
    (hH : Classical.HeckeMertensRayClasses) (hHR : HalberstamRichertLemma)
    (hLP : Classical.LatticePointsInClasses) (A : Finset Md.Om) (hA : A.Nonempty) :
    ∀ τ : ℝ, 0 < τ → ∃ R₀ : ℝ,
    ∀ R : ℝ, R₀ ≤ R → (1 - τ) * cSq * (periodicFinset Md A R).card
      / Real.sqrt (Real.log (periodicFinset Md A R).card) ≤ D (periodicFinset Md A R) := by
  obtain ⟨ρ⟩ := Md.exists_roots
  exact thm_P_lower_of_d hL hLP ρ A hA (thm_LG_d_of hP hL hH hHR ρ (A - A))

/-- **Theorem `ds:thm:P`**, second display, second part, from the classical theorems. -/
theorem thm_P_ratio_of (hP : Classical.PracharTheorem) (hL : Classical.LandauTheorem)
    (hH : Classical.HeckeMertensRayClasses) (hHR : HalberstamRichertLemma)
    (ρ : Md.Roots) (A : Finset Md.Om) (hA : A.Nonempty) :
    Tendsto (fun R : ℝ => (D (periodicFinset Md A R) : ℝ)
      / D (discFinset (R * Real.sqrt A.card / Md.m))) atTop
      (nhds (mu ρ (A - A) / ((A.card : ℝ) / (Md.m : ℝ) ^ 2))) :=
  thm_P_ratio_of_d hL ρ A hA (thm_LG_d_of hP hL hH hHR ρ (A - A))

end Modulus

end

end ArithmeticRigidity.PartII.LocalGlobal
