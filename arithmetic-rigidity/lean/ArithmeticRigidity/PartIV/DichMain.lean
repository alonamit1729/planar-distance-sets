/-
# Part IV, Lemma `cm:lem:dich` (dichotomy for type I sums): `LemR.Dichotomy K 𝔞 c` proved

Paper: `hexagon/part3.tex`, Lemmas `cm:lem:lattice`, `cm:lem:onelattice`, `cm:lem:dich`
(section `cm:sec:sieve`); `part4.tex`, proof of Lemma `nc:lem:R`, items 2 and 3.

Files of this package: `DichBasic.lean` (`|1 - e(s)| ≥ 4‖s‖`, the harmonic sum over ideals),
`DichLattice.lean` (`reduced_basis`: reduced basis and dual basis of an ideal lattice),
`DichShift.lean` (`one_lattice`: Lemma `cm:lem:onelattice`), this file.

## Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`; no
hypothesis (L) or (P) is used)

* `le_condIdeal`: `s ∈ (𝔠𝔞)*` implies `𝔣_𝔞(s) ∣ 𝔠`;
* `separation`: `s ∈ (𝔠𝔞)*`, `s' ∈ (𝔠'𝔞)*` within `ε` of the same `φ` at every place are equal if
  `(2 N𝔠 N𝔠' ε)^{2g} < η₀(𝔞)`;
* `sum_multiples`: `∑_{𝔣 ∣ 𝔠, N𝔠 ≤ t} 1/N𝔠 ≤ (1/N𝔣) ∑_{N𝔠 ≤ t} 1/N𝔠`;
* **`dichotomy : 𝔞 ≠ 0 → Dichotomy K 𝔞 c`** (Lemma `cm:lem:dich` in the form of
  `LemRMinor.lean`, for every balancing constant `c` and every `D₀ ≥ 1`);
* `lemmaRBalanced_of_caseII`, `lemmaR_of_blocks_caseII`: the theorems of `LemRMinor.lean`,
  `LemRParams.lean` without the hypothesis `Dichotomy`.

## ISSUES (reading of the paper; no error found, the statements hold as written)

1. **(RB) is not needed.** `cm:lem:lattice`(b) takes a reduced basis of `𝔟 = 𝔠𝔞` from the
   geometry of numbers. Here `𝔟 = β𝔞'` with `𝔞'` one of `h_K` fixed ideals and `β` balanced by a
   unit (`LemR.exists_balanced_generator`); the basis is `β e_i` and its dual basis for the trace
   form is `β⁻¹ e_i^♯`, so `|b_k| ≤ C ℓ`, `|b_k^♯| ≤ C/ℓ` uniformly in `𝔠` with no volume argument
   (the paper's bound of `|b_k^♯|` by the `(2g-1)`-volume, and the map `ι` of item 2 of the proof
   of `nc:lem:R`, are not needed).
2. **`cm:lem:lattice`(c), first statement** (points within `t` of the boundary) is stated for
   `0 ≤ t ≤ ϱ` but applied in the proof of `cm:lem:onelattice` with `t = |b_k| ≤ C ℓ`, which is
   `≤ C ϱ` only (part3.tex, l. 687-689 and l. 746-748). Its proof covers `t ≤ C'ϱ`; the statement
   should say so. Here the boundary count is replaced by `#(𝔟 ∩ 𝔅(Y)) - #(𝔟 ∩ 𝔅((1-η)Y))` with
   `η = C ℓ/ϱ`, bounded by `LemR.coset_count` (two uses) and Bernoulli's inequality; this needs
   `η ≤ 1/2`, so `one_lattice` has the hypothesis `κ N𝔟 ≤ x(Y)` with a constant `κ = κ(K, c)`
   instead of the paper's `N𝔠 N𝔞 ≤ 𝓎` (for `𝓎/κ < N𝔟 ≤ 𝓎` the paper's bound is the trivial one
   up to a constant, so the paper's statement is correct). In `dichotomy`, `κ N𝔠 N𝔞 ≤ 𝓎` holds
   for `𝓎 ≥ Y₁`.
3. **The dyadic decomposition and the count of bad ideals are not needed** (part3.tex,
   l. 771-790). The separation argument applies to any two ideals of norm `≤ Δ`, not only to two
   in one block `𝒞_A`. So either no `𝔠` with `N𝔠 ≤ Δ` has a point of `(𝔠𝔞)*` within `H/ϱ` of `φ`,
   or all these points are one `t`, and then every such `𝔠` is a multiple of `𝔣 = 𝔣_𝔞(t)`. If
   `N𝔣 ≤ H²` this is (II); if not, these `𝔠` contribute at most
   `C 𝓎 ∑_{𝔣 ∣ 𝔠} 1/N𝔠 ≤ C 𝓎 (1 + log Δ)/H²`. The result is (I) with
   `C 𝓎 (log 𝓎)/H = C 𝓎 (log 𝓎)^{-4g}`, better than the stated `(log 𝓎)^{-2g-1}`; only
   `∑_{N𝔠 ≤ t} 1/N𝔠 ≪ 1 + log t` is used (from `τ_K(t) ≪ t`), not `τ_K(t) ≤ t (1+log t)^{2g-1}`.
4. **Separation and the level.** The paper bounds the length of a nonzero element of
   `(𝔠𝔠')⁻¹𝔞*` from below by `c (N𝔠 N𝔠')^{-1/2g}` (norm and AM-GM), which needs
   `H/ϱ = o(Δ^{-1/g})`, true for `Δ = 𝓎^δ`, `δ < 1/2`. Here `N𝔠 N𝔠' (t_𝔠 - t_𝔠') ∈ 𝔞*` and the
   norm of a nonzero element of `𝔞*` is bounded below, which needs `Δ² H/ϱ = o(1)`, that is
   `δ < 1/(4g)`: enough for the level `D₀ 𝓎^{1/(8g)}` of `LemRMinor.lean`, but for the paper's
   `Δ = 𝓎^{1/10}` only if `g ≤ 2`. (The paper's argument is correct for all `g`; it is only
   formalized here in the weaker form.) The constant `c` there depends on `𝔞` (through `N𝔞*`),
   consistent with `Y₁ = Y₁(K, 𝔞)`.
5. Conclusion (II) is proved with the norm at each place, `|φ - t|_w ≤ H/ϱ` for all `w`, with
   the constant exactly `1`: the constants of the reduced basis are moved to the bound of the
   type I sum (`one_lattice` holds for every `M > 0`).
-/
import ArithmeticRigidity.PartIV.DichShift
import ArithmeticRigidity.PartIV.LemRParams

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Dich

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-! ## Dual lattices and the conductor ideal -/

variable {K} in
/-- If `s ∈ (𝔠𝔞)*` then `𝔠 ⊆ 𝔣_𝔞(s)`, that is, `𝔣_𝔞(s)` divides `𝔠`. -/
theorem le_condIdeal {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {𝔠 : Ideal (𝓞 K.K)} (h𝔠 : 𝔠 ≠ ⊥) {s : K.K}
    (hs : s ∈ dualA K ((𝔠 : FI) * 𝔞)) : 𝔠 ≤ condIdeal K 𝔞 s := by
  intro x hx
  show (x : K.K) * s ∈ dualA K 𝔞
  unfold dualA at hs ⊢
  rw [FractionalIdeal.mem_dual h𝔞]
  intro a ha
  have h1 := (FractionalIdeal.mem_dual (coe_mul_ne_zero h𝔞 h𝔠)).1 hs _
    (FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K.K)) hx) ha)
  rw [Algebra.traceForm_apply] at h1 ⊢
  have e : (x : K.K) * s * a = s * (algebraMap (𝓞 K.K) K.K x * a) := by
    show algebraMap (𝓞 K.K) K.K x * s * a = _
    ring
  rw [e]
  exact h1

theorem prodNorm_mul (x y : K.K) : prodNorm K (x * y) = prodNorm K x * prodNorm K y := by
  unfold prodNorm
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => by rw [map_mul, norm_mul]

/-- A nonzero algebraic integer has `∏_σ |σ z| ≥ 1`. -/
theorem one_le_prodNorm_int {z : 𝓞 K.K} (hz : z ≠ 0) : 1 ≤ prodNorm K (z : K.K) := by
  rw [prodNorm_eq, ← Algebra.coe_norm_int]
  have h1 : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h2 := Int.one_le_abs h1
  have h3 : ((1 : ℤ) : ℝ) ≤ ((|Algebra.norm ℤ z| : ℤ) : ℝ) := by exact_mod_cast h2
  have e : (((|((Algebra.norm ℤ z : ℤ) : ℚ)| : ℚ)) : ℝ) = ((|Algebra.norm ℤ z| : ℤ) : ℝ) := by
    push_cast; rfl
  rw [e]
  exact_mod_cast h3

/-- The nonzero elements of a fractional ideal have `∏_σ |σ v|` bounded below. -/
theorem prodNorm_lower (𝔡 : FI) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ v ∈ 𝔡, v ≠ 0 → η₀ ≤ prodNorm K v := by
  obtain ⟨a, ha, hint⟩ := 𝔡.isFractional
  have ha0 : algebraMap (𝓞 K.K) K.K a ≠ 0 := by
    have := nonZeroDivisors.ne_zero ha
    simpa using this
  have hpa : 0 < prodNorm K (algebraMap (𝓞 K.K) K.K a) := prodNorm_pos ha0
  refine ⟨1 / prodNorm K (algebraMap (𝓞 K.K) K.K a), by positivity, fun v hv hv0 => ?_⟩
  obtain ⟨z, hz⟩ := hint v hv
  rw [Algebra.smul_def] at hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact mul_ne_zero ha0 hv0 hz.symm
  have h1 := one_le_prodNorm_int K hz0
  have h2 : prodNorm K (z : K.K) = prodNorm K (algebraMap (𝓞 K.K) K.K a) * prodNorm K v := by
    rw [← prodNorm_mul]
    congr 1
  rw [div_le_iff₀ hpa, mul_comm, ← h2]
  exact h1

theorem prodNorm_le_pow {v : K.K} {B : ℝ} (h : ∀ σ : K.K →+* ℂ, ‖σ v‖ ≤ B) :
    prodNorm K v ≤ B ^ K.degree := by
  rw [← xR_const K B]
  unfold prodNorm xR
  exact Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) fun σ _ => h σ

variable {K} in
/-- **Separation**: two points `s ∈ (𝔠𝔞)*`, `s' ∈ (𝔠'𝔞)*` that are both within `ε` of `φ` at
every place are equal, if `(2 N𝔠 N𝔠' ε)^{2g} < η₀`, `η₀` the constant of `prodNorm_lower` for
`𝔞*`. -/
theorem separation {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) {η₀ : ℝ}
    (hη₀ : ∀ v ∈ dualA K 𝔞, v ≠ 0 → η₀ ≤ prodNorm K v) {𝔠 𝔠' : Ideal (𝓞 K.K)} (h𝔠 : 𝔠 ≠ ⊥)
    (h𝔠' : 𝔠' ≠ ⊥) {s s' : K.K} (hs : s ∈ dualA K ((𝔠 : FI) * 𝔞))
    (hs' : s' ∈ dualA K ((𝔠' : FI) * 𝔞)) {φ : mixedSpace K.K} {ε : ℝ}
    (hφ : ∀ w : InfinitePlace K.K, normAtPlace w (φ - mixedEmbedding K.K s) ≤ ε)
    (hφ' : ∀ w : InfinitePlace K.K, normAtPlace w (φ - mixedEmbedding K.K s') ≤ ε)
    (hsmall : ((Ideal.absNorm 𝔠 : ℝ) * (Ideal.absNorm 𝔠' : ℝ) * (2 * ε)) ^ K.degree < η₀) :
    s = s' := by
  by_contra hne
  have hu0 : s - s' ≠ 0 := sub_ne_zero.2 hne
  set n : 𝓞 K.K := (Ideal.absNorm 𝔠 : 𝓞 K.K) with hn
  set n' : 𝓞 K.K := (Ideal.absNorm 𝔠' : 𝓞 K.K) with hn'
  have hn0 : (Ideal.absNorm 𝔠 : K.K) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 h𝔠)
  have hn'0 : (Ideal.absNorm 𝔠' : K.K) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 h𝔠')
  have h1 : (n : K.K) * s ∈ dualA K 𝔞 := le_condIdeal h𝔞 h𝔠 hs (Ideal.absNorm_mem 𝔠)
  have h2 : (n' : K.K) * s' ∈ dualA K 𝔞 := le_condIdeal h𝔞 h𝔠' hs' (Ideal.absNorm_mem 𝔠')
  have h3 := (dualA K 𝔞 : Submodule (𝓞 K.K) K.K).smul_mem n' h1
  have h4 := (dualA K 𝔞 : Submodule (𝓞 K.K) K.K).smul_mem n h2
  have h5 := (dualA K 𝔞 : Submodule (𝓞 K.K) K.K).sub_mem h3 h4
  set v : K.K := (Ideal.absNorm 𝔠 : K.K) * (Ideal.absNorm 𝔠' : K.K) * (s - s') with hv
  have hv_eq : n' • ((n : K.K) * s) - n • ((n' : K.K) * s') = v := by
    rw [Algebra.smul_def, Algebra.smul_def, hv, hn, hn']
    simp only [map_natCast]
    ring
  rw [hv_eq] at h5
  have hv0 : v ≠ 0 := mul_ne_zero (mul_ne_zero hn0 hn'0) hu0
  have h6 := hη₀ v h5 hv0
  have h7 : ∀ σ : K.K →+* ℂ, ‖σ v‖
      ≤ (Ideal.absNorm 𝔠 : ℝ) * (Ideal.absNorm 𝔠' : ℝ) * (2 * ε) := by
    intro σ
    have h8 : ‖σ (s - s')‖ ≤ 2 * ε := by
      rw [← InfinitePlace.apply, ← normAtPlace_apply]
      have e : mixedEmbedding K.K (s - s')
          = (φ - mixedEmbedding K.K s') + -(φ - mixedEmbedding K.K s) := by
        rw [map_sub]; abel
      rw [e]
      refine (normAtPlace_add_le _ _ _).trans ?_
      rw [normAtPlace_neg]
      linarith [hφ (mk σ), hφ' (mk σ)]
    rw [hv, map_mul, map_mul, map_natCast, map_natCast, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have h9 := prodNorm_le_pow K h7
  linarith

/-! ## Sums over multiples of an ideal -/

/-- `∑_{0 ≠ 𝔠, N𝔠 ≤ t, 𝔣 ∣ 𝔠} 1/N𝔠 ≤ (1/N𝔣) ∑_{0 ≠ 𝔠, N𝔠 ≤ t} 1/N𝔠`. -/
theorem sum_multiples {t : ℝ} (ht : 0 ≤ t) {𝔣 : Ideal (𝓞 K.K)} (h𝔣 : 𝔣 ≠ ⊥) :
    ∑ 𝔠 ∈ ((idealsLe K t).filter (fun 𝔠 => 𝔠 ≠ ⊥)).filter (fun 𝔠 => 𝔣 ∣ 𝔠),
        (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ)
      ≤ 1 / (Ideal.absNorm 𝔣 : ℝ)
        * ∑ 𝔠 ∈ (idealsLe K t).filter (fun 𝔠 => 𝔠 ≠ ⊥), (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ) := by
  set T := (idealsLe K t).filter (fun 𝔠 => 𝔠 ≠ ⊥) with hT
  have h𝔣1 : (1 : ℝ) ≤ Ideal.absNorm 𝔣 := one_le_absNorm h𝔣
  have hsub : T.filter (fun 𝔠 => 𝔣 ∣ 𝔠) ⊆ T.image (fun 𝔠' => 𝔣 * 𝔠') := by
    intro 𝔠 h𝔠
    obtain ⟨h𝔠T, 𝔠', rfl⟩ := Finset.mem_filter.1 h𝔠
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h𝔠T
    have h3 := (mem_idealsLe ht).1 h1
    have h𝔠'0 : 𝔠' ≠ ⊥ := by
      rintro rfl
      exact h2 (by simp)
    refine Finset.mem_image.2 ⟨𝔠', Finset.mem_filter.2 ⟨(mem_idealsLe ht).2 ?_, h𝔠'0⟩, rfl⟩
    rw [map_mul, Nat.cast_mul] at h3
    have h4 : (0 : ℝ) ≤ Ideal.absNorm 𝔠' := Nat.cast_nonneg _
    nlinarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun 𝔠' _ => le_of_eq ?_
  rw [map_mul, Nat.cast_mul, one_div_mul_one_div]

/-! ## The parameters for large `𝓎` -/

/-- For large `x`: `A Δ ≤ x` and `(Δ² · 2H/ϱ)^{2g} < θ`, where `Δ = D₀ x^{1/(4·2g)}`,
`H = (log x)^{2·2g+1}`, `ϱ = x^{1/2g}`. -/
theorem eventually_params (D₀ A θ : ℝ) (hD₀ : 1 ≤ D₀) (hA : 0 ≤ A) (hθ : 0 < θ) :
    ∃ Y₁ : ℝ, 3 ≤ Y₁ ∧ ∀ x : ℝ, Y₁ ≤ x →
      A * (D₀ * x ^ (1 / (4 * (K.degree : ℝ)))) ≤ x ∧
      ((D₀ * x ^ (1 / (4 * (K.degree : ℝ)))) ^ 2
        * (2 * (Real.log x ^ (2 * K.degree + 1) / x ^ (1 / (K.degree : ℝ))))) ^ K.degree < θ := by
  have hd0 : 0 < K.degree := degree_pos K
  have hd : (0 : ℝ) < K.degree := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast hd0
  set θ' := min θ 1 with hθ'
  have hθ'0 : 0 < θ' := lt_min hθ one_pos
  set ε₀ := θ' / (4 * D₀ ^ 2) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop ((2 * K.degree + 1 : ℕ) : ℝ)
    (by positivity : (0 : ℝ) < 1 / (2 * (K.degree : ℝ)))).bound hε₀0
  obtain ⟨Y₂, hY₂⟩ := Filter.eventually_atTop.1 hlo
  refine ⟨max (max 3 Y₂) ((A * D₀) ^ 2), (le_max_left _ _).trans (le_max_left _ _),
    fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hxY₂ : Y₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxA : (A * D₀) ^ 2 ≤ x := (le_max_right _ _).trans hx
  set p := x ^ (1 / (4 * (K.degree : ℝ))) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hx0 _
  have hp2 : x ^ (1 / (2 * (K.degree : ℝ))) = p ^ 2 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    field_simp
    norm_num
  have hp4 : x ^ (1 / (K.degree : ℝ)) = p ^ 4 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    field_simp
  constructor
  · have h1 : p ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, hp]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : A * D₀ ≤ Real.sqrt x := (Real.le_sqrt (by positivity) hx0.le).2 hxA
    have h3 := Real.mul_self_sqrt hx0.le
    have h4 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    calc A * (D₀ * p) = A * D₀ * p := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul h2 h1 hp0.le h4
      _ = x := h3
  · have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 := hY₂ x hxY₂
    rw [Real.rpow_natCast, hp2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity)] at h1
    rw [hp4]
    set Hx := Real.log x ^ (2 * K.degree + 1) with hHx
    have hHx0 : 0 < Hx := by positivity
    have hq : (D₀ * p) ^ 2 * (2 * (Hx / p ^ 4)) ≤ θ' / 2 := by
      have e : (D₀ * p) ^ 2 * (2 * (Hx / p ^ 4)) = 2 * D₀ ^ 2 * Hx / p ^ 2 := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have e2 : θ' / 2 * p ^ 2 = 2 * D₀ ^ 2 * (ε₀ * p ^ 2) := by
        rw [hε₀]; field_simp; ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * D₀ ^ 2)
      linarith
    have hq0 : 0 ≤ (D₀ * p) ^ 2 * (2 * (Hx / p ^ 4)) := by positivity
    have hθ'1 : θ' ≤ 1 := min_le_right _ _
    have hθ'θ : θ' ≤ θ := min_le_left _ _
    refine lt_of_le_of_lt (pow_le_of_le_one hq0 (by linarith) hd0.ne') ?_
    linarith

theorem arith_end {A S H L Ld x C' Ch CL : ℝ} (hA : A = C' * x) (hS : S ≤ Ch * CL * L)
    (hH : L * Ld ≤ H) (hC' : 0 ≤ C') (hx : 0 ≤ x) (hCh : 0 ≤ Ch * CL) (hLd : 0 < Ld)
    (hL : 0 < L) : 2 * A * S / H ≤ 2 * C' * Ch * CL * x / Ld := by
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos hL hLd) hH
  rw [div_le_div_iff₀ hHpos hLd, hA]
  have h1 : C' * x * S ≤ C' * x * (Ch * CL * L) := mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : C' * x * (Ch * CL) * (L * Ld) ≤ C' * x * (Ch * CL) * H :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h1 hLd.le
  nlinarith

/-! ## The dichotomy -/

/-- **Lemma `cm:lem:dich`** (dichotomy for type I sums; item 3 of the proof of `nc:lem:R`). -/
theorem dichotomy {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) : Dichotomy K 𝔞 c := by
  intro D₀ hD₀
  obtain ⟨C, κ, hC, hκ, hone⟩ := one_lattice K c
  obtain ⟨Ch, hCh, hharm⟩ := harmonic_ideals K
  obtain ⟨η₀, hη₀, hlow⟩ := prodNorm_lower K (dualA K 𝔞)
  have hNa := normR_pos h𝔞
  obtain ⟨Y₁, hY₁3, hY₁⟩ := eventually_params K D₀ (κ * normR K 𝔞) η₀ hD₀ (by positivity) hη₀
  have hlogD : 0 ≤ Real.log D₀ := Real.log_nonneg hD₀
  have hd0 : 0 < K.degree := degree_pos K
  have hd1 : (1 : ℝ) ≤ K.degree := by exact_mod_cast hd0
  refine ⟨2 * (C / normR K 𝔞) * Ch * (2 + Real.log D₀), Y₁, fun Y hY hbal hx φ => ?_⟩
  obtain ⟨hp1, hp2⟩ := hY₁ _ hx
  have hx3 : (3 : ℝ) ≤ xR K Y := hY₁3.trans hx
  have hx0 : 0 < xR K Y := by linarith
  have hL1 : 1 ≤ Real.log (xR K Y) := one_le_log_of_three_le hx3
  have hρ : rho K Y = xR K Y ^ (1 / (K.degree : ℝ)) := rfl
  have hHdef : Hpar K (xR K Y) = Real.log (xR K Y) ^ (2 * K.degree + 1) := rfl
  set x := xR K Y with hxdef
  set L := Real.log x with hLdef
  set H := L ^ (2 * K.degree + 1) with hH
  set p := x ^ (1 / (4 * (K.degree : ℝ))) with hp
  set Δ := D₀ * p with hΔ
  set T := (idealsLe K Δ).filter (fun 𝔠 => 𝔠 ≠ ⊥) with hT
  have hH1 : 1 ≤ H := one_le_pow₀ hL1
  have hp1' : 1 ≤ p := Real.one_le_rpow (by linarith) (by positivity)
  have hΔ1 : 1 ≤ Δ := by nlinarith
  set A := C / normR K 𝔞 * x with hA
  have hA0 : 0 ≤ A := by positivity
  have hmemT : ∀ 𝔠 ∈ T, 𝔠 ≠ ⊥ ∧ (Ideal.absNorm 𝔠 : ℝ) ≤ Δ ∧ (1 : ℝ) ≤ Ideal.absNorm 𝔠 := by
    intro 𝔠 h𝔠
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h𝔠
    exact ⟨h2, (mem_idealsLe (by linarith)).1 h1, one_le_absNorm h2⟩
  -- one lattice
  have hper : ∀ 𝔠 ∈ T, ‖typeISum K 𝔞 𝔠 Y φ‖ ≤ A * (1 / (Ideal.absNorm 𝔠 : ℝ)) ∧
      ((∃ s ∈ dualA K ((𝔠 : FI) * 𝔞), ∀ w : InfinitePlace K.K,
          normAtPlace w (φ - mixedEmbedding K.K s) ≤ H / rho K Y) ∨
        ‖typeISum K 𝔞 𝔠 Y φ‖ ≤ A / H * (1 / (Ideal.absNorm 𝔠 : ℝ))) := by
    intro 𝔠 h𝔠
    obtain ⟨h𝔠0, h𝔠Δ, h𝔠1⟩ := hmemT 𝔠 h𝔠
    have hκ' : κ * normR K ((𝔠 : FI) * 𝔞) ≤ x := by
      rw [normR_coe_mul]
      refine le_trans ?_ hp1
      calc κ * ((Ideal.absNorm 𝔠 : ℝ) * normR K 𝔞) = κ * normR K 𝔞 * (Ideal.absNorm 𝔠 : ℝ) := by ring
        _ ≤ κ * normR K 𝔞 * Δ := mul_le_mul_of_nonneg_left h𝔠Δ (by positivity)
    obtain ⟨h1, h2⟩ := hone _ (coe_mul_ne_zero h𝔞 h𝔠0) Y hY hbal hκ' φ
    rw [← typeISum_eq_latSum, normR_coe_mul] at h1 h2
    have e1 : C * x / ((Ideal.absNorm 𝔠 : ℝ) * normR K 𝔞) = A * (1 / (Ideal.absNorm 𝔠 : ℝ)) := by
      rw [hA]; field_simp
    have e2 : C * x / ((Ideal.absNorm 𝔠 : ℝ) * normR K 𝔞 * H)
        = A / H * (1 / (Ideal.absNorm 𝔠 : ℝ)) := by
      rw [hA]; field_simp
    rw [e1] at h1
    refine ⟨h1, ?_⟩
    rcases h2 H (by linarith) with h3 | h3
    · exact Or.inl h3
    · rw [e2] at h3
      exact Or.inr h3
  -- the harmonic sum
  set S := Ch * (1 + Real.log Δ) with hS
  have hSsum : ∑ 𝔠 ∈ T, (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ) ≤ S := hharm Δ hΔ1
  have hlogΔ : Real.log Δ ≤ Real.log D₀ + L := by
    rw [hΔ, Real.log_mul (by linarith) (by linarith), hp, Real.log_rpow hx0]
    have : 1 / (4 * (K.degree : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hS0 : 0 ≤ S := by
    have := Real.log_nonneg hΔ1
    positivity
  have hSL : S ≤ Ch * (2 + Real.log D₀) * L := by
    rw [hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCh.le
    nlinarith
  have hHL : L * L ^ (K.degree + 1) ≤ H := by
    rw [hH, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  -- the sum of the type I sums, given a set of exceptional ideals
  have key : ∀ P : Ideal (𝓞 K.K) → Prop,
      (∀ 𝔠 ∈ T, (∃ s ∈ dualA K ((𝔠 : FI) * 𝔞), ∀ w : InfinitePlace K.K,
          normAtPlace w (φ - mixedEmbedding K.K s) ≤ H / rho K Y) → P 𝔠) →
      ∑ 𝔠 ∈ T.filter P, (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ) ≤ S / H →
      ∑ 𝔠 ∈ T, ‖typeISum K 𝔞 𝔠 Y φ‖
        ≤ 2 * (C / normR K 𝔞) * Ch * (2 + Real.log D₀) * x / L ^ (K.degree + 1) := by
    intro P hP hPsum
    have hterm : ∀ 𝔠 ∈ T, ‖typeISum K 𝔞 𝔠 Y φ‖
        ≤ A / H * (1 / (Ideal.absNorm 𝔠 : ℝ))
          + (if P 𝔠 then A * (1 / (Ideal.absNorm 𝔠 : ℝ)) else 0) := by
      intro 𝔠 h𝔠
      obtain ⟨h1, h2⟩ := hper 𝔠 h𝔠
      have hpos : 0 ≤ A / H * (1 / (Ideal.absNorm 𝔠 : ℝ)) := by positivity
      rcases h2 with h3 | h3
      · rw [ite_cond_eq_true _ _ (eq_true (hP 𝔠 h𝔠 h3))]
        linarith
      · split_ifs
        · have : 0 ≤ A * (1 / (Ideal.absNorm 𝔠 : ℝ)) := by positivity
          linarith
        · linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : A / H * ∑ 𝔠 ∈ T, (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ) ≤ A / H * S :=
      mul_le_mul_of_nonneg_left hSsum (by positivity)
    have h2 : A * ∑ 𝔠 ∈ T.filter P, (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ) ≤ A * (S / H) :=
      mul_le_mul_of_nonneg_left hPsum hA0
    have h3 : A / H * S + A * (S / H) = 2 * A * S / H := by ring
    have h4 := arith_end (C' := C / normR K 𝔞) (Ch := Ch) (CL := 2 + Real.log D₀) hA hSL hHL
      (by positivity) hx0.le (by positivity) (by positivity) (by linarith)
    linarith
  by_cases hB : ∃ 𝔠 ∈ T, ∃ s ∈ dualA K ((𝔠 : FI) * 𝔞), ∀ w : InfinitePlace K.K,
      normAtPlace w (φ - mixedEmbedding K.K s) ≤ H / rho K Y
  · obtain ⟨𝔠₀, h𝔠₀, s₀, hs₀, hs₀w⟩ := hB
    obtain ⟨h𝔠₀0, h𝔠₀Δ, h𝔠₀1⟩ := hmemT 𝔠₀ h𝔠₀
    by_cases hf : (Ideal.absNorm (condIdeal K 𝔞 s₀) : ℝ) ≤ H ^ 2
    · exact Or.inr ⟨s₀, hf, hs₀w⟩
    · left
      have h𝔣0 : condIdeal K 𝔞 s₀ ≠ ⊥ := Lim.condIdeal_ne_bot h𝔞 s₀
      refine key (fun 𝔠 => condIdeal K 𝔞 s₀ ∣ 𝔠) ?_ ?_
      · rintro 𝔠 h𝔠 ⟨s, hs, hsw⟩
        obtain ⟨h𝔠0, h𝔠Δ, h𝔠1⟩ := hmemT 𝔠 h𝔠
        have hsmall : ((Ideal.absNorm 𝔠 : ℝ) * (Ideal.absNorm 𝔠₀ : ℝ) * (2 * (H / rho K Y)))
            ^ K.degree < η₀ := by
          refine lt_of_le_of_lt (pow_le_pow_left₀ (by rw [hρ]; positivity) ?_ _) hp2
          rw [hρ]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [sq]
          exact mul_le_mul h𝔠Δ h𝔠₀Δ (by linarith) (by linarith)
        have hss : s = s₀ := separation h𝔞 hlow h𝔠0 h𝔠₀0 hs hs₀ hsw hs₀w hsmall
        subst hss
        exact Ideal.dvd_iff_le.2 (le_condIdeal h𝔞 h𝔠0 hs)
      · refine (sum_multiples K (by linarith) h𝔣0).trans ?_
        have hf' : H ^ 2 < (Ideal.absNorm (condIdeal K 𝔞 s₀) : ℝ) := not_le.1 hf
        have hHH : H ≤ H ^ 2 := by nlinarith
        have h1 : 1 / (Ideal.absNorm (condIdeal K 𝔞 s₀) : ℝ) ≤ 1 / H :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        calc 1 / (Ideal.absNorm (condIdeal K 𝔞 s₀) : ℝ)
              * ∑ 𝔠 ∈ T, (1 : ℝ) / (Ideal.absNorm 𝔠 : ℝ)
            ≤ 1 / H * S := mul_le_mul h1 hSsum
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = S / H := by ring
  · left
    refine key (fun _ => False) (fun 𝔠 h𝔠 hex => hB ⟨𝔠, h𝔠, hex⟩) ?_
    rw [Finset.filter_false, Finset.sum_empty]
    positivity

/-- **Lemma `nc:lem:R` for balanced radii**, with the dichotomy for type I sums proved. -/
theorem lemmaRBalanced_of_caseII {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (c : ℝ) (hS : SplitSieve K 𝔞)
    (hV : VLower K) (hII : CaseII K 𝔞 c) : LemmaRBalanced K 𝔞 c :=
  lemmaRBalanced_of K h𝔞 c hS hV (dichotomy K h𝔞 c) hII

/-- **Lemma `nc:lem:R`**, from `SplitPair`, (L) `BlockMertens`, (L) `VLower` and (P) `CaseII`;
the dichotomy for type I sums is proved. -/
theorem lemmaR_of_blocks_caseII {𝔞 : FI} (h𝔞 : 𝔞 ≠ 0) (hSP : SplitPair K)
    (hM : BlockMertens K) (hV : VLower K) (hII : CaseII K 𝔞 (balConst K)) : LemmaR K 𝔞 :=
  lemmaR_of_blocks K h𝔞 hSP hM hV (dichotomy K h𝔞 (balConst K)) hII

end
end Dich
end PartIV
end ArithmeticRigidity
