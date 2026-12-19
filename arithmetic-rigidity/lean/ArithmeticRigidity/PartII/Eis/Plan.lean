import ArithmeticRigidity.PartII.Eis.HRProof
import ArithmeticRigidity.PartII.Eis.LocalGlobalAnalytic
import ArithmeticRigidity.PartII.Eis.LocalGlobalHecke
import ArithmeticRigidity.PartII.Eis.FibreSumsProofs
import ArithmeticRigidity.PartII.Eis.FibresProofs
import ArithmeticRigidity.PartII.Eis.MainProofAux

/-!
# Part II for `ℤ[ω]`: plan of the formalization

Goal: `mainTheoremEisenstein_classical`, the Main Theorem of Part II for the Eisenstein
integers (`ArithmeticRigidity.MainTheoremEisenstein`, the triangular lattice) in the same shape
as `Final.mainTheoremGauss_classical`. This file holds only the plan; it imports what exists.

## Model of `ℤ[ω]`

`Eis.EisInt := QuadraticAlgebra ℤ (-1) (-1)` (Mathlib, `ω² = -1 - ω`), with elements `⟨x, y⟩ = x + yω`,
`star ⟨x, y⟩ = ⟨x - y, -y⟩` and `norm ⟨x, y⟩ = x² - xy + y²`. Mathlib has no Euclidean structure
on it (`Zsqrtd` covers only `ℤ[√d]`), so `Eis/EisInt.lean` proves `EuclideanDomain EisInt` by
rounding division. The lemma names follow `Zsqrtd` (`norm_mul`, `norm_conj`, `norm_eq_one_iff`,
`intCast_dvd`, …), so that Gaussian files port by substitution. `EisInt.toComplex` identifies
`EisInt` with `triLattice ⊂ ℂ` of `Defs.lean`. Residues: `𝒪/m = (ℤ/m)²`, the class of `a + bω`
is `(a, b)`, exactly as for `ℤ[i]`, with `gmul z w = (z₁w₁ - z₂w₂, z₁w₂ + z₂w₁ - z₂w₂)`.

## Classification of the files of `PartII/`

(i) Ring-independent, used as they are:
* `NormKneser`, `NormKneserAux`, `Equality` (Section 3, written for a local factor `Factor`);
* `BrunnMinkowski`;
* `LocalDensity` (`locDens`, `nuNorm_normClass`), the generic lemmas of `GaussDensity`
  (`card_fibre_unit`, `sum_locDens`-type facts) and of `LocalDensityScale` (`inert_mul_ge`,
  `ram_step_ge`);
* in `ReductionProofs`: the namespace `HRProof` up to `HalberstamRichertInequality` (`Fa`,
  `euler_bound`, `local_bound`);
* in `Reduction`: everything parametrized by a lattice `L` (`N`, `Phi`, `r`, `normSet`,
  `normCount`, `T`, the `D` lemmas) and the existing triangular statements (`boxCoords_tri`,
  `integralNorms_tri`, `mem_normSet_tri`, `D_le_normCount_tri`, `denseSubsetBound_eisenstein`);
* `Classical.DelangeTauberianHalf`.

(ii) Reusable after a small change, done in a new file:
* `Reduction` (`Sn`, `majorArcs`, `ReductionLemma`) and the namespace `RedProof` of
  `ReductionProofs`: the proof of `ds:lem:red` does not use the ring, but the definitions are
  written with the self-dual torus `ℂ/ℤ[i]`. Restated with the dual lattice `𝒪⋆ = (2/√-3)𝒪` and
  proved in `Eis/Reduction.lean` (done: `RedProof.dualTri`, `mem_dualTri_iff`, `majorArcs`,
  `ReductionLemma`, `reductionLemma_proof`).
* `Fibres` (statements of Section 6) → `Eis/Fibres.lean` (done; only `Np`, `gm`, `diag` change).
* `MainProofAux` (smoothing on `ℂ × 𝒪̂`, no lattice) → `Eis/MainProofAux.lean` (done; it had to
  be copied only because it refers to the types of `Fibres`).
* `FibresProofs` (Lemma `ds:lem:fibreprops`, Lemma T, Proposition N from their inputs) →
  `Eis/FibresProofs.lean` (done; only the conjugation of `𝒪_p` changes).

(iii) Gaussian-specific, ported file by file to `Eis/`:
* `Classical` → `Eis/Classical.lean` (done);
* arithmetic of `ℤ[i]` used throughout (`GaussianInt`, sums of two squares) → `Eis/EisInt.lean`,
  `Eis/NormSet.lean` (done);
* `LocalGlobal` → `Eis/LocalGlobal.lean` (done); `LocalGlobalHecke` → `Eis/LocalGlobalHecke.lean`
  (done); `GaussDensity` → `Eis/EisDensity.lean` (done); `LocalDensityScale` →
  `Eis/EisDensityScale.lean` (done); `LocalGlobalAnalytic` → `Eis/LocalGlobalAnalytic.lean` (done);
* `ReductionProofs.HRProof` (the part with primes `≡ 3 mod 4`) → `Eis/HRProof.lean` (done);
* `FibreSums`, `FibreSumsProofs` (Section 5: Theorem E from Lemma R) → `Eis/FibreSums.lean`,
  `Eis/FibreSumsProofs.lean` (done: `thmE_of_lemR_classical`);
* `MainProofCounting` (index of `M𝒪̂`, box counts `ds:eq:boxcount`): to do. This is the first
  file that needs new mathematics and not a substitution: the points of a residue class modulo
  `M` in an axis-parallel rectangle with sides `ℓ₁, ℓ₂` number at most
  `(Rℓ₁/M + 1)(2Rℓ₂/(√3 M) + 1)` (rows at distance `(√3/2)M`), and the measures `λ_j` carry the
  factor `√3/2`;
* `MainProof` (Section 7), `Assembly`, `Final`: to do;
* `LemmaRProof`, `LemmaRTypeI` (Lemma R): to do;
* `PropFProof`, `PropFFourier`, `PropFHaar` (Proposition F): to do.

## The paper's list of changes (`ds:sec:eis`) matched to files

* Norm form `x² - xy + y²`, six units, `3` ramified, `p ≡ 2 (3)` inert, `p ≡ 1 (3)` split, an
  integer is a norm iff inert primes divide it to even powers: `Eis/EisInt.lean`,
  `Eis/NormSet.lean` (`mem_normSet_tri_iff_even`, `eisFactor`). The formula
  `r(n) = 6 ∏ (v_p(n) + 1)` is needed first in Section 5 and is not yet formalized.
* "Sections NK and LG apply as written with `p₀ = 3`, `π₀ = √-3`, `η = -1`":
  Section NK is used as is through `eisFactor_valid`; Section LG is
  `Eis/LocalGlobal.lean` (`Modulus.thm_LG_a`, `Modulus.lem_units`),
  `Eis/LocalGlobalHecke.lean`, `Eis/EisDensity.lean` (`Modulus.prod_eisLocal`: the product of
  the local densities is the Prachar constant of `ℤ[ω]`), `Eis/EisDensityScale.lean`,
  `Eis/LocalGlobalAnalytic.lean` (`thm_LG_b_of`, `Modulus.thm_LG_c_of`, `Modulus.thm_LG_d_of`,
  `Modulus.thm_P_lower_of`, `Modulus.thm_P_ratio_of`).
* Dual lattice `(2/√-3)𝒪`, torus `ℂ/𝒪⋆`, major arcs with `a ∈ 𝒪⋆`, `ds:lem:red` unchanged:
  `Eis/Reduction.lean` (done).
* `ds:lem:HR` with the Euler factor `(1 - 1/3)⁻¹` at `3`: `Eis/HRProof.lean`
  (`halberstamRichertLemma_of`; the factor at `3` is absorbed in `G 3`).
  `b_{ℤ[ω]}/2 > 1/4`: `FibreSums.landau_const_ge` (`1/2 ≤ bTri`) in `Eis/FibreSumsProofs.lean`.
* Section 5, window (`P₁ ≥ 7`, six factorisations, `S_n = (1/6) Σ …`, `r(n) = r(n₁)r(n₂)/6`,
  `r₀ = 6·2^{κ/4}`), majorant with `1/6`, Mertens modulo 3, diagonal terms
  `(2π/√3)(1 + 1/10) ≤ 4`, `Q = 4N₀Q₁`, `K = √N₀ K₁`, Lemma X: `Eis/FibreSums.lean`,
  `Eis/FibreSumsProofs.lean` (done; `lem_window_proof`, `eq_majorant_proof`, `eq_CS_proof`,
  `eq_EV_of_classical`, `lem_X_of_classical`, `core_bound`, `not_major_of`,
  `thmE_of_lemR_classical`). The lower bound `r(n) ≥ 6·2^{ω_s(n)}` is `r_lower_gen`; the exact
  formula `r(n) = 6 ∏ (v_p(n) + 1)` is not needed and not formalized.
* Section 5, Lemma R (constant `2π/√3` in (i), sieve weights, pigeonhole with `|q| ≤ √3 L`,
  Type I along the directions `1`, `ω` with `‖ψ‖ ≤ 2 max`, spacing `2/(√3|q|)`, small
  denominators with `q̄ ∣ δ`, `Nπ ≥ 7`): stated as `Eis.FibreSums.LemmaR`; the proof
  (`Eis/LemmaRProof.lean`) is to do.
* Section 6: fibre measure, `ds:lem:fibreprops`, `ds:lem:T`, `ds:prop:N` unchanged:
  `Eis/Fibres.lean`, `Eis/FibresProofs.lean` (done: `fibrePropsA_proof` … `fibrePropsD_proof`,
  `lemmaT_of`, `propositionN_of`). Proposition F (six units, unit-trivial characters,
  `α = 1 + 3M + Mω`, density `1/2` of split primes): stated as `Eis.Fibres.PropositionF`; the
  proof (`Eis/PropFProof.lean`) is to do.
* Section 7 (normalization `(√3/2) R⁻²`, `|S| ≤ (2π/√3 + o(1)) R²`, constant
  `4 b_{ℤ[ω]} / (2π/√3) = c_{ℤ[ω]}`): planned `Eis/MainProofCounting.lean`, `Eis/MainProof.lean`,
  `Eis/Assembly.lean`, `Eis/Final.lean` (to do; `Eis/MainProofAux.lean` is done). The identity
  of constants is `Eis.Classical.bTri = π/(2√3) · cTri`. Not in the paper's list: the displayed
  bound `ds:eq:boxcount` itself changes (see `MainProofCounting` above).

## Unproved hypotheses

As in the Gaussian development, classical theorems are `def … : Prop` and are passed as
hypotheses: `Eis.Classical.LandauTheorem`, `PracharTheorem`, `HeckeMertensRayClasses`,
`LatticePointsInClasses`, `HalberstamRichertLemma`, `Eis.HRProof.MertensOneModThree`, and the
ring-independent `HRProof.HalberstamRichertInequality`. Results of the paper not yet ported are
`Prop`s as well: `Eis.FibreSums.LemmaR`, `Eis.Fibres.PropositionF`. The hypotheses inside the
Gaussian proofs of these two (`TypeIBound`, `SmallTypeI`, `FibreFourier`, …) get Eisenstein
analogues when `LemmaRProof` and `PropFProof` are ported; they are not stated yet.
-/

namespace ArithmeticRigidity.PartII.Eis.Plan

/-- The model: the norm of `x + yω` is `x² - xy + y²`. -/
example (z : EisInt) : z.norm = z.re ^ 2 - z.re * z.im + z.im ^ 2 := EisInt.norm_def z

end ArithmeticRigidity.PartII.Eis.Plan
