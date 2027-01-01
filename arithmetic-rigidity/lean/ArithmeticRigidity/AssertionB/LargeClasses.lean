/-
The statement of Sections 10, 13 and 15 of Price's manuscript (Hexagon 2612.03581v1) that
Section 16 uses, as a named hypothesis `LargeResidueClasses`.

Section 15: "Assume §11.1. Fix `b ≥ 2`, an integer, and put `C = 10⁷`, `B = 10⁸`. Use any finite
collection of places of `K` over `p > S^A`, with `A` sufficiently large in terms of `b`. ... In the
unrestricted range take `S = L`, `H = L^{0.005}`, `D(P) ≤ n/√L`, with no upper bound on the
primes. Use `F` from Section 10 and `K_* = √n F^{50}`. Mark as eligible the places with
`p ≤ √n F^{−20}`. ... Form intervals `[R, R^{1.1})` starting with `R = S^A` and replacing `R` by
`R^{1.1}`, through the last start not exceeding the eligibility bound. ... Take the normalizations
of Section 13 with the present `B`. In the unrestricted range intersect the resulting set with
that of Proposition 10.1, using spread up to a similarity, with no change to the arithmetic
coordinates. Denote the set so obtained by `P₀`, of size `(1 − o(1))n`. ... Mass is measured in
units of `n`."

"Proposition 15.1 (Large residue characteristics). ... (1) At all listed places each single
coordinate class in `U` has mass at most `S^C/min(p, √n)`. (2) In any one interval, for a list of
at most `b` eligible places with distinct rational primes, each joint class of one chosen
coordinate per place has mass at most `S^C/min(q, √n)`, `q = ∏ p` (15.1). At each eligible place
a joint class of both coordinates has mass at most `1/(pS^{100})`. In the unrestricted range there
exists `U ⊆ P₀` with `|P₀ \ U| < nL^{−0.02}` satisfying property 1. It has a disjoint
decomposition `U₁, …, U_N, U_{N+1}`, with one group per successive interval, possibly empty, and a
final remainder. On `U_{≥j} = ⋃_{i≥j} U_i` property 2 holds for all intervals strictly before
`j`. For `j ≤ N` with interval start `R`, in either orientation
`∑_{K_* ≤ k_g ≤ n/R^{0.5}} k_g(U_j)² ≪_b n³LS^{−30}` (15.2), where `k_g = k_g(P₀)` and `k_g(E)`
counts point matches internal to `E`."

Section 10: "`L = log(2n)`, `W = log L`, and put `F = exp(W^{6100})`." Section 10.9, a
consequence of Proposition 10.1 and of the estimate (9.7) of Proposition 9.2: "On any subset of
the output one can omit segments on lines with more than `L^{0.1}` points of the subset, losing
`O(n²L^{−0.1})` segments. With `K = √n F^{50}`, comparisons for which both multiplicities are
`≤ K` in either one of the two target orders then number `O(n³L^{0.1})`, by (9.7)." Section 16:
"Use the line exclusions and multiplicity estimate of §10.9 on `P₀`."

Proposition 13.1: "There are separate affine changes in `z, z̄` at each place and a single set
`P₀`, omitting `O(nS^{−0.0003})` points, on which the new coordinates are all integral and each
single first residue at each place has mass `≤ S^{−B}`."

THIS FILE (Claude):
* `bigF n = exp((log log 2n)^{6100})`, `kStar n = √n F^{50}`, `eligBound n = √n F^{−20}`,
  `ivStart n A i = L^{A·1.1^i}` (so `R₀ = L^A` and `R_{i+1} = R_i^{1.1}`), `InIv n A i p`: the
  prime `p` is eligible and lies in the `i`-th interval.
* `OnLine x y w`, `RichSeg Q B q`: the point `w` lies on the line through `x, y`; the segment `q`
  lies on a line with more than `B` points of `Q`.
* `LargeResidueClasses`: the named hypothesis, Propositions 10.1 (with the consequence of
  Section 10.9 stated there), 13.1 and 15.1 in the unrestricted range, as Section 16 uses them. The
  normalization is `a, z₀` (`NInt`, `SameRes` of `ResidueClasses.lean`), the groups are given by
  an index `ix : U → {0, …, N}` (group `N` is the final remainder, so `U_{≥j}` is
  `{x ∈ U : j ≤ ix x}`), and the motions of either orientation are those of
  `OrientedMotions.lean`. Weaker than the manuscript in these respects: `|P \ U| ≤ δn` for each
  `δ > 0` and large `n` in place of `O(nW^{−4}) + nL^{−0.02}`; a constant `C_b` in place of each
  `O`, allowed to depend on `A`; (9.7) only for the in-order target; only what Section 16 uses of
  Proposition 13.1 (integrality on `P₀`). As everywhere in this library, the bound on distances
  is `D(P) ≤ C_d n/√L` with any constant `C_d` (the manuscript has `C_d = 1`), and the constants
  depend on it. The line condition of (9.7) is on the first segment of a comparison only, as in
  (9.7). It is not proved in this library.
-/
import ArithmeticRigidity.AssertionB.OrientedMotions
import ArithmeticRigidity.AssertionB.PrimeReciprocals
import ArithmeticRigidity.AssertionB.PatternCount

open Finset NumberField IsDedekindDomain
open scoped WithZero

namespace ArithmeticRigidity.AssertionB

/-- `F = exp(W^{6100})`, `W = log L`, `L = log 2n` (Section 10). -/
noncomputable def bigF (n : ℕ) : ℝ := Real.exp (Real.log (Real.log (2 * n)) ^ 6100)

/-- The threshold `K_* = √n F^{50}` of Section 15 in the unrestricted range. -/
noncomputable def kStar (n : ℕ) : ℝ := Real.sqrt n * bigF n ^ 50

/-- The eligibility bound `√n F^{−20}` of Section 15 in the unrestricted range. -/
noncomputable def eligBound (n : ℕ) : ℝ := Real.sqrt n / bigF n ^ 20

/-- The start `R_i = L^{A·1.1^i}` of the `i`-th interval of Section 15, `L = log 2n`: `R₀ = S^A`
with `S = L`, and `R_{i+1} = R_i^{1.1}`. -/
noncomputable def ivStart (n : ℕ) (A : ℝ) (i : ℕ) : ℝ :=
  Real.log (2 * n) ^ (A * (11 / 10 : ℝ) ^ i)

/-- The prime `p` is eligible, `p ≤ √n F^{−20}`, and lies in the `i`-th interval
`[R_i, R_{i+1})`. -/
def InIv (n : ℕ) (A : ℝ) (i p : ℕ) : Prop :=
  ivStart n A i ≤ p ∧ (p : ℝ) < ivStart n A (i + 1) ∧ (p : ℝ) ≤ eligBound n

noncomputable instance (n : ℕ) (A : ℝ) (i p : ℕ) : Decidable (InIv n A i p) :=
  inferInstanceAs (Decidable (_ ∧ _))

section Lines

variable {K : IntermediateField ℚ ℂ}

/-- The point `w` lies on the line through `x` and `y` of the plane `ℂ`. -/
def OnLine (x y w : K) : Prop := (((w : ℂ) - x) * (starRingEnd ℂ) ((y : ℂ) - x)).im = 0

noncomputable instance (x y w : K) : Decidable (OnLine x y w) :=
  inferInstanceAs (Decidable (_ = _))

/-- The segment `q` lies on a line with more than `B` points of `Q`. -/
def RichSeg (Q : Finset K) (B : ℝ) (q : K × K) : Prop :=
  B < #(Q.filter fun w => OnLine q.1 q.2 w)

noncomputable instance (Q : Finset K) (B : ℝ) (q : K × K) : Decidable (RichSeg Q B q) :=
  inferInstanceAs (Decidable (_ < _))

end Lines

/-- **Propositions 10.1, 13.1 and 15.1 of the manuscript in the unrestricted range**, with the
consequence of Proposition 10.1 and (9.7) stated in Section 10.9, in the form Section 16 uses
them. For `S = L = log 2n`, `D(P) ≤ C_d n/√L`, the integer `b ≥ 2` and `A` large in terms of `b`,
for every finite list `Λ` of places over primes `p > L^A`: normalizations `a, z₀` (nonzero `a`),
sets `U ⊆ P₀ ⊆ P` with `|P \ U| ≤ δn`, all coordinates of the points of `P₀` integral at all
listed places, the groups `ix x ≤ N` of `U` with `N` the number of interval starts
`R_i ≤ √n F^{−20}`, and:
1. property 1 on `U`: single coordinate classes of at most `nL^C/min(p, √n)` points;
2. property 2 on `U_{≥j}` for the intervals `i < j`: joint classes of one coordinate per place,
   for lists of at most `b` eligible places of the interval with distinct primes, of at most
   `nL^C/min(q, √n)` points, `q = ∏ p` (15.1); joint classes of both coordinates at an eligible
   place of the interval of at most `n/(pL^{100})` points;
3. (15.2): for `j < N` and either orientation, over motions with `|u| = 1` and
   `K_* ≤ k_g(P₀) ≤ n/R_j^{0.5}`, `∑ k_g(U_j)² ≤ C_b n³L^{−29}`;
4. Section 10.9 on `P₀`: at most `C_b n²L^{−0.1}` segments lie on lines with more than `L^{0.1}`
   points of `P₀`, and at most `C_b n³L^{0.1}` comparisons of segments of `P₀` whose first segment
   does not have both in-order multiplicities, direct and reversing, at most `K_* = √n F^{50}`. -/
def LargeResidueClasses : Prop :=
  ∀ Cd : ℝ, ∃ Cp : ℝ, ∀ b : ℕ, 2 ≤ b → ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ Cb : ℝ, ∀ δ : ℝ, 0 < δ →
    ∃ n₀ : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (P : Finset K), n₀ ≤ #P →
    ∀ hK : ConjStable K, FewDistances Cd (P.image (algebraMap K ℂ)) →
    ∀ Λ : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ 𝔭 ∈ Λ, Real.log (2 * #P) ^ A < resChar 𝔭.asIdeal) →
      ∃ (a z₀ : HeightOneSpectrum (𝓞 K) → Fin 2 → K) (P₀ U : Finset K) (ix : K → ℕ) (N : ℕ),
        U ⊆ P₀ ∧ P₀ ⊆ P ∧ (#(P \ U) : ℝ) ≤ δ * #P ∧
        (∀ 𝔭 ∈ Λ, ∀ c, a 𝔭 c ≠ 0) ∧ (∀ x ∈ P₀, ∀ 𝔭 ∈ Λ, ∀ c, NInt hK a z₀ 𝔭 c x) ∧
        (∀ i : ℕ, i < N ↔ ivStart #P A i ≤ eligBound #P) ∧ (∀ x ∈ U, ix x ≤ N) ∧
        -- property 1
        (∀ 𝔭 ∈ Λ, ∀ c : Fin 2, ∀ x ∈ U,
          (#(U.filter fun y => SameRes hK a 𝔭 c x y) : ℝ) ≤
            #P * Real.log (2 * #P) ^ Cp / min (resChar 𝔭.asIdeal : ℝ) (Real.sqrt #P)) ∧
        -- property 2 on `U_{≥j}`, (15.1)
        (∀ j ≤ N, ∀ i < j, ∀ J ⊆ Λ, (∀ 𝔭 ∈ J, InIv #P A i (resChar 𝔭.asIdeal)) → #J ≤ b →
          Set.InjOn (fun 𝔭 : HeightOneSpectrum (𝓞 K) => resChar 𝔭.asIdeal) J →
          ∀ (c : HeightOneSpectrum (𝓞 K) → Fin 2), ∀ x ∈ U, j ≤ ix x →
            (#(U.filter fun y => j ≤ ix y ∧ ∀ 𝔭 ∈ J, SameRes hK a 𝔭 (c 𝔭) x y) : ℝ) ≤
              #P * Real.log (2 * #P) ^ Cp /
                min (∏ 𝔭 ∈ J, (resChar 𝔭.asIdeal : ℝ)) (Real.sqrt #P)) ∧
        -- property 2 on `U_{≥j}`, double agreements
        (∀ j ≤ N, ∀ i < j, ∀ 𝔭 ∈ Λ, InIv #P A i (resChar 𝔭.asIdeal) → ∀ x ∈ U, j ≤ ix x →
          (#(U.filter fun y => j ≤ ix y ∧ SameRes hK a 𝔭 0 x y ∧ SameRes hK a 𝔭 1 x y) : ℝ) ≤
            #P / (resChar 𝔭.asIdeal * Real.log (2 * #P) ^ (100 : ℝ))) ∧
        -- (15.2)
        (∀ j < N, ∀ (ε : Fin 2) (M : Finset (K × K)),
          (∀ g ∈ M, ‖(g.1 : ℂ)‖ = 1 ∧ kStar #P ≤ #(omatch hK P₀ ε g) ∧
            (#(omatch hK P₀ ε g) : ℝ) ≤ #P / ivStart #P A j ^ (1 / 2 : ℝ)) →
          ∑ g ∈ M, (#(omatch hK (U.filter fun x => ix x = j) ε g) : ℝ) ^ 2 ≤
            Cb * #P ^ 3 * Real.log (2 * #P) ^ (-29 : ℝ)) ∧
        -- Section 10.9 on `P₀`: segments on rich lines
        (#(P₀.offDiag.filter fun q => RichSeg P₀ (Real.log (2 * #P) ^ (1 / 10 : ℝ)) q) : ℝ) ≤
          Cb * #P ^ 2 * Real.log (2 * #P) ^ (-1 / 10 : ℝ) ∧
        -- Section 10.9 on `P₀`: the comparisons with both in-order multiplicities at most `K_*`
        (#((cmpBetween P₀.offDiag P₀.offDiag).filter fun q =>
            ¬ RichSeg P₀ (Real.log (2 * #P) ^ (1 / 10 : ℝ)) q.1 ∧
            (#(omatch hK P₀ 0 (omotion hK 0 q)) : ℝ) ≤ kStar #P ∧
            (#(omatch hK P₀ 1 (omotion hK 1 q)) : ℝ) ≤ kStar #P) : ℝ) ≤
          Cb * #P ^ 3 * Real.log (2 * #P) ^ (1 / 10 : ℝ)

end ArithmeticRigidity.AssertionB
