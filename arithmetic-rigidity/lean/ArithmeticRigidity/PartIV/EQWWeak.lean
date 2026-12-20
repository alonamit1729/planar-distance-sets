/-
# Part IV, Lemma `nc:lem:weak` on the characters of `𝕋_F` (field `weak` of `EQO.Chain`)

Paper: `hexagon/part4.tex`, Lemma `nc:lem:weak`, first paragraph of the proof (`nc:eq:mxi` and the
determination of the pairs `(ψ, ω)` with a main term; lines 925 to 965). Target: `EQO.LemWeak K 𝔞`
(`EQOLemmas.lean`). See `EQWSteps.lean` for the final statements.

## Result

`lemWeak_of : TildeExists K → WeakDich K → AllDich K → OmegaDet K → ChiSgn K → SgnNe K →
  LemHasseC K 𝔞 → LemDirichlet K → LemWeak K 𝔞` (axioms `propext`, `Classical.choice`,
`Quot.sound`), with `allDich : LemChar K → LemDirichlet K → AllDich K` and
`omegaDet : WeakApproximation K → OmegaDet K` proved.

Proved here:
* `thetaChar_eq` (**`nc:eq:thetachar`**): if `υ((a)) = ω(a)` on principal ideals and `𝔟 = d 𝔫₀`,
  then `ω(θ(𝔪)) = υ(𝔪) υ(𝔟) ω(d)⁻¹` for `𝔪 ∈ 𝒞` and the Lean `thetaChar` is `0` outside `𝒞`
  (so `υ(𝔟) ω(d)⁻¹` is the paper's `υ(𝔫₀)`);
* `thetaChar_decomp`, `idealSum_theta` (**`nc:eq:mxi`**): with the class characters `ψ`
  (`G →* ℂˣ` for `G = ClassGroup (𝓞 F)`, orthogonality `EQO.sum_monoidHom_eq`),
  `∑_{𝔪 ∈ 𝒜 ∩ 𝒞, N𝔪 ≤ y} ξ(𝔪) ω(θ(𝔪)) = h⁻¹ ∑_ψ (ψυ)(𝔫₀) ∑_{𝔪 ∈ 𝒜, N𝔪 ≤ y} (ξ ψυ)(𝔪)`;
* `exists_classChar`, `exists_twist_eq`, `twist_unique`: the characters of `I_F` with given values
  on the principal ideals are a torsor under the class characters;
* `weak_ii` (Lemma `nc:lem:weak`(ii) on characters): from `TildeExists` alone;
* `weak_i`: exactly one `ψ` gives `ψυ = 1` if `ω = 1`, exactly one gives `ψυ = χ` if `r = 0` and
  `ω = sgn_E`, with coefficient `(ψυ)(𝔫₀) = 1` in both cases (the second by `χ(𝔫₀) = 1`, Lemma
  `nc:lem:hasse`(c)); all other `ψ` are negligible by `WeakDich`; main terms from Lemma
  `nc:lem:dirichlet`(a) and `χ = 1` on `S`;
* `weak_iii`: the same with Lemma `nc:lem:dirichlet`(c);
* `allDich`: Lemma `nc:lem:char`(ii) with `V' = ∅` and the trivial local character;
* `omegaDet`: density of `F` in `F_ℝ` ((WA) with no finite place).

## Hypotheses

(L): `WeakApproximation K` (for `OmegaDet`).

(P), statements of the paper not proved here:
* `TildeExists K`: `ω̃` exists (extension of a character from the principal ideals to `I_F`; from
  (P) `CharacterExtension` for the discrete group `I_F`, or directly: the class group is finite).
* `WeakDich K`: the case distinction of the proof of (i) ("The inner sum is `o(y/√(log y))` unless
  …"): from Lemmas `nc:lem:char`(ii), `nc:lem:hasse`(b), (c), `nc:lem:dirichlet`(b). Missing in
  Lean: `η_Ram` as a `LocalChar` on `V ∪ Ram` (continuous characters `η_v` of `F_v^×` of order
  two, ramified), `sgn_E` as a character of `F_ℝ^×`, and "every ideal class contains ideals prime
  to `V`".
* `ChiSgn K`: for `r = 0`, `χ` is a character of `I_F`, `sgn_E` a continuous character of `F_ℝ^×`
  and `χ((a)) = sgn_E(a)` (Lemma `nc:lem:hasse`(c) gives `χ((a)) = sgnE K a` with `sgnE` defined on
  `F`; missing: multiplicativity of `chiF`, and `sgnE K a = sgnEinf K a`).
* `SgnNe K`: `sgn_E ≠ 1` if `r = 0` (`e ≥ 1`).

## ISSUES

Paper:
1. Lemma `nc:lem:weak` does not use (D): the Tauberian theorem enters through Lemma
   `nc:lem:dirichlet` only (exponent `ϖ = 1/2` for `S_a`, `ϖ = 1` for all ideals; for a twisted
   series, which is holomorphic near `Re s ≥ 1`, (D) is applied to `1 + Re υ`, `1 + Im υ`). In
   `nc:eq:mxi` the argument `ζ₀ y` of the inner sum changes `√(log y)` by a factor `1 + o(1)`
   only; nothing else is needed, and no uniformity in `ω`, `ψ` or the cell (finitely many `ψ`,
   one `ω` at a time).
2. Lines 941 to 944: Lemma `nc:lem:char`(ii) is applied to `υχ`, but `χ` is a character of
   `I^{Ram}` only and the lemma is stated for characters of `I_F`. One has to say that `χ` is
   extended to `I_F` (for example by `χ(𝔭) = 1` at `𝔭 ∈ Ram`, as `chiF` does); the conclusion only
   concerns the restriction to `I^{V ∪ Ram}`, so the choice does not matter.
3. Line 964, "(The two cases are different, since `sgn_E ≠ 1`.)": this is where `e ≥ 1` is used;
   without it (i) would have the density `2` for `r = 0`. The statement `EQO.LemWeak` needs it too
   (`SgnNe`). The reason (`F ⊂ ℝ` is a Euclidean place because `K ⊄ ℝ`) is not in the paper at
   this point.
4. The class of `ψ` in `nc:eq:mxi`: `ψ̄(𝒞) = ψ(𝔫₀)` since `𝒞` is the class of `𝔫₀⁻¹`; the proof here
   uses `(ψυ)(𝔫₀)` directly and never separates `ψ` from `ω̃`. With this the coefficient of the
   second main term is `χ(𝔫₀) = 1` at once (no `ψ₀`).
5. "`υ` trivial on `I^V` … so `ψ = 1`": the argument needs that a class character which is trivial
   on the ideals prime to `V` is trivial; correct (every class contains an ideal prime to `V`),
   not formalized (inside `WeakDich`).

Lean definitions:
6. `EQO.thetaChar K 𝔞 ω ⊥ = ω(0)` (since `⊥ · 𝔫₀ = (0)`), not `0`; harmless: `Sa ⊆ SNorm` and
   `SNorm` excludes `⊥`, and (iii) sums over `𝔪 ≠ ⊥`.
7. `EQO.LemWeak`(i) has the density `1[ω = 1] + 1[r = 0, ω = sgn_E]`; it is correct only because
   `sgn_E ≠ 1` (item 3). Statement (ii) of `LemWeak` has a hypothesis `IsIdealChar ξ` that the
   proof does not use.
-/
import ArithmeticRigidity.PartIV.EQOChain

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQW

open PartIII EQ EQS EQO

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## 1. `o(y/√(log y))` and sums over ideals -/

theorem isNegl_add {f g : ℝ → ℂ} (hf : IsNegl f) (hg : IsNegl g) :
    IsNegl (fun y => f y + g y) := by
  unfold IsNegl at *
  simpa [add_mul] using hf.add hg

theorem isNegl_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : IsNegl f) : IsNegl (fun y => c * f y) := by
  unfold IsNegl at *
  simpa [mul_assoc] using hf.const_mul c

theorem isNegl_zero : IsNegl (fun _ => (0 : ℂ)) := by
  unfold IsNegl
  simp

theorem isNegl_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, IsNegl (f i)) :
    IsNegl (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using isNegl_zero
  | insert i s hi ih =>
    have h1 := isNegl_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (show IsNegl _ from h1).congr' ?_ |> id
    exact Eventually.of_forall fun y => by simp [Finset.sum_insert hi]

theorem idealSet_finite (𝒜 : Set (Ideal (𝓞 K.F))) (y : ℝ) :
    {𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}.Finite := by
  refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K.F) ⌊y⌋₊).subset ?_
  rintro 𝔪 ⟨-, h⟩
  exact Nat.le_floor h

theorem idealSum_congr {𝒜 : Set (Ideal (𝓞 K.F))} {f g : Ideal (𝓞 K.F) → ℂ}
    (h : ∀ 𝔪 ∈ 𝒜, f 𝔪 = g 𝔪) (y : ℝ) : idealSum K 𝒜 f y = idealSum K 𝒜 g y :=
  finsum_mem_congr rfl fun 𝔪 h𝔪 => h 𝔪 h𝔪.1

theorem idealSum_sum {ι : Type*} (𝒜 : Set (Ideal (𝓞 K.F))) (s : Finset ι) (c : ι → ℂ)
    (f : ι → Ideal (𝓞 K.F) → ℂ) (y : ℝ) :
    idealSum K 𝒜 (fun 𝔪 => ∑ i ∈ s, c i * f i 𝔪) y = ∑ i ∈ s, c i * idealSum K 𝒜 (f i) y := by
  unfold idealSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y), Finset.mul_sum]

theorem idealSum_one (𝒜 : Set (Ideal (𝓞 K.F))) (y : ℝ) :
    idealSum K 𝒜 (fun _ => 1) y =
      (({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ 𝒜 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℂ) := by
  unfold idealSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (idealSet_finite K 𝒜 y), Finset.sum_const,
    Set.ncard_eq_toFinset_card _ (idealSet_finite K 𝒜 y)]
  simp

/-! ## 2. Ideal classes and class characters -/

/-- The class of a nonzero integral ideal (and `1` for the zero ideal). -/
def clsI (𝔪 : Ideal (𝓞 K.F)) : ClassGroup (𝓞 K.F) :=
  if h : 𝔪 = ⊥ then 1 else ClassGroup.mk0 ⟨𝔪, mem_nonZeroDivisors_of_ne_zero h⟩

variable {K}

theorem clsI_of_ne {𝔪 : Ideal (𝓞 K.F)} (h : 𝔪 ≠ ⊥) :
    clsI K 𝔪 = ClassGroup.mk0 ⟨𝔪, mem_nonZeroDivisors_of_ne_zero h⟩ := by
  simp [clsI, h]

theorem clsI_mul {𝔪 𝔫 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) (h𝔫 : 𝔫 ≠ ⊥) :
    clsI K (𝔪 * 𝔫) = clsI K 𝔪 * clsI K 𝔫 := by
  rw [clsI_of_ne h𝔪, clsI_of_ne h𝔫, clsI_of_ne (mul_ne_zero h𝔪 h𝔫), ← map_mul]
  rfl

theorem clsI_eq_one_iff {𝔪 : Ideal (𝓞 K.F)} (h : 𝔪 ≠ ⊥) :
    clsI K 𝔪 = 1 ↔ Submodule.IsPrincipal 𝔪 := by
  rw [clsI_of_ne h, ClassGroup.mk0_eq_one_iff]

theorem clsI_span {a : 𝓞 K.F} (ha : a ≠ 0) : clsI K (Ideal.span {a}) = 1 := by
  rw [clsI_eq_one_iff (by simpa using ha)]
  exact ⟨a, rfl⟩

theorem clsI_surjective (c : ClassGroup (𝓞 K.F)) : ∃ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ ∧ clsI K 𝔪 = c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (𝓞 K.F)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 I.2
  exact ⟨I, hI, clsI_of_ne hI⟩

/-- An ideal character that is trivial on the principal ideals is a class character. -/
theorem exists_classChar {ρ : Ideal (𝓞 K.F) → ℂ} (hρ : IsIdealChar K.F ρ)
    (h1 : ∀ a : 𝓞 K.F, a ≠ 0 → ρ (Ideal.span {a}) = 1) :
    ∃ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → ((ψ (clsI K 𝔪) : ℂˣ) : ℂ) = ρ 𝔪 := by
  have key : ∀ 𝔪 𝔫 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → 𝔫 ≠ ⊥ → clsI K 𝔪 = clsI K 𝔫 → ρ 𝔪 = ρ 𝔫 := by
    intro 𝔪 𝔫 h𝔪 h𝔫 h
    rw [clsI_of_ne h𝔪, clsI_of_ne h𝔫, ClassGroup.mk0_eq_mk0_iff] at h
    obtain ⟨x, y, hx, hy, hxy⟩ := h
    have h2 := congrArg ρ hxy
    rw [hρ.1 _ _ (by simpa using hx) h𝔪, hρ.1 _ _ (by simpa using hy) h𝔫, h1 x hx, h1 y hy,
      one_mul, one_mul] at h2
    exact h2
  choose rep hrep0 hrep using clsI_surjective (K := K)
  have hf : ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → ρ (rep (clsI K 𝔪)) = ρ 𝔪 := fun 𝔪 h𝔪 =>
    key _ _ (hrep0 _) h𝔪 (hrep _)
  let f : ClassGroup (𝓞 K.F) →* ℂ :=
    { toFun := fun c => ρ (rep c)
      map_one' := by
        have h := hf (Ideal.span {(1 : 𝓞 K.F)}) (by simp)
        rw [clsI_span one_ne_zero] at h
        rw [h, h1 1 one_ne_zero]
      map_mul' := by
        intro c c'
        have h := hf (rep c * rep c') (mul_ne_zero (hrep0 c) (hrep0 c'))
        rw [clsI_mul (hrep0 c) (hrep0 c'), hrep, hrep] at h
        rw [h, hρ.1 _ _ (hrep0 c) (hrep0 c')] }
  exact ⟨f.toHomUnits, fun 𝔪 h𝔪 => hf 𝔪 h𝔪⟩

theorem norm_emb_ne_zero {a : K.F} (ha : a ≠ 0) :
    mixedEmbedding.norm (mixedEmbedding K.F a) ≠ 0 := by
  rw [mixedEmbedding.norm_eq_norm]
  simpa using ha

theorem infChar_ne_zero {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω) {x : mixedSpace K.F}
    (hx : mixedEmbedding.norm x ≠ 0) : ω x ≠ 0 := by
  intro h
  have := hω.2.2 x hx
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-! ## 3. `ω(θ(𝔪))` in terms of a character `υ` of `I_F` with `υ((ν)) = ω(ν)` (`nc:eq:thetachar`) -/

variable {𝔞}

/-- **`nc:eq:thetachar`**: if `υ((a)) = ω(a)` on principal ideals and `𝔟 = d 𝔫₀` is integral, then
`ω(θ(𝔪)) = υ(𝔪) υ(𝔟) ω(d)⁻¹` for `𝔪 ∈ 𝒞` (`𝔪 𝔟` principal), and `0` otherwise. (In the paper:
`υ = ψ ω̃`, `υ(𝔟) ω(d)⁻¹ = υ(𝔫₀)`.) -/
theorem thetaChar_eq (h𝔞 : 𝔞 ≠ 0) {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω)
    {υ : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ)
    (hυω : ∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F)))
    {d : 𝓞 K.F} (hd : d ≠ 0) {𝔟 : Ideal (𝓞 K.F)}
    (h𝔟 : (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞)
    {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) :
    thetaChar K 𝔞 ω 𝔪 = if Submodule.IsPrincipal (𝔪 * 𝔟) then
      υ 𝔪 * υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹ else 0 := by
  have hn := n0_ne_zero K 𝔞 h𝔞
  have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hd
  have h𝔟0 : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot] at h𝔟
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hd') hn h𝔟.symm
  have hm𝔟 : ((𝔪 * 𝔟 : Ideal (𝓞 K.F)) : FIF K) =
      FractionalIdeal.spanSingleton _ (d : K.F) * ((𝔪 : FIF K) * n0 K 𝔞) := by
    rw [FractionalIdeal.coeIdeal_mul, h𝔟]; ring
  have main : ∀ ν : K.F, (𝔪 : FIF K) * n0 K 𝔞 = FractionalIdeal.spanSingleton _ ν →
      Submodule.IsPrincipal (𝔪 * 𝔟) ∧ ω (mixedEmbedding K.F ν) =
        υ 𝔪 * υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹ := by
    intro ν hν
    have hν0 : ν ≠ 0 := by
      rintro rfl
      rw [map_zero] at hν
      exact mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 h𝔪) hn hν
    have h1 : ((𝔪 * 𝔟 : Ideal (𝓞 K.F)) : FIF K) =
        FractionalIdeal.spanSingleton _ ((d : K.F) * ν) := by
      rw [hm𝔟, hν, ← map_mul]
    have h2 : (d : K.F) * ν ∈ ((𝔪 * 𝔟 : Ideal (𝓞 K.F)) : FIF K) := by
      rw [h1]; exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨c, hc, hcν⟩ := (FractionalIdeal.mem_coeIdeal _).1 h2
    have h3 : 𝔪 * 𝔟 = Ideal.span {c} := by
      apply FractionalIdeal.coeIdeal_injective (K := K.F)
      show ((𝔪 * 𝔟 : Ideal (𝓞 K.F)) : FIF K) = ((Ideal.span {c} : Ideal (𝓞 K.F)) : FIF K)
      rw [h1, FractionalIdeal.coeIdeal_span_singleton, hcν]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hcν
      exact mul_ne_zero hd' hν0 hcν.symm
    refine ⟨⟨c, h3⟩, ?_⟩
    have h4 := hυω c hc0
    rw [← h3, hυ.1 _ _ h𝔪 h𝔟0] at h4
    have h5 : mixedEmbedding K.F ((c : 𝓞 K.F) : K.F) =
        mixedEmbedding K.F (d : K.F) * mixedEmbedding K.F ν := by
      rw [← map_mul]; exact congrArg _ hcν
    rw [h5, hω.2.1 _ _ (norm_emb_ne_zero hd') (norm_emb_ne_zero hν0)] at h4
    have hωd := infChar_ne_zero hω (norm_emb_ne_zero hd')
    rw [h4]; field_simp
  unfold thetaChar
  split_ifs with h h' h'
  · exact (main _ h.choose_spec).2
  · exact absurd (main _ h.choose_spec).1 h'
  · exfalso
    obtain ⟨c, hc⟩ := h'
    apply h
    refine ⟨((d : 𝓞 K.F) : K.F)⁻¹ * (c : K.F), ?_⟩
    have h6 : ((𝔪 * 𝔟 : Ideal (𝓞 K.F)) : FIF K) = FractionalIdeal.spanSingleton _ (c : K.F) := by
      rw [hc]; exact FractionalIdeal.coeIdeal_span_singleton c
    rw [map_mul, ← h6, hm𝔟, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd', map_one, one_mul]
  · rfl

/-- `ψ υ` for a class character `ψ`. -/
def twistC (ψ : ClassGroup (𝓞 K.F) →* ℂˣ) (υ : Ideal (𝓞 K.F) → ℂ) (𝔪 : Ideal (𝓞 K.F)) : ℂ :=
  ((ψ (clsI K 𝔪) : ℂˣ) : ℂ) * υ 𝔪

theorem norm_classChar (ψ : ClassGroup (𝓞 K.F) →* ℂˣ) (c : ClassGroup (𝓞 K.F)) :
    ‖((ψ c : ℂˣ) : ℂ)‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ClassGroup (𝓞 K.F))) ?_
    Fintype.card_ne_zero
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]

theorem twistC_idealChar (ψ : ClassGroup (𝓞 K.F) →* ℂˣ) {υ : Ideal (𝓞 K.F) → ℂ}
    (hυ : IsIdealChar K.F υ) : IsIdealChar K.F (twistC ψ υ) := by
  refine ⟨fun 𝔪 𝔫 h𝔪 h𝔫 => ?_, fun 𝔪 h𝔪 => ?_⟩
  · unfold twistC
    rw [clsI_mul h𝔪 h𝔫, map_mul, Units.val_mul, hυ.1 _ _ h𝔪 h𝔫]; ring
  · unfold twistC
    rw [norm_mul, norm_classChar, hυ.2 _ h𝔪, one_mul]

theorem twistC_span (ψ : ClassGroup (𝓞 K.F) →* ℂˣ) (υ : Ideal (𝓞 K.F) → ℂ) {a : 𝓞 K.F}
    (ha : a ≠ 0) : twistC ψ υ (Ideal.span {a}) = υ (Ideal.span {a}) := by
  unfold twistC
  rw [clsI_span ha, map_one, Units.val_one, one_mul]

/-- **`nc:eq:thetachar` with the class characters**: for `𝔪 ≠ 0`,
`ω(θ(𝔪)) 1[𝔪 ∈ 𝒞] = h⁻¹ ∑_ψ (ψυ)(𝔫₀) (ψυ)(𝔪)`. -/
theorem thetaChar_decomp (h𝔞 : 𝔞 ≠ 0) {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω)
    {υ : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ)
    (hυω : ∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F)))
    {d : 𝓞 K.F} (hd : d ≠ 0) {𝔟 : Ideal (𝓞 K.F)}
    (h𝔟 : (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞)
    [Fintype (ClassGroup (𝓞 K.F) →* ℂˣ)] {𝔪 : Ideal (𝓞 K.F)} (h𝔪 : 𝔪 ≠ ⊥) :
    thetaChar K 𝔞 ω 𝔪 = ∑ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
      ((classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹)) *
        twistC ψ υ 𝔪 := by
  have hn := n0_ne_zero K 𝔞 h𝔞
  have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hd
  have h𝔟0 : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot] at h𝔟
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hd') hn h𝔟.symm
  have hh : (classNumber K.F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (classNumber_ne_zero K.F)
  have e : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
      ((classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹)) *
        twistC ψ υ 𝔪 = ((classNumber K.F : ℂ)⁻¹ * (υ 𝔪 * υ 𝔟 *
          (ω (mixedEmbedding K.F (d : K.F)))⁻¹)) * ((ψ (clsI K (𝔪 * 𝔟)) : ℂˣ) : ℂ) := by
    intro ψ
    unfold twistC
    rw [clsI_mul h𝔪 h𝔟0, map_mul, Units.val_mul]; ring
  rw [Finset.sum_congr rfl fun ψ _ => e ψ, ← Finset.mul_sum, sum_monoidHom_eq,
    thetaChar_eq h𝔞 hω hυ hυω hd h𝔟 h𝔪, clsI_eq_one_iff (mul_ne_zero h𝔪 h𝔟0)]
  split_ifs with h
  · have : (Nat.card (ClassGroup (𝓞 K.F)) : ℂ) = (classNumber K.F : ℂ) := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [this]; field_simp
  · rw [mul_zero]

/-- **`nc:eq:mxi`**: the sum over `𝒜 ∩ 𝒞` twisted by `ω(θ(𝔪))` as a combination of sums over `𝒜`
twisted by the characters `ψυ`. -/
theorem idealSum_theta (h𝔞 : 𝔞 ≠ 0) {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω)
    {υ : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ)
    (hυω : ∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F)))
    {d : 𝓞 K.F} (hd : d ≠ 0) {𝔟 : Ideal (𝓞 K.F)}
    (h𝔟 : (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞)
    [Fintype (ClassGroup (𝓞 K.F) →* ℂˣ)] {𝒜 : Set (Ideal (𝓞 K.F))} (h𝒜 : ∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥)
    (ξ : Ideal (𝓞 K.F) → ℂ) (y : ℝ) :
    idealSum K 𝒜 (fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪) y =
      ∑ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
        ((classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹)) *
          idealSum K 𝒜 (fun 𝔪 => ξ 𝔪 * twistC ψ υ 𝔪) y := by
  rw [← idealSum_sum]
  refine idealSum_congr K (fun 𝔪 h => ?_) y
  rw [thetaChar_decomp h𝔞 hω hυ hυω hd h𝔟 (h𝒜 𝔪 h), Finset.mul_sum]
  exact Finset.sum_congr rfl fun ψ _ => by ring

theorem idealSum_theta1 (h𝔞 : 𝔞 ≠ 0) {ω : mixedSpace K.F → ℂ} (hω : IsInfChar K.F ω)
    {υ : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ)
    (hυω : ∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F)))
    {d : 𝓞 K.F} (hd : d ≠ 0) {𝔟 : Ideal (𝓞 K.F)}
    (h𝔟 : (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞)
    [Fintype (ClassGroup (𝓞 K.F) →* ℂˣ)] {𝒜 : Set (Ideal (𝓞 K.F))} (h𝒜 : ∀ 𝔪 ∈ 𝒜, 𝔪 ≠ ⊥)
    (y : ℝ) :
    idealSum K 𝒜 (thetaChar K 𝔞 ω) y =
      ∑ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
        ((classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹)) *
          idealSum K 𝒜 (twistC ψ υ) y := by
  have h := idealSum_theta h𝔞 hω hυ hυω hd h𝔟 h𝒜 (fun _ => 1) y
  simp only [one_mul] at h
  exact h

variable (K 𝔞)

/-- `𝔫₀ = 𝔟/(d)` with `𝔟` integral, `d ∈ 𝒪_F ∖ {0}`. -/
theorem exists_d𝔟 : ∃ d : 𝓞 K.F, d ≠ 0 ∧ ∃ 𝔟 : Ideal (𝓞 K.F),
    (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞 := by
  obtain ⟨a, aI, ha, h⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (n0 K 𝔞)
  have ha' : (algebraMap (𝓞 K.F) K.F a) ≠ 0 := by simpa using ha
  refine ⟨a, ha, aI, ?_⟩
  rw [h, ← mul_assoc, ← map_mul]
  show (aI : FIF K) = FractionalIdeal.spanSingleton _ (algebraMap (𝓞 K.F) K.F a *
    (algebraMap (𝓞 K.F) K.F a)⁻¹) * (aI : FIF K)
  rw [mul_inv_cancel₀ ha', map_one, one_mul]

variable {K 𝔞}

theorem b_ne_bot (h𝔞 : 𝔞 ≠ 0) {d : 𝓞 K.F} (hd : d ≠ 0) {𝔟 : Ideal (𝓞 K.F)}
    (h𝔟 : (𝔟 : FIF K) = FractionalIdeal.spanSingleton _ (d : K.F) * n0 K 𝔞) : 𝔟 ≠ ⊥ := by
  have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hd
  rintro rfl
  rw [FractionalIdeal.coeIdeal_bot] at h𝔟
  exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hd') (n0_ne_zero K 𝔞 h𝔞) h𝔟.symm

theorem idealChar_ne_zero {υ : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ) {𝔪 : Ideal (𝓞 K.F)}
    (h𝔪 : 𝔪 ≠ ⊥) : υ 𝔪 ≠ 0 := by
  intro h
  have := hυ.2 𝔪 h𝔪
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- Two characters of `I_F` that agree on the principal ideals differ by a class character. -/
theorem exists_twist_eq {υ υ' : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ)
    (hυ' : IsIdealChar K.F υ') (h : ∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = υ' (Ideal.span {a})) :
    ∃ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = υ' 𝔪 := by
  have hρ : IsIdealChar K.F fun 𝔪 => υ' 𝔪 * (υ 𝔪)⁻¹ := by
    refine ⟨fun 𝔪 𝔫 h𝔪 h𝔫 => ?_, fun 𝔪 h𝔪 => ?_⟩
    · show υ' (𝔪 * 𝔫) * (υ (𝔪 * 𝔫))⁻¹ = υ' 𝔪 * (υ 𝔪)⁻¹ * (υ' 𝔫 * (υ 𝔫)⁻¹)
      rw [hυ.1 _ _ h𝔪 h𝔫, hυ'.1 _ _ h𝔪 h𝔫, mul_inv]; ring
    · show ‖υ' 𝔪 * (υ 𝔪)⁻¹‖ = 1
      rw [norm_mul, norm_inv, hυ.2 _ h𝔪, hυ'.2 _ h𝔪]; norm_num
  obtain ⟨ψ, hψ⟩ := exists_classChar hρ (fun a ha => by
    have h0 : (Ideal.span {a} : Ideal (𝓞 K.F)) ≠ ⊥ := by simpa using ha
    show υ' (Ideal.span {a}) * (υ (Ideal.span {a}))⁻¹ = 1
    rw [← h a ha, mul_inv_cancel₀ (idealChar_ne_zero hυ h0)])
  refine ⟨ψ, fun 𝔪 h𝔪 => ?_⟩
  unfold twistC
  rw [hψ 𝔪 h𝔪, mul_assoc, inv_mul_cancel₀ (idealChar_ne_zero hυ h𝔪), mul_one]

theorem twist_unique {υ : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ)
    {ψ ψ' : ClassGroup (𝓞 K.F) →* ℂˣ}
    (h : ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = twistC ψ' υ 𝔪) : ψ = ψ' := by
  ext c
  obtain ⟨𝔪, h𝔪, rfl⟩ := clsI_surjective c
  exact mul_right_cancel₀ (idealChar_ne_zero hυ h𝔪) (h 𝔪 h𝔪)

/-- The indicator `1[p]` as a complex number. -/
def ind (p : Prop) : ℂ := @ite ℂ p (Classical.propDecidable p) 1 0

theorem ind_pos {p : Prop} (hp : p) : ind p = 1 := by unfold ind; simp [hp]

theorem ind_neg {p : Prop} (hp : ¬ p) : ind p = 0 := by unfold ind; simp [hp]

theorem ind_eq (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases hp : p <;> simp [ind, hp]

theorem sum_ite_twist {υ υ' : Ideal (𝓞 K.F) → ℂ} (hυ : IsIdealChar K.F υ)
    [Fintype (ClassGroup (𝓞 K.F) →* ℂˣ)] (P Q : Prop)
    (h1 : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, Q →
      (∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = υ' 𝔪) → P)
    (h2 : P → Q ∧ ∃ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
      ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = υ' 𝔪) :
    ∑ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
      ind (Q ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = υ' 𝔪) = ind P := by
  by_cases hP : P
  · obtain ⟨hQ, ψ₁, hψ₁⟩ := h2 hP
    have e : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
        (Q ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = υ' 𝔪) ↔ ψ = ψ₁ := by
      intro ψ
      constructor
      · rintro ⟨-, h⟩
        exact twist_unique hυ fun 𝔪 h𝔪 => (h 𝔪 h𝔪).trans (hψ₁ 𝔪 h𝔪).symm
      · rintro rfl
        exact ⟨hQ, hψ₁⟩
    rw [ind_pos hP, Finset.sum_eq_single ψ₁ (fun ψ _ hne => ind_neg fun h => hne ((e ψ).1 h))
      (fun h => absurd (Finset.mem_univ _) h), ind_pos ((e ψ₁).2 rfl)]
  · have hn : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
        ¬ (Q ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = υ' 𝔪) :=
      fun ψ ⟨hQ, h⟩ => hP (h1 ψ hQ h)
    rw [ind_neg hP]
    exact Finset.sum_eq_zero fun ψ _ => ind_neg (hn ψ)

theorem isNegl_congr {f g : ℝ → ℂ} (h : ∀ y, f y = g y) (hf : IsNegl f) : IsNegl g := by
  rwa [show g = f from funext fun y => (h y).symm]

/-- `y/√(log y)`. -/
def mainT (y : ℝ) : ℂ := ((y / Real.sqrt (Real.log y) : ℝ) : ℂ)

theorem isNegl_count {N : ℝ → ℝ} {D : ℝ}
    (h : Tendsto (fun y => N y * (Real.sqrt (Real.log y) / y)) atTop (nhds D)) :
    IsNegl (fun y => (N y : ℂ) - (D : ℂ) * mainT y) := by
  unfold IsNegl
  have h1 : Tendsto (fun y : ℝ => ((N y * (Real.sqrt (Real.log y) / y) - D : ℝ) : ℂ)) atTop
      (nhds 0) := by
    have := (Complex.continuous_ofReal.tendsto _).comp (h.sub_const D)
    simp only [sub_self, Complex.ofReal_zero] at this
    exact this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  have hl : 0 < Real.sqrt (Real.log y) := Real.sqrt_pos.2 (Real.log_pos hy)
  have hy0 : y ≠ 0 := by positivity
  unfold mainT
  push_cast
  field_simp

/-! ## 4. The hypotheses of the reduction -/

variable (K 𝔞)

/-- **(P) `ω̃`**: a character `ω` of `𝕋_F` extends from the principal ideals to a character of
`I_F` (`υ((a)) = ω(a)`). Paper: "extend it to `I_F` by (P)" (as in Lemma `nc:lem:char`(i)); the
class group is finite and the circle is divisible. -/
def TildeExists : Prop :=
  ∀ ω : mixedSpace K.F → ℂ, IsTorusChar K ω → ∃ υ : Ideal (𝓞 K.F) → ℂ, IsIdealChar K.F υ ∧
    ∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F))

/-- **(P) A continuous character of `F_ℝ^×` is determined by its values on `𝒪_F ∖ {0}`** (`F^×` is
dense in `F_ℝ^×`: (WA) with no finite place). -/
def OmegaDet : Prop :=
  ∀ ω ω' : mixedSpace K.F → ℂ, IsInfChar K.F ω → IsInfChar K.F ω' →
    (∀ a : 𝓞 K.F, a ≠ 0 → ω (mixedEmbedding K.F (a : K.F)) = ω' (mixedEmbedding K.F (a : K.F))) →
    ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = ω' x

/-- **(P) The case distinction in the proof of Lemma `nc:lem:weak`(i)**: for `υ = ψ ω̃`
(`υ((ν)) = ω(ν)`), either `υ = 1`, or `r = 0` and `υ = χ`, or
`∑_{𝔪 ∈ S_a, N𝔪 ≤ y} υ(𝔪) = o(y/√(log y))`. (From Lemmas `nc:lem:char`(ii) (applied to `υ` with the
trivial local character on `V` and to `υχ` with `η_Ram` on `V ∪ Ram`), `nc:lem:hasse`(b), (c),
`nc:lem:dirichlet`(b) with `Σ₁ = V`, `Σ₂ = V ∪ Ram`, and "every ideal class contains ideals prime
to `V`".) -/
def WeakDich : Prop :=
  ∀ (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (υ : Ideal (𝓞 K.F) → ℂ) (ω : mixedSpace K.F → ℂ),
    IsTorusChar K ω → IsIdealChar K.F υ →
    (∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F))) →
    (∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → υ 𝔪 = 1) ∨
    (Ram K = ∅ ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → υ 𝔪 = chiF K 𝔪) ∨
    IsNegl (idealSum K (Sa K V a) υ)

/-- **(P) The same for all ideals (Lemma `nc:lem:weak`(iii))**: `υ = ψ ω̃` is trivial or
`∑_{N𝔪 ≤ y} υ(𝔪) = o(y)`. Proved from Lemmas `nc:lem:char`(ii) (`V' = ∅`) and
`nc:lem:dirichlet`(c): `allDich`. -/
def AllDich : Prop :=
  ∀ (υ : Ideal (𝓞 K.F) → ℂ) (ω : mixedSpace K.F → ℂ),
    IsTorusChar K ω → IsIdealChar K.F υ →
    (∀ a : 𝓞 K.F, a ≠ 0 → υ (Ideal.span {a}) = ω (mixedEmbedding K.F (a : K.F))) →
    (∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → υ 𝔪 = 1) ∨
    Tendsto (fun y : ℝ => idealSum K {𝔪 | 𝔪 ≠ ⊥} υ y / (y : ℂ)) atTop (nhds 0)

/-- **(P) `χ` and `sgn_E` for `r = 0`** (Lemma `nc:lem:hasse`(c), first statement, in the form used
in Lemma `nc:lem:weak`): `χ` is a character of `I_F`, `sgn_E` is a continuous character of
`F_ℝ^×`, and `χ((a)) = sgn_E(a)`. -/
def ChiSgn : Prop :=
  Ram K = ∅ → IsIdealChar K.F (chiF K) ∧ IsInfChar K.F (sgnEinf K) ∧
    ∀ a : 𝓞 K.F, a ≠ 0 → chiF K (Ideal.span {a}) = sgnEinf K (mixedEmbedding K.F (a : K.F))

/-- **(P) `sgn_E ≠ 1`** (`e ≥ 1`: the place `F ⊂ ℝ` is Euclidean; the paper: "The two cases are
different, since `sgn_E ≠ 1`"). Needed for `r = 0` only. -/
def SgnNe : Prop :=
  Ram K = ∅ → ∃ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 ∧ sgnEinf K x ≠ 1

variable {K 𝔞}

theorem isInfChar_one : IsInfChar K.F (fun _ => (1 : ℂ)) :=
  ⟨continuousOn_const, fun _ _ _ _ => (one_mul 1).symm, fun _ _ => norm_one⟩

/-! ## 5. Lemma `nc:lem:weak` on characters -/

/-- **Lemma `nc:lem:weak`(ii)** on characters. -/
theorem weak_ii (h𝔞 : 𝔞 ≠ 0) (hT : TildeExists K) (V : Finset (PrimeF K)) (a : PrimeF K → ℕ)
    (ξ : Ideal (𝓞 K.F) → ℂ)
    (hξ : ∀ υ : Ideal (𝓞 K.F) → ℂ, IsUnramGrossen K υ →
      IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * υ 𝔪))
    (ω : mixedSpace K.F → ℂ) (hω : IsTorusChar K ω) :
    IsNegl (idealSum K (Sa K V a) fun 𝔪 => ξ 𝔪 * thetaChar K 𝔞 ω 𝔪) := by
  obtain ⟨υ, hυ, hυω⟩ := hT ω hω
  obtain ⟨d, hd, 𝔟, h𝔟⟩ := exists_d𝔟 K 𝔞
  let _ : Fintype (ClassGroup (𝓞 K.F) →* ℂˣ) := Fintype.ofFinite _
  have hSa : ∀ 𝔪 ∈ Sa K V a, 𝔪 ≠ ⊥ := fun 𝔪 h => h.1.1
  refine isNegl_congr (fun y => (idealSum_theta h𝔞 hω.1.1 hυ hυω hd h𝔟 hSa ξ y).symm) ?_
  refine isNegl_sum _ _ fun ψ _ => isNegl_const_mul _ (hξ _ ⟨twistC_idealChar ψ hυ, ω, hω, ?_⟩)
  intro a ha
  rw [twistC_span ψ υ ha, hυω a ha]

/-- **Lemma `nc:lem:weak`(i)** on characters. -/
theorem weak_i (h𝔞 : 𝔞 ≠ 0) (hT : TildeExists K) (hWD : WeakDich K) (hOD : OmegaDet K)
    (hCS : ChiSgn K) (hSN : SgnNe K) (hC : LemHasseC K 𝔞) (hD : LemDirichlet K)
    (V : Finset (PrimeF K)) (a : PrimeF K → ℕ) (ω : mixedSpace K.F → ℂ) (hω : IsTorusChar K ω) :
    IsNegl (fun y => idealSum K (Sa K V a) (thetaChar K 𝔞 ω) y -
      ((dProd K V a * bK K / (classNumber K.F : ℝ) *
        ((if ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 then 1 else 0) +
          (if Ram K = ∅ ∧ ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 →
            ω x = sgnEinf K x then 1 else 0)) * (y / Real.sqrt (Real.log y)) : ℝ) : ℂ)) := by
  obtain ⟨υ, hυ, hυω⟩ := hT ω hω
  obtain ⟨d, hd, 𝔟, h𝔟⟩ := exists_d𝔟 K 𝔞
  have h𝔟0 := b_ne_bot h𝔞 hd h𝔟
  have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hd
  let _ : Fintype (ClassGroup (𝓞 K.F) →* ℂˣ) := Fintype.ofFinite _
  have hωI : IsInfChar K.F ω := hω.1.1
  have hSa : ∀ 𝔪 ∈ Sa K V a, 𝔪 ≠ ⊥ := fun 𝔪 h => h.1.1
  have hh : (classNumber K.F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (classNumber_ne_zero K.F)
  set D : ℝ := dProd K V a * bK K with hDdef
  -- the two exceptional families
  have hA1 : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
      (∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = 1) →
      ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 := by
    intro ψ h
    refine hOD ω (fun _ => 1) hωI isInfChar_one fun a ha => ?_
    have h0 : (Ideal.span {a} : Ideal (𝓞 K.F)) ≠ ⊥ := by simpa using ha
    rw [← hυω a ha, ← twistC_span ψ υ ha, h _ h0]
  have hB1 : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, Ram K = ∅ →
      (∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = chiF K 𝔪) →
      ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = sgnEinf K x := by
    intro ψ h0 h
    refine hOD ω (sgnEinf K) hωI (hCS h0).2.1 fun a ha => ?_
    have h1 : (Ideal.span {a} : Ideal (𝓞 K.F)) ≠ ⊥ := by simpa using ha
    rw [← hυω a ha, ← twistC_span ψ υ ha, h _ h1, (hCS h0).2.2 a ha]
  have hexcl : ¬ ((∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1) ∧ Ram K = ∅ ∧
      ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = sgnEinf K x) := by
    rintro ⟨h1, h0, h2⟩
    obtain ⟨x, hx, hne⟩ := hSN h0
    exact hne ((h2 x hx).symm.trans (h1 x hx))
  have hcount := isNegl_count (hD.1 V a)
  rw [← hDdef] at hcount
  set c : (ClassGroup (𝓞 K.F) →* ℂˣ) → ℂ := fun ψ =>
    (classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹) with hc
  set eA : (ClassGroup (𝓞 K.F) →* ℂˣ) → ℂ := fun ψ =>
    ind (True ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = (fun _ => (1 : ℂ)) 𝔪) with heA
  set eB : (ClassGroup (𝓞 K.F) →* ℂˣ) → ℂ := fun ψ =>
    ind (Ram K = ∅ ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = chiF K 𝔪) with heB
  have hone : ∀ y : ℝ, idealSum K (Sa K V a) (fun _ => 1) y =
      (((({𝔪 : Ideal (𝓞 K.F) | 𝔪 ∈ Sa K V a ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ y}).ncard : ℝ)) : ℂ) := by
    intro y; rw [idealSum_one]; norm_cast
  have per : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, IsNegl (fun y =>
      c ψ * idealSum K (Sa K V a) (twistC ψ υ) y -
        (eA ψ + eB ψ) * ((classNumber K.F : ℂ)⁻¹ * ((D : ℂ) * mainT y))) := by
    intro ψ
    by_cases hA : ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = 1
    · have hB : ¬ (Ram K = ∅ ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = chiF K 𝔪) :=
        fun h => hexcl ⟨hA1 ψ hA, h.1, hB1 ψ h.1 h.2⟩
      have hcψ : c ψ = (classNumber K.F : ℂ)⁻¹ := by
        rw [hc]
        show (classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹) = _
        rw [hA 𝔟 h𝔟0, hA1 ψ hA _ (norm_emb_ne_zero hd')]; simp
      have he : eA ψ + eB ψ = 1 := by
        rw [heA, heB]
        show ind _ + ind _ = 1
        rw [ind_pos (show True ∧ _ from ⟨trivial, hA⟩), ind_neg hB, add_zero]
      refine isNegl_congr (fun y => ?_) (isNegl_const_mul (classNumber K.F : ℂ)⁻¹ hcount)
      rw [hcψ, he, idealSum_congr K (fun 𝔪 h𝔪 => hA 𝔪 (hSa 𝔪 h𝔪)) y, hone y]
      ring
    · by_cases hB : Ram K = ∅ ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = chiF K 𝔪
      · obtain ⟨h0, hB'⟩ := hB
        have hχ𝔟 : chiF K 𝔟 ≠ 0 := by
          rw [← hB' 𝔟 h𝔟0]; exact idealChar_ne_zero (twistC_idealChar ψ hυ) h𝔟0
        have hωd : ω (mixedEmbedding K.F (d : K.F)) = chiF K 𝔟 := by
          have h1 : (Ideal.span {d} : Ideal (𝓞 K.F)) ≠ ⊥ := by simpa using hd
          rw [← hυω d hd, ← twistC_span ψ υ hd, hB' _ h1]
          exact ((hC h0).2.2.2.2 h𝔞 d 𝔟 hd h𝔟).symm
        have hcψ : c ψ = (classNumber K.F : ℂ)⁻¹ := by
          rw [hc]
          show (classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹) = _
          rw [hB' 𝔟 h𝔟0, hωd, mul_inv_cancel₀ hχ𝔟, mul_one]
        have he : eA ψ + eB ψ = 1 := by
          rw [heA, heB]
          show ind _ + ind _ = 1
          rw [ind_neg (fun h : True ∧ _ => hA h.2), ind_pos (show _ ∧ _ from ⟨h0, hB'⟩), zero_add]
        refine isNegl_congr (fun y => ?_) (isNegl_const_mul (classNumber K.F : ℂ)⁻¹ hcount)
        rw [hcψ, he, idealSum_congr K (fun 𝔪 h𝔪 => (hB' 𝔪 (hSa 𝔪 h𝔪)).trans
          ((hC h0).2.2.2.1 𝔪 h𝔪.1)) y, hone y]
        ring
      · have he : eA ψ + eB ψ = 0 := by
          rw [heA, heB]
          show ind _ + ind _ = 0
          rw [ind_neg (fun h : True ∧ _ => hA h.2), ind_neg hB, add_zero]
        have hneg : IsNegl (idealSum K (Sa K V a) (twistC ψ υ)) := by
          rcases hWD V a (twistC ψ υ) ω hω (twistC_idealChar ψ hυ)
            (fun a ha => by rw [twistC_span ψ υ ha, hυω a ha]) with h | h | h
          · exact absurd h hA
          · exact absurd h hB
          · exact h
        refine isNegl_congr (fun y => ?_) (isNegl_const_mul (c ψ) hneg)
        rw [he]; ring
  have sumA : ∑ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, eA ψ =
      ind (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1) := by
    refine sum_ite_twist (υ' := fun _ => (1 : ℂ)) hυ
      (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1) True
      (fun ψ _ h => hA1 ψ h) fun h => ⟨trivial, ?_⟩
    exact exists_twist_eq hυ ⟨fun _ _ _ _ => (one_mul 1).symm, fun _ _ => norm_one⟩
      fun a ha => by rw [hυω a ha, h _ (norm_emb_ne_zero (by simpa using ha))]
  have sumB : ∑ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, eB ψ =
      ind (Ram K = ∅ ∧ ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = sgnEinf K x) := by
    refine sum_ite_twist (υ' := chiF K) hυ
      (Ram K = ∅ ∧ ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = sgnEinf K x) (Ram K = ∅)
      (fun ψ h0 h => ⟨h0, hB1 ψ h0 h⟩) fun h => ⟨h.1, ?_⟩
    exact exists_twist_eq hυ (hCS h.1).1
      fun a ha => by rw [hυω a ha, h.2 _ (norm_emb_ne_zero (by simpa using ha)), (hCS h.1).2.2 a ha]
  refine isNegl_congr (fun y => ?_) (isNegl_sum Finset.univ _ fun ψ _ => per ψ)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, sumA, sumB,
    ← idealSum_theta1 h𝔞 hωI hυ hυω hd h𝔟 hSa y]
  rw [ind_eq, ind_eq]
  unfold mainT
  split_ifs <;> push_cast <;> ring

/-- **Lemma `nc:lem:weak`(iii)** on characters. -/
theorem weak_iii (h𝔞 : 𝔞 ≠ 0) (hT : TildeExists K) (hAD : AllDich K) (hOD : OmegaDet K)
    (hD : LemDirichlet K) (ω : mixedSpace K.F → ℂ) (hω : IsTorusChar K ω) :
    Tendsto (fun y : ℝ => idealSum K {𝔪 | 𝔪 ≠ ⊥} (thetaChar K 𝔞 ω) y / (y : ℂ)) atTop
      (nhds (((residueF K / (classNumber K.F : ℝ) *
        (if ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 then 1 else 0) : ℝ) : ℂ))) := by
  obtain ⟨υ, hυ, hυω⟩ := hT ω hω
  obtain ⟨d, hd, 𝔟, h𝔟⟩ := exists_d𝔟 K 𝔞
  have h𝔟0 := b_ne_bot h𝔞 hd h𝔟
  have hd' : ((d : 𝓞 K.F) : K.F) ≠ 0 := by simpa using hd
  let _ : Fintype (ClassGroup (𝓞 K.F) →* ℂˣ) := Fintype.ofFinite _
  have hωI : IsInfChar K.F ω := hω.1.1
  have hall : ∀ 𝔪 ∈ {𝔪 : Ideal (𝓞 K.F) | 𝔪 ≠ ⊥}, 𝔪 ≠ ⊥ := fun 𝔪 h => h
  have hA1 : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ,
      (∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = 1) →
      ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 := by
    intro ψ h
    refine hOD ω (fun _ => 1) hωI isInfChar_one fun a ha => ?_
    have h0 : (Ideal.span {a} : Ideal (𝓞 K.F)) ≠ ⊥ := by simpa using ha
    rw [← hυω a ha, ← twistC_span ψ υ ha, h _ h0]
  have hcount : Tendsto (fun y : ℝ => idealSum K {𝔪 | 𝔪 ≠ ⊥} (fun _ => 1) y / (y : ℂ)) atTop
      (nhds ((residueF K : ℝ) : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp hD.2.2.1
    refine this.congr fun y => ?_
    rw [idealSum_one]
    simp
  set c : (ClassGroup (𝓞 K.F) →* ℂˣ) → ℂ := fun ψ =>
    (classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹) with hc
  set eA : (ClassGroup (𝓞 K.F) →* ℂˣ) → ℂ := fun ψ =>
    ind (True ∧ ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = (fun _ => (1 : ℂ)) 𝔪) with heA
  have per : ∀ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, Tendsto (fun y : ℝ =>
      c ψ * idealSum K {𝔪 | 𝔪 ≠ ⊥} (twistC ψ υ) y / (y : ℂ)) atTop
      (nhds (eA ψ * ((classNumber K.F : ℂ)⁻¹ * ((residueF K : ℝ) : ℂ)))) := by
    intro ψ
    by_cases hA : ∀ 𝔪 : Ideal (𝓞 K.F), 𝔪 ≠ ⊥ → twistC ψ υ 𝔪 = 1
    · have hcψ : c ψ = (classNumber K.F : ℂ)⁻¹ := by
        rw [hc]
        show (classNumber K.F : ℂ)⁻¹ * (twistC ψ υ 𝔟 * (ω (mixedEmbedding K.F (d : K.F)))⁻¹) = _
        rw [hA 𝔟 h𝔟0, hA1 ψ hA _ (norm_emb_ne_zero hd')]; simp
      have he : eA ψ = 1 := by
        rw [heA]
        exact ind_pos ⟨trivial, hA⟩
      rw [he, one_mul, hcψ]
      refine (hcount.const_mul (classNumber K.F : ℂ)⁻¹).congr fun y => ?_
      rw [idealSum_congr K (fun 𝔪 h𝔪 => hA 𝔪 h𝔪) y, mul_div_assoc]
    · have he : eA ψ = 0 := by
        rw [heA]
        exact ind_neg fun h => hA h.2
      have hneg := (hAD (twistC ψ υ) ω hω (twistC_idealChar ψ hυ)
        (fun a ha => by rw [twistC_span ψ υ ha, hυω a ha])).resolve_left hA
      rw [he, zero_mul]
      have := hneg.const_mul (c ψ)
      rw [mul_zero] at this
      refine this.congr fun y => ?_
      rw [mul_div_assoc]
  have sumA : ∑ ψ : ClassGroup (𝓞 K.F) →* ℂˣ, eA ψ =
      ind (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1) := by
    refine sum_ite_twist (υ' := fun _ => (1 : ℂ)) hυ
      (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1) True
      (fun ψ _ h => hA1 ψ h) fun h => ⟨trivial, ?_⟩
    exact exists_twist_eq hυ ⟨fun _ _ _ _ => (one_mul 1).symm, fun _ _ => norm_one⟩
      fun a ha => by rw [hυω a ha, h _ (norm_emb_ne_zero (by simpa using ha))]
  have htot := tendsto_finsetSum Finset.univ fun ψ _ => per ψ
  rw [← Finset.sum_mul, sumA] at htot
  have e : (((residueF K / (classNumber K.F : ℝ) *
      (if ∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1 then 1 else 0) : ℝ) : ℂ)) =
      ind (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ω x = 1) *
        ((classNumber K.F : ℂ)⁻¹ * ((residueF K : ℝ) : ℂ)) := by
    rw [ind_eq]
    split_ifs <;> push_cast <;> ring
  rw [e]
  refine htot.congr fun y => ?_
  rw [idealSum_theta1 h𝔞 hωI hυ hυω hd h𝔟 hall y, Finset.sum_div]

/-- **Lemma `nc:lem:weak` on the characters of `𝕋_F`**, from Lemmas `nc:lem:hasse`(c),
`nc:lem:dirichlet`(a), (c) and the hypotheses of Section 4. -/
theorem lemWeak_of (hT : TildeExists K) (hWD : WeakDich K) (hAD : AllDich K) (hOD : OmegaDet K)
    (hCS : ChiSgn K) (hSN : SgnNe K) (hC : LemHasseC K 𝔞) (hD : LemDirichlet K) : LemWeak K 𝔞 :=
  fun h𝔞 => ⟨fun V a ω hω => weak_i h𝔞 hT hWD hOD hCS hSN hC hD V a ω hω,
    fun V a ξ _ hξ ω hω => weak_ii h𝔞 hT V a ξ hξ ω hω,
    fun ω hω => weak_iii h𝔞 hT hAD hOD hD ω hω⟩

/-! ## 6. `AllDich` from Lemmas `nc:lem:char`(ii) and `nc:lem:dirichlet`(c) -/

/-- The trivial local character on the empty set of primes. -/
def trivChar (V' : Finset (PrimeF K)) : LocalChar K V' :=
  ⟨fun _ => 1, fun _ _ => continuous_const, fun _ _ => ⟨1, one_pos, by ext x; simp⟩⟩

theorem trivChar_eval (V' : Finset (PrimeF K)) (ν : K.Fˣ) : (trivChar V').eval K ν = 1 := by
  unfold LocalChar.eval
  refine Finset.prod_eq_one fun v _ => ?_
  simp [trivChar]

theorem allDich (hCh : LemChar K) (hD : LemDirichlet K) : AllDich K := by
  intro υ ω hω hυ hυω
  by_cases hN : IsNormPower K.F ⊤ υ
  · left
    have h := (hCh ∅ (trivChar ∅)).2 υ ω hυ hω.1 (fun ν a ha _ => by
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact ν.ne_zero (by rw [← ha]; rfl)
      rw [trivChar_eval, one_mul, hυω a ha0, ha])
    have hp : prodP K ∅ = ⊤ := by simp [prodP, Ideal.one_eq_top]
    rw [hp] at h
    intro 𝔪 h𝔪
    exact (h.2 hN).1 𝔪 h𝔪 (Ideal.isCoprime_iff_sup_eq.2 (by simp))
  · right
    refine hD.2.2.2 υ ⟨hυ, 1, ω, hω.1.1, fun α hα _ => ?_⟩ hN
    have : Subsingleton (𝓞 K.F ⧸ (⊤ : Ideal (𝓞 K.F))) := Ideal.Quotient.subsingleton_iff.2 rfl
    rw [hυω α hα, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]

/-! ## 7. `OmegaDet` from (WA) -/

theorem omegaDet (hWA : WeakApproximation K) : OmegaDet K := by
  intro ω ω' hω hω' hint x hx
  have hd : DenseRange (mixedEmbedding K.F) := by
    have h := (Function.Surjective.denseRange (Prod.fst_surjective
      (α := mixedSpace K.F) (β := ∀ v : (∅ : Finset (PrimeF K)), v.1.adicCompletion K.F))).comp
      (hWA ∅) continuous_fst
    exact h
  have hU : IsOpen {x : mixedSpace K.F | mixedEmbedding.norm x ≠ 0} :=
    isOpen_ne_fun (mixedEmbedding.continuous_norm K.F) continuous_const
  have hdU : Dense ((Subtype.val : {x : mixedSpace K.F | mixedEmbedding.norm x ≠ 0} → _) ⁻¹'
      Set.range (mixedEmbedding K.F)) := hd.preimage hU.isOpenMap_subtypeVal
  have hc1 := continuousOn_iff_continuous_domRestrict.1 hω.1
  have hc2 := continuousOn_iff_continuous_domRestrict.1 hω'.1
  have heq := Continuous.ext_on hdU hc1 hc2 (by
    rintro ⟨u, hu⟩ ⟨b, hb⟩
    have hb' : u = mixedEmbedding K.F b := hb.symm
    subst hb'
    show ω (mixedEmbedding K.F b) = ω' (mixedEmbedding K.F b)
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hu (by simp)
    obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K.F) b
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hc' : (algebraMap (𝓞 K.F) K.F c) ≠ 0 := by simpa using hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hb0 (by simp)
    have e : mixedEmbedding K.F (algebraMap (𝓞 K.F) K.F a) =
        mixedEmbedding K.F (algebraMap (𝓞 K.F) K.F a / algebraMap (𝓞 K.F) K.F c) *
          mixedEmbedding K.F (algebraMap (𝓞 K.F) K.F c) := by
      rw [← map_mul, div_mul_cancel₀ _ hc']
    have h1 := hint a ha0
    have h2 := hint c hc0
    change ω (mixedEmbedding K.F (algebraMap (𝓞 K.F) K.F a)) = _ at h1
    change ω (mixedEmbedding K.F (algebraMap (𝓞 K.F) K.F c)) = _ at h2
    rw [e, hω.2.1 _ _ hu (norm_emb_ne_zero hc'), hω'.2.1 _ _ hu (norm_emb_ne_zero hc'), h2] at h1
    exact mul_right_cancel₀ (infChar_ne_zero hω' (norm_emb_ne_zero hc')) h1)
  exact congrFun heq ⟨x, hx⟩

end
end EQW
end PartIV
end ArithmeticRigidity
