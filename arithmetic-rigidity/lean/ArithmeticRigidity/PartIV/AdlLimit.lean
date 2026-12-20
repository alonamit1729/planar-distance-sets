/-
# Part IV, Theorem `nc:thm:NKinf`: from the finite levels to `G = K_ℝ × 𝔞̂` (the limit)

Paper: `part4.tex`, Section `nc:sec:NK`, Theorem `nc:thm:NKinf`; `part3.tex`, Lemma
`cm:lem:local`, Theorem `cm:thm:NK`. This is step (iii) of the header of `ArchNKinf.lean`;
steps (i), (ii) are `AdlApprox.lean`, `AdlMaps.lean`; the result is in `AdlMain.lean`,
`AdlCount.lean`, `AdlFinal.lean`.

## Results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `LevelMaps K 𝔞 M hM j`: the identification of the level `M^j` of `𝔞̂ → 𝔫̂₀` with the finite
  factor `levelFactor K (M^j)`: surjective maps `q : 𝔞̂ → 𝒪_K/M^j`, `r : 𝔫̂₀ → 𝒪_F/M^j` whose
  fibres are the classes modulo `M^j` at the primes `p ∣ M` (`lvl p (M^j) = M^j ℤ_p^ι`), `q`
  additive, `r ∘ N = N ∘ q`. (Constructed in `AdlMaps.lean` for `𝔞 ≠ 0`.)
* `LevelMaps.measurePreserving_q`: `q` carries `Haar` to the uniform measure `haarM`.
* `LevelMaps.sn_fibre`: `𝗇` of a class modulo `M^j` that lies in `N(𝔞_p)` for all `p ∣ M` is
  `1 / (∏_{p ∣ M} Haar(N(𝔞_p)) · #(𝒪_F/M^j))`.
* `LevelMaps.nuM_le_sn`, `LevelMaps.nuM_badT_le`: so a class that contains a norm has at least
  the weight of `levelFactor`, unless it is *bad* (it meets `N(𝔞_p)` without being contained in
  it, for some `p ∣ M`); the bad classes have total weight at most
  `|d_M|⁻¹ ∑_{p ∣ M} Haar(bad_p(M^j))`, which tends to `0` (`tendsto_measure_bad`).
* `LevelMaps.compare`: comparison of `Leb × ν_j` and `Leb × 𝗇` at one level.
* `LevelMaps.level_ineq`: the inequality of `NKinfFiniteLevel` transported to `G`.
* **`normKneserInf_at`**: Theorem `nc:thm:NKinf` for the sets of level `M`, from level maps at
  the levels `M^{n+1}`, `NormSetOpen`, `RegularAE`, the bound
  `∏_{p ∣ M} Haar(N(𝔞_p)) ≤ |densityM K M|`, and `NKinfFiniteLevel K`.

## The proof

`X` compact of level `M`, `Z = 𝐍(X - X)`. At the level `M^j`: `c_∞ m(X) ≤ (Leb × ν_j)(r_j Z)`
(finite level) `≤ (Leb × 𝗇)(V_j) + Leb(pr Z) ν_j(bad_j)`, where `V_j = r_j⁻¹(r_j Z)` is the
neighbourhood of level `M^j` of `Z`. The `V_j` are closed and decrease to the saturation of `Z`
at the primes `p ∤ M`, which differs from `Z` by a `(Leb × 𝗇)`-null set (at `p ∤ M` the set `Z`
is all of `N(𝔞_p)`, which carries `𝗇_p`). Continuity of measure from above gives the theorem.

## ISSUES

1. `NormKneserInf` (`SettingStatements.lean`) is not defective. `ArchNKinf.lean`, ISSUES 2
   asked whether the continuous extension `normHatP` exists; it does (`FibAdelic.lean`), and
   with it the compactness statement and the inequality are proved here as stated. Consumers
   (`FibN.propositionN_of`, `FibP.propNStep`, `ncMainAt_of_sections''`) need no change.
2. The paper proves `cm:thm:NK` directly for the measures `𝗇_v` (Lemma `cm:lem:local`(b), (c)),
   so it has no limit over levels. The Lean route (`NormKneserLevel`: uniform weights
   `1/(d_M #(𝒪_F/M))` on *all* classes, then this file) needs in addition
   `Haar(N(𝔞_p)) ≤ ∏_{v ∣ p} d_v`: the upper half of Lemma `cm:lem:local`(a) =
   `nc:lem:localnorms` (measures). The finite levels use the lower half (fibre bounds; "the
   norms of units have index at most 2" at ramified `v`); the limit uses "index at least 2".
   Both halves are in the paper's lemma; nothing is missing in the paper.
3. For `p ∤ M` the classes modulo `M` are all of `𝔞_p`, so a set of level `M` (`LevelSetG`)
   is saturated at these primes, as in the paper (`X ⊆ K_P × 𝔞̂_M`).
-/
import ArithmeticRigidity.PartIV.AdlPadic
import ArithmeticRigidity.PartIV.ArchNKinf

open MeasureTheory Filter Topology Set NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal NNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Adl

open PartIII PartII.NormKneser PartII.Fibres Arch

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The rational primes dividing `M`. -/
def primesDvd (M : ℕ) : Finset Nat.Primes := M.primeFactors.subtype Nat.Prime

theorem mem_primesDvd {M : ℕ} (hM : M ≠ 0) (p : Nat.Primes) :
    p ∈ primesDvd M ↔ (p : ℕ) ∣ M := by
  refine (Finset.mem_subtype (p := Nat.Prime) (s := M.primeFactors) (a := p)).trans ?_
  rw [Nat.mem_primeFactors]
  exact ⟨fun h => h.2.1, fun h => ⟨p.2, h, hM⟩⟩

/-- The finite factor of `K/F` at the level `M^j`. -/
abbrev LF (M : ℕ) (hM : M ≠ 0) (j : ℕ) : NormFactor := levelFactor K (M ^ j) (pow_ne_zero j hM)

/-- The norm on `𝔞̂`, prime by prime. -/
def normFin (x : AHat K 𝔞) : NHat K 𝔞 := fun p => normHatP K 𝔞 p (x p)

theorem continuous_normFin : Continuous (normFin K 𝔞) :=
  continuous_pi fun p => (FibAd.normHatP_spec K 𝔞 p).1.comp (continuous_apply p)

theorem normHat_eq (x : G K 𝔞) : normHat K 𝔞 x = (normInf K x.1, normFin K 𝔞 x.2) := rfl

theorem continuous_normHat : Continuous (normHat K 𝔞) :=
  ((Arch.continuous_normInf K).comp continuous_fst).prodMk
    ((continuous_normFin K 𝔞).comp continuous_snd)

/-- **The identification of the level `M^j` of `𝔞̂`, `𝔫̂₀` with the finite factor
`𝒪_K/M^j → 𝒪_F/M^j`** (steps (i), (ii) of the header of `ArchNKinf.lean`): surjective maps
`q : 𝔞̂ → 𝒪_K/M^j`, `r : 𝔫̂₀ → 𝒪_F/M^j` whose fibres are the classes modulo `M^j` at the primes
`p ∣ M`, with `q` additive and `r ∘ N = N ∘ q`. -/
structure LevelMaps (M : ℕ) (hM : M ≠ 0) (j : ℕ) where
  q : AHat K 𝔞 → (LF K M hM j).Λ
  r : NHat K 𝔞 → (LF K M hM j).T
  q_sub : ∀ x y, q (x - y) = q x - q y
  q_eq : ∀ x y, q x = q y ↔ ∀ p ∈ primesDvd M, x p - y p ∈ lvl (p : ℕ) (M ^ j)
  q_surj : Function.Surjective q
  r_eq : ∀ δ δ', r δ = r δ' ↔ ∀ p ∈ primesDvd M, δ p - δ' p ∈ lvl (p : ℕ) (M ^ j)
  r_surj : Function.Surjective r
  r_norm : ∀ x, r (normFin K 𝔞 x) = (LF K M hM j).N (q x)

/-! ## Maps with fibres of level `M^j` -/

section Fibres

variable {ι : Nat.Primes → Type*} [∀ p, Fintype (ι p)] {T : Type*} {M : ℕ} {j : ℕ}

theorem fibre_eq_pi (f : (∀ p : Nat.Primes, ι p → ℤ_[(p : ℕ)]) → T)
    (hf : ∀ δ δ', f δ = f δ' ↔ ∀ p ∈ primesDvd M, δ p - δ' p ∈ lvl (p : ℕ) (M ^ j))
    (δ' : ∀ p : Nat.Primes, ι p → ℤ_[(p : ℕ)]) :
    f ⁻¹' {f δ'} = Set.pi (primesDvd M : Set Nat.Primes)
      fun p => (fun y => y - δ' p) ⁻¹' lvl (p : ℕ) (M ^ j) := by
  ext δ
  simp only [mem_preimage, mem_singleton_iff, hf, Set.mem_pi, Finset.mem_coe]

theorem isOpen_coset (hM : M ≠ 0) (j : ℕ) (p : Nat.Primes) (y₀ : ι p → ℤ_[(p : ℕ)]) :
    IsOpen ((fun y => y - y₀) ⁻¹' lvl (p : ℕ) (M ^ j)) :=
  (isOpen_lvl (pow_ne_zero j hM)).preimage (by fun_prop)

theorem isOpen_fibre (hM : M ≠ 0) (f : (∀ p : Nat.Primes, ι p → ℤ_[(p : ℕ)]) → T)
    (hf : ∀ δ δ', f δ = f δ' ↔ ∀ p ∈ primesDvd M, δ p - δ' p ∈ lvl (p : ℕ) (M ^ j))
    (hs : Function.Surjective f) (c : T) : IsOpen (f ⁻¹' {c}) := by
  obtain ⟨δ', rfl⟩ := hs c
  rw [fibre_eq_pi f hf]
  exact isOpen_set_pi (Finset.finite_toSet _) fun p _ => isOpen_coset hM j p _

theorem continuous_of_fibres [TopologicalSpace T] [DiscreteTopology T] (hM : M ≠ 0)
    (f : (∀ p : Nat.Primes, ι p → ℤ_[(p : ℕ)]) → T)
    (hf : ∀ δ δ', f δ = f δ' ↔ ∀ p ∈ primesDvd M, δ p - δ' p ∈ lvl (p : ℕ) (M ^ j))
    (hs : Function.Surjective f) : Continuous f :=
  continuous_discrete_rng.2 fun c => isOpen_fibre hM f hf hs c

end Fibres

/-- A probability measure whose fibres over a finite set have the same mass `h`: then
`h = 1/|T|`. -/
theorem fibre_mass {α T : Type*} [Fintype T] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → T) (hf : ∀ c, MeasurableSet (f ⁻¹' {c})) (h : ℝ≥0∞)
    (heq : ∀ c, μ (f ⁻¹' {c}) = h) : h = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  have h1 := sum_measure_preimage_singleton (μ := μ) (Finset.univ : Finset T)
    (fun y _ => hf y)
  simp only [heq, Finset.sum_const, Finset.card_univ, Finset.coe_univ, preimage_univ,
    measure_univ, nsmul_eq_mul] at h1
  have hc : (Fintype.card T : ℝ≥0∞) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  rw [← one_mul (Fintype.card T : ℝ≥0∞)⁻¹, ← h1, mul_comm _ h, mul_assoc,
    ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), mul_one]

/-! ## The level maps and the measures -/

section Maps

instance instHaarAProb : IsProbabilityMeasure (haarA K 𝔞) :=
  ⟨by unfold haarA; exact Measure.addHaarMeasure_self⟩

variable {K 𝔞} {M : ℕ} {hM : M ≠ 0} {j : ℕ} (φ : LevelMaps K 𝔞 M hM j)

theorem LevelMaps.continuous_q : Continuous φ.q :=
  continuous_of_fibres hM φ.q φ.q_eq φ.q_surj

theorem LevelMaps.continuous_r : Continuous φ.r :=
  continuous_of_fibres hM φ.r φ.r_eq φ.r_surj

theorem LevelMaps.haar_fibre (a : (LF K M hM j).Λ) :
    haarA K 𝔞 (φ.q ⁻¹' {a}) = (Fintype.card (LF K M hM j).Λ : ℝ≥0∞)⁻¹ := by
  have heq : ∀ c, haarA K 𝔞 (φ.q ⁻¹' {c}) = haarA K 𝔞 (φ.q ⁻¹' {φ.q 0}) := by
    intro c
    obtain ⟨y, rfl⟩ := φ.q_surj c
    have h : φ.q ⁻¹' {φ.q y} = (fun x => x + (-y)) ⁻¹' (φ.q ⁻¹' {φ.q 0}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, φ.q_eq]
      refine forall₂_congr fun p _ => ?_
      simp [sub_eq_add_neg]
    rw [h, measure_preimage_add_right]
  rw [heq a]
  exact fibre_mass (haarA K 𝔞) φ.q
    (fun c => (isOpen_fibre hM φ.q φ.q_eq φ.q_surj c).measurableSet) _ heq

theorem LevelMaps.measurePreserving_q :
    MeasurePreserving φ.q (haarA K 𝔞) (haarM (LF K M hM j)) := by
  refine ⟨φ.continuous_q.measurable, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply φ.continuous_q.measurable (MeasurableSet.singleton a), φ.haar_fibre a]
  simp [haarM]

/-- The product of the Haar measures of the `𝔫_{0,p}`. -/
def muN (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : Measure (NHat K 𝔞) :=
  Measure.infinitePi fun p : Nat.Primes => haarNP K 𝔞 p

instance : IsProbabilityMeasure (muN K 𝔞) := by unfold muN; infer_instance

theorem LevelMaps.muN_fibre (δ' : NHat K 𝔞) :
    muN K 𝔞 (φ.r ⁻¹' {φ.r δ'}) =
      ∏ p ∈ primesDvd M, haarNP K 𝔞 p (lvl (p : ℕ) (M ^ j)) := by
  rw [fibre_eq_pi φ.r φ.r_eq, muN]
  refine (Measure.infinitePi_pi _ fun p _ => (isOpen_coset (ι := fun _ => IdxN K 𝔞) hM j p _).measurableSet).trans ?_
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [sub_eq_add_neg]
  exact measure_preimage_add_right _ _ _

theorem LevelMaps.prod_haar_lvl (φ : LevelMaps K 𝔞 M hM j) :
    ∏ p ∈ primesDvd M, haarNP K 𝔞 p (lvl (p : ℕ) (M ^ j)) =
      (Fintype.card (LF K M hM j).T : ℝ≥0∞)⁻¹ :=
  fibre_mass (muN K 𝔞) φ.r
    (fun c => (isOpen_fibre hM φ.r φ.r_eq φ.r_surj c).measurableSet) _ fun c => by
      obtain ⟨δ', rfl⟩ := φ.r_surj c
      exact φ.muN_fibre δ'

theorem LevelMaps.muN_fibre' (c : (LF K M hM j).T) :
    muN K 𝔞 (φ.r ⁻¹' {c}) = (Fintype.card (LF K M hM j).T : ℝ≥0∞)⁻¹ := by
  obtain ⟨δ', rfl⟩ := φ.r_surj c
  rw [φ.muN_fibre, φ.prod_haar_lvl]

/-- The mass of a class modulo `M^j` that lies in `N(𝔞̂_M)` at every `p ∣ M`. -/
theorem LevelMaps.sn_fibre (hO : FibP.NormSetOpen K 𝔞) (hR : FibN.RegularAE K 𝔞) (δ' : NHat K 𝔞)
    (hδ : ∀ p ∈ primesDvd M, δ' p ∈ Set.range (normHatP K 𝔞 p) ∧
      δ' p ∉ bad (Set.range (normHatP K 𝔞 p)) (M ^ j)) :
    sn K 𝔞 (φ.r ⁻¹' {φ.r δ'}) =
      (∏ p ∈ primesDvd M, (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹) *
        (Fintype.card (LF K M hM j).T : ℝ≥0∞)⁻¹ := by
  rw [fibre_eq_pi φ.r φ.r_eq, sn, ← φ.prod_haar_lvl, ← Finset.prod_mul_distrib]
  refine (Measure.infinitePi_pi _ fun p _ => (isOpen_coset (ι := fun _ => IdxN K 𝔞) hM j p _).measurableSet).trans ?_
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [snP_apply_of_subset (hO p) (hR p) (isOpen_coset (ι := fun _ => IdxN K 𝔞) hM j p _).measurableSet]
  · congr 1
    simp only [sub_eq_add_neg]
    exact measure_preimage_add_right _ _ _
  · intro y hy
    have := coset_subset_of_not_bad (hδ p hp).1 (hδ p hp).2 hy
    simpa using this

end Maps

/-! ## Comparison of the weights of the finite factor with `𝗇` -/

section Compare

theorem densityM_pow (M : ℕ) {j : ℕ} (hj : 1 ≤ j) : densityM K (M ^ j) = densityM K M := by
  unfold densityM
  refine finprod_congr fun 𝔭 => ?_
  have h : ((M ^ j : ℕ) : 𝓞 K.F) ∈ 𝔭.asIdeal ↔ (M : 𝓞 K.F) ∈ 𝔭.asIdeal := by
    rw [Nat.cast_pow]
    exact 𝔭.isPrime.pow_mem_iff_mem j hj
  exact finprod_congr_Prop (propext h) fun _ => rfl

theorem nuM_singleton (L : NormFactor) (c : L.T) : nuM L {c} = ENNReal.ofReal (L.w c) := by
  rw [nuM_apply]
  simp [NormFactor.nu]

theorem measure_eq_sum {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure T) (E : Set T) : μ E = ∑ c ∈ E.toFinset, μ {c} := by
  have h := sum_measure_preimage_singleton (μ := μ) E.toFinset (f := id)
    (fun y _ => MeasurableSet.singleton y)
  simpa using h.symm

theorem measure_coe_finset {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure T) (E : Finset T) : μ ↑E = ∑ c ∈ E, μ {c} := by
  have h := sum_measure_preimage_singleton (μ := μ) E (f := id)
    (fun y _ => MeasurableSet.singleton y)
  simpa using h.symm

variable {K 𝔞} {M : ℕ} {hM : M ≠ 0} {j : ℕ} (φ : LevelMaps K 𝔞 M hM j)

theorem w_eq (hM : M ≠ 0) (hj : 1 ≤ j) (c : (LF K M hM j).T) :
    ENNReal.ofReal ((LF K M hM j).w c) =
      ENNReal.ofReal (|densityM K M|⁻¹) * (Fintype.card (LF K M hM j).T : ℝ≥0∞)⁻¹ := by
  haveI : Nonempty (LF K M hM j).T := ⟨(LF K M hM j).N 0⟩
  have hpos : (0 : ℝ) < Fintype.card (LF K M hM j).T := by exact_mod_cast Fintype.card_pos
  have h : (LF K M hM j).w c =
      |densityM K M|⁻¹ * ((Fintype.card (LF K M hM j).T : ℝ))⁻¹ := by
    show 1 / (|densityM K (M ^ j)| * (Nat.card (LF K M hM j).T : ℝ)) = _
    rw [densityM_pow K M hj, Nat.card_eq_fintype_card, one_div, mul_inv]
  rw [h, ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _)), ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_natCast]

/-- The classes modulo `M^j` of `𝔫̂₀` that, at some `p ∣ M`, meet `N(𝔞_p)` without being
contained in it. -/
def LevelMaps.badT : Set (LF K M hM j).T :=
  φ.r '' {δ | ∃ p ∈ primesDvd M, δ p ∈ bad (Set.range (normHatP K 𝔞 p)) (M ^ j)}

/-- A class that contains a norm and is not bad has at least the mass of the finite factor. -/
theorem LevelMaps.nuM_le_sn (hj : 1 ≤ j) (hO : FibP.NormSetOpen K 𝔞) (hR : FibN.RegularAE K 𝔞)
    (hD : ∏ p ∈ primesDvd M, haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≤
      ENNReal.ofReal |densityM K M|)
    (c : (LF K M hM j).T) (hc : c ∈ Set.range (LF K M hM j).N) (hb : c ∉ φ.badT) :
    nuM (LF K M hM j) {c} ≤ sn K 𝔞 (φ.r ⁻¹' {c}) := by
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨x, rfl⟩ := φ.q_surj a
  rw [← φ.r_norm] at hb ⊢
  have hδ : ∀ p ∈ primesDvd M, normFin K 𝔞 x p ∈ Set.range (normHatP K 𝔞 p) ∧
      normFin K 𝔞 x p ∉ bad (Set.range (normHatP K 𝔞 p)) (M ^ j) := fun p hp =>
    ⟨⟨x p, rfl⟩, fun h => hb ⟨_, ⟨p, hp, h⟩, rfl⟩⟩
  rw [φ.sn_fibre hO hR _ hδ, nuM_singleton, w_eq hM hj]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.prod_inv_distrib fun _ _ _ _ _ => Or.inr (measure_ne_top _ _)]
  by_cases d0 : |densityM K M| = 0
  · simp [d0]
  · have dpos : 0 < |densityM K M| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm d0)
    rw [ENNReal.ofReal_inv_of_pos dpos]
    exact ENNReal.inv_le_inv.2 hD

theorem muN_eval (p : Nat.Primes) {A : Set (NHatP K 𝔞 p)} (hA : MeasurableSet A) :
    muN K 𝔞 ((fun δ : NHat K 𝔞 => δ p) ⁻¹' A) = haarNP K 𝔞 p A := by
  rw [← Measure.map_apply (measurable_pi_apply p) hA, muN, Measure.infinitePi_map_eval]

theorem sn_eval (p : Nat.Primes) {A : Set (NHatP K 𝔞 p)} (hA : MeasurableSet A) :
    sn K 𝔞 ((fun δ : NHat K 𝔞 => δ p) ⁻¹' A) = snP K 𝔞 p A := by
  rw [← Measure.map_apply (measurable_pi_apply p) hA, sn, Measure.infinitePi_map_eval]

/-- The total weight of the bad classes. -/
theorem LevelMaps.nuM_badT_le (hj : 1 ≤ j) :
    nuM (LF K M hM j) φ.badT ≤ ENNReal.ofReal (|densityM K M|⁻¹) *
      ∑ p ∈ primesDvd M, haarNP K 𝔞 p (bad (Set.range (normHatP K 𝔞 p)) (M ^ j)) := by
  rw [measure_eq_sum]
  have hterm : ∀ c ∈ φ.badT.toFinset, nuM (LF K M hM j) {c} =
      ENNReal.ofReal (|densityM K M|⁻¹) * muN K 𝔞 (φ.r ⁻¹' {c}) := fun c _ => by
    rw [nuM_singleton, w_eq hM hj, φ.muN_fibre']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_measure_preimage_singleton _ fun c _ =>
    (isOpen_fibre hM φ.r φ.r_eq φ.r_surj c).measurableSet]
  refine mul_le_mul_right ?_ _
  have hsub : φ.r ⁻¹' ↑(φ.badT.toFinset) ⊆ ⋃ p ∈ primesDvd M,
      (fun δ : NHat K 𝔞 => δ p) ⁻¹' bad (Set.range (normHatP K 𝔞 p)) (M ^ j) := by
    intro δ hδ
    rw [Set.coe_toFinset] at hδ
    obtain ⟨δ', ⟨p, hp, hbad⟩, heq⟩ := hδ
    have h := (φ.r_eq δ δ').1 heq.symm p hp
    have := add_mem_bad hbad h
    simp only [mem_iUnion, mem_preimage]
    exact ⟨p, hp, by simpa using this⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine Finset.sum_le_sum fun p _ => le_of_eq ?_
  exact muN_eval p (isOpen_bad _ (pow_ne_zero j hM)).measurableSet

/-- **Comparison at one level.** For a compact set `Z ⊆ F_ℝ × 𝔫̂₀` of types that are norms
modulo `M^j`: the measure of its image in `F_ℝ × 𝒪_F/M^j` (weights of the finite factor) is at
most `(Leb × 𝗇)` of its neighbourhood of level `M^j`, up to the weight of the bad classes. -/
theorem LevelMaps.compare (hj : 1 ≤ j) (hO : FibP.NormSetOpen K 𝔞) (hR : FibN.RegularAE K 𝔞)
    (hD : ∏ p ∈ primesDvd M, haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≤
      ENNReal.ofReal |densityM K M|)
    (Z : Set (mixedSpace K.F × NHat K 𝔞)) (hZ : IsCompact Z)
    (hZr : ∀ z ∈ Z, φ.r z.2 ∈ Set.range (LF K M hM j).N) :
    ((volume : Measure (mixedSpace K.F)).prod (nuM (LF K M hM j))) (Prod.map id φ.r '' Z) ≤
      typeMeasure K 𝔞 (Prod.map id φ.r ⁻¹' (Prod.map id φ.r '' Z)) +
        nuM (LF K M hM j) φ.badT * volume (Prod.fst '' Z) := by
  have hRr : Continuous (Prod.map id φ.r : mixedSpace K.F × NHat K 𝔞 → _) :=
    continuous_id.prodMap φ.continuous_r
  have hYm : MeasurableSet (Prod.map id φ.r '' Z) := (hZ.image hRr).isClosed.measurableSet
  have hVm : MeasurableSet (Prod.map id φ.r ⁻¹' (Prod.map id φ.r '' Z)) :=
    ((hZ.image hRr).isClosed.preimage hRr).measurableSet
  have hPm : MeasurableSet (Prod.fst '' Z) := (hZ.image continuous_fst).isClosed.measurableSet
  rw [Measure.prod_apply hYm, typeMeasure, Measure.prod_apply hVm, ← lintegral_indicator_const hPm,
    ← lintegral_add_right _ (measurable_const.indicator hPm)]
  refine lintegral_mono fun t => ?_
  show nuM (LF K M hM j) (Prod.mk t ⁻¹' (Prod.map id φ.r '' Z)) ≤
    sn K 𝔞 (φ.r ⁻¹' (Prod.mk t ⁻¹' (Prod.map id φ.r '' Z))) +
      (Prod.fst '' Z).indicator (fun _ => nuM (LF K M hM j) φ.badT) t
  set E : Set (LF K M hM j).T := Prod.mk t ⁻¹' (Prod.map id φ.r '' Z) with hE
  have hEmem : ∀ c ∈ E, c ∈ Set.range (LF K M hM j).N ∧ t ∈ Prod.fst '' Z := by
    rintro c ⟨z, hz, hzc⟩
    have h1 : z.1 = t := congrArg Prod.fst hzc
    have h2 : φ.r z.2 = c := congrArg Prod.snd hzc
    exact ⟨h2 ▸ hZr z hz, ⟨z, hz, h1⟩⟩
  by_cases hne : E.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hne
    rw [Set.indicator_of_mem (hEmem c₀ hc₀).2]
    have h1 : nuM (LF K M hM j) E ≤ nuM (LF K M hM j) (E \ φ.badT) + nuM (LF K M hM j) φ.badT :=
      (measure_mono (by rw [Set.diff_union_self]; exact Set.subset_union_left)).trans
        (measure_union_le _ _)
    refine h1.trans (add_le_add_left ?_ _)
    obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (LF K M hM j).T, (Fs : Set (LF K M hM j).T) = E \ φ.badT :=
      ⟨(Set.toFinite (E \ φ.badT)).toFinset, Set.Finite.coe_toFinset _⟩
    rw [← hFs, measure_coe_finset]
    have h2 : ∑ c ∈ Fs, nuM (LF K M hM j) {c} ≤ ∑ c ∈ Fs, sn K 𝔞 (φ.r ⁻¹' {c}) :=
      Finset.sum_le_sum fun c hc => by
        have hc' : c ∈ E \ φ.badT := by rw [← hFs]; exact hc
        exact φ.nuM_le_sn hj hO hR hD c (hEmem c hc'.1).1 hc'.2
    refine h2.trans ?_
    rw [sum_measure_preimage_singleton _ fun c _ =>
      (isOpen_fibre hM φ.r φ.r_eq φ.r_surj c).measurableSet, hFs]
    exact measure_mono (Set.preimage_mono Set.diff_subset)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    simp

end Compare

/-! ## The limit over the levels -/

section Limit

variable {K 𝔞} {M : ℕ}

theorem lvl_pow_subset {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime] (M : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    lvl (ι := ι) p (M ^ j) ⊆ lvl p M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, pow_one]
  exact lvl_mul_subset _ _

theorem exists_smul_of_lvl (hM : M ≠ 0) {ι : Nat.Primes → Type*} [∀ p, Fintype (ι p)]
    (x x' : ∀ p : Nat.Primes, ι p → ℤ_[(p : ℕ)])
    (h : ∀ p ∈ primesDvd M, x p - x' p ∈ lvl (p : ℕ) M) : ∃ y, x = x' + M • y := by
  have h' : ∀ p : Nat.Primes, ∃ z : ι p → ℤ_[(p : ℕ)], x p - x' p = M • z := by
    intro p
    by_cases hp : p ∈ primesDvd M
    · exact h p hp
    · have : x p - x' p ∈ lvl (p : ℕ) M := by
        rw [lvl_eq_univ fun hd => hp ((mem_primesDvd hM p).2 hd)]
        exact mem_univ _
      exact this
  choose y hy using h'
  refine ⟨y, funext fun p => ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, ← hy p]
  abel

/-- The level inequality, transported to `G`: for `X` of level `M` and `j ≥ 1`,
`c_∞ m(X)` is at most the measure of the image of `𝐍(X - X)` in `F_ℝ × 𝒪_F/M^j`. -/
theorem LevelMaps.level_ineq (hM : M ≠ 0) {j : ℕ} (φ : LevelMaps K 𝔞 M hM j) (hj : 1 ≤ j)
    (hNK : NKinfFiniteLevel K) (X : Set (G K 𝔞)) (hX : IsCompact X) (hne : X.Nonempty)
    (hlev : LevelSetG K 𝔞 M X) :
    ENNReal.ofReal (cInf K) * mG K 𝔞 X ≤
      ((volume : Measure (mixedSpace K.F)).prod (nuM (LF K M hM j)))
        (Prod.map id φ.r '' (normHat K 𝔞 '' (X - X))) := by
  set Q : G K 𝔞 → mixedSpace K.K × (LF K M hM j).Λ := Prod.map id φ.q with hQ
  have hQc : Continuous Q := continuous_id.prodMap φ.continuous_q
  have hQmp : MeasurePreserving Q (mG K 𝔞)
      ((volume : Measure (mixedSpace K.K)).prod (haarM (LF K M hM j))) :=
    (MeasurePreserving.id _).prod φ.measurePreserving_q
  have hpre : Q ⁻¹' (Q '' X) = X := by
    refine Subset.antisymm ?_ (subset_preimage_image Q X)
    rintro ⟨w, x⟩ ⟨⟨w', x'⟩, hx', heq⟩
    have h1 : w' = w := congrArg Prod.fst heq
    have h2 : φ.q x' = φ.q x := congrArg Prod.snd heq
    obtain ⟨y, rfl⟩ := exists_smul_of_lvl hM x x' fun p hp =>
      lvl_pow_subset M hj ((φ.q_eq x x').1 h2.symm p hp)
    subst h1
    exact (hlev w' x' y).2 hx'
  have hmeas : mG K 𝔞 X =
      ((volume : Measure (mixedSpace K.K)).prod (haarM (LF K M hM j))) (Q '' X) := by
    rw [← hQmp.measure_preimage (hX.image hQc).isClosed.measurableSet.nullMeasurableSet, hpre]
  have hsub : Q '' X - Q '' X = Q '' (X - X) := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, Set.sub_mem_sub ha hb,
        (show Q (a - b) = Q a - Q b from Prod.ext rfl (φ.q_sub a.2 b.2))⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Q a, ⟨a, ha, rfl⟩, Q b, ⟨b, hb, rfl⟩,
        (show Q (a - b) = Q a - Q b from Prod.ext rfl (φ.q_sub a.2 b.2)).symm⟩
  have himg : Prod.map (normInf K) (LF K M hM j).N '' (Q '' (X - X)) =
      Prod.map id φ.r '' (normHat K 𝔞 '' (X - X)) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun g _ => ?_
    exact Prod.ext rfl (φ.r_norm g.2).symm
  obtain ⟨-, h⟩ := hNK (M ^ j) (pow_ne_zero j hM) (Q '' X) (hX.image hQc) (hne.image _)
  rw [hmeas, ← himg, ← hsub]
  exact h

/-- **Theorem `nc:thm:NKinf` for the sets of level `M`**, from the level maps, the local
hypotheses and the finite levels. -/
theorem normKneserInf_at (hM : M ≠ 0) (φ : ∀ n : ℕ, LevelMaps K 𝔞 M hM (n + 1))
    (hO : FibP.NormSetOpen K 𝔞) (hR : FibN.RegularAE K 𝔞)
    (hD : ∏ p ∈ primesDvd M, haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≤
      ENNReal.ofReal |densityM K M|)
    (hNK : NKinfFiniteLevel K) (X : Set (G K 𝔞)) (hX : IsCompact X) (hne : X.Nonempty)
    (hlev : LevelSetG K 𝔞 M X) :
    IsCompact (normHat K 𝔞 '' (X - X)) ∧
      ENNReal.ofReal (cInf K) * mG K 𝔞 X ≤ typeMeasure K 𝔞 (normHat K 𝔞 '' (X - X)) := by
  have hXX : IsCompact (X - X) := by
    rw [← Set.sub_image_prod]
    exact (hX.prod hX).image (continuous_fst.sub continuous_snd)
  have hZc : IsCompact (normHat K 𝔞 '' (X - X)) := hXX.image (continuous_normHat K 𝔞)
  refine ⟨hZc, ?_⟩
  set Z := normHat K 𝔞 '' (X - X) with hZdef
  set V : ℕ → Set (mixedSpace K.F × NHat K 𝔞) :=
    fun n => Prod.map id (φ n).r ⁻¹' (Prod.map id (φ n).r '' Z) with hV
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (|densityM K M|⁻¹) *
      (∑ p ∈ primesDvd M, haarNP K 𝔞 p (bad (Set.range (normHatP K 𝔞 p)) (M ^ (n + 1)))) *
        volume (Prod.fst '' Z) with he
  have hPfin : volume (Prod.fst '' Z) ≠ ⊤ := (hZc.image continuous_fst).measure_lt_top.ne
  have hZr : ∀ n, ∀ z ∈ Z, (φ n).r z.2 ∈ Set.range (LF K M hM (n + 1)).N := by
    rintro n _ ⟨g, -, rfl⟩
    exact ⟨(φ n).q g.2, ((φ n).r_norm g.2).symm⟩
  have hn : ∀ n, ENNReal.ofReal (cInf K) * mG K 𝔞 X ≤ typeMeasure K 𝔞 (V n) + e n := fun n =>
    ((φ n).level_ineq hM (Nat.succ_pos n) hNK X hX hne hlev).trans
      (((φ n).compare (Nat.succ_pos n) hO hR hD Z hZc (hZr n)).trans
        (add_le_add_right (mul_le_mul_left ((φ n).nuM_badT_le (Nat.succ_pos n)) _) _))
  have hRc : ∀ n, Continuous (Prod.map id (φ n).r : mixedSpace K.F × NHat K 𝔞 → _) := fun n =>
    continuous_id.prodMap (φ n).continuous_r
  have hVmeas : ∀ n, MeasurableSet (V n) := fun n =>
    ((hZc.image (hRc n)).isClosed.preimage (hRc n)).measurableSet
  have hVanti : Antitone V := by
    refine antitone_nat_of_succ_le fun n => ?_
    rintro ⟨t, δ⟩ ⟨z, hz, hzeq⟩
    have h1 : z.1 = t := congrArg Prod.fst hzeq
    have h2 : (φ (n + 1)).r z.2 = (φ (n + 1)).r δ := congrArg Prod.snd hzeq
    refine ⟨z, hz, Prod.ext h1 ?_⟩
    exact ((φ n).r_eq _ _).2 fun p hp =>
      lvl_pow_succ_subset M (n + 1) (((φ (n + 1)).r_eq _ _).1 h2 p hp)
  have hVfin : typeMeasure K 𝔞 (V 0) ≠ ⊤ := by
    have hsub : V 0 ⊆ (Prod.fst '' Z) ×ˢ (univ : Set (NHat K 𝔞)) := by
      rintro ⟨t, δ⟩ ⟨z, hz, hzeq⟩
      exact ⟨⟨z, hz, (congrArg Prod.fst hzeq : z.1 = t)⟩, mem_univ _⟩
    refine ((measure_mono hsub).trans_lt ?_).ne
    rw [typeMeasure, Measure.prod_prod, measure_univ, mul_one]
    exact hPfin.lt_top
  have lim1 : Tendsto (fun n => typeMeasure K 𝔞 (V n)) atTop (𝓝 (typeMeasure K 𝔞 (⋂ n, V n))) :=
    tendsto_measure_iInter_atTop (fun n => (hVmeas n).nullMeasurableSet) hVanti ⟨0, hVfin⟩
  have lim2 : Tendsto e atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ∑ p ∈ primesDvd M,
        haarNP K 𝔞 p (bad (Set.range (normHatP K 𝔞 p)) (M ^ (n + 1)))) atTop (𝓝 0) := by
      have : (0 : ℝ≥0∞) = ∑ p ∈ primesDvd M, (0 : ℝ≥0∞) := by simp
      rw [this]
      refine tendsto_finsetSum _ fun p hp => ?_
      exact (tendsto_measure_bad (FibAd.isClosed_range_normHatP K 𝔞 p) hM
        ((mem_primesDvd hM p).1 hp) (haarNP K 𝔞 p)
        (haar_frontier_range (hO p) (hR p))).comp (tendsto_add_atTop_nat 1)
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hs
      (Or.inr (ENNReal.ofReal_ne_top (r := |densityM K M|⁻¹)))) (Or.inr hPfin)
    simpa using h1
  have hle : ENNReal.ofReal (cInf K) * mG K 𝔞 X ≤ typeMeasure K 𝔞 (⋂ n, V n) := by
    have h := ge_of_tendsto' (lim1.add lim2) hn
    simpa using h
  refine hle.trans ?_
  -- the limit set
  set ρ : mixedSpace K.F × NHat K 𝔞 →
      mixedSpace K.F × (∀ p : primesDvd M, NHatP K 𝔞 (p : Nat.Primes)) :=
    fun z => (z.1, fun p => z.2 p) with hρ
  have hρc : Continuous ρ :=
    continuous_fst.prodMk (continuous_pi fun p => (continuous_apply _).comp continuous_snd)
  set R' : Set (NHat K 𝔞) := {δ | ∀ p, p ∉ primesDvd M → δ p ∈ Set.range (normHatP K 𝔞 p)}
    with hR'
  have h1 : ⋂ n, V n ⊆ ρ ⁻¹' (ρ '' Z) := by
    rintro ⟨t, δ⟩ hmem
    rw [mem_iInter] at hmem
    choose z hz hzeq using hmem
    have hz1 : ∀ n, (z n).1 = t := fun n => congrArg Prod.fst (hzeq n)
    have hz2 : ∀ n, (φ n).r (z n).2 = (φ n).r δ := fun n => congrArg Prod.snd (hzeq n)
    have hlim : Tendsto (fun n => ρ (z n)) atTop (𝓝 (ρ (t, δ))) := by
      refine Tendsto.prodMk_nhds ?_ ?_
      · exact tendsto_const_nhds.congr fun n => (hz1 n).symm
      · rw [tendsto_pi_nhds]
        intro p
        exact tendsto_of_sub_mem_lvl ((mem_primesDvd hM p.1).1 p.2) (fun n => (z n).2 p.1)
          (δ p.1) fun n => lvl_pow_succ_subset M n (((φ n).r_eq _ _).1 (hz2 n) p.1 p.2)
    exact (hZc.image hρc).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨z n, hz n, rfl⟩)
  have h2 : ρ ⁻¹' (ρ '' Z) ⊆ Z ∪ (univ : Set (mixedSpace K.F)) ×ˢ R'ᶜ := by
    rintro ⟨t, δ⟩ ⟨z, hz, hzeq⟩
    by_cases hδ : δ ∈ R'
    · left
      obtain ⟨g, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hz
      have e1 : normInf K (a - b).1 = t := congrArg Prod.fst hzeq
      have e2 : ∀ p ∈ primesDvd M, normHatP K 𝔞 p ((a - b).2 p) = δ p := fun p hp =>
        congrFun (congrArg Prod.snd hzeq) ⟨p, hp⟩
      let x'' : AHat K 𝔞 := fun p =>
        if h : p ∈ primesDvd M then (a - b).2 p else (hδ p h).choose
      have hx'' : normFin K 𝔞 x'' = δ := by
        funext p
        by_cases h : p ∈ primesDvd M
        · simp only [normFin, x'', dite_eq_left h]
          exact e2 p h
        · simp only [normFin, x'', dite_eq_right h]
          exact (hδ p h).choose_spec
      obtain ⟨w, hw⟩ := exists_smul_of_lvl hM x'' (a - b).2 fun p hp => by
        simp only [x'', dite_eq_left hp, sub_self]
        exact zero_mem_lvl _
      have ha' : (a.1, a.2 + M • w) ∈ X := (hlev a.1 a.2 w).2 ha
      refine ⟨(a.1, a.2 + M • w) - b, Set.sub_mem_sub ha' hb, ?_⟩
      refine Prod.ext e1 ?_
      show normFin K 𝔞 (a.2 + M • w - b.2) = δ
      rw [← hx'', hw]
      congr 1
      show a.2 + M • w - b.2 = a.2 - b.2 + M • w
      abel
    · right
      exact ⟨mem_univ _, hδ⟩
  have h3 : typeMeasure K 𝔞 ((univ : Set (mixedSpace K.F)) ×ˢ R'ᶜ) = 0 := by
    have hsn : sn K 𝔞 R'ᶜ = 0 := by
      have hsub : R'ᶜ ⊆ ⋃ p : Nat.Primes,
          (fun δ : NHat K 𝔞 => δ p) ⁻¹' (Set.range (normHatP K 𝔞 p))ᶜ := by
        intro δ hδ
        simp only [hR', mem_compl_iff, mem_ofPred_eq, not_forall] at hδ
        obtain ⟨p, -, hp⟩ := hδ
        exact mem_iUnion.2 ⟨p, hp⟩
      refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
      rw [sn_eval p (measurableSet_range K 𝔞 p).compl]
      exact snP_range_compl (hR p)
    rw [typeMeasure, Measure.prod_prod, hsn, mul_zero]
  calc typeMeasure K 𝔞 (⋂ n, V n) ≤ typeMeasure K 𝔞 (Z ∪ (univ : Set (mixedSpace K.F)) ×ˢ R'ᶜ) :=
        measure_mono (h1.trans h2)
    _ ≤ typeMeasure K 𝔞 Z + typeMeasure K 𝔞 ((univ : Set (mixedSpace K.F)) ×ˢ R'ᶜ) :=
        measure_union_le _ _
    _ = typeMeasure K 𝔞 Z := by rw [h3, add_zero]

end Limit

end

end Adl
end PartIV
end ArithmeticRigidity
