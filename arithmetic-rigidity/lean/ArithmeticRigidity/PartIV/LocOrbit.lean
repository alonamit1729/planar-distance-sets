/-
# Part IV, local theory at the finite places: the measures `σ_{p,δ}`; Lemma `fibreprops`(a)

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(e), Definition `cm:def:fibre`,
Lemma `cm:lem:fibreprops`(a); `part4.tex`, Definition `nc:def:fibre`, Lemma `nc:lem:fibreprops`(a)
("the finite part is Lemma `cm:lem:fibreprops`(a)").

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `isInvProbP_unique`: an orbit of `U1P` carries at most one invariant probability measure
  (all residue classes modulo `p^n` that meet the orbit have the same mass).
* `orbitMeasureP_orbitP`: `orbitMeasureP (orbitP x) = orbitHaar x`; so the
  "`if ∃ μ … then … else 0`" of `SettingAdelic.orbitMeasureP` is always in its first branch
  on orbits, and the measure is the image of the Haar measure of `𝒪¹_{K,p}`.
* `exists_close`: for regular `δ` there is `n` such that two points of `N⁻¹(δ)` that are
  congruent modulo `p^n` lie in the same orbit (the orbits are open in the fibre).
* `orbitsP_finite`: for regular `δ` the fibre `N⁻¹(δ)` consists of finitely many orbits
  (Lemma `cm:lem:local`(e), without the count `∏_{v split}(e_v + 1)`).
* `sigmaP_apply`: for `δ ∈ N(𝔞_p)` regular, `σ_{p,δ}` is the equal-weight average of the orbit
  measures (the fallback of `toProb` is not used).
* **`fibrePropsAFin : FibM.FibrePropsAFin K 𝔞`** (hypothesis (P) of `FibMeasure.lean`).

## ISSUES

1. **Paper, Lemma `cm:lem:local`(e)**, "in a field, two elements of the same norm have the same
   valuation, so their quotient is a unit of norm `1`": correct (inert and ramified `v`,
   including `v ∣ 2`). The Lean proof does not use valuations or the splitting type: if
   `N(x) = N(y) = δ` is regular and `y ≡ x` modulo `m² e 𝔞_p` (where `𝒪_{F,p} δ ⊇ e 𝔫_{0,p}`),
   then `y = a x` with `a ∈ 𝒪_{K,p}`, and `Tr(a τ a) δ = 2 N(y) = 2 δ` forces `a τ(a) = 1`.
   This gives "finitely many orbits, each open in the fibre", which is all that
   Definition `cm:def:fibre` and Lemma `cm:lem:fibreprops` use. The exact number of orbits
   (`1` at inert or ramified `v`, `e + 1` at split `v`) is not formalized; it is used in the
   paper only in the proof of Proposition F (`cm:prop:F`, Step 1).
-/
import ArithmeticRigidity.PartIV.LocGroup

open NumberField MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
set_option linter.unusedSectionVars false
open PartIII FibAd PartII.Fibres
attribute [local instance] numberField_K numberField_F

/-! ## Residue classes modulo `p^n` in `ℤ_p^ι` -/

section Balls

variable {ι : Type*} [Fintype ι] (p : ℕ) [hp : Fact p.Prime]

/-- Reduction modulo `p^n`. -/
def redV (n : ℕ) (y : ι → ℤ_[p]) : ι → ZMod (p ^ n) := fun i => PadicInt.toZModPow n (y i)

theorem redV_eq_iff (n : ℕ) (y z : ι → ℤ_[p]) :
    redV p n y = redV p n z ↔ ∃ w : ι → ℤ_[p], y = z + (p : ℤ_[p]) ^ n • w := by
  constructor
  · intro h
    have : ∀ i, ∃ c, y i = z i + (p : ℤ_[p]) ^ n * c := by
      intro i
      have hi : PadicInt.toZModPow n (y i) = PadicInt.toZModPow n (z i) := congrFun h i
      have hd : (p : ℤ_[p]) ^ n ∣ y i - z i := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub]
        exact sub_eq_zero.2 hi
      obtain ⟨c, hc⟩ := hd
      exact ⟨c, by rw [← hc]; ring⟩
    choose w hw using this
    exact ⟨w, funext fun i => hw i⟩
  · rintro ⟨w, rfl⟩
    funext i
    have h0 : PadicInt.toZModPow n ((p : ℤ_[p]) ^ n) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton_self _
    show PadicInt.toZModPow n (z i + (p : ℤ_[p]) ^ n * w i) = PadicInt.toZModPow n (z i)
    rw [map_add, map_mul, h0, zero_mul, add_zero]

/-- The residue class `{y : y ≡ r (mod p^n)}`. -/
def ballV (n : ℕ) (r : ι → ZMod (p ^ n)) : Set (ι → ℤ_[p]) := {y | redV p n y = r}

theorem pow_p_ne_zero (n : ℕ) : ((p : ℤ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (p_ne_zero p)

theorem isOpen_ballV (n : ℕ) (r : ι → ZMod (p ^ n)) : IsOpen (ballV p n r) := by
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨‖(p : ℤ_[p]) ^ n‖, norm_pos_iff.2 (pow_p_ne_zero p n), fun y' hy' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy'
  obtain ⟨w, hw⟩ := exists_smul_of_norm_le p (pow_p_ne_zero p n) (y' - y) hy'.le
  have h1 : redV p n y' = redV p n y := (redV_eq_iff p n y' y).2 ⟨w, by rw [← hw]; abel⟩
  show redV p n y' = r
  rw [h1]; exact hy

theorem redV_mono {n m : ℕ} (h : n ≤ m) {y z : ι → ℤ_[p]} (hyz : redV p m y = redV p m z) :
    redV p n y = redV p n z := by
  obtain ⟨w, rfl⟩ := (redV_eq_iff p m y z).1 hyz
  refine (redV_eq_iff p n _ z).2 ⟨(p : ℤ_[p]) ^ (m - n) • w, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem ballV_mono {n m : ℕ} (h : n ≤ m) (y : ι → ℤ_[p]) :
    ballV p m (redV p m y) ⊆ ballV p n (redV p n y) := fun _ hz => redV_mono p h hz

/-- The residue classes. -/
def ballsV : Set (Set (ι → ℤ_[p])) := {S | ∃ n r, S = ballV p n r}

theorem isPiSystem_ballsV : IsPiSystem (ballsV (ι := ι) p) := by
  rintro _ ⟨n, r, rfl⟩ _ ⟨m, r', rfl⟩ ⟨y, hy, hy'⟩
  have e1 : r = redV p n y := hy.symm
  have e2 : r' = redV p m y := hy'.symm
  subst e1 e2
  rcases le_total n m with h | h
  · exact ⟨m, _, Set.inter_eq_right.2 (ballV_mono p h y)⟩
  · exact ⟨n, _, Set.inter_eq_left.2 (ballV_mono p h y)⟩

theorem ballV_subset_ball (n : ℕ) (a : ι → ℤ_[p]) {ε : ℝ} (hε : ‖(p : ℤ_[p]) ^ n‖ < ε) :
    ballV p n (redV p n a) ⊆ Metric.ball a ε := by
  intro z hz
  obtain ⟨w, rfl⟩ := (redV_eq_iff p n z a).1 hz
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  calc ‖(p : ℤ_[p]) ^ n • w‖ ≤ ‖(p : ℤ_[p]) ^ n‖ * ‖w‖ := norm_smul_le _ _
    _ ≤ ‖(p : ℤ_[p]) ^ n‖ * 1 := mul_le_mul_of_nonneg_left (norm_le_one_pi p w) (norm_nonneg _)
    _ < ε := by rw [mul_one]; exact hε

theorem isTopologicalBasis_ballsV : TopologicalSpace.IsTopologicalBasis (ballsV (ι := ι) p) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨n, r, rfl⟩; exact isOpen_ballV p n r
  · intro a U ha hU
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU a ha
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt_one p)
    refine ⟨_, ⟨n, redV p n a, rfl⟩, rfl, (ballV_subset_ball p n a ?_).trans hεU⟩
    rw [norm_pow]; exact hn

theorem measure_ext_ballsV (μ μ' : Measure (ι → ℤ_[p])) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (h : ∀ n r, μ (ballV p n r) = μ' (ballV p n r)) : μ = μ' := by
  refine ext_of_generate_finite (ballsV p) ?_ (isPiSystem_ballsV p) ?_ (by simp)
  · rw [← (isTopologicalBasis_ballsV p).borel_eq_generateFrom]
    exact BorelSpace.measurable_eq
  · rintro _ ⟨n, r, rfl⟩; exact h n r

end Balls

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}
variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Uniqueness of the orbit measure -/

theorem redV_U1P {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) (n : ℕ)
    {y z : AHatP K 𝔞 p} (h : redV p n y = redV p n z) : redV p n (u y) = redV p n (u z) := by
  obtain ⟨w, rfl⟩ := (redV_eq_iff p n y z).1 h
  exact (redV_eq_iff p n _ _).2 ⟨u w, by rw [hu.2.1, U1P_smul hu]⟩

theorem measure_ballV_le {x : AHatP K 𝔞 p} {μ : Measure (AHatP K 𝔞 p)}
    (hμ : IsInvProbP K 𝔞 p (orbitP K 𝔞 p x) μ) (n : ℕ) {r r' : IdxA K 𝔞 → ZMod (p ^ n)}
    (hr : (ballV p n r ∩ orbitP K 𝔞 p x).Nonempty)
    (hr' : (ballV p n r' ∩ orbitP K 𝔞 p x).Nonempty) : μ (ballV p n r) ≤ μ (ballV p n r') := by
  obtain ⟨y, hy, hyo⟩ := hr
  obtain ⟨y', hy', hyo'⟩ := hr'
  have hy'o : y' ∈ orbitP K 𝔞 p y := by rw [orbitP_eq_of_mem hyo]; exact hyo'
  obtain ⟨v, hv, rfl⟩ := hy'o
  have hsub : ballV p n r ⊆ v ⁻¹' ballV p n r' := by
    intro z hz
    have hz' : redV p n z = redV p n y := by
      rw [show redV p n z = r from hz, show redV p n y = r from hy]
    show redV p n (v z) = r'
    rw [redV_U1P hv n hz']; exact hy'
  calc μ (ballV p n r) ≤ μ (v ⁻¹' ballV p n r') := measure_mono hsub
    _ = μ.map v (ballV p n r') :=
        (Measure.map_apply hv.1.measurable (isOpen_ballV p n r').measurableSet).symm
    _ = μ (ballV p n r') := by rw [hμ.2.2 v hv]

open _root_.Classical in
theorem measure_ballV_mul {x : AHatP K 𝔞 p} {μ : Measure (AHatP K 𝔞 p)}
    (hμ : IsInvProbP K 𝔞 p (orbitP K 𝔞 p x) μ) (n : ℕ) {r : IdxA K 𝔞 → ZMod (p ^ n)}
    (hr : (ballV p n r ∩ orbitP K 𝔞 p x).Nonempty) :
    ((Finset.univ.filter fun r' : IdxA K 𝔞 → ZMod (p ^ n) =>
      (ballV p n r' ∩ orbitP K 𝔞 p x).Nonempty).card : ℝ≥0∞) * μ (ballV p n r) = 1 := by
  have := hμ.1
  have hzero : ∀ r' : IdxA K 𝔞 → ZMod (p ^ n), ¬ (ballV p n r' ∩ orbitP K 𝔞 p x).Nonempty →
      μ (ballV p n r') = 0 := by
    intro r' h
    exact measure_mono_null
      (show ballV p n r' ⊆ (orbitP K 𝔞 p x)ᶜ from fun y hy ho => h ⟨y, hy, ho⟩) hμ.2.1
  have hsum : ∑ r' : IdxA K 𝔞 → ZMod (p ^ n), μ (ballV p n r') = 1 := by
    rw [← measure_biUnion_finset]
    · have : (⋃ r' ∈ (Finset.univ : Finset (IdxA K 𝔞 → ZMod (p ^ n))),
          ballV (ι := IdxA K 𝔞) p n r') = Set.univ := by
        ext y; simp [ballV]
      rw [this]; exact measure_univ
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun y hya hyb => hab (hya.symm.trans hyb)
    · exact fun r' _ => (isOpen_ballV p n r').measurableSet
  rw [← Finset.sum_filter_of_ne (p := fun r' => (ballV p n r' ∩ orbitP K 𝔞 p x).Nonempty)
    (fun r' _ h => by by_contra hc; exact h (hzero r' hc))] at hsum
  rw [← hsum, Finset.sum_congr rfl (fun r' hr' =>
    le_antisymm (measure_ballV_le hμ n (Finset.mem_filter.1 hr').2 hr)
      (measure_ballV_le hμ n hr (Finset.mem_filter.1 hr').2)), Finset.sum_const, nsmul_eq_mul]

/-- **Uniqueness of the orbit measure**: an orbit of `U1P` carries at most one invariant
probability measure. -/
theorem isInvProbP_unique {x : AHatP K 𝔞 p} {μ μ' : Measure (AHatP K 𝔞 p)}
    (hμ : IsInvProbP K 𝔞 p (orbitP K 𝔞 p x) μ) (hμ' : IsInvProbP K 𝔞 p (orbitP K 𝔞 p x) μ') :
    μ = μ' := by
  classical
  have := hμ.1
  have := hμ'.1
  refine measure_ext_ballsV p μ μ' fun n r => ?_
  by_cases hr : (ballV p n r ∩ orbitP K 𝔞 p x).Nonempty
  · have h1 := measure_ballV_mul hμ n hr
    have h2 := measure_ballV_mul hμ' n hr
    have hne : ((Finset.univ.filter fun r' : IdxA K 𝔞 → ZMod (p ^ n) =>
        (ballV p n r' ∩ orbitP K 𝔞 p x).Nonempty).card : ℝ≥0∞) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact (ENNReal.mul_right_inj hne (ENNReal.natCast_ne_top _)).1 (h1.trans h2.symm)
  · have hs : ballV p n r ⊆ (orbitP K 𝔞 p x)ᶜ := fun y hy ho => hr ⟨y, hy, ho⟩
    rw [measure_mono_null hs hμ.2.1, measure_mono_null hs hμ'.2.1]

/-- The orbit measure of `SettingAdelic.lean` is the image of the Haar measure of `𝒪¹_{K,p}`. -/
theorem orbitMeasureP_orbitP (x : AHatP K 𝔞 p) :
    orbitMeasureP K 𝔞 p (orbitP K 𝔞 p x) = orbitHaar K 𝔞 p x := by
  have h : ∃ μ, IsInvProbP K 𝔞 p (orbitP K 𝔞 p x) μ := ⟨_, isInvProbP_orbitHaar x⟩
  unfold orbitMeasureP
  rw [dite_eq_left h]
  exact isInvProbP_unique h.choose_spec (isInvProbP_orbitHaar x)

/-! ## The orbits in a regular fibre -/

/-- For regular `δ`, two points of `N⁻¹(δ)` that are congruent modulo `p^n` (`n` depending on
`δ`) lie in the same orbit. -/
theorem exists_close {δ : NHatP K 𝔞 p} (hreg : IsRegularP K 𝔞 p δ) :
    ∃ n : ℕ, ∀ x y : AHatP K 𝔞 p, normHatP K 𝔞 p x = δ → normHatP K 𝔞 p y = δ →
      redV p n y = redV p n x → y ∈ orbitP K 𝔞 p x := by
  by_cases h0 : 𝔞 = 0
  · have := isEmpty_IdxA K 𝔞 h0
    refine ⟨0, fun x y _ _ _ => ?_⟩
    have : y = x := funext fun i => isEmptyElim i
    rw [this]; exact mem_orbitP_self x
  obtain ⟨x₁, m, B⟩ := exists_base K 𝔞 p h0
  obtain ⟨j, hj⟩ := (isRegularP_iff K 𝔞 p δ).1 hreg
  have hpj : ((p : ℤ_[p]) ^ j) ≠ 0 := pow_p_ne_zero p j
  have hE : (m ^ 2 * (p : ℤ_[p]) ^ j) ≠ 0 := mul_ne_zero (pow_ne_zero _ B.ne) hpj
  obtain ⟨n, u, hu⟩ := exists_pow_smul_of_ne_zero (ι := IdxA K 𝔞) p hE
  refine ⟨n, fun x y hx hy hred => ?_⟩
  obtain ⟨w, hw⟩ := (redV_eq_iff p n y x).1 hred
  rw [hu] at hw
  obtain ⟨a, ha, hax⟩ := B.exists_norm_one hpj (by rw [hx]; exact hj) (hy.trans hx.symm)
    (u • w) hw
  exact ⟨_, actAK_mem_U1P ha, hax.symm⟩

/-- **Lemma `cm:lem:local`(e)** (finiteness): for regular `δ` the set of orbits of `𝒪¹_{K,p}` in
`N⁻¹(δ)` is finite. -/
theorem orbitsP_finite {δ : NHatP K 𝔞 p} (hreg : IsRegularP K 𝔞 p δ) :
    (orbitsP K 𝔞 p δ).Finite := by
  obtain ⟨n, hn⟩ := exists_close hreg
  refine Set.Finite.of_injOn (f := fun o : Set (AHatP K 𝔞 p) => redV p n '' o)
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ heq
  have hmem : redV p n x ∈ redV p n '' orbitP K 𝔞 p x' := by
    rw [← show redV p n '' orbitP K 𝔞 p x = redV p n '' orbitP K 𝔞 p x' from heq]
    exact ⟨x, mem_orbitP_self x, rfl⟩
  obtain ⟨y', hy', hred⟩ := hmem
  have hNy' : normHatP K 𝔞 p y' = δ := (normHatP_of_mem_orbitP hy').trans hx'
  have : y' ∈ orbitP K 𝔞 p x := hn x y' hx hNy' hred
  rw [← orbitP_eq_of_mem this, orbitP_eq_of_mem hy']

/-! ## The measures `σ_{p,δ}` -/

theorem measure_finset_sum_apply' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The formula for `σ_{p,δ}` when `δ ∈ N(𝔞_p)` is regular (the fallback of `toProb` is not
used). -/
theorem sigmaP_apply {δ : NHatP K 𝔞 p} (hreg : IsRegularP K 𝔞 p δ)
    (hr : δ ∈ Set.range (normHatP K 𝔞 p)) (S : Set (AHatP K 𝔞 p)) :
    sigmaP K 𝔞 p δ S = ((orbitsP_finite hreg).toFinset.card : ℝ≥0∞)⁻¹ *
      ∑ o ∈ (orbitsP_finite hreg).toFinset, orbitMeasureP K 𝔞 p o S := by
  have hne : (orbitsP_finite hreg).toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hr
    exact ⟨orbitP K 𝔞 p x, (Set.Finite.mem_toFinset _).2 ⟨x, hx, rfl⟩⟩
  have hprob : ∀ o ∈ (orbitsP_finite hreg).toFinset, orbitMeasureP K 𝔞 p o Set.univ = 1 := by
    intro o ho
    obtain ⟨x, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
    rw [orbitMeasureP_orbitP]
    exact (isInvProbP_orbitHaar x).1.measure_univ
  have hform : ∀ S : Set (AHatP K 𝔞 p),
      (((orbitsP K 𝔞 p δ).ncard : ℝ≥0∞)⁻¹ • ∑ᶠ o ∈ orbitsP K 𝔞 p δ, orbitMeasureP K 𝔞 p o) S
        = ((orbitsP_finite hreg).toFinset.card : ℝ≥0∞)⁻¹ *
          ∑ o ∈ (orbitsP_finite hreg).toFinset, orbitMeasureP K 𝔞 p o S := by
    intro S
    rw [finsum_mem_eq_finite_toFinset_sum _ (orbitsP_finite hreg),
      Set.ncard_eq_toFinset_card _ (orbitsP_finite hreg), smul_apply, measure_finset_sum_apply',
      smul_eq_mul]
  have hP : IsProbabilityMeasure
      (((orbitsP K 𝔞 p δ).ncard : ℝ≥0∞)⁻¹ • ∑ᶠ o ∈ orbitsP K 𝔞 p δ, orbitMeasureP K 𝔞 p o) := by
    refine ⟨?_⟩
    rw [hform, Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
    exact_mod_cast hne.card_pos.ne'
  unfold sigmaP toProb
  rw [ite_eq_left hP, hform]

/-- `σ_{p,δ}` is carried by `N⁻¹(δ)`. -/
theorem sigmaP_compl_fibre {δ : NHatP K 𝔞 p} (hreg : IsRegularP K 𝔞 p δ)
    (hr : δ ∈ Set.range (normHatP K 𝔞 p)) :
    sigmaP K 𝔞 p δ {y | normHatP K 𝔞 p y ≠ δ} = 0 := by
  rw [sigmaP_apply hreg hr, Finset.sum_eq_zero, mul_zero]
  intro o ho
  obtain ⟨x, hx, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
  rw [orbitMeasureP_orbitP]
  refine measure_mono_null ?_ (isInvProbP_orbitHaar x).2.1
  intro y hy hyo
  exact hy ((normHatP_of_mem_orbitP hyo).trans hx)

/-- `σ_{p,δ}` gives positive mass to every open set that meets `N⁻¹(δ)`. -/
theorem sigmaP_pos {y : AHatP K 𝔞 p} (hreg : IsRegularP K 𝔞 p (normHatP K 𝔞 p y))
    {U : Set (AHatP K 𝔞 p)} (hU : IsOpen U) (hy : y ∈ U) :
    0 < sigmaP K 𝔞 p (normHatP K 𝔞 p y) U := by
  rw [sigmaP_apply hreg ⟨y, rfl⟩]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ?_
  have hmem : orbitP K 𝔞 p y ∈ (orbitsP_finite hreg).toFinset :=
    (Set.Finite.mem_toFinset _).2 ⟨y, rfl, rfl⟩
  have hpos : 0 < orbitMeasureP K 𝔞 p (orbitP K 𝔞 p y) U := by
    rw [orbitMeasureP_orbitP]
    exact orbitHaar_pos y hU (mem_orbitP_self y) hy
  exact (lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun o => orbitMeasureP K 𝔞 p o U)
    (fun _ _ => bot_le) hmem)).ne'

variable (K 𝔞)

/-- **`FibrePropsAFin`** (hypothesis (P) of `FibMeasure.lean`): Lemma `nc:lem:fibreprops`(a) at
the finite places, i.e. Lemma `cm:lem:fibreprops`(a) for the product over `v ∣ p`. -/
theorem fibrePropsAFin : FibM.FibrePropsAFin K 𝔞 := by
  intro p δ hδ
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  refine ⟨sigmaP_compl_fibre hδ.2 hδ.1, fun y hy U hU hyU => ?_⟩
  subst hy
  exact sigmaP_pos hδ.2 hU hyU

end
end Loc
end PartIV
end ArithmeticRigidity
