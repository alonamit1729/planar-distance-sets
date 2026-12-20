/-
# Part IV, local theory at the finite places: `N(𝔞_p) ∖ {δ_v = 0}` is open and of full measure

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(d) ("`N(𝔞_v) ∖ {0}` is open in `𝔫_{0,v}`, and
`𝗇_v({0}) = 0`"); `part4.tex`, Lemma `nc:lem:localnorms` and the sentence after
`nc:eq:sigmabox` ("the complement of `𝒟_Ψ` in `F_ℝ^• × supp 𝗇` is a null set").

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `isRegularP_iff`: `IsRegularP δ` (all components `δ_v`, `v ∣ p`, are nonzero) if and only if
  `𝒪_{F,p} δ ⊇ p^j 𝔫_{0,p}` for some `j`.
* `isOpen_regular`: the set of regular `δ` is open.
* `exists_regular_norm`: there is `x ∈ 𝔞_p` with `N(x)` regular.
* **`normSetOpen : FibP.NormSetOpen K 𝔞`** (Lemma `cm:lem:local`(d), first half, for the product
  over `v ∣ p`): if `δ₀ = N(x)` is regular and `𝒪_{F,p} δ₀ ⊇ p^j 𝔫_{0,p}`, then every
  `δ ∈ δ₀ + 4p^{j+1} 𝔫_{0,p}` is `N(f x)` with `f ∈ 1 + 2p 𝒪_{F,p}`.
* `haarNP_range_ne_zero`, `snP_eq`: `N(𝔞_p)` has positive Haar measure, so `𝗇_p` is the
  normalised restriction of the Haar measure (the fallback of `toProb` is not used).
* `haarNP_not_regular`: the set of `δ` that are not regular is a Haar null set.
* **`regularAE : FibN.RegularAE K 𝔞`** (Lemma `cm:lem:local`(d), second half).

## Method

No decomposition over the primes `v ∣ p` of `F`, no case distinction split/inert/ramified and
no special treatment of `p = 2`:

* openness uses only that `1 + 4p 𝒪_{F,p}` consists of squares of elements of `1 + 2p 𝒪_{F,p}`
  (`Loc.exists_sq_eq`, a contraction argument) and `N(f x) = f² N(x)` for `f ∈ 𝒪_{F,p}`;
* the null set: if `δ₁` is regular and `p^{j₁} δ = c δ₁`, then `δ + t δ₁` is regular unless
  `t p^{j₁}` is a root of the characteristic polynomial of multiplication by `-c` on
  `𝒪_{F,p}`; so every line in the direction `δ₁` meets the set in a finite set, and Fubini's
  theorem applies.

## ISSUES

1. **Paper, Lemma `cm:lem:local`(d), proof** (part3.tex): "`N(𝒪_{K,v}^×)` is an open subgroup of
   `𝒪_v^×`". This is correct for every quadratic étale algebra `K_v/F_v`, including wildly
   ramified `v ∣ 2`; the reason (not spelled out in the paper) is that it contains the squares
   of `𝒪_v^×`, which contain `1 + 4𝔭_v`. The Lean proof uses exactly this.
2. `SettingAdelic.snP` is `toProb (c⁻¹ • Haar|_{N(𝔞_p)})`; it is the intended measure because
   `c = Haar(N(𝔞_p)) > 0` (`haarNP_range_ne_zero`). For `𝔞 = 0` all spaces are points and the
   statements hold trivially (this case is covered: no hypothesis `𝔞 ≠ 0` is needed).
-/
import ArithmeticRigidity.PartIV.LocRing
import ArithmeticRigidity.PartIV.FibProps

open NumberField MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
set_option linter.unusedSectionVars false
open PartIII FibAd PartII.Fibres
attribute [local instance] numberField_K numberField_F

/-! ## Divisibility in `ℤ_p^ι` -/

section Div

variable {ι : Type*} [Fintype ι] (p : ℕ) [hp : Fact p.Prime]

theorem exists_smul_of_norm_le {a : ℤ_[p]} (ha : a ≠ 0) (w : ι → ℤ_[p]) (h : ‖w‖ ≤ ‖a‖) :
    ∃ z : ι → ℤ_[p], w = a • z := by
  have hdvd : ∀ i, a ∣ w i := by
    intro i
    have h1 : ‖w i‖ ≤ ‖a‖ := (norm_le_pi_norm w i).trans h
    rw [PadicInt.norm_eq_zpow_neg_valuation ha, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton] at h1
    have hs := PadicInt.unitCoeff_spec ha
    rw [hs, (Units.isUnit _).mul_left_dvd]
    exact h1
  choose z hz using hdvd
  exact ⟨z, funext fun i => hz i⟩

theorem smul_right_injective_pi {a : ℤ_[p]} (ha : a ≠ 0) {w w' : ι → ℤ_[p]}
    (h : a • w = a • w') : w = w' := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ ha this

theorem exists_pow_smul_of_ne_zero {a : ℤ_[p]} (ha : a ≠ 0) :
    ∃ (j : ℕ) (u : ℤ_[p]), ∀ z : ι → ℤ_[p], (p : ℤ_[p]) ^ j • z = a • (u • z) := by
  refine ⟨a.valuation, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p]ˣ, a = (u : ℤ_[p]) * (p : ℤ_[p]) ^ a.valuation :=
    ⟨_, PadicInt.unitCoeff_spec ha⟩
  generalize a.valuation = n at hu
  subst hu
  refine ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), fun z => ?_⟩
  rw [smul_smul, mul_comm (u : ℤ_[p]), mul_assoc, Units.mul_inv, mul_one]

theorem norm_p_lt_one : ‖(p : ℤ_[p])‖ < 1 := by
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem p_ne_zero : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

end Div

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
variable (p : ℕ) [hp : Fact p.Prime]

/-! ## Regular elements -/

/-- The closure of `𝒪_F δ` is `𝒪_{F,p} δ`. -/
theorem closure_range_mulHatNP (δ : NHatP K 𝔞 p) :
    closure (Set.range fun a : 𝓞 K.F => mulHatNP K 𝔞 p a δ)
      = Set.range fun c : RF K p => actN K 𝔞 p c δ := by
  have hc : Continuous fun c : RF K p => actN K 𝔞 p c δ :=
    cont_actN K 𝔞 p continuous_id continuous_const
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ (isCompact_range hc).isClosed
    rintro _ ⟨a, rfl⟩
    exact ⟨dg p (basisF K) a, (mulHatNP_eq_actN K 𝔞 p a δ).symm⟩
  · rintro _ ⟨c, rfl⟩
    have := map_mem_closure (f := fun c : RF K p => actN K 𝔞 p c δ)
      (t := Set.range fun a : 𝓞 K.F => mulHatNP K 𝔞 p a δ) hc (denseRange_dg p (basisF K) c) (by
        rintro _ ⟨a, rfl⟩
        exact ⟨a, mulHatNP_eq_actN K 𝔞 p a δ⟩)
    exact this

/-- `δ` is regular if and only if `𝒪_{F,p} δ ⊇ p^j 𝔫_{0,p}` for some `j`. -/
theorem isRegularP_iff (δ : NHatP K 𝔞 p) :
    IsRegularP K 𝔞 p δ ↔ ∃ j : ℕ, ∀ y : NHatP K 𝔞 p, ∃ c : RF K p,
      actN K 𝔞 p c δ = (p : ℤ_[p]) ^ j • y := by
  unfold IsRegularP
  rw [closure_range_mulHatNP]
  rfl

theorem isRegularP_of_smul {δ : NHatP K 𝔞 p} {a : ℤ_[p]} (ha : a ≠ 0)
    (h : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c δ = a • y) : IsRegularP K 𝔞 p δ := by
  rw [isRegularP_iff]
  obtain ⟨j, u, hu⟩ := exists_pow_smul_of_ne_zero (ι := IdxN K 𝔞) p ha
  refine ⟨j, fun y => ?_⟩
  obtain ⟨c, hc⟩ := h (u • y)
  exact ⟨c, by rw [hc, hu]⟩

/-- A unit `1 + π e` of `𝒪_{F,p}` maps regular elements to regular elements. -/
theorem isRegularP_actN_unit {δ : NHatP K 𝔞 p} (hδ : IsRegularP K 𝔞 p δ) (π : ℤ_[p])
    (hπ : ‖π‖ < 1) (e : RF K p) : IsRegularP K 𝔞 p (actN K 𝔞 p (oneF K p + π • e) δ) := by
  rw [isRegularP_iff] at hδ ⊢
  obtain ⟨j, hj⟩ := hδ
  obtain ⟨h, hh⟩ := exists_inv K p π hπ e
  refine ⟨j, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hj y
  refine ⟨mulF K p c h, ?_⟩
  rw [actN_mulF, ← actN_mulF K 𝔞 p h, hh, actN_oneF, hc]

/-- If `δ` is regular with `𝒪_{F,p} δ ⊇ p^j 𝔫_{0,p}`, then `δ + p^{j+1} z` is regular. -/
theorem isRegularP_add {δ : NHatP K 𝔞 p} {j : ℕ}
    (hj : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c δ = (p : ℤ_[p]) ^ j • y)
    (z : NHatP K 𝔞 p) : IsRegularP K 𝔞 p (δ + (p : ℤ_[p]) ^ (j + 1) • z) := by
  obtain ⟨c, hc⟩ := hj z
  have h := isRegularP_actN_unit K 𝔞 p ((isRegularP_iff K 𝔞 p δ).2 ⟨j, hj⟩) p (norm_p_lt_one p) c
  have e : actN K 𝔞 p (oneF K p + (p : ℤ_[p]) • c) δ = δ + (p : ℤ_[p]) ^ (j + 1) • z := by
    rw [actN_add_left, actN_oneF, actN_smul_left, hc, smul_smul, pow_succ']
  rwa [e] at h

/-- The set of regular elements is open. -/
theorem isOpen_regular : IsOpen {δ : NHatP K 𝔞 p | IsRegularP K 𝔞 p δ} := by
  rw [Metric.isOpen_iff]
  intro δ hδ
  obtain ⟨j, hj⟩ := (isRegularP_iff K 𝔞 p δ).1 hδ
  have ha : ((p : ℤ_[p]) ^ (j + 1)) ≠ 0 := pow_ne_zero _ (p_ne_zero p)
  refine ⟨‖(p : ℤ_[p]) ^ (j + 1)‖, norm_pos_iff.2 ha, fun δ' hδ' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hδ'
  obtain ⟨z, hz⟩ := exists_smul_of_norm_le p ha (δ' - δ) hδ'.le
  have : δ' = δ + (p : ℤ_[p]) ^ (j + 1) • z := by rw [← hz]; abel
  rw [Set.mem_ofPred_eq, this]
  exact isRegularP_add K 𝔞 p hj z

/-! ## The norm set is open -/

/-- If `δ₀ = N(x)` and `𝒪_{F,p} δ₀ ⊇ p^j 𝔫_{0,p}`, then `δ₀ + 4 p^{j+1} z` is a regular norm:
it is `N(f x)` with `f ∈ 1 + 2p 𝒪_{F,p}`. -/
theorem exists_norm_eq_add (x : AHatP K 𝔞 p) {j : ℕ}
    (hj : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p,
      actN K 𝔞 p c (normHatP K 𝔞 p x) = (p : ℤ_[p]) ^ j • y)
    (π : ℤ_[p]) (hπ : ‖π‖ < 1) (z : NHatP K 𝔞 p) :
    ∃ y : RF K p,
      normHatP K 𝔞 p (actA K 𝔞 p (oneF K p + (2 * π) • y) x)
        = normHatP K 𝔞 p x + (4 * π * (p : ℤ_[p]) ^ j) • z ∧
      IsRegularP K 𝔞 p (normHatP K 𝔞 p x + (4 * π * (p : ℤ_[p]) ^ j) • z) := by
  obtain ⟨c, hc⟩ := hj z
  obtain ⟨y, hy⟩ := exists_sq_eq K p π hπ c
  have e : actN K 𝔞 p (oneF K p + (4 * π) • c) (normHatP K 𝔞 p x)
      = normHatP K 𝔞 p x + (4 * π * (p : ℤ_[p]) ^ j) • z := by
    rw [actN_add_left, actN_oneF, actN_smul_left, hc, smul_smul]
  refine ⟨y, ?_, ?_⟩
  · rw [normHatP_actA, hy, e]
  · rw [← e]
    have h4 : ‖(4 * π : ℤ_[p])‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) hπ
    exact isRegularP_actN_unit K 𝔞 p ((isRegularP_iff K 𝔞 p _).2 ⟨j, hj⟩) _ h4 c

/-- **Lemma `cm:lem:local`(d), first half** (for the product over `v ∣ p`):
`N(𝔞_p) ∖ {δ : some δ_v = 0}` is open in `𝔫_{0,p}`. -/
theorem isOpen_normSetP : IsOpen (normSetP K 𝔞 p) := by
  rw [Metric.isOpen_iff]
  rintro δ ⟨⟨x, rfl⟩, hreg⟩
  obtain ⟨j, hj⟩ := (isRegularP_iff K 𝔞 p _).1 hreg
  have h4 : (4 : ℤ_[p]) ≠ 0 := by
    have : ((4 : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by norm_num)
    exact_mod_cast this
  have ha : (4 * (p : ℤ_[p]) * (p : ℤ_[p]) ^ j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 (p_ne_zero p)) (pow_ne_zero _ (p_ne_zero p))
  refine ⟨‖(4 * (p : ℤ_[p]) * (p : ℤ_[p]) ^ j)‖, norm_pos_iff.2 ha, fun δ' hδ' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hδ'
  obtain ⟨z, hz⟩ := exists_smul_of_norm_le p ha (δ' - normHatP K 𝔞 p x) hδ'.le
  have : δ' = normHatP K 𝔞 p x + (4 * (p : ℤ_[p]) * (p : ℤ_[p]) ^ j) • z := by rw [← hz]; abel
  obtain ⟨y, hy, hr⟩ := exists_norm_eq_add K 𝔞 p x hj p (norm_p_lt_one p) z
  rw [this]
  exact ⟨⟨_, hy⟩, hr⟩

/-- **`NormSetOpen`** (hypothesis (P) of `FibProps.lean`). -/
theorem normSetOpen : FibP.NormSetOpen K 𝔞 := fun p => by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact isOpen_normSetP K 𝔞 p

/-! ## A regular norm exists -/

omit hp in
/-- `𝔫₀ = 0` if `𝔞 = 0`. -/
theorem n0_eq_zero_of_eq_zero (h : 𝔞 = 0) : n0 K 𝔞 = 0 := by
  have hnum : (𝔞.num : Ideal (𝓞 K.K)) = ⊥ := by
    subst h
    exact FractionalIdeal.num_zero_eq (IsFractionRing.injective (𝓞 K.K) K.K)
  unfold n0
  rw [hnum]
  have h00 : relNormO K 0 = 0 := by
    apply RingOfIntegers.ext
    rw [coe_relNormO]
    simp
  have : relNormO K '' ((⊥ : Ideal (𝓞 K.K)) : Set (𝓞 K.K)) = {0} := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_bot, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl, rfl⟩
      exact h00
    · rintro rfl
      exact ⟨0, rfl, h00⟩
  rw [this, Ideal.span_singleton_eq_bot.2 rfl]
  simp

omit hp in
/-- For nonzero `ν₁ ∈ F` there is a nonzero integer `m` with `m 𝔫₀ ⊆ 𝒪_F ν₁`. -/
theorem exists_int_smul_subset {ν₁ : K.F} (hν₁ : ν₁ ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ ν ∈ n0 K 𝔞, ∃ a : 𝓞 K.F, (a : K.F) * ν₁ = (m : K.F) * ν := by
  obtain ⟨d, hd, hdI⟩ := (n0 K 𝔞).isFractional
  have hd0 : (algebraMap (𝓞 K.F) K.F d) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hd
    exact fun h => this ((IsFractionRing.injective (𝓞 K.F) K.F) (by rw [h, map_zero]))
  have halg : IsAlgebraic ℤ ((algebraMap (𝓞 K.F) K.F d * ν₁)⁻¹) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K.F).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨m, hm, ht⟩ := halg.exists_integral_multiple
  refine ⟨m, hm, fun ν hν => ?_⟩
  obtain ⟨b, hb⟩ := hdI ν hν
  refine ⟨⟨m • (algebraMap (𝓞 K.F) K.F d * ν₁)⁻¹, ht⟩ * b, ?_⟩
  have e1 : ((⟨m • (algebraMap (𝓞 K.F) K.F d * ν₁)⁻¹, ht⟩ * b : 𝓞 K.F) : K.F)
      = (m • (algebraMap (𝓞 K.F) K.F d * ν₁)⁻¹) * algebraMap (𝓞 K.F) K.F b := rfl
  rw [e1, hb, zsmul_eq_mul, Algebra.smul_def]
  field_simp

/-- There is `x ∈ 𝔞_p` such that `N(x)` is regular. -/
theorem exists_regular_norm : ∃ x : AHatP K 𝔞 p, IsRegularP K 𝔞 p (normHatP K 𝔞 p x) := by
  by_cases h0 : 𝔞 = 0
  · -- all spaces are points
    have key : ∀ w : K.F, w ∈ n0 K 𝔞 → w = 0 := by
      intro w hw
      rw [n0_eq_zero_of_eq_zero K 𝔞 h0] at hw
      exact (FractionalIdeal.mem_zero_iff _).1 hw
    have hsub : ∀ ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F), ν = 0 := fun ν =>
      Subtype.ext (key ν ν.2)
    refine ⟨0, isRegularP_of_smul K 𝔞 p (one_ne_zero) fun y => ⟨0, ?_⟩⟩
    have hy : ∀ w : NHatP K 𝔞 p, w = 0 := by
      intro w
      have hd := denseRange_dg p (basisN K 𝔞)
      have hcl : w ∈ closure (Set.range (dg p (basisN K 𝔞))) := hd w
      have hr : Set.range (dg p (basisN K 𝔞)) ⊆ {0} := by
        rintro _ ⟨ν, rfl⟩
        rw [hsub ν, dg_zero]; rfl
      have := closure_minimal hr isClosed_singleton hcl
      exact this
    rw [hy (actN K 𝔞 p 0 _), hy (1 • y)]
  · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ 𝔞, y ≠ 0 := by
      obtain ⟨x, hx, hxI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger h0
      exact ⟨_, hxI, fun h => hx ((IsFractionRing.injective (𝓞 K.K) K.K) (by rw [h, map_zero]))⟩
    have hν₁ : relNorm K y ≠ 0 := fun h => hy0 ((relNorm_eq_zero K).1 h)
    obtain ⟨m, hm, hmul⟩ := exists_int_smul_subset K 𝔞 hν₁
    let y' : (𝔞 : Submodule (𝓞 K.K) K.K) := ⟨y, hy⟩
    let ν₁ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) := ⟨relNorm K y, relNorm_mem_n0 K 𝔞 hy⟩
    have hN : normHatP K 𝔞 p (dg p (basisA K 𝔞) y') = dg p (basisN K 𝔞) ν₁ :=
      (normHatP_spec K 𝔞 p).2 y' ν₁ rfl
    refine ⟨dg p (basisA K 𝔞) y', ?_⟩
    rw [hN]
    have hm' : ((m : ℤ) : ℤ_[p]) ≠ 0 := by exact_mod_cast hm
    refine isRegularP_of_smul K 𝔞 p hm' fun w => ?_
    -- the set of `w` with `m w ∈ 𝒪_{F,p} ν₁` is closed and contains `𝔫₀`
    have hc : Continuous fun c : RF K p => actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁) :=
      cont_actN K 𝔞 p continuous_id continuous_const
    have hclosed : IsClosed {w : NHatP K 𝔞 p | ((m : ℤ) : ℤ_[p]) • w
        ∈ Set.range fun c : RF K p => actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁)} :=
      (isCompact_range hc).isClosed.preimage (continuous_const_smul _)
    have hsub : Set.range (dg p (basisN K 𝔞)) ⊆ {w : NHatP K 𝔞 p | ((m : ℤ) : ℤ_[p]) • w
        ∈ Set.range fun c : RF K p => actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁)} := by
      rintro _ ⟨ν, rfl⟩
      obtain ⟨a, ha⟩ := hmul ν ν.2
      refine ⟨dg p (basisF K) a, ?_⟩
      show actN K 𝔞 p (dg p (basisF K) a) (dg p (basisN K 𝔞) ν₁) = _
      rw [actN_diag, ← dg_zsmul]
      congr 1
      apply Subtype.ext
      show (((a • ν₁ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F)) = ((m • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F)
      have e2 : ((m • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F) = (m : K.F) * ν := by
        rw [← zsmul_eq_mul]; exact AddSubgroupClass.coe_zsmul ν m
      rw [Submodule.coe_smul, Algebra.smul_def, e2]
      exact ha
    obtain ⟨c, hc'⟩ := closure_minimal hsub hclosed (denseRange_dg p (basisN K 𝔞) w)
    exact ⟨c, hc'⟩

/-! ## The measure `𝗇_p` -/

instance instHaarNP : (haarNP K 𝔞 p).IsAddHaarMeasure := by unfold haarNP; infer_instance

theorem normSetP_nonempty : (normSetP K 𝔞 p).Nonempty := by
  obtain ⟨x, hx⟩ := exists_regular_norm K 𝔞 p
  exact ⟨_, ⟨x, rfl⟩, hx⟩

/-- `N(𝔞_p)` has positive Haar measure (Lemma `cm:lem:local`(a), qualitatively). -/
theorem haarNP_range_ne_zero : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≠ 0 := by
  have h1 : 0 < haarNP K 𝔞 p (normSetP K 𝔞 p) :=
    (isOpen_normSetP K 𝔞 p).measure_pos _ (normSetP_nonempty K 𝔞 p)
  exact (lt_of_lt_of_le h1 (measure_mono fun t ht => ht.1)).ne'

theorem haarNP_range_ne_top : haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) isCompact_univ.measure_lt_top).ne

/-- `𝗇_p` is the normalised restriction of the Haar measure to `N(𝔞_p)` (the fallback of
`toProb` is not used). -/
theorem snP_eq : snP K 𝔞 p = (haarNP K 𝔞 p (Set.range (normHatP K 𝔞 p)))⁻¹ •
    (haarNP K 𝔞 p).restrict (Set.range (normHatP K 𝔞 p)) := by
  unfold snP toProb
  rw [ite_eq_left]
  refine ⟨?_⟩
  rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
    ENNReal.inv_mul_cancel (haarNP_range_ne_zero K 𝔞 p) (haarNP_range_ne_top K 𝔞 p)]

/-! ## The elements that are not regular form a null set -/

section Null

/-- The matrix of multiplication by `c` on `𝒪_{F,p}`. -/
def Lmat (c : RF K p) : Matrix (IdxF K) (IdxF K) ℤ_[p] :=
  fun i k => ∑ j, (((basisF K).repr ((basisF K j) * (basisF K k)) i : ℤ) : ℤ_[p]) * c j

theorem mulF_eq_mulVec (c d : RF K p) : mulF K p c d = (Lmat K p c).mulVec d := by
  funext i
  simp only [mulF, bilExt, Matrix.mulVec, dotProduct, Lmat, Finset.sum_mul, LinearMap.mul_apply']
  rw [Finset.sum_comm]

theorem Lmat_add (c c' : RF K p) : Lmat K p (c + c') = Lmat K p c + Lmat K p c' := by
  funext i k
  simp only [Lmat, Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem Lmat_smul (s : ℤ_[p]) (c : RF K p) : Lmat K p (s • c) = s • Lmat K p c := by
  funext i k
  simp only [Lmat, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Lmat_oneF : Lmat K p (oneF K p) = 1 := by
  apply Matrix.mulVec_injective
  funext d
  rw [← mulF_eq_mulVec, oneF_mulF, Matrix.one_mulVec]

/-- `e h = det(e) · 1` for some `h` (the adjugate). -/
theorem exists_mulF_eq_det (e : RF K p) :
    ∃ h : RF K p, mulF K p e h = (Lmat K p e).det • oneF K p := by
  refine ⟨(Lmat K p e).adjugate.mulVec (oneF K p), ?_⟩
  rw [mulF_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- If `δ₁` is regular and `p^{j₁} δ = c δ₁`, then `δ + t δ₁` is regular unless `t p^{j₁}` is a
root of the characteristic polynomial of `-c`. -/
theorem isRegularP_add_smul {δ₁ δ : NHatP K 𝔞 p} {j₁ : ℕ}
    (hj₁ : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c δ₁ = (p : ℤ_[p]) ^ j₁ • y)
    {c : RF K p} (hc : actN K 𝔞 p c δ₁ = (p : ℤ_[p]) ^ j₁ • δ) (t : ℤ_[p])
    (ht : (-Lmat K p c).charpoly.eval (t * (p : ℤ_[p]) ^ j₁) ≠ 0) :
    IsRegularP K 𝔞 p (δ + t • δ₁) := by
  set e : RF K p := c + (t * (p : ℤ_[p]) ^ j₁) • oneF K p with he
  have hdet : (Lmat K p e).det ≠ 0 := by
    have : Lmat K p e = Matrix.scalar (IdxF K) (t * (p : ℤ_[p]) ^ j₁) - (-Lmat K p c) := by
      rw [he, Lmat_add, Lmat_smul, Lmat_oneF, sub_neg_eq_add, add_comm]
      congr 1
      ext i k
      simp [Matrix.scalar, Matrix.diagonal, Matrix.one_apply]
    rw [this, ← Matrix.eval_charpoly]
    exact ht
  obtain ⟨h, hh⟩ := exists_mulF_eq_det K p e
  have hpj : ((p : ℤ_[p]) ^ j₁) ≠ 0 := pow_ne_zero _ (p_ne_zero p)
  have hact : actN K 𝔞 p e δ₁ = (p : ℤ_[p]) ^ j₁ • (δ + t • δ₁) := by
    rw [he, actN_add_left, actN_smul_left, actN_oneF, hc, smul_add, smul_smul, mul_comm]
  refine isRegularP_of_smul K 𝔞 p hdet fun z => ?_
  obtain ⟨c', hc'⟩ := hj₁ z
  refine ⟨mulF K p c' h, ?_⟩
  apply smul_right_injective_pi p hpj
  rw [← actN_smul_right, ← hact, ← actN_mulF, mulF_assoc, mulF_comm K p h e, hh, mulF_smul_right,
    mulF_oneF, actN_smul_left, hc', smul_smul, smul_smul, mul_comm]

instance instNeBotPadicInt' : (𝓝[≠] (0 : ℤ_[p])).NeBot := by
  have h1 : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p)
  have h2 : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => pow_ne_zero n (p_ne_zero p)⟩
  exact h2.neBot

/-- The Haar measure of `ℤ_p`. -/
def haarZ : Measure ℤ_[p] := Measure.addHaarMeasure ⊤

instance : (haarZ p).IsAddHaarMeasure := by unfold haarZ; infer_instance

instance : IsProbabilityMeasure (haarZ p) := ⟨by unfold haarZ; exact Measure.addHaarMeasure_self⟩

instance : IsProbabilityMeasure (haarNP K 𝔞 p) :=
  ⟨by unfold haarNP; exact Measure.addHaarMeasure_self⟩

/-- A measurable set that meets every line in the direction `δ₁` in a null set is a null set. -/
theorem haarNP_null_of_lines {S : Set (NHatP K 𝔞 p)} (hS : MeasurableSet S) (δ₁ : NHatP K 𝔞 p)
    (h : ∀ δ, haarZ p {t : ℤ_[p] | δ + t • δ₁ ∈ S} = 0) : haarNP K 𝔞 p S = 0 := by
  let E : Set (NHatP K 𝔞 p × ℤ_[p]) := {q | q.1 + q.2 • δ₁ ∈ S}
  have hcont : Continuous fun q : NHatP K 𝔞 p × ℤ_[p] => q.1 + q.2 • δ₁ := by fun_prop
  have hE : MeasurableSet E := hS.preimage hcont.measurable
  have h1 : ((haarNP K 𝔞 p).prod (haarZ p)) E = 0 := by
    rw [Measure.prod_apply hE]
    have : ∀ δ, haarZ p (Prod.mk δ ⁻¹' E) = 0 := fun δ => h δ
    simp [this]
  have h2 : ((haarNP K 𝔞 p).prod (haarZ p)) E = haarNP K 𝔞 p S := by
    rw [Measure.prod_apply_symm hE]
    have : ∀ t, haarNP K 𝔞 p ((fun δ => (δ, t)) ⁻¹' E) = haarNP K 𝔞 p S := fun t =>
      measure_preimage_add_right (haarNP K 𝔞 p) (t • δ₁) S
    simp [this]
  rw [← h2, h1]

/-- **The set of elements that are not regular is a Haar null set.** -/
theorem haarNP_not_regular : haarNP K 𝔞 p {δ : NHatP K 𝔞 p | ¬ IsRegularP K 𝔞 p δ} = 0 := by
  obtain ⟨x, hx⟩ := exists_regular_norm K 𝔞 p
  obtain ⟨j₁, hj₁⟩ := (isRegularP_iff K 𝔞 p _).1 hx
  refine haarNP_null_of_lines K 𝔞 p (isOpen_regular K 𝔞 p).isClosed_compl.measurableSet
    (normHatP K 𝔞 p x) fun δ => ?_
  classical
  obtain ⟨c, hc⟩ := hj₁ δ
  set P := (-Lmat K p c).charpoly with hP
  have hP0 : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hfin : {t : ℤ_[p] | δ + t • normHatP K 𝔞 p x ∈ {δ | ¬ IsRegularP K 𝔞 p δ}}.Finite := by
    refine Set.Finite.subset (Set.Finite.preimage (f := fun t : ℤ_[p] => t * (p : ℤ_[p]) ^ j₁)
      ?_ (P.roots.toFinset.finite_toSet)) ?_
    · intro t _ t' _ htt
      exact mul_right_cancel₀ (pow_ne_zero _ (p_ne_zero p)) htt
    · intro t ht
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hP0]
      by_contra hne
      exact ht (isRegularP_add_smul K 𝔞 p hj₁ hc t hne)
  exact hfin.measure_zero _

end Null

/-- **Lemma `cm:lem:local`(d), second half** (for the product over `v ∣ p`): `𝗇_p` is carried
by `N(𝔞_p) ∖ {δ : some δ_v = 0}`. -/
theorem snP_compl_normSetP : snP K 𝔞 p (normSetP K 𝔞 p)ᶜ = 0 := by
  rw [snP_eq, smul_apply,
    Measure.restrict_apply (isOpen_normSetP K 𝔞 p).measurableSet.compl, smul_eq_mul]
  have : (normSetP K 𝔞 p)ᶜ ∩ Set.range (normHatP K 𝔞 p) ⊆ {δ | ¬ IsRegularP K 𝔞 p δ} := by
    rintro t ⟨h1, h2⟩ h3
    exact h1 ⟨h2, h3⟩
  rw [measure_mono_null this (haarNP_not_regular K 𝔞 p), mul_zero]

/-- **`RegularAE`** (hypothesis (P) of `FibPropN.lean`). -/
theorem regularAE : FibN.RegularAE K 𝔞 := fun p => by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact snP_compl_normSetP K 𝔞 p

end
end Loc
end PartIV
end ArithmeticRigidity
