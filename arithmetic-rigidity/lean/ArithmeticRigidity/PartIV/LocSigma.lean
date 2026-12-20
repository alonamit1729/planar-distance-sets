/-
# Part IV, local theory at the finite places: the local step of Lemma `fibreprops`(c)

Paper: `hexagon/part3.tex`, proof of Lemma `cm:lem:fibreprops`(c) (lines 1274-1281): "if `v ∣ M`
and `δ'_v/δ_v = N(u)` with `u ∈ 1 + M𝒪_{K,v}`, then multiplication by `u` maps
`N⁻¹(δ_v) ∩ 𝔞_v` onto `N⁻¹(δ'_v) ∩ 𝔞_v`, orbit to orbit, commutes with `𝒪¹_{K,v}`, and is the
identity on `𝔞_v/M𝔞_v`; so `σ_{v,δ_v}` and `σ_{v,δ'_v}` have the same image in `𝔞_v/M𝔞_v`.
The group `N(1 + M𝒪_{K,v})` is open in `𝒪_v^×`."

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `sigmaP_scale`: if `f ∈ 𝒪_{F,p}` is a unit, then multiplication by `f` on `𝔞_p` carries
  `σ_{p,δ}` to `σ_{p,f²δ}` (for every `δ`; no regularity is needed).
* **`sigmaLocMap : FibP.SigmaLocMap K 𝔞`** (hypothesis (P) of `FibProps.lean`): for `p ∣ M` and
  `δ₀` regular with `𝒪_{F,p} δ₀ ⊇ p^j 𝔫_{0,p}`, every `δ ∈ δ₀ + 4M p^j 𝔫_{0,p}` is `f² δ₀` with
  `f ∈ 1 + 2M 𝒪_{F,p}`.

## ISSUES

1. **Paper, proof of `cm:lem:fibreprops`(c)**: "the continuous image of a compact open subgroup
   of `𝒪_{K,v}^×` under a homomorphism with open image is open". The statement used is that
   `N(1 + M𝒪_{K,v})` is open in `𝒪_v^×`; it is true, but the reason given is not a proof (a
   continuous homomorphism with open image need not be an open map without an argument such
   as: `N(𝒪_{K,v}^×)` is compact, so the open mapping theorem for σ-compact groups applies, or
   finite index of `1 + M𝒪_{K,v}` in `𝒪_{K,v}^×`). The formal proof uses the direct argument:
   `N(1 + M𝒪_{K,v}) ⊇ (1 + 2M𝒪_v)² = 1 + 4M𝒪_v` for `v ∣ M`. Suggest replacing the sentence by
   "`N(1 + M𝒪_{K,v})` contains the squares of `1 + M𝒪_v`, an open subgroup of `𝒪_v^×`".
-/
import ArithmeticRigidity.PartIV.LocOrbit

open NumberField MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
set_option linter.unusedSectionVars false
open PartIII FibAd PartII.Fibres
attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}
variable {p : ℕ} [hp : Fact p.Prime]

/-- The elements of `U1P` commute with `𝒪_{F,p}`. -/
theorem U1P_commute_F {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) (c : RF K p)
    (x : AHatP K 𝔞 p) : u (actA K 𝔞 p c x) = actA K 𝔞 p c (u x) := by
  obtain ⟨hu1, -, hu3, -⟩ := hu
  have := ext_dense₁ p (basisF K) (f := fun c : RF K p => u (actA K 𝔞 p c x))
    (g := fun c : RF K p => actA K 𝔞 p c (u x))
    (hu1.comp (cont_actA K 𝔞 p continuous_id continuous_const))
    (cont_actA K 𝔞 p continuous_id continuous_const) fun a' => by
      show u (actA K 𝔞 p (dg p (basisF K) a') x) = actA K 𝔞 p (dg p (basisF K) a') (u x)
      rw [← mulHatP_eq_actA, ← mulHatP_eq_actA, hu3]
  exact congrFun this c

variable (K 𝔞 p)

/-- Multiplication by a unit `f` of `𝒪_{F,p}` (with inverse `h`) on `𝔞_p`. -/
def scaleA (f h : RF K p) (hhf : mulF K p h f = oneF K p) : AHatP K 𝔞 p ≃ₜ AHatP K 𝔞 p where
  toFun := actA K 𝔞 p f
  invFun := actA K 𝔞 p h
  left_inv x := by rw [← actA_mulF, hhf, actA_oneF]
  right_inv x := by rw [← actA_mulF, mulF_comm, hhf, actA_oneF]
  continuous_toFun := cont_actA K 𝔞 p continuous_const continuous_id
  continuous_invFun := cont_actA K 𝔞 p continuous_const continuous_id

variable {K 𝔞 p}

section Scale

variable (f h : RF K p) (hhf : mulF K p h f = oneF K p)

theorem scaleA_apply (x : AHatP K 𝔞 p) : scaleA K 𝔞 p f h hhf x = actA K 𝔞 p f x := rfl

theorem scaleA_symm_apply (x : AHatP K 𝔞 p) :
    (scaleA K 𝔞 p f h hhf).symm x = actA K 𝔞 p h x := rfl

theorem scaleA_comm {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) (x : AHatP K 𝔞 p) :
    scaleA K 𝔞 p f h hhf (u x) = u (scaleA K 𝔞 p f h hhf x) := by
  rw [scaleA_apply, scaleA_apply, U1P_commute_F hu]

theorem normHatP_scaleA (x : AHatP K 𝔞 p) :
    normHatP K 𝔞 p (scaleA K 𝔞 p f h hhf x)
      = actN K 𝔞 p (mulF K p f f) (normHatP K 𝔞 p x) := by
  rw [scaleA_apply, normHatP_actA]

theorem normHatP_scaleA_symm (x : AHatP K 𝔞 p) :
    normHatP K 𝔞 p ((scaleA K 𝔞 p f h hhf).symm x)
      = actN K 𝔞 p (mulF K p h h) (normHatP K 𝔞 p x) := by
  rw [scaleA_symm_apply, normHatP_actA]

include hhf in
theorem actN_inv_sq (w : NHatP K 𝔞 p) :
    actN K 𝔞 p (mulF K p h h) (actN K 𝔞 p (mulF K p f f) w) = w := by
  have e : ∀ w : NHatP K 𝔞 p, actN K 𝔞 p h (actN K 𝔞 p f w) = w := fun w => by
    rw [← actN_mulF, hhf, actN_oneF]
  rw [actN_mulF, actN_mulF, e, e]

theorem orbitP_scaleA (x : AHatP K 𝔞 p) :
    orbitP K 𝔞 p (scaleA K 𝔞 p f h hhf x) = scaleA K 𝔞 p f h hhf '' orbitP K 𝔞 p x := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u x, ⟨u, hu, rfl⟩, scaleA_comm f h hhf hu x⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, scaleA_comm f h hhf hu x⟩

theorem orbitsP_scaleA (δ : NHatP K 𝔞 p) :
    orbitsP K 𝔞 p (actN K 𝔞 p (mulF K p f f) δ)
      = Set.image (scaleA K 𝔞 p f h hhf) '' orbitsP K 𝔞 p δ := by
  ext o
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨orbitP K 𝔞 p ((scaleA K 𝔞 p f h hhf).symm x'),
      ⟨(scaleA K 𝔞 p f h hhf).symm x', ?_, rfl⟩, ?_⟩
    · rw [normHatP_scaleA_symm, hx', actN_inv_sq f h hhf]
    · rw [← orbitP_scaleA, Homeomorph.apply_symm_apply]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨scaleA K 𝔞 p f h hhf x, by rw [normHatP_scaleA, hx], (orbitP_scaleA f h hhf x).symm⟩

theorem isInvProbP_scaleA {o : Set (AHatP K 𝔞 p)} {μ : Measure (AHatP K 𝔞 p)}
    (hμ : IsInvProbP K 𝔞 p o μ) :
    IsInvProbP K 𝔞 p (scaleA K 𝔞 p f h hhf '' o) (μ.map (scaleA K 𝔞 p f h hhf)) := by
  have := hμ.1
  have hsm : Measurable (scaleA K 𝔞 p f h hhf) := (scaleA K 𝔞 p f h hhf).continuous.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 hμ.1, ?_, ?_⟩
  · have : (μ.map (scaleA K 𝔞 p f h hhf)) (scaleA K 𝔞 p f h hhf '' o)ᶜ
        = μ (scaleA K 𝔞 p f h hhf ⁻¹' (scaleA K 𝔞 p f h hhf '' o)ᶜ) :=
      (scaleA K 𝔞 p f h hhf).toMeasurableEquiv.map_apply _
    rw [this, Set.preimage_compl, Set.preimage_image_eq _ (scaleA K 𝔞 p f h hhf).injective]
    exact hμ.2.1
  · intro u hu
    rw [Measure.map_map hu.1.measurable hsm]
    have : u ∘ scaleA K 𝔞 p f h hhf = scaleA K 𝔞 p f h hhf ∘ u := by
      funext x; exact (scaleA_comm f h hhf hu x).symm
    rw [this, ← Measure.map_map hsm hu.1.measurable, hμ.2.2 u hu]

theorem orbitMeasureP_scaleA (x : AHatP K 𝔞 p) :
    orbitMeasureP K 𝔞 p (scaleA K 𝔞 p f h hhf '' orbitP K 𝔞 p x)
      = (orbitMeasureP K 𝔞 p (orbitP K 𝔞 p x)).map (scaleA K 𝔞 p f h hhf) := by
  have h1 := isInvProbP_scaleA f h hhf (isInvProbP_orbitHaar x)
  rw [← orbitP_scaleA] at h1 ⊢
  rw [orbitMeasureP_orbitP, orbitMeasureP_orbitP]
  exact isInvProbP_unique (isInvProbP_orbitHaar _) h1

/-- `Measure.map` of a measurable equivalence, as an additive equivalence. -/
def mapAddEquiv' {α : Type*} [MeasurableSpace α] (f : α ≃ᵐ α) : Measure α ≃+ Measure α where
  toFun μ := μ.map f
  invFun μ := μ.map f.symm
  left_inv μ := by simp [Measure.map_map f.symm.measurable f.measurable]
  right_inv μ := by simp [Measure.map_map f.measurable f.symm.measurable]
  map_add' μ ν := Measure.map_add μ ν f.measurable

theorem toProb_map' {α : Type*} [MeasurableSpace α] [Zero α] [MeasurableSingletonClass α]
    (f : α ≃ᵐ α) (hf0 : f 0 = 0) (m : Measure α) : toProb (m.map f) = (toProb m).map f := by
  unfold toProb
  have hiff := Measure.isProbabilityMeasure_map_iff (μ := m) f.measurable.aemeasurable
  by_cases h : IsProbabilityMeasure m
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.1 h')), Measure.map_dirac' f.measurable,
      hf0]

/-- Multiplication by a unit `f` of `𝒪_{F,p}` carries `σ_{p,δ}` to `σ_{p,f²δ}`. -/
theorem sigmaP_scale (δ : NHatP K 𝔞 p) :
    sigmaP K 𝔞 p (actN K 𝔞 p (mulF K p f f) δ)
      = (sigmaP K 𝔞 p δ).map (scaleA K 𝔞 p f h hhf) := by
  have hinj : Function.Injective (Set.image (scaleA K 𝔞 p f h hhf)) :=
    Set.image_injective.2 (scaleA K 𝔞 p f h hhf).injective
  unfold sigmaP
  rw [orbitsP_scaleA f h hhf, Set.ncard_image_of_injective _ hinj, finsum_mem_image hinj.injOn]
  have h1 : ∑ᶠ o ∈ orbitsP K 𝔞 p δ, orbitMeasureP K 𝔞 p (scaleA K 𝔞 p f h hhf '' o)
      = ∑ᶠ o ∈ orbitsP K 𝔞 p δ, mapAddEquiv' (scaleA K 𝔞 p f h hhf).toMeasurableEquiv
          (orbitMeasureP K 𝔞 p o) := by
    refine finsum_mem_congr rfl ?_
    rintro _ ⟨x, -, rfl⟩
    exact orbitMeasureP_scaleA f h hhf x
  have h2 : ∑ᶠ o ∈ orbitsP K 𝔞 p δ, mapAddEquiv' (scaleA K 𝔞 p f h hhf).toMeasurableEquiv
        (orbitMeasureP K 𝔞 p o)
      = mapAddEquiv' (scaleA K 𝔞 p f h hhf).toMeasurableEquiv
          (∑ᶠ o ∈ orbitsP K 𝔞 p δ, orbitMeasureP K 𝔞 p o) := by
    rw [AddEquiv.map_finsum]
    exact finsum_congr fun o => (AddEquiv.map_finsum _ _).symm
  rw [h1, h2]
  have h3 : ∀ m : Measure (AHatP K 𝔞 p),
      mapAddEquiv' (scaleA K 𝔞 p f h hhf).toMeasurableEquiv m
        = m.map (scaleA K 𝔞 p f h hhf).toMeasurableEquiv := fun _ => rfl
  rw [h3, ← Measure.map_smul _ (scaleA K 𝔞 p f h hhf).toMeasurableEquiv.measurable.aemeasurable,
    toProb_map' _ (by
      show actA K 𝔞 p f 0 = 0
      exact bilExt_zero_right p _ _ _ _ _)]
  rfl

end Scale

/-- If `𝒪_{F,p} δ₀ ⊇ p^j 𝔫_{0,p}`, then `δ₀ + 4π p^j z = f² δ₀` with `f = 1 + 2π y`
(`π ∈ pℤ_p`). -/
theorem exists_sq_actN {δ₀ : NHatP K 𝔞 p} {j : ℕ}
    (hj : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c δ₀ = (p : ℤ_[p]) ^ j • y)
    (π : ℤ_[p]) (hπ : ‖π‖ < 1) (z : NHatP K 𝔞 p) :
    ∃ y : RF K p,
      actN K 𝔞 p (mulF K p (oneF K p + (2 * π) • y) (oneF K p + (2 * π) • y)) δ₀
        = δ₀ + (4 * π * (p : ℤ_[p]) ^ j) • z := by
  obtain ⟨c, hc⟩ := hj z
  obtain ⟨y, hy⟩ := exists_sq_eq K p π hπ c
  refine ⟨y, ?_⟩
  rw [hy, actN_add_left, actN_oneF, actN_smul_left, hc, smul_smul]

variable (K 𝔞)

/-- **`SigmaLocMap`** (hypothesis (P) of `FibProps.lean`): the local step of the proof of
Lemma `cm:lem:fibreprops`(c). -/
theorem sigmaLocMap : FibP.SigmaLocMap K 𝔞 := by
  intro M hM p hpM δ₀ hδ₀
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨j, hj⟩ := (isRegularP_iff K 𝔞 p δ₀).1 hδ₀.2
  have hπ : ‖((M : ℕ) : ℤ_[(p : ℕ)])‖ < 1 := by
    obtain ⟨k, hk⟩ := hpM
    rw [hk, Nat.cast_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _))
      (norm_p_lt_one (p : ℕ))
  have hM0 : ((M : ℕ) : ℤ_[(p : ℕ)]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h4 : (4 : ℤ_[(p : ℕ)]) ≠ 0 := by
    have : ((4 : ℕ) : ℤ_[(p : ℕ)]) ≠ 0 := Nat.cast_ne_zero.2 (by norm_num)
    exact_mod_cast this
  have ha : (4 * ((M : ℕ) : ℤ_[(p : ℕ)]) * ((p : ℕ) : ℤ_[(p : ℕ)]) ^ j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hM0) (pow_p_ne_zero (p : ℕ) j)
  refine ⟨Metric.ball δ₀ ‖(4 * ((M : ℕ) : ℤ_[(p : ℕ)]) * ((p : ℕ) : ℤ_[(p : ℕ)]) ^ j)‖,
    Metric.isOpen_ball, Metric.mem_ball_self (norm_pos_iff.2 ha), fun δ hδ => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hδ
  obtain ⟨z, hz⟩ := exists_smul_of_norm_le (p : ℕ) ha (δ - δ₀) hδ.le
  have hδeq : δ = δ₀ + (4 * ((M : ℕ) : ℤ_[(p : ℕ)]) * ((p : ℕ) : ℤ_[(p : ℕ)]) ^ j) • z := by
    rw [← hz]; abel
  obtain ⟨y, hy⟩ := exists_sq_actN hj _ hπ z
  have h2π : ‖(2 * ((M : ℕ) : ℤ_[(p : ℕ)]))‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) hπ
  obtain ⟨h, hh⟩ := exists_inv K (p : ℕ) _ h2π y
  refine ⟨scaleA K 𝔞 (p : ℕ) _ h hh, (scaleA K 𝔞 (p : ℕ) _ h hh).continuous.measurable,
    fun x => ⟨(2 : ℤ_[(p : ℕ)]) • actA K 𝔞 (p : ℕ) y x, ?_⟩, ?_⟩
  · rw [scaleA_apply, actA_add_left, actA_oneF, actA_smul_left, ← Nat.cast_smul_eq_nsmul ℤ_[(p : ℕ)],
      smul_smul, mul_comm]
  · rw [hδeq, ← hy]
    exact sigmaP_scale _ h hh δ₀

end
end Loc
end PartIV
end ArithmeticRigidity
