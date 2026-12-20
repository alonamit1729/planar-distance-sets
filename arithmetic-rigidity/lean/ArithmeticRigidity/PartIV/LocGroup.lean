/-
# Part IV, local theory at the finite places: `𝒪¹_{K,p}` is a compact group; orbit measures exist

Paper: `hexagon/part3.tex`, Definition `cm:def:local` (`𝒪¹_{K,v}`), Definition `cm:def:fibre`
("the `𝒪¹_{K,v}`-invariant probability measures on the orbits of `𝒪¹_{K,v}`").

`SettingAdelic.lean` models `𝒪¹_{K,p} = ∏_{v ∣ p} 𝒪¹_{K,v}` by the *set* `U1P` of continuous
additive maps of `𝔞_p` that commute with `𝒪_K` and preserve the norm, and characterises the
orbit measure as "the invariant probability measure, `0` if there is none". Here:

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `exists_inverse_U1P`: every `u ∈ U1P` is bijective and its inverse is in `U1P`; so `U1P` is a
  group under composition. (Proof: `u` is `ℤ_p`-linear, given by a matrix `M`; by
  `Base.U1P_quasi_surjective` all powers satisfy `M^k V_k = m³`, so `|det M|^k ≥ |m|^{3n}` for
  all `k`, hence `det M` is a unit.)
* `GU`: the closed subgroup of `GL(𝔞_p)` of the matrices in `U1P`; it is compact, and
  `mem_orbitP_iff`: the orbits of `U1P` are the orbits of `GU`.
* `orbitHaar x`: the image of the Haar probability measure of `GU` under `g ↦ g x`;
  **`isInvProbP_orbitHaar`**: it is an invariant probability measure carried by the orbit of `x`
  (existence of the orbit measure, for every `x ∈ 𝔞_p`).
* `orbitHaar_pos`: it charges every open set that meets the orbit.
* `isClosed_orbitP`, `orbitP_eq_of_mem`: orbits are closed, and they are equivalence classes.
-/
import ArithmeticRigidity.PartIV.LocUnits

open NumberField MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
set_option linter.unusedSectionVars false
open PartIII FibAd PartII.Fibres
attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
variable (p : ℕ) [hp : Fact p.Prime]

/-! ## The trivial case `𝔞 = 0` -/

theorem isEmpty_IdxA (h0 : 𝔞 = 0) : IsEmpty (IdxA K 𝔞) := by
  have key : ∀ w : K.K, w ∈ 𝔞 → w = 0 := by
    intro w hw
    rw [h0] at hw
    exact (FractionalIdeal.mem_zero_iff _).1 hw
  refine ⟨fun i => ?_⟩
  have h1 : (basisA K 𝔞 i : (𝔞 : Submodule (𝓞 K.K) K.K)) = 0 := Subtype.ext (key _ (basisA K 𝔞 i).2)
  exact (basisA K 𝔞).ne_zero i h1

/-! ## Matrices -/

/-- `M` (acting on `𝔞_p = ℤ_p^{2g}`) belongs to `U1P`. -/
def IsU (M : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]) : Prop :=
  (fun x : AHatP K 𝔞 p => M.mulVec x) ∈ U1P K 𝔞 p

variable {K 𝔞 p}

theorem isU_one : IsU K 𝔞 p 1 := by
  have : (fun x : AHatP K 𝔞 p => (1 : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]).mulVec x)
      = fun x => x := by
    funext x; rw [Matrix.one_mulVec]
  unfold IsU
  rw [this]
  exact id_mem_U1P K 𝔞 p

theorem IsU.mul {M N : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]} (hM : IsU K 𝔞 p M)
    (hN : IsU K 𝔞 p N) : IsU K 𝔞 p (M * N) := by
  have : (fun x : AHatP K 𝔞 p => (M * N).mulVec x) = fun x => M.mulVec (N.mulVec x) := by
    funext x; rw [Matrix.mulVec_mulVec]
  unfold IsU
  rw [this]
  exact comp_mem_U1P hM hN

theorem IsU.pow {M : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]} (hM : IsU K 𝔞 p M) (k : ℕ) :
    IsU K 𝔞 p (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isU_one
  | succ k ih => rw [pow_succ]; exact ih.mul hM

/-- Every element of `U1P` is given by a matrix. -/
theorem exists_matrix {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) :
    ∃ M : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p], ∀ x, M.mulVec x = u x := by
  let L : (IdxA K 𝔞 → ℤ_[p]) →ₗ[ℤ_[p]] (IdxA K 𝔞 → ℤ_[p]) :=
    { toFun := u
      map_add' := hu.2.1
      map_smul' := fun s x => U1P_smul hu s x }
  refine ⟨LinearMap.toMatrix' L, fun x => ?_⟩
  rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  rfl

/-- The determinant of a matrix in `U1P` is a unit. -/
theorem IsU.isUnit_det {M : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]} (hM : IsU K 𝔞 p M) :
    IsUnit M.det := by
  by_cases h0 : 𝔞 = 0
  · have := isEmpty_IdxA K 𝔞 h0
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  obtain ⟨x₁, m, B⟩ := exists_base K 𝔞 p h0
  set E : ℤ_[p] := m ^ 2 * m with hE
  have hE0 : E ≠ 0 := mul_ne_zero (pow_ne_zero _ B.ne) B.ne
  have hV : ∀ k : ℕ, ∃ V : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p], M ^ k * V = E • 1 := by
    intro k
    have hk := hM.pow k
    choose w hw using fun i : IdxA K 𝔞 => B.U1P_quasi_surjective hk (Pi.single i 1)
    refine ⟨Matrix.of fun r i => w i r, ?_⟩
    ext r i
    have h1 := congrFun (hw i) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [h1]
  have hbound : ∀ k : ℕ, ‖E‖ ^ Fintype.card (IdxA K 𝔞) ≤ ‖M.det‖ ^ k := by
    intro k
    obtain ⟨V, hV⟩ := hV k
    have h1 := congrArg Matrix.det hV
    rw [Matrix.det_mul, Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_pow, norm_pow] at h2
    rw [← h2]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)
  rw [PadicInt.isUnit_iff]
  by_contra hne
  have hlt : ‖M.det‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
  have hpos : 0 < ‖E‖ ^ Fintype.card (IdxA K 𝔞) := pow_pos (norm_pos_iff.2 hE0) _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hlt
  exact absurd (hbound k) (not_le.2 hk)

theorem mulVec_inv_mulVec {M : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]} (hM : IsUnit M.det)
    (x : AHatP K 𝔞 p) : M⁻¹.mulVec (M.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]

theorem mulVec_mulVec_inv {M : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]} (hM : IsUnit M.det)
    (x : AHatP K 𝔞 p) : M.mulVec (M⁻¹.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]

/-- The inverse of a matrix in `U1P` is in `U1P`. -/
theorem IsU.inv {M : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]} (hM : IsU K 𝔞 p M) :
    IsU K 𝔞 p M⁻¹ := by
  have hdet := hM.isUnit_det
  have hinj : Function.Injective fun x : AHatP K 𝔞 p => M.mulVec x := by
    intro x y hxy
    have := congrArg (fun z => M⁻¹.mulVec z) hxy
    simpa only [mulVec_inv_mulVec hdet] using this
  obtain ⟨-, -, h3, h4⟩ := hM
  have h3' : ∀ (a : 𝓞 K.K) (x : AHatP K 𝔞 p),
      M.mulVec (mulHatP K 𝔞 p a x) = mulHatP K 𝔞 p a (M.mulVec x) := h3
  have h4' : ∀ x : AHatP K 𝔞 p, normHatP K 𝔞 p (M.mulVec x) = normHatP K 𝔞 p x := h4
  refine ⟨continuous_const.matrix_mulVec continuous_id, fun x y => Matrix.mulVec_add _ x y,
    fun a x => ?_, fun x => ?_⟩
  · apply hinj
    show M.mulVec (M⁻¹.mulVec (mulHatP K 𝔞 p a x)) = M.mulVec (mulHatP K 𝔞 p a (M⁻¹.mulVec x))
    rw [mulVec_mulVec_inv hdet, h3' a (M⁻¹.mulVec x), mulVec_mulVec_inv hdet]
  · have := h4' (M⁻¹.mulVec x)
    rw [mulVec_mulVec_inv hdet] at this
    exact this.symm

/-- **`U1P` is a group**: every `u ∈ U1P` has a two-sided inverse in `U1P`. -/
theorem exists_inverse_U1P {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) :
    ∃ v ∈ U1P K 𝔞 p, (∀ x, v (u x) = x) ∧ ∀ x, u (v x) = x := by
  obtain ⟨M, hMu⟩ := exists_matrix hu
  have hM : IsU K 𝔞 p M := by
    have : (fun x : AHatP K 𝔞 p => M.mulVec x) = u := funext hMu
    unfold IsU; rw [this]; exact hu
  refine ⟨fun x => M⁻¹.mulVec x, hM.inv, fun x => ?_, fun x => ?_⟩
  · show M⁻¹.mulVec (u x) = x
    rw [← hMu, mulVec_inv_mulVec hM.isUnit_det]
  · show u (M⁻¹.mulVec x) = x
    rw [← hMu, mulVec_mulVec_inv hM.isUnit_det]

/-! ## Orbits are equivalence classes -/

theorem mem_orbitP_self (x : AHatP K 𝔞 p) : x ∈ orbitP K 𝔞 p x := ⟨_, id_mem_U1P K 𝔞 p, rfl⟩

theorem normHatP_of_mem_orbitP {x y : AHatP K 𝔞 p} (h : y ∈ orbitP K 𝔞 p x) :
    normHatP K 𝔞 p y = normHatP K 𝔞 p x := by
  obtain ⟨u, hu, rfl⟩ := h
  exact hu.2.2.2 x

theorem orbitP_subset {x y : AHatP K 𝔞 p} (h : y ∈ orbitP K 𝔞 p x) :
    orbitP K 𝔞 p y ⊆ orbitP K 𝔞 p x := by
  obtain ⟨u, hu, rfl⟩ := h
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, comp_mem_U1P hv hu, rfl⟩

theorem mem_orbitP_symm {x y : AHatP K 𝔞 p} (h : y ∈ orbitP K 𝔞 p x) : x ∈ orbitP K 𝔞 p y := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, hvu, -⟩ := exists_inverse_U1P hu
  exact ⟨v, hv, (hvu x).symm⟩

theorem orbitP_eq_of_mem {x y : AHatP K 𝔞 p} (h : y ∈ orbitP K 𝔞 p x) :
    orbitP K 𝔞 p y = orbitP K 𝔞 p x :=
  Set.Subset.antisymm (orbitP_subset h) (orbitP_subset (mem_orbitP_symm h))

/-! ## The compact group -/

variable (K 𝔞 p)

/-- The group `𝒪¹_{K,p}`, as the group of the invertible matrices that belong to `U1P`. -/
def GU : Subgroup (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ where
  carrier := {g | IsU K 𝔞 p (g : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])}
  mul_mem' := fun {a b} ha hb => by
    show IsU K 𝔞 p ((a * b : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) :
      Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])
    rw [Units.val_mul]; exact IsU.mul ha hb
  one_mem' := by
    show IsU K 𝔞 p ((1 : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) :
      Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])
    rw [Units.val_one]; exact isU_one
  inv_mem' := fun {a} ha => by
    show IsU K 𝔞 p ((a⁻¹ : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) :
      Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])
    rw [Matrix.coe_units_inv]; exact IsU.inv ha

theorem continuous_units_mulVec (x : AHatP K 𝔞 p) :
    Continuous fun g : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ =>
      (g : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]).mulVec x :=
  Units.continuous_val.matrix_mulVec continuous_const

theorem isClosed_GU : IsClosed (GU K 𝔞 p : Set (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) := by
  have : (GU K 𝔞 p : Set (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ)
      = (⋂ (a : 𝓞 K.K) (x : AHatP K 𝔞 p), {g : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ |
          (g : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]).mulVec (mulHatP K 𝔞 p a x)
            = mulHatP K 𝔞 p a ((g : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]).mulVec x)})
        ∩ ⋂ x : AHatP K 𝔞 p, {g : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ |
          normHatP K 𝔞 p ((g : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]).mulVec x)
            = normHatP K 𝔞 p x} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hg
      exact ⟨fun a x => hg.2.2.1 a x, fun x => hg.2.2.2 x⟩
    · rintro ⟨h1, h2⟩
      exact ⟨continuous_const.matrix_mulVec continuous_id, fun x y => Matrix.mulVec_add _ x y,
        h1, h2⟩
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun x => ?_)
    (isClosed_iInter fun x => ?_)
  · exact isClosed_eq (continuous_units_mulVec K 𝔞 p _)
      ((mulHatP_spec K 𝔞 p a).1.comp (continuous_units_mulVec K 𝔞 p x))
  · exact isClosed_eq ((continuous_normHatP K 𝔞 p).comp (continuous_units_mulVec K 𝔞 p x))
      continuous_const

instance instCompactGU : CompactSpace (GU K 𝔞 p) :=
  isCompact_iff_compactSpace.1 (isClosed_GU K 𝔞 p).isCompact

instance instMeasurableSpaceGU : MeasurableSpace (GU K 𝔞 p) := borel _

instance instBorelSpaceGU : BorelSpace (GU K 𝔞 p) := ⟨rfl⟩

/-- The Haar probability measure of `𝒪¹_{K,p}`. -/
def haarGU : Measure (GU K 𝔞 p) := Measure.haarMeasure ⊤

instance : (haarGU K 𝔞 p).IsHaarMeasure := by unfold haarGU; infer_instance

instance : IsProbabilityMeasure (haarGU K 𝔞 p) := ⟨by
  unfold haarGU
  exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (GU K 𝔞 p)))⟩

/-- The orbit map `g ↦ g x`. -/
def actGU (x : AHatP K 𝔞 p) (g : GU K 𝔞 p) : AHatP K 𝔞 p :=
  ((g : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]).mulVec x

theorem continuous_actGU (x : AHatP K 𝔞 p) : Continuous (actGU K 𝔞 p x) :=
  (continuous_units_mulVec K 𝔞 p x).comp continuous_subtypeVal

variable {K 𝔞 p}

/-- Every element of `U1P` is the action of an element of the group `GU`. -/
theorem exists_GU {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) :
    ∃ g : GU K 𝔞 p, ∀ x, actGU K 𝔞 p x g = u x := by
  obtain ⟨M, hMu⟩ := exists_matrix hu
  have hM : IsU K 𝔞 p M := by
    have : (fun x : AHatP K 𝔞 p => M.mulVec x) = u := funext hMu
    unfold IsU; rw [this]; exact hu
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 hM.isUnit_det
  refine ⟨⟨hunit.unit, ?_⟩, fun x => ?_⟩
  · show IsU K 𝔞 p (hunit.unit : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])
    rw [IsUnit.unit_spec]; exact hM
  · show ((hunit.unit : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])).mulVec x = u x
    rw [IsUnit.unit_spec]; exact hMu x

theorem actGU_mem_U1P (g : GU K 𝔞 p) : (fun x => actGU K 𝔞 p x g) ∈ U1P K 𝔞 p := g.2

theorem range_actGU (x : AHatP K 𝔞 p) : Set.range (actGU K 𝔞 p x) = orbitP K 𝔞 p x := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, actGU_mem_U1P g, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, hg⟩ := exists_GU hu
    exact ⟨g, hg x⟩

theorem isClosed_orbitP (x : AHatP K 𝔞 p) : IsClosed (orbitP K 𝔞 p x) := by
  rw [← range_actGU]
  exact (isCompact_range (continuous_actGU K 𝔞 p x)).isClosed

theorem actGU_mul (g h : GU K 𝔞 p) (x : AHatP K 𝔞 p) :
    actGU K 𝔞 p x (g * h) = actGU K 𝔞 p (actGU K 𝔞 p x h) g := by
  show ((((g * h : GU K 𝔞 p) : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) :
    Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])).mulVec x = _
  rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
  rfl

/-! ## The orbit measures -/

variable (K 𝔞 p)

/-- The invariant probability measure of the orbit of `x`: the image of the Haar measure. -/
def orbitHaar (x : AHatP K 𝔞 p) : Measure (AHatP K 𝔞 p) := (haarGU K 𝔞 p).map (actGU K 𝔞 p x)

variable {K 𝔞 p}

/-- **Existence of the orbit measure**: `orbitHaar x` is an invariant probability measure
carried by the orbit of `x`. -/
theorem isInvProbP_orbitHaar (x : AHatP K 𝔞 p) :
    IsInvProbP K 𝔞 p (orbitP K 𝔞 p x) (orbitHaar K 𝔞 p x) := by
  have hm := (continuous_actGU K 𝔞 p x).measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · unfold orbitHaar
    rw [Measure.map_apply hm (isClosed_orbitP x).measurableSet.compl]
    have : actGU K 𝔞 p x ⁻¹' (orbitP K 𝔞 p x)ᶜ = ∅ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      rw [← range_actGU]
      exact ⟨g, rfl⟩
    rw [this, measure_empty]
  · intro u hu
    obtain ⟨g, hg⟩ := exists_GU hu
    unfold orbitHaar
    rw [Measure.map_map hu.1.measurable hm]
    have : u ∘ actGU K 𝔞 p x = actGU K 𝔞 p x ∘ (g * ·) := by
      funext h
      show u (actGU K 𝔞 p x h) = actGU K 𝔞 p x (g * h)
      rw [actGU_mul, hg]
    rw [this, ← Measure.map_map hm (measurable_const_mul g), map_mul_left_eq_self]

/-- The invariant measure of an orbit gives positive mass to every open set that meets it. -/
theorem orbitHaar_pos (x : AHatP K 𝔞 p) {U : Set (AHatP K 𝔞 p)} (hU : IsOpen U)
    {y : AHatP K 𝔞 p} (hy : y ∈ orbitP K 𝔞 p x) (hyU : y ∈ U) : 0 < orbitHaar K 𝔞 p x U := by
  rw [← range_actGU] at hy
  obtain ⟨g, rfl⟩ := hy
  unfold orbitHaar
  rw [Measure.map_apply (continuous_actGU K 𝔞 p x).measurable hU.measurableSet]
  exact (hU.preimage (continuous_actGU K 𝔞 p x)).measure_pos _ ⟨g, hyU⟩

end
end Loc
end PartIV
end ArithmeticRigidity
