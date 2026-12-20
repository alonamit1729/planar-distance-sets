/-
Part IV, Section `nc:sec:kappa`: Lemma `nc:lem:reg`, the regulators of `K`, of `F = K ∩ ℝ` and
of the group `U¹` of units of relative norm one.

* `normKF`      : the relative norm `𝒪_K^× → 𝒪_F^×`, `v ↦ v · conj v`; `U1 K` is its kernel, its
                  range is `NonCM.normUnitUnits K`.
* `normSqUnits` : the units of `K` whose norm is a square in `𝒪_F^×` (this is `𝒪_F^× U¹`,
                  Lemma `nc:lem:reg` (a)); `index_normSqUnits_mul`:
                  `[𝒪_K^× : 𝒪_F^× U¹] · [𝒪_F^× : N 𝒪_K^×] = [𝒪_F^× : (𝒪_F^×)²]`.
* `pos`, `posLattice` : the lattice `Λ' = {(n_σ log|σ u|)_{σ ∈ S} : u ∈ U¹}` in `ℝ^S`
                  (`S` the transversal of `RegPlaces.lean`, `n_σ = 1, 2` for real, complex `σ`).
                  It is the paper's lattice `Λ = pos(U¹)` with the complex coordinates doubled,
                  and `regOne K := covolume Λ'` is the paper's `Reg¹ = 2^s covol(Λ)`.
* `isZLattice_posLattice` : `Λ'` is discrete and spans `ℝ^S` (Lemma `nc:lem:U1` (a)).
* `regulator_relation` : **Lemma `nc:lem:reg` (b)** with `ι` eliminated, in the form
                  `[𝒪_F^× : N 𝒪_K^×] · R_F · Reg¹ ≤ 2 R_K` (equality holds; only `≤` is needed
                  and proved).

No `sorry`.
-/
import Mathlib
import ArithmeticRigidity.PartIII.RegPlaces
import ArithmeticRigidity.PartIII.UnitIndexCM

open NumberField NumberField.InfinitePlace NumberField.Units

namespace ArithmeticRigidity
namespace PartIII
namespace Reg

attribute [local instance] numberField_K numberField_F

local notation "cj" => starRingEnd ℂ

variable (K : CField)

/-! ## Values in `ℂ` -/

/-- The value of a unit of `K` in `ℂ`. -/
noncomputable def cval : (𝓞 K.K)ˣ →* ℂ :=
  (((algebraMap K.K ℂ).comp (algebraMap (𝓞 K.K) K.K) : 𝓞 K.K →+* ℂ) : 𝓞 K.K →* ℂ).comp
    (Units.coeHom _)

/-- The value of a unit of `F` in `ℂ`. -/
noncomputable def fval : (𝓞 K.F)ˣ →* ℂ :=
  (((algebraMap K.F ℂ).comp (algebraMap (𝓞 K.F) K.F) : 𝓞 K.F →+* ℂ) : 𝓞 K.F →* ℂ).comp
    (Units.coeHom _)

theorem cval_apply (u : (𝓞 K.K)ˣ) : cval K u = (((u : 𝓞 K.K) : K.K) : ℂ) := rfl

theorem fval_apply (η : (𝓞 K.F)ˣ) : fval K η = (((η : 𝓞 K.F) : K.F) : ℂ) := rfl

theorem cval_injective : Function.Injective (cval K) := fun _ _ h =>
  Units.ext (RingOfIntegers.ext (Subtype.ext h))

theorem fval_injective : Function.Injective (fval K) := fun _ _ h =>
  Units.ext (RingOfIntegers.ext (Subtype.ext h))

theorem conj_fval (η : (𝓞 K.F)ˣ) : cj (fval K η) = fval K η := NonCM.conj_F K _

theorem cval_unitFK (η : (𝓞 K.F)ˣ) : cval K (unitFK K η) = fval K η := rfl

/-! ## The relative norm and `U¹` -/

theorem exists_norm (v : (𝓞 K.K)ˣ) : ∃ η : (𝓞 K.F)ˣ, fval K η = cval K v * cj (cval K v) := by
  let c : (𝓞 K.K)ˣ := Units.map ((RingOfIntegers.mapRingHom (conjK K) : 𝓞 K.K →+* 𝓞 K.K) :
    𝓞 K.K →* 𝓞 K.K) v
  have hc : cval K c = cj (cval K v) := rfl
  obtain ⟨η, hη⟩ := exists_unitF_of_conj_fixed K (v * c) (by
    show cj (cval K (v * c)) = cval K (v * c)
    rw [map_mul, hc, map_mul, Complex.conj_conj, mul_comm])
  exact ⟨η, by rw [fval_apply, hη]; show cval K (v * c) = _; rw [map_mul, hc]⟩

/-- The relative norm `N : 𝒪_K^× → 𝒪_F^×`, `v ↦ v · conj v`. -/
noncomputable def normKF : (𝓞 K.K)ˣ →* (𝓞 K.F)ˣ where
  toFun v := Classical.choose (exists_norm K v)
  map_one' := fval_injective K (by rw [Classical.choose_spec (exists_norm K 1)]; simp)
  map_mul' a b := fval_injective K (by
    refine (Classical.choose_spec (exists_norm K (a * b))).trans ?_
    rw [map_mul (fval K), Classical.choose_spec (exists_norm K a),
      Classical.choose_spec (exists_norm K b)]
    simp only [map_mul]; ring)

theorem fval_normKF (v : (𝓞 K.K)ˣ) : fval K (normKF K v) = cval K v * cj (cval K v) :=
  Classical.choose_spec (exists_norm K v)

theorem normKF_unitFK (η : (𝓞 K.F)ˣ) : normKF K (unitFK K η) = η ^ 2 :=
  fval_injective K (by rw [fval_normKF, cval_unitFK, conj_fval, map_pow, sq])

/-- `U¹`, the units of `K` of relative norm one. -/
noncomputable def U1 : Subgroup (𝓞 K.K)ˣ := (normKF K).ker

variable {K}

theorem mem_U1 {u : (𝓞 K.K)ˣ} : u ∈ U1 K ↔ cval K u * cj (cval K u) = 1 := by
  unfold U1
  rw [MonoidHom.mem_ker, ← (fval_injective K).eq_iff, fval_normKF, map_one]

theorem mul_conjK_of_mem_U1 {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) :
    ((u : 𝓞 K.K) : K.K) * conjK K ((u : 𝓞 K.K) : K.K) = 1 :=
  Subtype.ext (mem_U1.1 hu)

theorem place_mul_tw {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) (w : InfinitePlace K.K) :
    w ((u : 𝓞 K.K) : K.K) * tw w ((u : 𝓞 K.K) : K.K) = 1 := by
  rw [tw_apply, ← map_mul, mul_conjK_of_mem_U1 hu, map_one]

theorem place_eq_one_of_isFix {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) {w : InfinitePlace K.K}
    (hw : IsFix w) : w ((u : 𝓞 K.K) : K.K) = 1 := by
  have h := place_mul_tw hu w
  rw [hw] at h
  have h0 : 0 ≤ w ((u : 𝓞 K.K) : K.K) := apply_nonneg _ _
  nlinarith

theorem log_tw {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) (w : InfinitePlace K.K) :
    Real.log (tw w ((u : 𝓞 K.K) : K.K)) = -Real.log (w ((u : 𝓞 K.K) : K.K)) := by
  have h := place_mul_tw hu w
  have h0 : w ((u : 𝓞 K.K) : K.K) ≠ 0 := left_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_right h, Real.log_inv]

theorem torsion_le_U1 : torsion K.K ≤ U1 K := by
  intro u hu
  rw [mem_U1]
  have h1 : ‖cval K u‖ = 1 := by
    have := (mem_torsion K.K).1 hu (w₁ K)
    exact this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

variable (K)

theorem range_normKF : (normKF K).range = NonCM.normUnitUnits K := by
  ext η
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, Units.ext ?_⟩
    show cval K v * cj (cval K v) = fval K (normKF K v)
    rw [fval_normKF]
  · rintro ⟨v, hv⟩
    refine ⟨v, fval_injective K ?_⟩
    rw [fval_normKF]
    exact congrArg Units.val hv

/-- The squares in `𝒪_F^×`. -/
noncomputable def sqUnits : Subgroup (𝓞 K.F)ˣ := (powMonoidHom 2 : (𝓞 K.F)ˣ →* (𝓞 K.F)ˣ).range

/-- The units of `K` whose relative norm is a square: the group `𝒪_F^× U¹`. -/
noncomputable def normSqUnits : Subgroup (𝓞 K.K)ˣ := (sqUnits K).comap (normKF K)

theorem sqUnits_le : sqUnits K ≤ (normKF K).range := by
  rintro _ ⟨η, rfl⟩
  exact ⟨unitFK K η, normKF_unitFK K η⟩

/-- `[𝒪_K^× : 𝒪_F^× U¹] · [𝒪_F^× : N 𝒪_K^×] = [𝒪_F^× : (𝒪_F^×)²]` (Lemma `nc:lem:reg` (a)). -/
theorem index_normSqUnits_mul :
    (normSqUnits K).index * (NonCM.normUnitUnits K).index = (sqUnits K).index := by
  unfold normSqUnits
  rw [Subgroup.index_comap, ← range_normKF, Subgroup.relIndex_mul_index (sqUnits_le K)]

theorem torsionOrder_F : torsionOrder K.F = 2 := by
  apply torsionOrder_eq_two_of_nrRealPlaces_pos
  obtain ⟨-, -, h3, h4⟩ := NonCM.signature_facts K
  omega

theorem index_sqUnits : (sqUnits K).index ≠ 0 ∧ (sqUnits K).index ≤ 2 * 2 ^ rank K.F :=
  index_sq_units K.F (torsionOrder_F K)

/-- If `N v = η²` then `v / η ∈ U¹`. -/
theorem exists_of_mem_normSqUnits {v : (𝓞 K.K)ˣ} (hv : v ∈ normSqUnits K) :
    ∃ η : (𝓞 K.F)ˣ, v * (unitFK K η)⁻¹ ∈ U1 K := by
  obtain ⟨η, hη⟩ := hv
  refine ⟨η, ?_⟩
  show normKF K (v * (unitFK K η)⁻¹) = 1
  rw [map_mul, map_inv, normKF_unitFK, ← hη]
  simp [powMonoidHom_apply]

/-! ## The lattice `Λ'` -/

open dirichletUnitTheorem

attribute [local instance] Classical.propDecidable

/-- `u ↦ (n_σ log|σ u|)_{σ ∈ S}`. -/
noncomputable def pos : Additive (𝓞 K.K)ˣ →+ (SPl K → ℝ) :=
{ toFun := fun x σ ↦ mult σ.1 * Real.log (σ.1 ↑x.toMul)
  map_zero' := by simp; rfl
  map_add' := fun _ _ ↦ by simp [Real.log_mul, mul_add]; rfl }

theorem pos_apply (u : (𝓞 K.K)ˣ) (σ : SPl K) :
    pos K (Additive.ofMul u) σ = mult σ.1 * Real.log (σ.1 ((u : 𝓞 K.K) : K.K)) := rfl

/-- The lattice `Λ' = pos(U¹)`. -/
noncomputable def posLattice : Submodule ℤ (SPl K → ℝ) :=
  Submodule.map (pos K).toIntLinearMap (AddSubgroup.toIntSubmodule (U1 K).toAddSubgroup)

variable {K} in
theorem mem_posLattice {x : SPl K → ℝ} :
    x ∈ posLattice K ↔ ∃ u ∈ U1 K, pos K (Additive.ofMul u) = x := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Additive.toMul a, ha, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Additive.ofMul u, hu, rfl⟩

variable {K} in
theorem isFix_tw_iff {w : InfinitePlace K.K} : IsFix (tw w) ↔ IsFix w := by
  unfold IsFix
  rw [tw_tw]
  exact eq_comm

variable {K} in
theorem mult_tw {w : InfinitePlace K.K} (h : ¬ IsFix w) : mult (tw w) = mult w := by
  rw [← mult_res_of_not_isFix h, ← mult_res_of_not_isFix (fun h' => h (isFix_tw_iff.1 h')), res_tw]

variable {K} in
theorem isFix_of_not_inS {w : InfinitePlace K.K} (h1 : ¬ InS w) (h2 : ¬ InS (tw w)) : IsFix w := by
  by_cases hp : Pref w
  · exact (pref_iff.1 hp).resolve_right h1
  · exact absurd (inS_tw_of_not_pref hp) h2

/-- The linear map `ℝ^S → logSpace K`, `x ↦ (x_σ at σ, -x_σ at σ ∘ τ, 0 at the fixed places)`. -/
noncomputable def J : (SPl K → ℝ) →ₗ[ℝ] logSpace K.K where
  toFun x w := if h : InS w.1 then x ⟨w.1, h⟩ else
    if h' : InS (tw w.1) then - x ⟨tw w.1, h'⟩ else 0
  map_add' x y := by
    ext w
    simp only [Pi.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' c x := by
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem J_apply (x : SPl K → ℝ) (w : {w : InfinitePlace K.K // w ≠ w₀}) :
    J K x w = if h : InS w.1 then x ⟨w.1, h⟩ else
      if h' : InS (tw w.1) then - x ⟨tw w.1, h'⟩ else 0 := rfl

variable {K} in
theorem J_pos {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) :
    J K (pos K (Additive.ofMul u)) = logEmbedding K.K (Additive.ofMul u) := by
  ext w
  rw [J_apply, logEmbedding_component]
  split_ifs with h h'
  · rfl
  · rw [pos_apply]
    show -((mult (tw w.1) : ℝ) * Real.log (tw w.1 ((u : 𝓞 K.K) : K.K))) = _
    rw [log_tw hu, mult_tw (fun hf => not_inS_of_isFix (isFix_tw_iff.2 hf) h')]
    ring
  · rw [place_eq_one_of_isFix hu (isFix_of_not_inS h h'), Real.log_one, mul_zero]

theorem J_injective : Function.Injective (J K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  ext σ
  by_cases hσ : σ.1 = w₀
  · have h1 : tw σ.1 ≠ w₀ := fun h => not_isFix_of_inS σ.2 (h.trans hσ.symm)
    have h2 := congrFun hx ⟨tw σ.1, h1⟩
    rw [J_apply, dif_neg (fun h => not_pref_tw_of_inS σ.2 (pref_of_inS h)),
      dif_pos (by rw [tw_tw]; exact σ.2)] at h2
    have h3 : (⟨tw (tw σ.1), by rw [tw_tw]; exact σ.2⟩ : SPl K) = σ := Subtype.ext (tw_tw _)
    simp only [h3] at h2
    simpa using h2
  · have h2 := congrFun hx ⟨σ.1, hσ⟩
    rw [J_apply, dif_pos σ.2] at h2
    exact h2

instance instDiscrete_posLattice : DiscreteTopology (posLattice K) := by
  have h0 : DiscreteTopology ((unitLattice K.K : Set (logSpace K.K))) :=
    (inferInstance : DiscreteTopology (unitLattice K.K))
  have h1 : DiscreteTopology (J K ⁻¹' (unitLattice K.K : Set (logSpace K.K))) :=
    DiscreteTopology.preimage_of_continuous_injective _
      (J K).continuous_of_finiteDimensional (J_injective K)
  rw [← SetLike.isDiscrete_iff_discreteTopology]
  refine (isDiscrete_iff_discreteTopology.2 h1).mono ?_
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_posLattice.1 hx
  show J K _ ∈ unitLattice K.K
  rw [J_pos hu]
  exact ⟨Additive.ofMul u, trivial, rfl⟩

theorem unitFK_mem_torsion {η : (𝓞 K.F)ˣ} (h : η ∈ torsion K.F) : unitFK K η ∈ torsion K.K :=
  (CommGroup.mem_torsion _).2 ((unitFK K).isOfFinOrder ((CommGroup.mem_torsion _).1 h))

theorem span_posLattice : Submodule.span ℝ (posLattice K : Set (SPl K → ℝ)) = ⊤ := by
  classical
  set P := Submodule.span ℝ (posLattice K : Set (SPl K → ℝ)) with hP
  set fam : Fin (rank K.F) → logSpace K.K := fun i =>
    logEmbedding K.K (Additive.ofMul (unitFK K (fundSystem K.F i))) with hfam
  set W := Submodule.span ℝ (Set.range fam) ⊔ P.map (J K) with hW
  have h1 : ∀ η : (𝓞 K.F)ˣ, logEmbedding K.K (Additive.ofMul (unitFK K η)) ∈
      Submodule.span ℝ (Set.range fam) := by
    intro η
    have hη : η ∈ Subgroup.closure (Set.range (fundSystem K.F)) ⊔ torsion K.F := by
      rw [closure_fundSystem_sup_torsion_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hη
    rw [map_mul, ofMul_mul, map_add]
    refine add_mem ?_ ?_
    · refine Subgroup.closure_induction (p := fun a _ =>
        logEmbedding K.K (Additive.ofMul (unitFK K a)) ∈ Submodule.span ℝ (Set.range fam))
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [map_mul, ofMul_mul, map_add]
        exact add_mem hx hy
      · intro x _ hx
        rw [map_inv, ofMul_inv, map_neg]
        exact neg_mem hx
    · rw [logEmbedding_eq_zero_iff.2 (unitFK_mem_torsion K hb)]
      exact zero_mem _
  have h2 : (unitLattice K.K : Set (logSpace K.K)) ⊆ W := by
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v : (𝓞 K.K)ˣ, Additive.ofMul v = x := ⟨Additive.toMul x, rfl⟩
    set y : (𝓞 K.K)ˣ := v ^ 2 * (unitFK K (normKF K v))⁻¹ with hy
    have hyU : y ∈ U1 K := by
      show normKF K y = 1
      rw [hy, map_mul, map_inv, normKF_unitFK, map_pow]
      simp
    have hv2 : v ^ 2 = unitFK K (normKF K v) * y := by
      rw [hy, mul_comm (v ^ 2), mul_inv_cancel_left]
    have h3 : (2 : ℝ) • logEmbedding K.K (Additive.ofMul v) ∈ W := by
      have e : (2 : ℝ) • logEmbedding K.K (Additive.ofMul v) =
          logEmbedding K.K (Additive.ofMul (v ^ 2)) := by
        rw [ofMul_pow, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num
      rw [e, hv2, ofMul_mul, map_add]
      refine Submodule.add_mem_sup (h1 _) ?_
      rw [← J_pos hyU]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (mem_posLattice.2 ⟨y, hyU, rfl⟩))
    have := W.smul_mem (2 : ℝ)⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this
  have h3 : W = ⊤ := by
    rw [eq_top_iff, ← unitLattice_span_eq_top K.K]
    exact Submodule.span_le.2 h2
  have h4 : Module.finrank ℝ W ≤ rank K.F + Module.finrank ℝ P := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
    · have := finrank_range_le_card (R := ℝ) fam
      simpa [Set.finrank] using this
    · exact Submodule.finrank_map_le _ _
  rw [h3, finrank_top, Units.finrank_eq_rank, rank_K_eq K] at h4
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  have h5 := Submodule.finrank_le P
  rw [Module.finrank_fintype_fun_eq_card] at h5
  omega

instance isZLattice_posLattice : IsZLattice ℝ (posLattice K) where
  span_top := span_posLattice K

/-- `Reg¹`, the regulator of `U¹` (the paper's `2^s covol(Λ)`). -/
noncomputable def regOne : ℝ := ZLattice.covolume (posLattice K)

theorem regOne_pos : 0 < regOne K := ZLattice.covolume_pos _ _

/-! ## A basis of `U¹` modulo torsion -/

/-- A `ℤ`-basis of `Λ'`, indexed by `S`. -/
noncomputable def posBasis : Module.Basis (SPl K) ℤ (posLattice K) :=
  haveI := ZLattice.module_free ℝ (posLattice K)
  haveI := ZLattice.module_finite ℝ (posLattice K)
  (Module.Free.chooseBasis ℤ (posLattice K)).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ,
      Module.finrank_fintype_fun_eq_card]))

theorem exists_unit_posBasis (σ : SPl K) :
    ∃ u ∈ U1 K, pos K (Additive.ofMul u) = (posBasis K σ : SPl K → ℝ) :=
  mem_posLattice.1 (posBasis K σ).2

/-- Units of `U¹` whose images are the basis of `Λ'`. -/
noncomputable def ub (σ : SPl K) : (𝓞 K.K)ˣ := Classical.choose (exists_unit_posBasis K σ)

theorem ub_mem (σ : SPl K) : ub K σ ∈ U1 K := (Classical.choose_spec (exists_unit_posBasis K σ)).1

theorem pos_ub (σ : SPl K) : pos K (Additive.ofMul (ub K σ)) = (posBasis K σ : SPl K → ℝ) :=
  (Classical.choose_spec (exists_unit_posBasis K σ)).2

/-- `U¹` is generated by the `u_σ` and the roots of unity. -/
theorem U1_le : U1 K ≤ Subgroup.closure (Set.range (ub K)) ⊔ torsion K.K := by
  intro x hx
  have hxm : pos K (Additive.ofMul x) ∈ posLattice K := mem_posLattice.2 ⟨x, hx, rfl⟩
  set c := (posBasis K).repr ⟨pos K (Additive.ofMul x), hxm⟩ with hc
  set y : (𝓞 K.K)ˣ := ∏ σ, ub K σ ^ (c σ) with hy
  have hyU : y ∈ U1 K := Subgroup.prod_mem _ fun σ _ => Subgroup.zpow_mem _ (ub_mem K σ) _
  have hpy : pos K (Additive.ofMul y) = pos K (Additive.ofMul x) := by
    have h := (posBasis K).sum_repr ⟨pos K (Additive.ofMul x), hxm⟩
    have h' := congrArg (Subtype.val) h
    rw [hy, ofMul_prod, map_sum]
    simp only [ofMul_zpow, map_zsmul, pos_ub]
    calc (∑ σ, c σ • (posBasis K σ : SPl K → ℝ))
        = ((∑ σ, c σ • posBasis K σ : posLattice K) : SPl K → ℝ) := by simp
      _ = _ := h'
  have hz : x * y⁻¹ ∈ torsion K.K := by
    rw [← logEmbedding_eq_zero_iff, ← J_pos (mul_mem hx (inv_mem hyU)), ofMul_mul, ofMul_inv,
      map_add, map_neg, hpy, add_neg_cancel, map_zero]
  have hxy : x = y * (x * y⁻¹) := by rw [mul_comm x, mul_inv_cancel_left]
  rw [hxy]
  exact Subgroup.mul_mem_sup (Subgroup.prod_mem _ fun σ _ =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self σ)) _) hz

/-! ## The family of units and its regulator -/

/-- The places of `F` other than `ρ₁`. -/
abbrev XPl : Type := {ρ : InfinitePlace K.F // ρ ≠ ρ₁ K}

noncomputable def eF : XPl K ≃ Fin (rank K.F) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp only [Fintype.card_unique]; rfl)

noncomputable def eK : {w : InfinitePlace K.K // w ≠ w₁ K} ≃ Fin (rank K.K) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp only [Fintype.card_unique]; rfl)

/-- Fundamental units of `F` and the basis of `U¹`. -/
noncomputable def gfam : XPl K ⊕ SPl K → (𝓞 K.K)ˣ
  | Sum.inl ρ => unitFK K (fundSystem K.F (eF K ρ))
  | Sum.inr σ => ub K σ

/-- The same family indexed by `Fin (rank K)`. -/
noncomputable def fam : Fin (rank K.K) → (𝓞 K.K)ˣ :=
  fun i => gfam K ((colEquiv K).symm ((eK K).symm i))

theorem fam_apply (x : XPl K ⊕ SPl K) : fam K (eK K (colEquiv K x)) = gfam K x := by
  simp [fam]

theorem range_fam : Set.range (fam K) = Set.range (gfam K) := by
  have : fam K = gfam K ∘ ((eK K).symm.trans (colEquiv K).symm) := rfl
  rw [this, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

theorem normSqUnits_le :
    normSqUnits K ≤ Subgroup.closure (Set.range (fam K)) ⊔ torsion K.K := by
  rw [range_fam]
  set T := Subgroup.closure (Set.range (gfam K)) ⊔ torsion K.K with hT
  have hF : ∀ η : (𝓞 K.F)ˣ, unitFK K η ∈ T := by
    intro η
    have hη : η ∈ Subgroup.closure (Set.range (fundSystem K.F)) ⊔ torsion K.F := by
      rw [closure_fundSystem_sup_torsion_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hη
    rw [map_mul]
    refine Subgroup.mul_mem_sup ?_ (unitFK_mem_torsion K hb)
    have h1 : unitFK K a ∈ (Subgroup.closure (Set.range (fundSystem K.F))).map (unitFK K) :=
      Subgroup.mem_map_of_mem _ ha
    rw [MonoidHom.map_closure] at h1
    refine Subgroup.closure_mono ?_ h1
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨Sum.inl ((eF K).symm i), by simp [gfam]⟩
  have hU : U1 K ≤ T := (U1_le K).trans (sup_le
    ((Subgroup.closure_mono (by rintro _ ⟨σ, rfl⟩; exact ⟨Sum.inr σ, rfl⟩)).trans le_sup_left)
    le_sup_right)
  intro v hv
  obtain ⟨η, hη⟩ := exists_of_mem_normSqUnits K hv
  have : v = unitFK K η * (v * (unitFK K η)⁻¹) := by rw [mul_comm v, mul_inv_cancel_left]
  rw [this]
  exact mul_mem (hF η) (hU hη)

theorem place_unitFK (w : InfinitePlace K.K) (η : (𝓞 K.F)ˣ) :
    w (((unitFK K η : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) = res w (((η : 𝓞 K.F) : K.F)) := rfl

variable {K} in
theorem res_ne_ρ₁ (σ : SPl K) : res σ.1 ≠ ρ₁ K := fun h =>
  not_inS_of_isFix isFix_w₁ (pref_unique (pref_of_inS σ.2) (pref_of_isFix isFix_w₁) h ▸ σ.2)

variable {K} in
theorem sum_P (ρ : XPl K) (f : SPl K → ℝ) :
    ∑ σ : SPl K, f σ * (if ρ.1 = res σ.1 then 1 else 0) =
      if h : InS (lift ρ.1) then f ⟨lift ρ.1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨lift ρ.1, h⟩ : SPl K)]
    · simp
    · intro σ _ hσ
      have : ρ.1 ≠ res σ.1 := fun h' => hσ (Subtype.ext (by
        have h2 := lift_res (pref_of_inS σ.2)
        rw [← h'] at h2
        exact h2.symm))
      simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun σ _ => ?_
    have : ρ.1 ≠ res σ.1 := fun h' => h (by
      have h2 := lift_res (pref_of_inS σ.2)
      rw [← h'] at h2
      rw [h2]; exact σ.2)
    simp [this]

open Matrix in
/-- The regulator of the family: `2^{rank F} R_F Reg¹` (the determinant computation in the
proof of Lemma `nc:lem:reg` (b)). -/
theorem regOfFamily_fam : regOfFamily (fam K) = 2 ^ rank K.F * regulator K.F * regOne K := by
  rw [regOfFamily_eq_det (fam K) (w₁ K) (eK K)]
  set M : Matrix {w : InfinitePlace K.K // w ≠ w₁ K} {w : InfinitePlace K.K // w ≠ w₁ K} ℝ :=
    of fun i w => (mult w.1 : ℝ) * Real.log (w.1 (((fam K (eK K i) : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K))
    with hM
  set B : Matrix (XPl K) (XPl K) ℝ := of fun ρ ρ' =>
    (mult ρ'.1 : ℝ) * Real.log (ρ'.1 (((fundSystem K.F (eF K ρ) : (𝓞 K.F)ˣ) : 𝓞 K.F) : K.F))
    with hB
  set A : Matrix (SPl K) (SPl K) ℝ := of fun σ σ' =>
    (mult σ'.1 : ℝ) * Real.log (σ'.1 (((ub K σ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) with hA
  set Dm : Matrix (XPl K) (XPl K) ℝ :=
    diagonal fun ρ => if InS (lift ρ.1) then (1 : ℝ) else 2 with hDm
  set P : Matrix (XPl K) (SPl K) ℝ := of fun ρ σ => if ρ.1 = res σ.1 then (1 : ℝ) else 0 with hPdef
  have hMeq : M.submatrix (colEquiv K) (colEquiv K) =
      fromBlocks B 0 0 A * fromBlocks Dm P Pᵀ (-1) := by
    rw [fromBlocks_multiply]
    ext (ρ | σ) (ρ' | σ')
    · simp only [submatrix_apply, hM, of_apply, fam_apply, gfam, colEquiv_inl, fromBlocks_apply₁₁,
        Matrix.zero_mul, add_zero, hDm, mul_diagonal, hB, place_unitFK, res_lift]
      by_cases h : InS (lift ρ'.1)
      · rw [if_pos h, mul_one, ← mult_res_of_not_isFix (not_isFix_of_inS h), res_lift]
      · have hf : IsFix (lift ρ'.1) := (pref_iff.1 (pref_lift _)).resolve_right h
        have h2 := mult_of_isFix hf
        rw [res_lift] at h2
        rw [if_neg h, h2.1, h2.2]
        push_cast; ring
    · simp only [submatrix_apply, hM, of_apply, fam_apply, gfam, colEquiv_inr, fromBlocks_apply₁₂,
        Matrix.zero_mul, add_zero, place_unitFK, res_tw, Matrix.mul_apply, hPdef, hB]
      rw [Finset.sum_eq_single (⟨res σ'.1, res_ne_ρ₁ σ'⟩ : XPl K)]
      · rw [if_pos rfl, mul_one, mult_tw (not_isFix_of_inS σ'.2),
          mult_res_of_not_isFix (not_isFix_of_inS σ'.2)]
      · intro ρ'' _ h
        have : ρ''.1 ≠ res σ'.1 := fun h' => h (Subtype.ext h')
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp only [submatrix_apply, hM, of_apply, fam_apply, gfam, colEquiv_inl, fromBlocks_apply₂₁,
        Matrix.zero_mul, zero_add, Matrix.mul_apply, hPdef, Matrix.transpose_apply]
      rw [sum_P ρ' (fun σ'' => A σ σ'')]
      split_ifs with h
      · rfl
      · have hf : IsFix (lift ρ'.1) := (pref_iff.1 (pref_lift _)).resolve_right h
        rw [place_eq_one_of_isFix (ub_mem K σ) hf, Real.log_one, mul_zero]
    · simp only [submatrix_apply, hM, of_apply, fam_apply, gfam, colEquiv_inr, fromBlocks_apply₂₂,
        Matrix.zero_mul, zero_add, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_apply, hA]
      rw [log_tw (ub_mem K σ), mult_tw (not_isFix_of_inS σ'.2)]
      ring
  have hPP : Dm + P * Pᵀ = (2 : ℝ) • (1 : Matrix (XPl K) (XPl K) ℝ) := by
    ext ρ ρ'
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (∑ σ, P ρ σ * P ρ' σ) = ∑ σ, P ρ σ * (if ρ'.1 = res σ.1 then 1 else 0) from rfl,
      sum_P ρ' (fun σ => P ρ σ)]
    by_cases hρ : ρ = ρ'
    · subst hρ
      by_cases h : InS (lift ρ.1)
      · simp [hDm, hPdef, h]; norm_num
      · simp [hDm, h]
    · have h1 : ρ.1 ≠ ρ'.1 := fun h => hρ (Subtype.ext h)
      simp [hDm, hPdef, hρ, h1]
  have hT : fromBlocks Dm P Pᵀ (-1) * fromBlocks 1 0 Pᵀ 1 =
      fromBlocks ((2 : ℝ) • (1 : Matrix (XPl K) (XPl K) ℝ)) P 0 (-1) := by
    rw [fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_one, hPP]
    · simp
    · simp
    · simp
  have hdetT : |(fromBlocks Dm P Pᵀ (-1)).det| = 2 ^ rank K.F := by
    have h1 := congrArg det hT
    rw [det_mul, det_fromBlocks_zero₁₂, det_one, det_one, mul_one, mul_one,
      det_fromBlocks_zero₂₁, det_smul, det_one, mul_one, det_neg, det_one, mul_one] at h1
    rw [h1, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_two]
    congr 1
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]; rfl
  have hdetB : |B.det| = regulator K.F := (regulator_eq_det K.F (ρ₁ K) (eF K)).symm
  have hdetA : |A.det| = regOne K := by
    unfold regOne
    rw [ZLattice.covolume_eq_det (posLattice K) (posBasis K)]
    congr 2
    ext σ σ'
    simp only [hA, of_apply, Function.comp_apply, ← pos_ub]
    rfl
  rw [← det_submatrix_equiv_self (colEquiv K) M, hMeq, det_mul, det_fromBlocks_zero₁₂, abs_mul,
    abs_mul, hdetT, hdetB, hdetA]
  ring

/-- **Lemma `nc:lem:reg` (b)**, with `ι` eliminated:
`[𝒪_F^× : N 𝒪_K^×] · R_F · Reg¹ ≤ 2 R_K`. -/
theorem regulator_relation :
    (NonCM.normUnitUnits K).index * regulator K.F * regOne K ≤ 2 * regulator K.K := by
  have h1 := regOfFamily_div_regulator (fam K)
  rw [regOfFamily_fam, div_eq_iff (regulator_ne_zero K.K)] at h1
  obtain ⟨hS0, hSle⟩ := index_sqUnits K
  have hmul := index_normSqUnits_mul K
  have hι0 : (normSqUnits K).index ≠ 0 := fun h => hS0 (by rw [← hmul, h, zero_mul])
  have hidx : (Subgroup.closure (Set.range (fam K)) ⊔ torsion K.K).index ≤ (normSqUnits K).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hι0) (Subgroup.index_dvd_of_le (normSqUnits_le K))
  have hRK := regulator_pos K.K
  have hRF := regulator_pos K.F
  have hR1 := regOne_pos K
  have h2 : ((normSqUnits K).index : ℝ) * (NonCM.normUnitUnits K).index ≤ 2 * 2 ^ rank K.F := by
    have : (normSqUnits K).index * (NonCM.normUnitUnits K).index ≤ 2 * 2 ^ rank K.F := by
      rw [hmul]; exact hSle
    exact_mod_cast this
  have h3 : ((Subgroup.closure (Set.range (fam K)) ⊔ torsion K.K).index : ℝ) ≤
      (normSqUnits K).index := by exact_mod_cast hidx
  have hp : (0 : ℝ) < 2 ^ rank K.F := by positivity
  have hj : (0 : ℝ) ≤ (NonCM.normUnitUnits K).index := Nat.cast_nonneg _
  have key : (2 : ℝ) ^ rank K.F * ((NonCM.normUnitUnits K).index * regulator K.F * regOne K) ≤
      2 ^ rank K.F * (2 * regulator K.K) := by
    calc (2 : ℝ) ^ rank K.F * ((NonCM.normUnitUnits K).index * regulator K.F * regOne K)
        = (NonCM.normUnitUnits K).index * (2 ^ rank K.F * regulator K.F * regOne K) := by ring
      _ = (NonCM.normUnitUnits K).index *
          ((Subgroup.closure (Set.range (fam K)) ⊔ torsion K.K).index * regulator K.K) := by rw [h1]
      _ ≤ (NonCM.normUnitUnits K).index * ((normSqUnits K).index * regulator K.K) := by gcongr
      _ = ((normSqUnits K).index * (NonCM.normUnitUnits K).index) * regulator K.K := by ring
      _ ≤ (2 * 2 ^ rank K.F) * regulator K.K := by gcongr
      _ = 2 ^ rank K.F * (2 * regulator K.K) := by ring
  exact le_of_mul_le_mul_left key hp

end Reg
end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIII Reg
#print axioms regulator_relation
end AxiomCheck
