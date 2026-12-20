/-
# Part IV: the box count `nc:eq:boxcount` on `G = K_ℝ × 𝔞̂` (for Step 0 of `nc:prop:limit`)

For `𝔞 ≠ 0`, radii `R` and a level `M ≥ 1`, let `D` be the fundamental cell of `𝔞`
(`GeoBoxCount.lean`) and
`U = U_{M,R} = {(w, a) ∈ G : R·w ∈ M D, a ∈ M 𝔞̂}` (`cellG`).

* `mulR`, `map_mulR_volume`: `w ↦ R·w` multiplies Lebesgue measure on `K_ℝ` by `x(R)`
  (from the uniqueness of Haar measure and the volumes of the boxes; no determinant).
* `exists_dgv_sub_mem`, `haar_MA_ge`: `𝔞/M𝔞 → 𝔞̂/M𝔞̂` is surjective, `Haar(M𝔞̂) ≥ M^{-2g}`;
  `exists_nsmul_of_diagA_sub_mem`: it is injective.
* `one_le_WR_mul_mG_cellG`: `m(U) ≥ 1/W_R`.
* `cellG_unique`: the translates `(z/R, z) + U`, `z ∈ 𝔞`, are disjoint (`nc:eq:boxcount`: a
  translate of `U` contains at most one point `(z/R, z)`).
* `lam_le_integral`: for `g ≥ 0` integrable with `g(x) ≤ g(x+u) + ε` for `u ∈ U`,
  `W_R⁻¹ ∑_{z ∈ S} g(z/R, z) ≤ ∫ g dm + ε |S|/W_R`.
* `cellG_subset`: the sets `U_{M,R}` shrink to `0` (`M` divisible, then `R` large).

Everything here is proved (no `sorry`, no axioms beyond the three standard ones).
-/
import ArithmeticRigidity.PartIV.GeoBoxCount
import ArithmeticRigidity.PartII.MainProofCounting

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace Geo

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-! ## Instances on `G = K_ℝ × 𝔞̂` -/

section Instances

variable (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

instance instBorelSpaceG : BorelSpace (G K 𝔞) := Prod.borelSpace

instance instIsProbabilityMeasureHaarA : IsProbabilityMeasure (haarA K 𝔞) := by
  unfold haarA
  exact ⟨Measure.addHaarMeasure_self⟩

instance instIsAddHaarMeasureHaarA : Measure.IsAddHaarMeasure (haarA K 𝔞) := by
  unfold haarA; infer_instance

instance instIsAddHaarMeasureMG : Measure.IsAddHaarMeasure (mG K 𝔞) :=
  Measure.prod.instIsAddHaarMeasure _ _

instance instSFiniteMG : SFinite (mG K 𝔞) := by unfold mG; infer_instance

end Instances

/-! ## Scaling `K_ℝ` by radii -/

/-- `w ↦ R·w` on `K_ℝ`, the inverse of `divR`. -/
def mulR (R : (K.K →+* ℂ) → ℝ) (x : mixedSpace K.K) : mixedSpace K.K :=
  (fun w => R w.1.embedding * x.1 w, fun w => (R w.1.embedding : ℂ) * x.2 w)

variable {K}

theorem mulR_divR {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (x : mixedSpace K.K) :
    mulR K R (divR K R x) = x := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have := (hR.1 w.1.embedding).ne'
    simp only [mulR, divR]
    field_simp
  · have : (R w.1.embedding : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hR.1 w.1.embedding).ne'
    simp only [mulR, divR]
    field_simp

theorem divR_mulR {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (x : mixedSpace K.K) :
    divR K R (mulR K R x) = x := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have := (hR.1 w.1.embedding).ne'
    simp only [mulR, divR]
    field_simp
  · have : (R w.1.embedding : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hR.1 w.1.embedding).ne'
    simp only [mulR, divR]
    field_simp

theorem mulR_add (R : (K.K →+* ℂ) → ℝ) (x y : mixedSpace K.K) :
    mulR K R (x + y) = mulR K R x + mulR K R y := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · simp [mulR, mul_add]
  · simp [mulR, mul_add]

theorem mulR_sub (R : (K.K →+* ℂ) → ℝ) (x y : mixedSpace K.K) :
    mulR K R (x - y) = mulR K R x - mulR K R y := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · simp [mulR, mul_sub]
  · simp [mulR, mul_sub]

theorem continuous_mulR (R : (K.K →+* ℂ) → ℝ) : Continuous (mulR K R) := by
  unfold mulR
  fun_prop

theorem continuous_divR (R : (K.K →+* ℂ) → ℝ) : Continuous (divR K R) := by
  unfold divR
  fun_prop

/-- `mulR` as an additive equivalence. -/
def mulREquiv {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) : mixedSpace K.K ≃+ mixedSpace K.K where
  toFun := mulR K R
  invFun := divR K R
  left_inv := divR_mulR hR
  right_inv := mulR_divR hR
  map_add' := mulR_add R

theorem normAtPlace_mulR {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (w : InfinitePlace K.K)
    (x : mixedSpace K.K) : normAtPlace w (mulR K R x) = R w.embedding * normAtPlace w x := by
  have hRw := hR.1 w.embedding
  by_cases h : IsReal w
  · rw [normAtPlace_apply_of_isReal h, normAtPlace_apply_of_isReal h]
    show ‖R w.embedding * x.1 ⟨w, h⟩‖ = _
    rw [norm_mul, Real.norm_of_nonneg hRw.le]
  · have h' := not_isReal_iff_isComplex.1 h
    rw [normAtPlace_apply_of_isComplex h', normAtPlace_apply_of_isComplex h']
    show ‖(R w.embedding : ℂ) * x.2 ⟨w, h'⟩‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRw.le]

theorem normAtPlace_divR {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (w : InfinitePlace K.K)
    (x : mixedSpace K.K) : normAtPlace w (divR K R x) = normAtPlace w x / R w.embedding := by
  have h := normAtPlace_mulR hR w (divR K R x)
  rw [mulR_divR hR] at h
  rw [h]
  have := (hR.1 w.embedding).ne'
  field_simp

/-- **Scaling of Lebesgue measure**: `x(R) · vol(R⁻¹E) = vol(E)`. -/
theorem xR_mul_volume_preimage_mulR {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    {E : Set (mixedSpace K.K)} (hE : MeasurableSet E) :
    ENNReal.ofReal (xR K R) * volume (mulR K R ⁻¹' E) = volume E := by
  have hx := xR_pos K hR
  have hV := volBox_one_pos K
  set ν : Measure (mixedSpace K.K) := Measure.map (mulREquiv hR) volume with hν
  have hHaar : ν.IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map volume (mulREquiv hR) (continuous_mulR R) (continuous_divR R)
  have hmeas : Measurable (mulREquiv hR) := (continuous_mulR R).measurable
  have hνE : ∀ s, MeasurableSet s → ν s = volume (mulR K R ⁻¹' s) := fun s hs => by
    rw [hν, Measure.map_apply hmeas hs]
    rfl
  have hsmul := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure (mixedSpace K.K))
  set c : ℝ≥0 := ν.addHaarScalarFactor volume with hc
  -- the test set: the open box with radii `R`
  have hE₀ : MeasurableSet (convexBodyLT K.K fun w => (R w.embedding).toNNReal) :=
    (IsOpen.prod (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)
      (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)).measurableSet
  have hpre : mulR K R ⁻¹' (convexBodyLT K.K fun w => (R w.embedding).toNNReal)
      = convexBodyLT K.K fun w => ((fun _ : K.K →+* ℂ => (1 : ℝ)) w.embedding).toNNReal := by
    ext x
    rw [Set.mem_preimage, mem_convexBodyLT_iff, mem_convexBodyLT_iff]
    refine forall_congr' fun w => ?_
    rw [normAtPlace_mulR hR, Real.coe_toNNReal _ (hR.1 _).le, Real.coe_toNNReal _ zero_le_one]
    have := hR.1 w.embedding
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have h1 := hνE _ hE₀
  rw [hpre, volume_convexBodyLT_toNNReal K (fun _ => 1) (fun _ => zero_le_one) (fun _ => rfl),
    hsmul, _root_.smul_apply,
    volume_convexBodyLT_toNNReal K R (fun σ => (hR.1 σ).le) hR.2, volBox_eq K R,
    ENNReal.ofReal_mul hV.le] at h1
  -- `c * x(R) = 1`
  have hcx : (c : ℝ≥0∞) * ENNReal.ofReal (xR K R) = 1 := by
    have hV0 : ENNReal.ofReal (volBox K fun _ => 1) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hV
    have h1' : (c : ℝ≥0∞) * (ENNReal.ofReal (volBox K fun _ => 1) * ENNReal.ofReal (xR K R))
        = ENNReal.ofReal (volBox K fun _ => 1) := by
      rw [ENNReal.smul_def, smul_eq_mul] at h1
      exact h1
    have h2 : (c : ℝ≥0∞) * ENNReal.ofReal (xR K R) * ENNReal.ofReal (volBox K fun _ => 1)
        = 1 * ENNReal.ofReal (volBox K fun _ => 1) := by
      rw [one_mul]
      calc (c : ℝ≥0∞) * ENNReal.ofReal (xR K R) * ENNReal.ofReal (volBox K fun _ => 1)
          = (c : ℝ≥0∞) * (ENNReal.ofReal (volBox K fun _ => 1) * ENNReal.ofReal (xR K R)) := by
            ring
        _ = _ := h1'
    exact (ENNReal.mul_left_inj hV0 ENNReal.ofReal_ne_top).1 h2
  rw [← hνE E hE, hsmul, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
    mul_comm _ (c : ℝ≥0∞), hcx, one_mul]

/-! ## The level `M` in `𝔞̂` -/

section Adelic

variable (K) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The lattice `𝔞` as a type with its `ℤ`-module structure (the subtype of the submodule;
`emb`, `diagA` take elements of the subtype of the fractional ideal, which is the same type up
to unfolding). -/
abbrev Lat : Type := ↥(𝔞 : Submodule (𝓞 K.K) K.K)

/-- `M 𝔞̂`. -/
def MA (M : ℕ) : Set (AHat K 𝔞) := Set.range fun y : AHat K 𝔞 => M • y

theorem MA_isClosed (M : ℕ) : IsClosed (MA K 𝔞 M) :=
  (isCompact_range (continuous_nsmul _)).isClosed

/-- The diagonal image of an integer vector (in the coordinates of `basisA`). -/
def dgv (a : IdxA K 𝔞 → ℤ) : AHat K 𝔞 := fun p i => ((a i : ℤ) : ℤ_[(p : ℕ)])

theorem diagA_eq (y : Lat K 𝔞) : diagA K 𝔞 y = dgv K 𝔞 fun i => (basisA K 𝔞).repr y i := rfl

/-- The classes of `𝔞` modulo `M` exhaust `𝔞̂ / M𝔞̂`. -/
theorem exists_dgv_sub_mem {M : ℕ} (hM : 1 ≤ M) (x : AHat K 𝔞) :
    ∃ a : IdxA K 𝔞 → ℕ, (∀ i, a i < M) ∧ x - dgv K 𝔞 (fun i => (a i : ℤ)) ∈ MA K 𝔞 M := by
  have h : ∀ i : IdxA K 𝔞, ∃ a : ℕ, a < M ∧ ∀ p : Nat.Primes,
      ((M : ℕ) : ℤ_[(p : ℕ)]) ∣ x p i - (((a : ℕ) : ℤ) : ℤ_[(p : ℕ)]) := by
    intro i
    obtain ⟨c, hc⟩ := PartII.MainProof.exists_nat_padic_dvd hM fun p => x p i
    refine ⟨c % M, Nat.mod_lt _ (by omega), fun p => ?_⟩
    have h1 : x p i - (((c % M : ℕ) : ℤ) : ℤ_[(p : ℕ)])
        = (x p i - (c : ℤ_[(p : ℕ)])) + ((M : ℕ) : ℤ_[(p : ℕ)]) * ((c / M : ℕ) : ℤ_[(p : ℕ)]) := by
      have hd : (c : ℤ_[(p : ℕ)]) = ((c % M : ℕ) : ℤ_[(p : ℕ)])
          + ((M : ℕ) : ℤ_[(p : ℕ)]) * ((c / M : ℕ) : ℤ_[(p : ℕ)]) := by
        exact_mod_cast congrArg (Nat.cast (R := ℤ_[(p : ℕ)])) (Nat.mod_add_div c M).symm
      rw [Int.cast_natCast]; linear_combination hd
    rw [h1]; exact dvd_add (hc p) (dvd_mul_right _ _)
  choose a ha1 ha2 using h
  choose c hc using ha2
  refine ⟨a, ha1, ⟨fun p i => c i p, ?_⟩⟩
  funext p i
  show M • c i p = x p i - _
  rw [nsmul_eq_mul, ← hc i p]
  rfl

/-- `[𝔞̂ : M𝔞̂] ≤ M^{2g}`: `Haar(M𝔞̂) ≥ M^{-2g}`. -/
theorem haar_MA_ge {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ (M : ℝ≥0∞) ^ Fintype.card (IdxA K 𝔞) * haarA K 𝔞 (MA K 𝔞 M) := by
  set T : Finset (IdxA K 𝔞 → ℕ) := Fintype.piFinset fun _ : IdxA K 𝔞 => Finset.range M with hT
  have hcov : (Set.univ : Set (AHat K 𝔞)) ⊆ ⋃ a ∈ T,
      (fun x : AHat K 𝔞 => -dgv K 𝔞 (fun i => (a i : ℤ)) + x) ⁻¹' MA K 𝔞 M := by
    intro x _
    obtain ⟨a, ha, h⟩ := exists_dgv_sub_mem K 𝔞 hM x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    refine ⟨a, ?_, ?_⟩
    · rw [hT, Fintype.mem_piFinset]
      exact fun i => Finset.mem_range.2 (ha i)
    · rw [neg_add_eq_sub]; exact h
  have h1 : (1 : ℝ≥0∞) ≤ ∑ _a ∈ T, haarA K 𝔞 (MA K 𝔞 M) := by
    calc (1 : ℝ≥0∞) = haarA K 𝔞 Set.univ := measure_univ.symm
      _ ≤ haarA K 𝔞 (⋃ a ∈ T,
          (fun x : AHat K 𝔞 => -dgv K 𝔞 (fun i => (a i : ℤ)) + x) ⁻¹' MA K 𝔞 M) :=
        measure_mono hcov
      _ ≤ ∑ a ∈ T, haarA K 𝔞
          ((fun x : AHat K 𝔞 => -dgv K 𝔞 (fun i => (a i : ℤ)) + x) ⁻¹' MA K 𝔞 M) :=
        measure_biUnion_finset_le _ _
      _ = _ := Finset.sum_congr rfl fun a _ => measure_preimage_add _ _ _
  have hcard : T.card = M ^ Fintype.card (IdxA K 𝔞) := by
    rw [hT, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
  exact_mod_cast h1

/-- Distinct classes of `𝔞` modulo `M` are distinct in `𝔞̂ / M𝔞̂`. -/
theorem exists_nsmul_of_diagA_sub_mem {M : ℕ} {y y' : Lat K 𝔞} {v : AHat K 𝔞}
    (h : v - diagA K 𝔞 y ∈ MA K 𝔞 M) (h' : v - diagA K 𝔞 y' ∈ MA K 𝔞 M) :
    ∃ z : Lat K 𝔞, y' - y = M • z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  have hdvd : ∀ i, (M : ℤ) ∣ (basisA K 𝔞).repr y' i - (basisA K 𝔞).repr y i := by
    intro i
    refine PartII.MainProof.int_dvd_of_padic_dvd fun p => ⟨u p i - u' p i, ?_⟩
    have h1 : M • u p i = v p i - (((basisA K 𝔞).repr y i : ℤ) : ℤ_[(p : ℕ)]) :=
      congrFun (congrFun hu p) i
    have h2 : M • u' p i = v p i - (((basisA K 𝔞).repr y' i : ℤ) : ℤ_[(p : ℕ)]) :=
      congrFun (congrFun hu' p) i
    rw [nsmul_eq_mul] at h1 h2
    push_cast
    linear_combination h2 - h1
  choose c hc using hdvd
  refine ⟨∑ i, c i • basisA K 𝔞 i, ?_⟩
  apply (basisA K 𝔞).ext_elem
  intro i
  have hr : (basisA K 𝔞).repr (∑ i, c i • basisA K 𝔞 i) i = c i := by
    rw [Module.Basis.repr_sum_self]
  rw [map_sub, map_nsmul, sub_apply, _root_.smul_apply, hr, hc i, nsmul_eq_mul]

/-- The sets `M𝔞̂` are a neighbourhood base at `0`. -/
theorem exists_MA_subset {V : Set (AHat K 𝔞)} (hV : V ∈ 𝓝 (0 : AHat K 𝔞)) :
    ∃ M : ℕ, 1 ≤ M ∧ MA K 𝔞 M ⊆ V := by
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, htV⟩ := hV
  have h2 : ∀ p ∈ I, ∀ᶠ k : ℕ in atTop, ∀ y : AHatP K 𝔞 (p : ℕ), k.factorial • y ∈ t p := by
    intro p _
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp (ht p)
    have hp1 : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
    filter_upwards [eventually_ge_atTop ((p : ℕ) ^ n)] with k hk y
    apply hεt
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (pow_pos p.2.pos n) hk
    have hnorm : ‖((k.factorial : ℕ) : ℤ_[(p : ℕ)])‖ ≤ ((p : ℕ) : ℝ)⁻¹ ^ n := by
      rw [hc]; push_cast
      rw [norm_mul, norm_pow, PadicInt.norm_p]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    have hcomp : ∀ a : ℤ_[(p : ℕ)], ‖k.factorial • a‖ < ε := by
      intro a
      rw [nsmul_eq_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _))
        (lt_of_le_of_lt hnorm hn)
    show dist (k.factorial • y) (0 : AHatP K 𝔞 (p : ℕ)) < ε
    rw [dist_zero_right, pi_norm_lt_iff hε]
    exact fun i => hcomp (y i)
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finite hI).2 h2).exists
  refine ⟨k.factorial, Nat.factorial_pos k, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact htV fun p hp => hk p hp (y p)

end Adelic

/-! ## The cells in `G` -/

section Cells

variable (K) {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

/-- `U_{M,R} = {(w, a) : R·w ∈ M D, a ∈ M𝔞̂}`. -/
def cellG (M : ℕ) (R : (K.K →+* ℂ) → ℝ) : Set (G K 𝔞) :=
  (mulR K R ⁻¹' ((M : ℝ) • fundD K h𝔞)) ×ˢ MA K 𝔞 M

theorem measurableSet_smul_fundD {M : ℕ} (hM : 1 ≤ M) :
    MeasurableSet ((M : ℝ) • fundD K h𝔞) :=
  (ZSpan.fundamentalDomain_measurableSet (latB K h𝔞)).const_smul_of_ne_zero
    (by exact_mod_cast (show M ≠ 0 by omega))

theorem measurableSet_cellG {M : ℕ} (hM : 1 ≤ M) (R : (K.K →+* ℂ) → ℝ) :
    MeasurableSet (cellG K h𝔞 M R) :=
  ((continuous_mulR R).measurable (measurableSet_smul_fundD K h𝔞 hM)).prod
    (MA_isClosed K 𝔞 M).measurableSet

include h𝔞 in
theorem card_idxA : Fintype.card (IdxA K 𝔞) = Module.finrank ℝ (mixedSpace K.K) :=
  (Module.finrank_eq_card_basis (latB K h𝔞)).symm

theorem xR_mul_mG_cellG {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    ENNReal.ofReal (xR K R) * mG K 𝔞 (cellG K h𝔞 M R)
      = ENNReal.ofReal (covolA K 𝔞) *
        ((M : ℝ≥0∞) ^ Fintype.card (IdxA K 𝔞) * haarA K 𝔞 (MA K 𝔞 M)) := by
  unfold cellG mG
  rw [Measure.prod_prod, ← mul_assoc,
    xR_mul_volume_preimage_mulR hR (measurableSet_smul_fundD K h𝔞 hM),
    Measure.addHaar_smul, volume_fundD, card_idxA K h𝔞,
    abs_of_nonneg (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ring

/-- `m(U_{M,R}) ≥ 1 / W_R`. -/
theorem covolA_le_xR_mul_mG_cellG {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ}
    (hR : IsRadii K.K R) :
    ENNReal.ofReal (covolA K 𝔞) ≤ ENNReal.ofReal (xR K R) * mG K 𝔞 (cellG K h𝔞 M R) := by
  rw [xR_mul_mG_cellG K h𝔞 hM hR]
  calc ENNReal.ofReal (covolA K 𝔞) = ENNReal.ofReal (covolA K 𝔞) * 1 := (mul_one _).symm
    _ ≤ _ := by gcongr; exact haar_MA_ge K 𝔞 hM

theorem mG_cellG_lt_top {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    mG K 𝔞 (cellG K h𝔞 M R) < ⊤ := by
  have h := xR_mul_mG_cellG K h𝔞 hM hR
  have h1 : haarA K 𝔞 (MA K 𝔞 M) ≤ 1 := prob_le_one
  have h2 : ENNReal.ofReal (xR K R) * mG K 𝔞 (cellG K h𝔞 M R) ≠ ⊤ := by
    rw [h]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ?_)
    exact (lt_of_le_of_lt h1 ENNReal.one_lt_top).ne
  exact ENNReal.lt_top_of_mul_ne_top_right h2
    (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact xR_pos K hR)

/-- In real numbers: `covol(𝔞) ≤ x(R) m(U_{M,R})`. -/
theorem covolA_le_xR_mul_toReal {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ}
    (hR : IsRadii K.K R) :
    covolA K 𝔞 ≤ xR K R * (mG K 𝔞 (cellG K h𝔞 M R)).toReal := by
  have h := covolA_le_xR_mul_mG_cellG K h𝔞 hM hR
  have hx := xR_pos K hR
  rw [← ENNReal.ofReal_toReal (mG_cellG_lt_top K h𝔞 hM hR).ne, ← ENNReal.ofReal_mul hx.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hx.le ENNReal.toReal_nonneg)).1 h

/-- **`nc:eq:boxcount`**: a translate of `U_{M,R}` contains at most one point `(z/R, z)`,
`z ∈ 𝔞`. -/
theorem cellG_unique {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    {v : G K 𝔞} {y y' : Lat K 𝔞} (h : v - emb K 𝔞 R y ∈ cellG K h𝔞 M R)
    (h' : v - emb K 𝔞 R y' ∈ cellG K h𝔞 M R) : y = y' := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  obtain ⟨z, hz⟩ := exists_nsmul_of_diagA_sub_mem K 𝔞 h.2 h'.2
  have h1 : mulR K R v.1 - mixedEmbedding K.K (y : K.K) ∈ (M : ℝ) • fundD K h𝔞 := by
    have := h.1
    rw [Set.mem_preimage] at this
    have e : (v - emb K 𝔞 R y).1 = v.1 - divR K R (mixedEmbedding K.K (y : K.K)) := rfl
    rwa [e, mulR_sub, mulR_divR hR] at this
  have h1' : mulR K R v.1 - mixedEmbedding K.K (y' : K.K) ∈ (M : ℝ) • fundD K h𝔞 := by
    have := h'.1
    rw [Set.mem_preimage] at this
    have e : (v - emb K 𝔞 R y').1 = v.1 - divR K R (mixedEmbedding K.K (y' : K.K)) := rfl
    rwa [e, mulR_sub, mulR_divR hR] at this
  obtain ⟨a, ha, hae⟩ := Set.mem_smul_set.1 h1
  obtain ⟨a', ha', hae'⟩ := Set.mem_smul_set.1 h1'
  have hzK : ((y' : K.K) - (y : K.K)) = M • (z : K.K) := by
    have := congrArg (fun t : Lat K 𝔞 => (t : K.K)) hz
    simpa using this
  have h3 : mixedEmbedding K.K (z : K.K) = a - a' := by
    have h4 : (M : ℝ) • mixedEmbedding K.K (z : K.K) = (M : ℝ) • (a - a') := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← hzK, map_sub, smul_sub, hae, hae']
      abel
    exact smul_right_injective _ hM0 h4
  have h5 : (0 : K.K) = (z : K.K) :=
    cell_unique K h𝔞 (x := a) (Submodule.zero_mem _) z.2 (by simpa using ha)
      (by rw [h3]; simpa using ha')
  have hz0 : z = 0 := Subtype.ext h5.symm
  rw [hz0, smul_zero, sub_eq_zero] at hz
  exact hz.symm

/-- The sets `U_{M,R}` shrink to `0`. -/
theorem cellG_subset {W : Set (G K 𝔞)} (hW : W ∈ 𝓝 (0 : G K 𝔞)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ ρ₀ : ℝ, ∀ R : (K.K →+* ℂ) → ℝ, IsRadii K.K R → (∀ σ, ρ₀ ≤ R σ) →
      cellG K h𝔞 M R ⊆ W := by
  have hW' : W ∈ 𝓝 ((0 : mixedSpace K.K), (0 : AHat K 𝔞)) := hW
  obtain ⟨V, hV, V', hV', hVW⟩ := mem_nhds_prod_iff.mp hW'
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨M, hM, hMV⟩ := exists_MA_subset K 𝔞 hV'
  have hδ := cellDiam_nonneg K h𝔞
  refine ⟨M, hM, M * cellDiam K h𝔞 / r + 1, fun R hR hρ x hx => ?_⟩
  have hmem : (x.1, x.2) ∈ V ×ˢ V' := by
    refine ⟨hrV ?_, hMV hx.2⟩
    rw [Metric.mem_ball, dist_zero_right, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
    intro w _
    obtain ⟨a, ha, hae⟩ := Set.mem_smul_set.1 hx.1
    have h1 : R w.embedding * normAtPlace w x.1 = M * normAtPlace w a := by
      rw [← normAtPlace_mulR hR, ← hae, normAtPlace_smul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 := fundD_bound K h𝔞 ha w
    have h3 := hρ w.embedding
    have hRw := hR.1 w.embedding
    have h4 : M * cellDiam K h𝔞 / r < R w.embedding := by linarith
    rw [div_lt_iff₀ hr] at h4
    have h5 : (M : ℝ) * normAtPlace w a ≤ M * cellDiam K h𝔞 :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have h6 : R w.embedding * normAtPlace w x.1 < R w.embedding * r := by linarith
    exact lt_of_mul_lt_mul_left h6 hRw.le
  exact hVW hmem

/-! ## Sums over lattice points against the Haar integral -/

/-- The functional form of `nc:eq:boxcount`. -/
theorem sum_le_integral {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (S : Finset (Lat K 𝔞)) {g : G K 𝔞 → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g (mG K 𝔞))
    {ε : ℝ} (hε : ∀ x, ∀ u ∈ cellG K h𝔞 M R, g x ≤ g (x + u) + ε) :
    (mG K 𝔞 (cellG K h𝔞 M R)).toReal * ∑ z ∈ S, g (emb K 𝔞 R z)
      ≤ ∫ x, g x ∂(mG K 𝔞) + ε * (mG K 𝔞 (cellG K h𝔞 M R)).toReal * S.card := by
  have hBm := measurableSet_cellG K h𝔞 hM R
  have hBfin := mG_cellG_lt_top K h𝔞 hM hR
  set B := cellG K h𝔞 M R with hB
  set b : ℝ := (mG K 𝔞 B).toReal with hb
  set h : Lat K 𝔞 → G K 𝔞 → ℝ := fun z v => if v - emb K 𝔞 R z ∈ B then g v else 0 with hh
  have hset : ∀ z : Lat K 𝔞, MeasurableSet {v : G K 𝔞 | v - emb K 𝔞 R z ∈ B} := fun z =>
    (measurable_id.sub_const _) hBm
  have hhi : ∀ z, Integrable (h z) (mG K 𝔞) := by
    intro z
    have : h z = Set.indicator {v : G K 𝔞 | v - emb K 𝔞 R z ∈ B} g := by
      funext v; simp [hh, Set.indicator]
    rw [this]; exact hgi.indicator (hset z)
  -- one point
  have h1 : ∀ z, b * g (emb K 𝔞 R z) ≤ ∫ v, h z v ∂(mG K 𝔞) + ε * b := by
    intro z
    have e1 : ∫ v, h z v ∂(mG K 𝔞) = ∫ u in B, g (emb K 𝔞 R z + u) ∂(mG K 𝔞) := by
      rw [← integral_add_left_eq_self (h z) (emb K 𝔞 R z), ← integral_indicator hBm]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp [hh, Set.indicator]
    have e2 : ∫ u in B, (g (emb K 𝔞 R z + u) + ε) ∂(mG K 𝔞)
        = ∫ u in B, g (emb K 𝔞 R z + u) ∂(mG K 𝔞) + ε * b := by
      rw [integral_add ((hgi.comp_add_left _).integrableOn) (integrableOn_const hBfin.ne),
        setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have e3 : ∫ _u in B, g (emb K 𝔞 R z) ∂(mG K 𝔞) = b * g (emb K 𝔞 R z) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [e1, ← e2, ← e3]
    refine setIntegral_mono_on (integrableOn_const hBfin.ne)
      (((hgi.comp_add_left _).integrableOn).add (integrableOn_const hBfin.ne)) hBm fun u hu => ?_
    exact hε _ u hu
  have h2 : ∑ z ∈ S, ∫ v, h z v ∂(mG K 𝔞) ≤ ∫ x, g x ∂(mG K 𝔞) := by
    refine (integral_finsetSum S fun z _ => hhi z).symm.le.trans ?_
    refine integral_mono (integrable_finsetSum _ fun z _ => hhi z) hgi fun v => ?_
    show ∑ z ∈ S, h z v ≤ _
    have : ∑ z ∈ S, h z v = ((S.filter fun z => v - emb K 𝔞 R z ∈ B).card : ℝ) * g v := by
      simp only [hh]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [this]
    have hc : (S.filter fun z => v - emb K 𝔞 R z ∈ B).card ≤ 1 := by
      refine Finset.card_le_one.2 fun y hy y' hy' => ?_
      exact cellG_unique K h𝔞 hM hR (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hy').2
    have hc' : ((S.filter fun z => v - emb K 𝔞 R z ∈ B).card : ℝ) ≤ 1 := by exact_mod_cast hc
    nlinarith [hg0 v]
  calc b * ∑ z ∈ S, g (emb K 𝔞 R z) = ∑ z ∈ S, b * g (emb K 𝔞 R z) := Finset.mul_sum _ _ _
    _ ≤ ∑ z ∈ S, (∫ v, h z v ∂(mG K 𝔞) + ε * b) := Finset.sum_le_sum fun z _ => h1 z
    _ = ∑ z ∈ S, ∫ v, h z v ∂(mG K 𝔞) + ε * b * S.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by linarith [h2]

/-- The normalised form: `W_R⁻¹ ∑_{z ∈ S} g(z/R, z) ≤ ∫ g dm + ε |S| / W_R`. -/
theorem lam_le_integral {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (S : Finset (Lat K 𝔞)) {g : G K 𝔞 → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g (mG K 𝔞))
    {ε : ℝ} (hε : ∀ x, ∀ u ∈ cellG K h𝔞 M R, g x ≤ g (x + u) + ε) :
    lam K 𝔞 R S g ≤ ∫ x, g x ∂(mG K 𝔞) + ε * ((WR K 𝔞 R)⁻¹ * S.card) := by
  have h1 := sum_le_integral K h𝔞 hM hR S hg0 hgi hε
  have hb1 := covolA_le_xR_mul_toReal K h𝔞 hM hR
  set b : ℝ := (mG K 𝔞 (cellG K h𝔞 M R)).toReal with hb
  have hx := xR_pos K hR
  have hcov := covolA_pos K h𝔞
  have hW : 0 < WR K 𝔞 R := div_pos hx hcov
  have hb0 : 0 < b := by
    by_contra hneg
    have : xR K R * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le (not_lt.1 hneg)
    linarith
  have hbW : 1 ≤ b * WR K 𝔞 R := by
    unfold WR
    rw [← mul_div_assoc, le_div_iff₀ hcov]
    linarith
  have hI : 0 ≤ ∫ x, g x ∂(mG K 𝔞) := integral_nonneg hg0
  set Sg : ℝ := ∑ z ∈ S, g (emb K 𝔞 R z) with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun z _ => hg0 _
  show (WR K 𝔞 R)⁻¹ * Sg ≤ _
  have h3 : b * WR K 𝔞 R * ((WR K 𝔞 R)⁻¹ * Sg)
      ≤ b * WR K 𝔞 R * (∫ x, g x ∂(mG K 𝔞) + ε * ((WR K 𝔞 R)⁻¹ * S.card)) := by
    have e1 : b * WR K 𝔞 R * ((WR K 𝔞 R)⁻¹ * Sg) = b * Sg := by field_simp
    have e2 : b * WR K 𝔞 R * (∫ x, g x ∂(mG K 𝔞) + ε * ((WR K 𝔞 R)⁻¹ * S.card))
        = b * WR K 𝔞 R * ∫ x, g x ∂(mG K 𝔞) + ε * b * S.card := by field_simp
    rw [e1, e2]
    have : ∫ x, g x ∂(mG K 𝔞) ≤ b * WR K 𝔞 R * ∫ x, g x ∂(mG K 𝔞) :=
      le_mul_of_one_le_left hI hbW
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

end Cells

end

end Geo
end PartIV
end ArithmeticRigidity
