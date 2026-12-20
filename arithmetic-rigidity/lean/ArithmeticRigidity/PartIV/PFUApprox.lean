/-
# Part IV, Proposition `nc:prop:F`, Step 4: `PFW.Approx` (`nc:eq:approx`)

Paper: `hexagon/part4.tex`, lines 2638-2686.

## Main result (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`PFU.approx : NcSeparates K 𝔞 → PFW.Approx K 𝔞`**.

## Hypothesis

* **(L) `NcSeparates K 𝔞`**: the continuous characters of `Γ⁺` that are trivial on `κ(U¹)`
  separate the points of `Γ_nc = Γ⁺/κ(U¹)` (Pontryagin duality / Peter-Weyl for the compact
  abelian group `Γ_nc`; Mathlib has no such theorem for general compact abelian groups).
  It is derived in `PFUDual.lean` from the general statement `CompactAbelianSeparates`.

## Proved here

* `compactSpace_quot`: `Γ⁺/κ(U¹)` is compact (as a coset space; the image of
  `(K¹_ℝ ∩ 𝔅_B) × Γ_f`).
* `mem_box_of_h0_ne`, `hper_eq_sum` (the finite set `U₀`), `continuousOn_hper` (joint
  continuity in `(w, c, γ)` on compact sets), `continuous_hper`.
* `ncDensity`: (SW) for `Γ_nc`, from `NcSeparates` and Mathlib's Stone-Weierstrass theorem
  (`PFU.density`, `PFUStone.lean`).
* `intNc_hper`, `intC_poly` (the integral of a trigonometric polynomial is its coefficient at
  `1`; orthogonality `PFU.intC_char`), `hper_dist_le`.
* `approx`: the finite `ε/8`-net (`PFU.finite_net`), `Ξ₀`, `C_H`, and the estimate for `c_1`.

## ISSUES / differences from the paper

1. The paper covers the family `{h_𝗑 : 𝗑 ∈ Z₀}` with `w` *reduced* (and `Z₀` compact by
   `nc:eq:reducedsize`). Here reducedness is not used: if `h_𝗑 ≠ 0` there is `γ₀ ∈ K¹_ℝ` with
   `w γ₀ ∈ 𝔅_3`, `h_{(w,c)}` is the translate by `(γ₀⁻¹, 1)` of `h_{(wγ₀, c)}`, a translate of a
   trigonometric polynomial is one with the same characters, coefficients of the same absolute
   value and the same coefficient at `1`, and `∫_{Γ_nc}` is the same (`intNc_hper`). So the
   compact parameter set is `{w ∈ 𝔅_3 : 𝐍(w) ∈ 𝔗_9^{η₀}} × ∏_{p ∣ M} 𝔞_p`.
2. The hypotheses `LevelFn K 𝔞 M H` and `η₀ < 1` of `PFW.Approx` are not used (`c` runs over
   the compact group `∏_{p ∣ M} 𝔞_p` instead of `𝔞/M𝔞`).
3. `Γ⁺` is not commutative as a Lean type (`Loc.GU` is a group of matrices), so `Γ_nc` is used
   only as the coset space `Γ⁺ ⧸ κ(U¹)`; Stone-Weierstrass needs no group structure on it.
4. `κ|U¹` is a homomorphism for every `𝔞` (`PFU.kapU`), because an element of `Loc.GU` is
   determined by its action on the image of `𝔞` (`PFU.actGU_ext`).
5. No error found in the paper for Step 4. Two remarks: the paper's sentence "`𝖣 ⊂ K¹_ℝ` a
   compact set that meets every coset" reuses the letter `𝖣` of Step 1 for a different set;
   and the estimate `|c_1 - ∫ h_𝗑| ≤ ε/4` uses `∫_{Γ_nc} ξ = 0` for `ξ ≠ 1`, which is not said.
-/
import ArithmeticRigidity.PartIV.PFUGroup
import ArithmeticRigidity.PartIV.PFUStone

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal Pointwise Topology

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

open PartIII PF FibP FibM Loc PartII.Fibres HaarOne PFW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **(L) The characters of `Γ_nc` separate points** (Pontryagin duality, or the Peter-Weyl
theorem, for the compact abelian group `Γ_nc = Γ⁺/κ(U¹)`; the paper's input (SW) in Step 4,
line 2671, uses it): an element of `Γ⁺` on which every continuous character of `Γ⁺` trivial
on `κ(U¹)` is `1` lies in `κ(U¹)`. -/
def NcSeparates : Prop :=
  ∀ (M : ℕ) (hM : 1 ≤ M) (γ : GamP K 𝔞 M hM), (∀ ξ : NcChar K 𝔞 M hM, ξ.1 γ = 1) →
    ∃ u ∈ PartIV.U1 K, γ = kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)

variable {K 𝔞}

/-! ## `Γ_nc` is compact -/

/-- The compact set `(K¹_ℝ ∩ 𝔅_B) × Γ_f`. -/
def boxP (M : ℕ) (hM : 1 ≤ M) (B : ℝ) : Set (GamP K 𝔞 M hM) :=
  (Subtype.val ⁻¹' K1Rbox K B : Set (G1 K)) ×ˢ (Set.univ : Set (GamF K 𝔞 M hM))

theorem isCompact_boxG1 (B : ℝ) : IsCompact (Subtype.val ⁻¹' K1Rbox K B : Set (G1 K)) :=
  isClosedEmbedding_val.isCompact_preimage (isCompact_K1Rbox B)

theorem isCompact_boxP (M : ℕ) (hM : 1 ≤ M) (B : ℝ) : IsCompact (boxP (K := K) (𝔞 := 𝔞) M hM B) :=
  (isCompact_boxG1 B).prod isCompact_univ

variable (K 𝔞) in
theorem exists_domE_subset (M : ℕ) (hM : 1 ≤ M) : ∃ B : ℝ, domE K 𝔞 M hM ⊆ boxP M hM B := by
  obtain ⟨B, -, hDB, -⟩ := domU1_spec K
  exact ⟨B, Set.prod_mono hDB (Set.Subset.refl _)⟩

instance compactSpace_quot (M : ℕ) (hM : 1 ≤ M) :
    CompactSpace (GamP K 𝔞 M hM ⧸ Nnc K 𝔞 M hM) := by
  obtain ⟨B, hB⟩ := exists_domE_subset K 𝔞 M hM
  refine isCompact_univ_iff.1 ?_
  have h := (isCompact_boxP (K := K) (𝔞 := 𝔞) M hM B).image
    (QuotientGroup.continuous_mk (N := Nnc K 𝔞 M hM))
  refine h.of_isClosed_subset isClosed_univ fun y _ => ?_
  induction y using Quotient.inductionOn with | _ γ => ?_
  obtain ⟨u, hu, -⟩ := domE_part_one M hM γ
  refine ⟨γ * (kapU K 𝔞 M hM u)⁻¹, hB hu, ?_⟩
  refine Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  exact ⟨u, rfl⟩

/-! ## The support of `h₀` and local finiteness -/

theorem mem_FRbullet_of_away {η₀ : ℝ} (hη₀ : 0 < η₀) {t : mixedSpace K.F}
    (ht : t ∈ typeBoxAway K 9 η₀) : t ∈ FRbullet K :=
  ⟨ht.1.2, fun ρ hρ => (lt_of_lt_of_le hη₀ (ht.2 ρ hρ)).ne'⟩

/-- `B₀ = max(1, 9/η₀)`. -/
def Bz (η₀ : ℝ) : ℝ := max 1 (9 / η₀)

/-- If `H` is supported in `𝔅_3`, `w ∈ 𝔅_3` with `𝐍(w) ∈ 𝔗_9^{η₀}` and `h₀(γ) ≠ 0`, then
`γ_∞ ∈ K¹_ℝ ∩ 𝔅_{B₀}`. -/
theorem mem_box_of_h0_ne {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hs : SuppInBox K 𝔞 3 H) {η₀ : ℝ}
    (hη₀ : 0 < η₀) {w : mixedSpace K.K} (hw3 : w ∈ boxC K 3)
    (hw : normInf K w ∈ typeBoxAway K 9 η₀)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) {γ : GamP K 𝔞 M hM}
    (hγ : h0 hM H w c γ ≠ 0) : γ.1 ∈ (Subtype.val ⁻¹' K1Rbox K (Bz η₀) : Set (G1 K)) := by
  have hbox : w * γ.1.1 ∈ boxC K 3 := by
    by_contra hcon
    exact hγ (hs _ hcon)
  have h1 : (1 : mixedSpace K.K)⁻¹ * γ.1.1 ∈ K1Rbox K (Bz η₀) := by
    refine mem_K1Rbox_of (mem_FRbullet_of_away hη₀ hw) γ.1.2 one_mem_K1R hbox
      (by rwa [mul_one]) (le_max_left _ _) fun ρ hρ => ?_
    have h2 : η₀ ≤ normAtPlace ρ (normInf K w) := hw.2 ρ hρ
    have h3 : 9 / η₀ ≤ Bz η₀ := le_max_right _ _
    calc (3 : ℝ) ^ 2 = 9 / η₀ * η₀ := by field_simp; norm_num
      _ ≤ Bz η₀ * normAtPlace ρ (normInf K w) :=
        mul_le_mul h3 h2 hη₀.le (le_trans (by positivity) h3)
  rwa [inv_one, one_mul] at h1

/-- The parameter set `{(w, c) : w ∈ 𝔅_3, 𝐍(w) ∈ 𝔗_9^{η₀}}`. -/
def Zset (K : CField) (η₀ : ℝ) : Set (mixedSpace K.K) :=
  {w | w ∈ boxC K 3 ∧ normInf K w ∈ typeBoxAway K 9 η₀}

theorem isClosed_typeBoxAway (c η₀ : ℝ) : IsClosed (typeBoxAway K c η₀) := by
  have h1 : ∀ ρ : InfinitePlace K.F, Continuous fun t : mixedSpace K.F => normAtPlace ρ t :=
    fun ρ => mixedEmbedding.continuous_normAtPlace ρ
  unfold typeBoxAway typeBox
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine ((isClosed_iInter fun ρ => isClosed_le (h1 ρ) continuous_const).inter
    (isClosed_iInter fun ρ => isClosed_iInter fun h =>
      isClosed_le continuous_const ((continuous_apply _).comp continuous_fst))).inter
    (isClosed_iInter fun ρ => isClosed_iInter fun _ => isClosed_le continuous_const (h1 ρ))

theorem isCompact_Zset (η₀ : ℝ) : IsCompact (Zset K η₀) :=
  (isCompact_boxC 3).inter_right ((isClosed_typeBoxAway 9 η₀).preimage (FibN.continuous_normInf K))

/-! ## Continuity of the periodisation -/

/-- `(w, c, γ) ↦ h₀_{(w,c)}(γ g)` is jointly continuous. -/
theorem continuous_h0_joint {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (g : GamP K 𝔞 M hM) :
    Continuous fun q : (mixedSpace K.K × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)))
        × GamP K 𝔞 M hM => h0 hM H q.1.1 q.1.2 (q.2 * g) := by
  unfold h0
  refine hc.comp (Continuous.prodMk ?_ ((continuous_extI _).comp (continuous_pi fun p => ?_)))
  · exact (continuous_fst.comp continuous_fst).mul (continuous_subtypeVal.comp
      (continuous_fst.comp (continuous_snd.mul continuous_const)))
  · unfold actGU
    exact Continuous.matrix_mulVec (Units.continuous_val.comp (continuous_subtypeVal.comp
      ((continuous_apply p).comp (continuous_snd.comp (continuous_snd.mul continuous_const)))))
      ((continuous_apply p).comp (continuous_snd.comp continuous_fst))

theorem finite_U0 {C' : Set (G1 K)} (hC' : IsCompact C') (B : ℝ) :
    {u : PartIV.U1 K | ∃ a ∈ C', a * iota K u ∈ (Subtype.val ⁻¹' K1Rbox K B : Set (G1 K))}.Finite :=
  (finite_iota_mem K (hC'.inv.mul (isCompact_boxG1 B))).subset fun u ⟨a, ha, hau⟩ =>
    ⟨a⁻¹, Set.inv_mem_inv.2 ha, a * iota K u, hau, inv_mul_cancel_left _ _⟩

/-- On a compact set of parameters and of `γ_∞` the periodisation is a finite sum (the paper's
finite set `U₀`). -/
theorem hper_eq_sum {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hs : SuppInBox K 𝔞 3 H) {η₀ : ℝ}
    (hη₀ : 0 < η₀) {C' : Set (G1 K)} (hC' : IsCompact C') :
    ∃ S : Finset (PartIV.U1 K), ∀ w ∈ Zset K η₀,
      ∀ (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) (γ : GamP K 𝔞 M hM), γ.1 ∈ C' →
        hper hM H w c γ = ∑ u ∈ S, h0 hM H w c (γ * kapU K 𝔞 M hM u) := by
  refine ⟨(finite_U0 hC' (Bz η₀)).toFinset, fun w hw c γ hγ => ?_⟩
  rw [hper_eq]
  refine finsum_eq_sum_of_support_subset _ fun u hu => ?_
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  have h1 := mem_box_of_h0_ne hM hs hη₀ hw.1 hw.2 c hu
  have h2 : (γ * kapU K 𝔞 M hM u).1 = γ.1 * iota K u := by
    show γ.1 * (kapU K 𝔞 M hM u).1 = _
    rw [kapU_fst]
  rw [h2] at h1
  exact ⟨γ.1, hγ, h1⟩

theorem continuousOn_hper {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hs : SuppInBox K 𝔞 3 H) {η₀ : ℝ} (hη₀ : 0 < η₀) {C' : Set (G1 K)} (hC' : IsCompact C') :
    ContinuousOn (fun q : (mixedSpace K.K × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)))
        × GamP K 𝔞 M hM => hper hM H q.1.1 q.1.2 q.2)
      ((Zset K η₀ ×ˢ Set.univ) ×ˢ (C' ×ˢ Set.univ)) := by
  obtain ⟨S, hS⟩ := hper_eq_sum (𝔞 := 𝔞) hM hs hη₀ hC'
  refine (continuous_finsetSum S fun u _ =>
    continuous_h0_joint hM hc (kapU K 𝔞 M hM u)).continuousOn.congr fun q hq => ?_
  exact hS _ hq.1.1 _ _ hq.2.1

/-- `h_𝗑` is continuous on `Γ⁺` (for `w ∈ 𝔅_3`, `𝐍(w) ∈ 𝔗_9^{η₀}`). -/
theorem continuous_hper {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hs : SuppInBox K 𝔞 3 H) {η₀ : ℝ} (hη₀ : 0 < η₀) {w : mixedSpace K.K} (hw : w ∈ Zset K η₀)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) : Continuous (hper hM H w c) := by
  refine continuous_iff_continuousAt.2 fun γ => ?_
  obtain ⟨C', hC', hmem⟩ := exists_compact_mem_nhds γ.1
  obtain ⟨S, hS⟩ := hper_eq_sum (𝔞 := 𝔞) hM hs hη₀ hC'
  have h1 : ContinuousOn (hper hM H w c) (C' ×ˢ (Set.univ : Set (GamF K 𝔞 M hM))) :=
    (continuous_finsetSum S fun u _ =>
      (continuous_h0 hM hc w c).comp (continuous_mul_const (kapU K 𝔞 M hM u))).continuousOn.congr
        fun γ' hγ' => hS w hw c γ' hγ'.1
  exact h1.continuousAt (prod_mem_nhds hmem Filter.univ_mem)

/-! ## Density of the trigonometric polynomials (SW) -/

/-- **(SW) for `Γ_nc`**: every continuous function on `Γ⁺` that is invariant under `κ(U¹)` is a
uniform limit of finite linear combinations of characters of `Γ_nc`. From `NcSeparates` and
the Stone-Weierstrass theorem on `Γ⁺/κ(U¹)` (`PFU.density`). -/
theorem ncDensity (hsep : NcSeparates K 𝔞) (M : ℕ) (hM : 1 ≤ M) (h : GamP K 𝔞 M hM → ℝ)
    (hh : Continuous h) (hinv : ∀ γ u, h (γ * kapU K 𝔞 M hM u) = h γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : NcChar K 𝔞 M hM →₀ ℂ,
      ∀ γ, ‖(h γ : ℂ) - c.sum fun ξ a => a * ((ξ.1 γ : Circle) : ℂ)‖ ≤ δ := by
  refine density (Nnc K 𝔞 M hM) (fun (ξ : NcChar K 𝔞 M hM) γ => ((ξ.1 γ : Circle) : ℂ))
    (fun ξ => continuous_subtypeVal.comp ξ.1.continuous_toFun) ?_ ⟨ncOne K 𝔞 M hM, fun _ => rfl⟩
    ?_ ?_ ?_ (fun γ => (h γ : ℂ)) (Complex.continuous_ofReal.comp hh) ?_ hδ
  · rintro ξ γ _ ⟨u, rfl⟩
    show ((ξ.1 (γ * kapU K 𝔞 M hM u) : Circle) : ℂ) = _
    rw [ncChar_mul_kapU]
  · intro ξ ξ'
    refine ⟨⟨ξ.1 * ξ'.1, fun u hu => ?_⟩, fun γ => ?_⟩
    · show ξ.1 _ * ξ'.1 _ = 1
      rw [ξ.2 u hu, ξ'.2 u hu, one_mul]
    · show ((ξ.1 γ * ξ'.1 γ : Circle) : ℂ) = _
      rw [Circle.coe_mul]
  · intro ξ
    refine ⟨⟨ξ.1⁻¹, fun u hu => ?_⟩, fun γ => ?_⟩
    · show (ξ.1 _)⁻¹ = 1
      rw [ξ.2 u hu, inv_one]
    · show (((ξ.1 γ)⁻¹ : Circle) : ℂ) = _
      rw [Circle.coe_inv_eq_conj]; rfl
  · intro γ γ' hall
    have h1 : ∀ ξ : NcChar K 𝔞 M hM, ξ.1 (γ⁻¹ * γ') = 1 := fun ξ => by
      have := Circle.ext (hall ξ)
      rw [map_mul, map_inv, this, inv_mul_cancel]
    obtain ⟨u, hu, hγ⟩ := hsep M hM _ h1
    exact ⟨⟨u, hu⟩, hγ.symm⟩
  · rintro γ _ ⟨u, rfl⟩
    show ((h (γ * kapU K 𝔞 M hM u) : ℝ) : ℂ) = _
    rw [hinv]

/-! ## The integral over `Γ_nc` of functions and of trigonometric polynomials -/

theorem intNc_eq (M : ℕ) (hM : 1 ≤ M) (h : GamP K 𝔞 M hM → ℝ) :
    (intNc K 𝔞 M hM h : ℂ) = ∫ γ in domE K 𝔞 M hM, (h γ : ℂ) ∂(gamPlus K 𝔞 M hM) :=
  integral_ofReal.symm

/-- `∫_{Γ_nc} h_𝗑 = I(𝐍(w), c)` (`nc:eq:unfold` and `PFW.integral_h0`). -/
theorem intNc_hper {M : ℕ} (hM : 1 ≤ M) {H : G K 𝔞 → ℝ} (hc : Continuous H)
    (hs : SuppInBox K 𝔞 3 H) {w : mixedSpace K.K} (hw : normInf K w ∈ FRbullet K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) :
    intNc K 𝔞 M hM (hper hM H w c) = Iorb M hM H (normInf K w) c :=
  (unfold K 𝔞 M hM (h0 hM H w c) (continuous_h0 hM hc w c)
    (hasCompactSupport_h0 hM hs hw c)).trans (integral_h0 hM hc hw c)

theorem integrableOn_domE {M : ℕ} {hM : 1 ≤ M} {f : GamP K 𝔞 M hM → ℂ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ γ, ‖f γ‖ ≤ C) : IntegrableOn f (domE K 𝔞 M hM) (gamPlus K 𝔞 M hM) :=
  Measure.integrableOn_of_bounded (by rw [gamPlus_domE]; exact ENNReal.one_ne_top)
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- The integral over `Γ_nc` of a trigonometric polynomial is its coefficient at `1`. -/
theorem intC_poly {M : ℕ} {hM : 1 ≤ M} (Ξ : Finset (NcChar K 𝔞 M hM))
    (hΞ : ncOne K 𝔞 M hM ∈ Ξ) (a : NcChar K 𝔞 M hM → ℂ) :
    ∫ γ in domE K 𝔞 M hM, (∑ ξ ∈ Ξ, a ξ * ((ξ.1 γ : Circle) : ℂ)) ∂(gamPlus K 𝔞 M hM)
      = a (ncOne K 𝔞 M hM) := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    rw [Finset.sum_eq_single (ncOne K 𝔞 M hM)]
    · rw [intC_one, mul_one]
    · intro ξ _ hξ
      rw [intC_char ξ hξ, mul_zero]
    · intro h; exact absurd hΞ h
  · intro ξ _
    refine integrableOn_domE (C := ‖a ξ‖)
      (continuous_const.mul (continuous_subtypeVal.comp ξ.1.continuous_toFun)) fun γ => ?_
    rw [norm_mul, Circle.norm_coe, mul_one]

/-- The supremum over `Γ⁺` of `|h_𝗑 - h_𝗑'|` is attained on `(K¹_ℝ ∩ 𝔅_B) × Γ_f`. -/
theorem hper_dist_le {M : ℕ} (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) {B : ℝ}
    (hB : domE K 𝔞 M hM ⊆ boxP M hM B) (w w' : mixedSpace K.K)
    (c c' : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) {δ : ℝ}
    (h : ∀ γ ∈ boxP (K := K) (𝔞 := 𝔞) M hM B, |hper hM H w c γ - hper hM H w' c' γ| ≤ δ)
    (γ : GamP K 𝔞 M hM) : |hper hM H w c γ - hper hM H w' c' γ| ≤ δ := by
  obtain ⟨u, hu, -⟩ := domE_part_one M hM γ
  have h1 := h _ (hB hu)
  have e : ∀ (w : mixedSpace K.K) (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)),
      hper hM H w c (γ * (kapU K 𝔞 M hM u)⁻¹) = hper hM H w c γ := fun w c => by
    rw [← map_inv, hper_mul_kapU]
  rwa [e, e] at h1

/-! ## `nc:eq:approx` -/

/-- **`nc:eq:approx`** (Step 4), from the separation of points by the characters of `Γ_nc`. -/
theorem approx (hsep : NcSeparates K 𝔞) : Approx K 𝔞 := by
  intro M hM H ε η₀ hc _ hs hε hη₀ _
  obtain ⟨B, hB⟩ := exists_domE_subset K 𝔞 M hM
  have hε8 : 0 < ε / 8 := by positivity
  -- the compact parameter space and the compact set of `γ`
  have hcZ : CompactSpace {w : mixedSpace K.K // w ∈ Zset K η₀} :=
    isCompact_iff_compactSpace.1 (isCompact_Zset η₀)
  have hcP : CompactSpace {γ : GamP K 𝔞 M hM // γ ∈ boxP M hM B} :=
    isCompact_iff_compactSpace.1 (isCompact_boxP M hM B)
  have hF : Continuous fun q : ({w : mixedSpace K.K // w ∈ Zset K η₀}
      × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)))
      × {γ : GamP K 𝔞 M hM // γ ∈ boxP M hM B} => hper hM H q.1.1.1 q.1.2 q.2.1 := by
    refine (continuousOn_hper hM hc hs hη₀ (isCompact_boxG1 B)).comp_continuous
      (f := fun q : ({w : mixedSpace K.K // w ∈ Zset K η₀}
        × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)))
        × {γ : GamP K 𝔞 M hM // γ ∈ boxP M hM B} => ((q.1.1.1, q.1.2), q.2.1))
      (by fun_prop) fun q => ⟨⟨q.1.1.2, trivial⟩, q.2.2⟩
  obtain ⟨T, hT⟩ := finite_net (fun (z : {w : mixedSpace K.K // w ∈ Zset K η₀}
      × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)))
      (p : {γ : GamP K 𝔞 M hM // γ ∈ boxP M hM B}) => hper hM H z.1.1 z.2 p.1) hF hε8
  have hTall : ∀ z : {w : mixedSpace K.K // w ∈ Zset K η₀}
      × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)), ∃ t ∈ T, ∀ γ,
        |hper hM H z.1.1 z.2 γ - hper hM H t.1.1 t.2 γ| ≤ ε / 8 := fun z => by
    obtain ⟨t, ht, h⟩ := hT z
    exact ⟨t, ht, hper_dist_le hM H hB _ _ _ _ fun γ hγ => h ⟨γ, hγ⟩⟩
  -- trigonometric polynomials near the centres
  choose cf hcf using fun t : {w : mixedSpace K.K // w ∈ Zset K η₀}
      × (∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) =>
    ncDensity hsep M hM (hper hM H t.1.1 t.2) (continuous_hper hM hc hs hη₀ t.1.2 t.2)
      (fun γ u => hper_mul_kapU hM H _ _ γ u) hε8
  set Ξ₀ : Finset (NcChar K 𝔞 M hM) :=
    insert (ncOne K 𝔞 M hM) (T.biUnion fun t => (cf t).support) with hΞ₀
  set CH : ℝ := ∑ t ∈ T, ∑ ξ ∈ (cf t).support, ‖cf t ξ‖ with hCH
  have hsub : ∀ t ∈ T, (cf t).support ⊆ Ξ₀ := fun t ht ξ hξ =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, hξ⟩)
  have hsum : ∀ t ∈ T, ∀ γ : GamP K 𝔞 M hM,
      ((cf t).sum fun ξ a => a * ((ξ.1 γ : Circle) : ℂ))
        = ∑ ξ ∈ Ξ₀, cf t ξ * ((ξ.1 γ : Circle) : ℂ) := fun t ht γ =>
    Finset.sum_subset (hsub t ht) fun ξ _ hnot => by
      simp only [Finsupp.notMem_support_iff.1 hnot, zero_mul]
  have hCHle : ∀ t ∈ T, ∀ ξ, ‖cf t ξ‖ ≤ CH := fun t ht ξ => by
    by_cases hξ : ξ ∈ (cf t).support
    · exact (Finset.single_le_sum (f := fun ξ => ‖cf t ξ‖) (fun _ _ => norm_nonneg _) hξ).trans
        (Finset.single_le_sum (f := fun t => ∑ ξ ∈ (cf t).support, ‖cf t ξ‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ht)
    · rw [Finsupp.notMem_support_iff.1 hξ, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨Ξ₀, CH, Finset.mem_insert_self _ _,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun w c hw => ?_⟩
  by_cases hex : ∃ γ₀ : G1 K, w * γ₀.1 ∈ boxC K 3
  swap
  · -- `h_𝗑 = 0`
    have h0z : hper hM H w c = fun _ => 0 := funext fun γ => by
      rw [hper_eq]
      refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
      exact hs _ fun hbox => hex ⟨_, hbox⟩
    refine ⟨fun _ => 0, fun γ => ?_, fun ξ _ => ?_, ?_⟩
    · rw [h0z]; simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero,
        norm_zero]; positivity
    · rw [norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    · rw [h0z]
      have : intNc K 𝔞 M hM (fun _ => 0) = 0 := by unfold intNc; simp
      rw [this]; simp only [Complex.ofReal_zero, sub_zero, norm_zero]; positivity
  obtain ⟨γ₀, hγ₀⟩ := hex
  have hN : normInf K (w * γ₀.1) = normInf K w := by
    rw [normInf_mul, show normInf K γ₀.1 = 1 from γ₀.2, mul_one]
  have hz₀ : w * γ₀.1 ∈ Zset K η₀ := ⟨hγ₀, by rw [hN]; exact hw⟩
  obtain ⟨t, ht, htz⟩ := hTall (⟨w * γ₀.1, hz₀⟩, c)
  -- the approximation of `h_{(w γ₀, c)}`
  have key : ∀ γ : GamP K 𝔞 M hM, ‖(hper hM H (w * γ₀.1) c γ : ℂ)
      - ∑ ξ ∈ Ξ₀, cf t ξ * ((ξ.1 γ : Circle) : ℂ)‖ ≤ ε / 4 := fun γ => by
    have h1 := hcf t γ
    rw [hsum t ht] at h1
    have h2 : ‖(hper hM H (w * γ₀.1) c γ : ℂ) - (hper hM H t.1.1 t.2 γ : ℂ)‖ ≤ ε / 8 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact htz γ
    calc ‖(hper hM H (w * γ₀.1) c γ : ℂ) - ∑ ξ ∈ Ξ₀, cf t ξ * ((ξ.1 γ : Circle) : ℂ)‖
        ≤ ‖(hper hM H (w * γ₀.1) c γ : ℂ) - (hper hM H t.1.1 t.2 γ : ℂ)‖
          + ‖(hper hM H t.1.1 t.2 γ : ℂ) - ∑ ξ ∈ Ξ₀, cf t ξ * ((ξ.1 γ : Circle) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 8 + ε / 8 := add_le_add h2 h1
      _ = ε / 4 := by ring
  -- translation back to `w`
  have htr : ∀ γ : GamP K 𝔞 M hM,
      hper hM H w c γ = hper hM H (w * γ₀.1) c ((γ₀⁻¹, 1) * γ) := fun γ => by
    rw [← hper_translate]
    congr 1
    rw [mul_assoc]
    have : γ₀.1 * (γ₀⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ₀)
    rw [this, mul_one]
  refine ⟨fun ξ => cf t ξ * ((ξ.1 ((γ₀⁻¹, 1) : GamP K 𝔞 M hM) : Circle) : ℂ),
    fun γ => ?_, fun ξ _ => ?_, ?_⟩
  · have h1 := key ((γ₀⁻¹, 1) * γ)
    rw [← htr] at h1
    refine le_of_eq_of_le ?_ h1
    congr 2
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [map_mul, Circle.coe_mul, mul_assoc]
  · rw [norm_mul, Circle.norm_coe, mul_one]
    exact hCHle t ht ξ
  · have hone : cf t (ncOne K 𝔞 M hM)
        * (((ncOne K 𝔞 M hM).1 ((γ₀⁻¹, 1) : GamP K 𝔞 M hM) : Circle) : ℂ)
        = cf t (ncOne K 𝔞 M hM) := by
      have : (((ncOne K 𝔞 M hM).1 ((γ₀⁻¹, 1) : GamP K 𝔞 M hM) : Circle) : ℂ) = 1 := rfl
      rw [this, mul_one]
    have hFR := mem_FRbullet_of_away hη₀ hw
    have hint : intNc K 𝔞 M hM (hper hM H w c) = intNc K 𝔞 M hM (hper hM H (w * γ₀.1) c) := by
      rw [intNc_hper hM hc hs hFR c, intNc_hper hM hc hs (by rw [hN]; exact hFR) c, hN]
    show ‖cf t (ncOne K 𝔞 M hM)
        * (((ncOne K 𝔞 M hM).1 ((γ₀⁻¹, 1) : GamP K 𝔞 M hM) : Circle) : ℂ) - _‖ ≤ ε / 4
    rw [hone, hint, intNc_eq]
    -- `r = q - h` is continuous and bounded by `ε/4`
    set q : GamP K 𝔞 M hM → ℂ := fun γ => ∑ ξ ∈ Ξ₀, cf t ξ * ((ξ.1 γ : Circle) : ℂ) with hq
    set r : GamP K 𝔞 M hM → ℂ := fun γ => q γ - (hper hM H (w * γ₀.1) c γ : ℂ) with hr
    have hqc : Continuous q := continuous_finsetSum _ fun ξ _ =>
      continuous_const.mul (continuous_subtypeVal.comp ξ.1.continuous_toFun)
    have hrc : Continuous r :=
      hqc.sub (Complex.continuous_ofReal.comp (continuous_hper hM hc hs hη₀ hz₀ c))
    have hrb : ∀ γ, ‖r γ‖ ≤ ε / 4 := fun γ => by rw [hr, norm_sub_rev]; exact key γ
    have hqb : ∀ γ, ‖q γ‖ ≤ ∑ ξ ∈ Ξ₀, ‖cf t ξ‖ := fun γ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => by
        rw [norm_mul, Circle.norm_coe, mul_one])
    have hqi := integrableOn_domE hqc hqb
    have hri := integrableOn_domE hrc hrb
    have e1 : (fun γ => (hper hM H (w * γ₀.1) c γ : ℂ)) = fun γ => q γ - r γ := funext fun γ => by
      rw [hr]; ring
    rw [e1, integral_sub hqi hri, hq, intC_poly Ξ₀ (Finset.mem_insert_self _ _), sub_sub_cancel]
    exact norm_intC_le r hrb

end
end PFU
end PartIV
end ArithmeticRigidity
