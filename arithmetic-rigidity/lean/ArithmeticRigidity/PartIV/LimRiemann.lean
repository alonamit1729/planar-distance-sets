/-
# Part IV, Proposition `nc:prop:limit`, Step 1: Riemann sums over `𝔞` in `G = K_ℝ × 𝔞̂`

The sets `(z/R, z) + U_{M,R}`, `z ∈ 𝔞`, tile `G` exactly (`exists_emb_cell`, `Geo.cellG_unique`)
and have measure `1 / W_R` (`mG_cellG_toReal`; this needs `Haar(M𝔞̂) = M^{-2g}` exactly,
`haar_MA_eq`, where `GeoStep0Count` has `≥`).  Hence the two-sided Riemann sum estimate
`riemann`: for integrable `g` vanishing outside `𝔅_2 × 𝔞̂` with oscillation `≤ ε` over the cell,
`|W_R⁻¹ ∑_{z ∈ 𝔞 ∩ 𝔅(3R)} g(z/R, z) - ∫ g dm| ≤ ε |𝔞 ∩ 𝔅(3R)| / W_R`, and
`|𝔞 ∩ 𝔅(3R)| / W_R ≤ vol(𝔅_4)` (`card_T3_le`).

No ISSUES: everything in this file is proved.
-/
import ArithmeticRigidity.PartIV.LimKernel

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Lim

open PartIII PartII.Fibres

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## Additivity of the embedding -/

theorem divR_add (R : (K.K →+* ℂ) → ℝ) (x y : mixedSpace K.K) :
    divR K R (x + y) = divR K R x + divR K R y :=
  Prod.ext (funext fun _ => add_div _ _ _) (funext fun _ => add_div _ _ _)

theorem divR_neg (R : (K.K →+* ℂ) → ℝ) (x : mixedSpace K.K) :
    divR K R (-x) = -divR K R x :=
  Prod.ext (funext fun _ => neg_div _ _) (funext fun _ => neg_div _ _)

theorem diagA_add (y y' : Geo.Lat K 𝔞) :
    diagA K 𝔞 (y + y') = diagA K 𝔞 y + diagA K 𝔞 y' := by
  funext p i
  show ((((basisA K 𝔞).repr (y + y') i : ℤ)) : ℤ_[(p : ℕ)])
    = (((basisA K 𝔞).repr y i : ℤ) : ℤ_[(p : ℕ)]) + (((basisA K 𝔞).repr y' i : ℤ) : ℤ_[(p : ℕ)])
  rw [map_add, add_apply, Int.cast_add]

theorem diagA_neg (y : Geo.Lat K 𝔞) : diagA K 𝔞 (-y) = -diagA K 𝔞 y := by
  funext p i
  show ((((basisA K 𝔞).repr (-y) i : ℤ)) : ℤ_[(p : ℕ)])
    = -(((basisA K 𝔞).repr y i : ℤ) : ℤ_[(p : ℕ)])
  rw [map_neg, neg_apply, Int.cast_neg]

theorem diagA_nsmul (M : ℕ) (y : Geo.Lat K 𝔞) : diagA K 𝔞 (M • y) = M • diagA K 𝔞 y := by
  funext p i
  show ((((basisA K 𝔞).repr (M • y) i : ℤ)) : ℤ_[(p : ℕ)])
    = M • (((basisA K 𝔞).repr y i : ℤ) : ℤ_[(p : ℕ)])
  rw [map_nsmul, _root_.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  rfl

theorem emb_add (R : (K.K →+* ℂ) → ℝ) (y y' : Geo.Lat K 𝔞) :
    emb K 𝔞 R (y + y') = emb K 𝔞 R y + emb K 𝔞 R y' := by
  refine Prod.ext ?_ (diagA_add y y')
  show divR K R (mixedEmbedding K.K ((y : K.K) + (y' : K.K))) = _
  rw [map_add, divR_add]
  rfl

theorem emb_neg (R : (K.K →+* ℂ) → ℝ) (y : Geo.Lat K 𝔞) :
    emb K 𝔞 R (-y) = -emb K 𝔞 R y := by
  refine Prod.ext ?_ (diagA_neg y)
  show divR K R (mixedEmbedding K.K (-(y : K.K))) = _
  rw [map_neg, divR_neg]
  rfl

theorem emb_sub (R : (K.K →+* ℂ) → ℝ) (y y' : Geo.Lat K 𝔞) :
    emb K 𝔞 R (y - y') = emb K 𝔞 R y - emb K 𝔞 R y' := by
  rw [sub_eq_add_neg, emb_add, emb_neg, ← sub_eq_add_neg]

theorem emb_zero (R : (K.K →+* ℂ) → ℝ) : emb K 𝔞 R (0 : Geo.Lat K 𝔞) = 0 := by
  have h := emb_add (K := K) (𝔞 := 𝔞) R 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-! ## `Haar(M𝔞̂) = M^{-2g}` -/

/-- The lattice point with coordinates `a`. -/
def latOf (a : IdxA K 𝔞 → ℤ) : Geo.Lat K 𝔞 := ∑ i, a i • basisA K 𝔞 i

theorem diagA_latOf (a : IdxA K 𝔞 → ℤ) : diagA K 𝔞 (latOf a) = Geo.dgv K 𝔞 a := by
  funext p i
  show ((((basisA K 𝔞).repr (latOf a) i : ℤ)) : ℤ_[(p : ℕ)]) = ((a i : ℤ) : ℤ_[(p : ℕ)])
  unfold latOf
  rw [Module.Basis.repr_sum_self]

theorem haar_MA_eq {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ≥0∞) ^ Fintype.card (IdxA K 𝔞) * haarA K 𝔞 (Geo.MA K 𝔞 M) = 1 := by
  refine le_antisymm ?_ (Geo.haar_MA_ge K 𝔞 hM)
  set T : Finset (IdxA K 𝔞 → ℕ) := Fintype.piFinset fun _ : IdxA K 𝔞 => Finset.range M with hT
  set A : (IdxA K 𝔞 → ℕ) → Set (AHat K 𝔞) := fun a =>
    (fun x : AHat K 𝔞 => -Geo.dgv K 𝔞 (fun i => (a i : ℤ)) + x) ⁻¹' Geo.MA K 𝔞 M with hA
  have hmeas : ∀ a ∈ T, MeasurableSet (A a) := fun a _ =>
    (measurable_const_add _) (Geo.MA_isClosed K 𝔞 M).measurableSet
  have hdisj : (T : Set (IdxA K 𝔞 → ℕ)).PairwiseDisjoint A := by
    intro a ha a' ha' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hne
    have h1 : x - diagA K 𝔞 (latOf fun i => (a i : ℤ)) ∈ Geo.MA K 𝔞 M := by
      rw [diagA_latOf, sub_eq_neg_add]; exact hx
    have h2 : x - diagA K 𝔞 (latOf fun i => (a' i : ℤ)) ∈ Geo.MA K 𝔞 M := by
      rw [diagA_latOf, sub_eq_neg_add]; exact hx'
    obtain ⟨z, hz⟩ := Geo.exists_nsmul_of_diagA_sub_mem K 𝔞 h1 h2
    funext i
    have h3 := congrArg (fun t : Geo.Lat K 𝔞 => (basisA K 𝔞).repr t i) hz
    simp only [map_sub, sub_apply, map_nsmul, _root_.smul_apply] at h3
    unfold latOf at h3
    rw [Module.Basis.repr_sum_self, Module.Basis.repr_sum_self, nsmul_eq_mul] at h3
    have ha1 : a i < M := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ha) i)
    have ha2 : a' i < M := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ha') i)
    have h4 : (M : ℤ) ∣ (a' i : ℤ) - (a i : ℤ) := ⟨_, h3⟩
    have h5 : (a' i : ℤ) - (a i : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h4
      rw [abs_lt]; constructor <;> omega
    omega
  have h1 : ∑ a ∈ T, haarA K 𝔞 (A a) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have h2 : ∑ a ∈ T, haarA K 𝔞 (A a) = ∑ _a ∈ T, haarA K 𝔞 (Geo.MA K 𝔞 M) :=
    Finset.sum_congr rfl fun a _ => measure_preimage_add _ _ _
  have hcard : T.card = M ^ Fintype.card (IdxA K 𝔞) := by
    rw [hT, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]
  rw [h2, Finset.sum_const, hcard, nsmul_eq_mul] at h1
  exact_mod_cast h1

/-! ## The cells -/

section Cells

variable (h𝔞 : 𝔞 ≠ 0)

/-- `m(U_{M,R}) = 1 / W_R`. -/
theorem mG_cellG_toReal {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    (mG K 𝔞 (Geo.cellG K h𝔞 M R)).toReal = (WR K 𝔞 R)⁻¹ := by
  have h := Geo.xR_mul_mG_cellG K h𝔞 hM hR
  rw [haar_MA_eq hM, mul_one] at h
  have hx := xR_pos K hR
  have hfin := Geo.mG_cellG_lt_top K h𝔞 hM hR
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (Geo.covolA_pos K h𝔞).le] at h2
  unfold WR
  rw [inv_div, eq_div_iff hx.ne']
  linarith

/-- The cells `(z/R, z) + U_{M,R}`, `z ∈ 𝔞`, cover `G`. -/
theorem exists_emb_cell {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (v : G K 𝔞) : ∃ z : Geo.Lat K 𝔞, v - emb K 𝔞 R z ∈ Geo.cellG K h𝔞 M R := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  obtain ⟨a, -, ha⟩ := Geo.exists_dgv_sub_mem K 𝔞 hM v.2
  set y₀ : Geo.Lat K 𝔞 := latOf fun i => (a i : ℤ) with hy₀
  set x : mixedSpace K.K :=
    (M : ℝ)⁻¹ • (Geo.mulR K R v.1 - mixedEmbedding K.K (y₀ : K.K)) with hx
  obtain ⟨t, ht, htx⟩ := Geo.exists_cell K h𝔞 x
  set t' : Geo.Lat K 𝔞 := ⟨t, ht⟩ with ht'
  refine ⟨y₀ + M • t', ?_, ?_⟩
  · rw [Set.mem_preimage]
    have e : (v - emb K 𝔞 R (y₀ + M • t')).1
        = v.1 - divR K R (mixedEmbedding K.K ((y₀ + M • t' : Geo.Lat K 𝔞) : K.K)) := rfl
    rw [e, Geo.mulR_sub, Geo.mulR_divR hR]
    refine Set.mem_smul_set.2 ⟨x - mixedEmbedding K.K t, htx, ?_⟩
    have e2 : ((y₀ + M • t' : Geo.Lat K 𝔞) : K.K) = (y₀ : K.K) + M • t := rfl
    rw [e2, map_add, map_nsmul, smul_sub, hx, smul_inv_smul₀ hM0, Nat.cast_smul_eq_nsmul]
    abel
  · have e : (v - emb K 𝔞 R (y₀ + M • t')).2 = v.2 - diagA K 𝔞 (y₀ + M • t') := rfl
    rw [e, diagA_add, diagA_nsmul, hy₀, diagA_latOf, ← sub_sub]
    rw [sub_eq_add_neg]
    exact MA_add ha (MA_neg (MA_nsmul M _))

end Cells

/-! ## Riemann sums -/

section Riemann

variable (h𝔞 : 𝔞 ≠ 0)

include h𝔞 in
/-- The lattice points with `‖z/R‖ ≤ ρ` form a finite set. -/
theorem exists_T {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : Finset (Geo.Lat K 𝔞), ∀ z, z ∈ T ↔ ‖(emb K 𝔞 R z).1‖ ≤ ρ := by
  have hR' : IsRadii K.K fun σ => ρ * R σ :=
    ⟨fun σ => mul_pos hρ (hR.1 σ), fun σ => by show ρ * R _ = ρ * R σ; rw [hR.2]⟩
  have hfin := Geo.modelSetK_finite K h𝔞 hR'
  have hfin' : {z : Geo.Lat K 𝔞 | (z : K.K) ∈ modelSetK K 𝔞 fun σ => ρ * R σ}.Finite :=
    hfin.preimage Subtype.val_injective.injOn
  refine ⟨hfin'.toFinset, fun z => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← mem_boxC_iff]
  show _ ↔ divR K R (mixedEmbedding K.K (z : K.K)) ∈ boxC K ρ
  rw [divR_mem_boxC hR]
  exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩

/-- The translated cell `(z/R, z) + U_{M,R}`. -/
def cellAt (M : ℕ) (R : (K.K →+* ℂ) → ℝ) (z : Geo.Lat K 𝔞) : Set (G K 𝔞) :=
  (fun v : G K 𝔞 => v + -emb K 𝔞 R z) ⁻¹' Geo.cellG K h𝔞 M R

theorem measurableSet_cellAt {M : ℕ} (hM : 1 ≤ M) (R : (K.K →+* ℂ) → ℝ) (z : Geo.Lat K 𝔞) :
    MeasurableSet (cellAt h𝔞 M R z) :=
  (measurable_add_const _) (Geo.measurableSet_cellG K h𝔞 hM R)

theorem mG_cellAt (M : ℕ) (R : (K.K →+* ℂ) → ℝ) (z : Geo.Lat K 𝔞) :
    mG K 𝔞 (cellAt h𝔞 M R z) = mG K 𝔞 (Geo.cellG K h𝔞 M R) :=
  measure_preimage_add_right _ _ _

theorem cellAt_disjoint {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (T : Finset (Geo.Lat K 𝔞)) :
    Set.Pairwise (T : Set (Geo.Lat K 𝔞)) (Function.onFun Disjoint (cellAt h𝔞 M R)) := by
  intro z _ z' _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hv hv'
  apply hne
  refine Geo.cellG_unique K h𝔞 hM hR (v := v) ?_ ?_
  · rw [sub_eq_add_neg]; exact hv
  · rw [sub_eq_add_neg]; exact hv'

/-- `|𝔞 ∩ 𝔅(3R)| / W_R ≤ vol(𝔅_4)` when the cell lies in `𝔅_1 × 𝔞̂`. -/
theorem card_T_le {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (hcell : ∀ u ∈ Geo.cellG K h𝔞 M R, ‖u.1‖ ≤ 1) {T : Finset (Geo.Lat K 𝔞)}
    (hT : ∀ z ∈ T, ‖(emb K 𝔞 R z).1‖ ≤ 3) :
    (WR K 𝔞 R)⁻¹ * T.card ≤ (volume (boxC K 4)).toReal := by
  have h1 : mG K 𝔞 (⋃ z ∈ T, cellAt h𝔞 M R z)
      = ∑ _z ∈ T, mG K 𝔞 (Geo.cellG K h𝔞 M R) := by
    rw [measure_biUnion_finset (cellAt_disjoint h𝔞 hM hR T)
      fun z _ => measurableSet_cellAt h𝔞 hM R z]
    exact Finset.sum_congr rfl fun z _ => mG_cellAt h𝔞 M R z
  have h2 : (⋃ z ∈ T, cellAt h𝔞 M R z) ⊆ boxC K 4 ×ˢ (Set.univ : Set (AHat K 𝔞)) := by
    intro v hv
    simp only [Set.mem_iUnion] at hv
    obtain ⟨z, hz, hv⟩ := hv
    refine ⟨mem_boxC_iff.2 ?_, trivial⟩
    have h3 := hcell _ hv
    have h4 := hT z hz
    have e : v.1 = (v + -emb K 𝔞 R z).1 + (emb K 𝔞 R z).1 := by
      show v.1 = (v.1 + -(emb K 𝔞 R z).1) + (emb K 𝔞 R z).1
      abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have h3 : (T.card : ℝ≥0∞) * mG K 𝔞 (Geo.cellG K h𝔞 M R) ≤ volume (boxC K 4) := by
    have := measure_mono (μ := mG K 𝔞) h2
    rw [h1, Finset.sum_const, nsmul_eq_mul] at this
    refine this.trans_eq ?_
    unfold mG
    rw [Measure.prod_prod, measure_univ, mul_one]
  have h4 := ENNReal.toReal_mono (FibN.volume_boxC_lt_top (K := K) 4).ne h3
  rw [ENNReal.toReal_mul, mG_cellG_toReal h𝔞 hM hR] at h4
  rw [mul_comm]
  simpa using h4

/-- **Riemann sums** for functions on `G` supported in `𝔅_2 × 𝔞̂`. -/
theorem riemann {M : ℕ} (hM : 1 ≤ M) {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (hcell : ∀ u ∈ Geo.cellG K h𝔞 M R, ‖u.1‖ ≤ 1) {T : Finset (Geo.Lat K 𝔞)}
    (hT : ∀ z, ‖(emb K 𝔞 R z).1‖ ≤ 3 → z ∈ T)
    {g : G K 𝔞 → ℝ} (hgi : Integrable g (mG K 𝔞)) (hgs : ∀ x : G K 𝔞, 2 < ‖x.1‖ → g x = 0)
    {ε : ℝ} (hε : ∀ x, ∀ u ∈ Geo.cellG K h𝔞 M R, |g (x + u) - g x| ≤ ε) :
    |(WR K 𝔞 R)⁻¹ * ∑ z ∈ T, g (emb K 𝔞 R z) - ∫ x, g x ∂(mG K 𝔞)|
      ≤ ε * ((WR K 𝔞 R)⁻¹ * T.card) := by
  set B := Geo.cellG K h𝔞 M R with hB
  set b : ℝ := (WR K 𝔞 R)⁻¹ with hb
  have hBfin := Geo.mG_cellG_lt_top K h𝔞 hM hR
  have hbB : (mG K 𝔞).real B = b := mG_cellG_toReal h𝔞 hM hR
  have hsupp : ∀ x, x ∉ ⋃ z ∈ T, cellAt h𝔞 M R z → g x = 0 := by
    intro x hx
    by_contra hgx
    have hx2 : ‖x.1‖ ≤ 2 := not_lt.1 fun h => hgx (hgs x h)
    obtain ⟨z, hz⟩ := exists_emb_cell h𝔞 hM hR x
    have h3 := hcell _ hz
    have hzT : z ∈ T := by
      apply hT
      have e : (emb K 𝔞 R z).1 = x.1 - (x - emb K 𝔞 R z).1 := by
        show (emb K 𝔞 R z).1 = x.1 - (x.1 - (emb K 𝔞 R z).1)
        abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    apply hx
    simp only [Set.mem_iUnion]
    refine ⟨z, hzT, ?_⟩
    show x + -emb K 𝔞 R z ∈ B
    rw [← sub_eq_add_neg]; exact hz
  have h1 : ∫ x, g x ∂(mG K 𝔞) = ∑ z ∈ T, ∫ x in cellAt h𝔞 M R z, g x ∂(mG K 𝔞) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    exact integral_biUnion_finset T (fun z _ => measurableSet_cellAt h𝔞 hM R z)
      (cellAt_disjoint h𝔞 hM hR T) fun z _ => hgi.integrableOn
  have h2 : ∀ z ∈ T, |b * g (emb K 𝔞 R z) - ∫ x in cellAt h𝔞 M R z, g x ∂(mG K 𝔞)| ≤ ε * b := by
    intro z _
    have hfin : mG K 𝔞 (cellAt h𝔞 M R z) < ⊤ := by rw [mG_cellAt]; exact hBfin
    have hreal : (mG K 𝔞).real (cellAt h𝔞 M R z) = b := by
      rw [← hbB]; unfold Measure.real; rw [mG_cellAt]
    have e : b * g (emb K 𝔞 R z) - ∫ x in cellAt h𝔞 M R z, g x ∂(mG K 𝔞)
        = ∫ x in cellAt h𝔞 M R z, (g (emb K 𝔞 R z) - g x) ∂(mG K 𝔞) := by
      rw [integral_sub (integrableOn_const hfin.ne) hgi.integrableOn, setIntegral_const, hreal,
        smul_eq_mul]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const hfin fun x hx => ?_).trans_eq (by rw [hreal])
    rw [Real.norm_eq_abs, abs_sub_comm]
    have := hε (emb K 𝔞 R z) (x + -emb K 𝔞 R z) hx
    have e2 : emb K 𝔞 R z + (x + -emb K 𝔞 R z) = x := by abel
    rwa [e2] at this
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]; ring

end Riemann

end

end Lim
end PartIV
end ArithmeticRigidity
