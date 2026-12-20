/-
# Part IV: lattice points in boxes (Section `nc:sub:reductions`, `cm:lem:lattice`(c))

Proved here, for `K : CField` and a fractional ideal `𝔞 ≠ 0`:

* `volume_fundD`, `volume_convexBodyLT_toNNReal`: the formulas `covolA`, `volBox` of
  `Setting.lean` **are** the covolume of `𝔞` and the volume of a box in Mathlib's `mixedSpace`
  (`Setting.lean`, ISSUES 2, said "not proved here").
* `card_mul_covolA_le` : for all radii `R`, `|M(𝔞,R)| covol(𝔞) ≤ vol 𝔅(R + δ₁)`;
  `volBox_le_card_mul_covolA` : `vol 𝔅(R - δ) ≤ |M(𝔞,R)| covol(𝔞)` if all `R_σ ≥ δ`;
  `modelSetK_finite`. Here `δ` is the sum of the norms of a `ℤ`-basis of `𝔞` (a bound for the
  diameter of a fundamental cell) and `δ₁ = δ + 1`.
* `boxCount K h𝔞 c : BoxCount K 𝔞 c` for every real `c`.

Proof: the fundamental-cell argument of the paper (item 2 of the proof of Lemma `nc:lem:R`):
the cells `z + D`, `z ∈ M(𝔞,R)`, are disjoint and lie in `𝔅(R + δ)`, and they cover `𝔅(R - δ)`.

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## ISSUES

1. `BoxCount K 𝔞 c` is **false for `𝔞 = 0`** (`M(0,R) = {0}`, `covolA = 0`, `W_R = 0`, and the
   second part would say `1 ≤ 0`). It is proved for `𝔞 ≠ 0`, which is how
   `ncMainAt_of_sections` uses it; nothing has to change there.
2. No hypothesis on `c` is needed (for `c ≤ 0` there are no balanced radii).
-/
import ArithmeticRigidity.PartIV.GeoBalancing
import ArithmeticRigidity.PartIV.GeoOrbit
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Geo

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

/-! ## The lattice `𝔞 ⊂ K_ℝ` and its fundamental cell -/

/-- `𝔞` as a unit of the monoid of fractional ideals. -/
def idl : (FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)ˣ := Units.mk0 𝔞 h𝔞

/-- A basis of `K_ℝ` that is a `ℤ`-basis of (the image of) `𝔞`. -/
def latB : Module.Basis (Module.Free.ChooseBasisIndex ℤ (idl K h𝔞)) ℝ (mixedSpace K.K) :=
  fractionalIdealLatticeBasis K.K (idl K h𝔞)

/-- The fundamental cell. -/
def fundD : Set (mixedSpace K.K) := ZSpan.fundamentalDomain (latB K h𝔞)

/-- A bound for the diameter of the fundamental cell. -/
def cellDiam : ℝ := ∑ i, ‖latB K h𝔞 i‖

theorem cellDiam_nonneg : 0 ≤ cellDiam K h𝔞 := by unfold cellDiam; positivity

theorem normAtPlace_le_norm (w : InfinitePlace K.K) (x : mixedSpace K.K) :
    normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ w)

theorem fundD_bound {x : mixedSpace K.K} (hx : x ∈ fundD K h𝔞) (w : InfinitePlace K.K) :
    normAtPlace w x ≤ cellDiam K h𝔞 := by
  have h := ZSpan.norm_fract_le (latB K h𝔞) x
  rw [(ZSpan.fract_eq_self (b := latB K h𝔞)).2 hx] at h
  exact (normAtPlace_le_norm K w x).trans h

theorem mem_span_latB {x : mixedSpace K.K} :
    x ∈ Submodule.span ℤ (Set.range (latB K h𝔞)) ↔ ∃ y : K.K, y ∈ 𝔞 ∧ mixedEmbedding K.K y = x := by
  unfold latB
  rw [mem_span_fractionalIdealLatticeBasis]
  rfl

/-- Every point lies in a cell `z + D`, `z ∈ 𝔞`. -/
theorem exists_cell (x : mixedSpace K.K) :
    ∃ y : K.K, y ∈ 𝔞 ∧ x - mixedEmbedding K.K y ∈ fundD K h𝔞 := by
  obtain ⟨y, hy, hyx⟩ := (mem_span_latB K h𝔞).1 (ZSpan.floor (latB K h𝔞) x).2
  refine ⟨y, hy, ?_⟩
  rw [hyx, ← ZSpan.fract_apply]
  exact ZSpan.fract_mem_fundamentalDomain _ x

/-- The cells are disjoint. -/
theorem cell_unique {x : mixedSpace K.K} {y y' : K.K} (hy : y ∈ 𝔞) (hy' : y' ∈ 𝔞)
    (h : x - mixedEmbedding K.K y ∈ fundD K h𝔞) (h' : x - mixedEmbedding K.K y' ∈ fundD K h𝔞) :
    y = y' := by
  have e : ∀ z : K.K, z ∈ 𝔞 → x - mixedEmbedding K.K z ∈ fundD K h𝔞 →
      ZSpan.fract (latB K h𝔞) x = x - mixedEmbedding K.K z := by
    intro z hz hD
    have h1 := ZSpan.fract_zSpan_add (latB K h𝔞) (x - mixedEmbedding K.K z)
      ((mem_span_latB K h𝔞).2 ⟨z, hz, rfl⟩)
    rw [add_sub_cancel, (ZSpan.fract_eq_self (b := latB K h𝔞)).2 hD] at h1
    exact h1
  have h2 : mixedEmbedding K.K y = mixedEmbedding K.K y' := by
    have := (e y hy h).symm.trans (e y' hy' h')
    exact sub_right_injective this
  exact mixedEmbedding_injective K.K h2

include h𝔞 in
theorem covolA_pos : 0 < covolA K 𝔞 := by
  unfold covolA
  have hN : (0 : ℝ) < ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) := by
    have h1 : (0 : ℚ) ≤ FractionalIdeal.absNorm 𝔞 := FractionalIdeal.absNorm_nonneg 𝔞
    have h2 : (FractionalIdeal.absNorm 𝔞 : ℚ) ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.2 h𝔞
    exact_mod_cast lt_of_le_of_ne h1 (Ne.symm h2)
  have hd : 0 < Real.sqrt (absDiscrK K) :=
    Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K.K)))
  positivity

/-- **The covolume of `𝔞` in `K_ℝ` is `covolA`** (Mathlib:
`volume_fundamentalDomain_fractionalIdealLatticeBasis`, `volume_fundamentalDomain_latticeBasis`). -/
theorem volume_fundD : volume (fundD K h𝔞) = ENNReal.ofReal (covolA K 𝔞) := by
  unfold fundD latB
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis]
  have e1 : (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K.K = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ nrComplexPlaces K.K) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have e2 : ((NNReal.sqrt ‖discr K.K‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt (absDiscrK K)) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt]
    congr 2
  have e3 : (idl K h𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) = 𝔞 := rfl
  rw [e1, e2, e3, ← ENNReal.ofReal_mul (p := (2 : ℝ)⁻¹ ^ nrComplexPlaces K.K) (by positivity),
    ← ENNReal.ofReal_mul (Rat.cast_nonneg.2 (FractionalIdeal.absNorm_nonneg 𝔞))]
  congr 1
  unfold covolA
  ring

theorem mem_convexBodyLT_iff (f : InfinitePlace K.K → ℝ≥0) (x : mixedSpace K.K) :
    x ∈ convexBodyLT K.K f ↔ ∀ w, normAtPlace w x < f w := by
  constructor
  · intro h w
    by_cases hw : IsReal w
    · rw [normAtPlace_apply_of_isReal hw]
      exact mem_ball_zero_iff.1 (h.1 ⟨w, hw⟩ (Set.mem_univ _))
    · have hw' := not_isReal_iff_isComplex.1 hw
      rw [normAtPlace_apply_of_isComplex hw']
      exact mem_ball_zero_iff.1 (h.2 ⟨w, hw'⟩ (Set.mem_univ _))
  · intro h
    refine ⟨fun w _ => ?_, fun w _ => ?_⟩
    · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.2]
      exact h w
    · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.2]
      exact h w

/-- **The volume of the open box with radii `g ≥ 0` is `volBox`**: `π^{r₂} 2^{r₁} ∏_σ g_σ`. -/
theorem volume_convexBodyLT_toNNReal (g : (K.K →+* ℂ) → ℝ) (hg : ∀ σ, 0 ≤ g σ)
    (hconj : ∀ σ, g (ComplexEmbedding.conjugate σ) = g σ) :
    volume (convexBodyLT K.K fun w => (g w.embedding).toNNReal) = ENNReal.ofReal (volBox K g) := by
  rw [convexBodyLT_volume]
  have h1 : volBox K g = ((convexBodyLTFactor K.K *
      ∏ w : InfinitePlace K.K, (g w.embedding).toNNReal ^ mult w : ℝ≥0) : ℝ) := by
    unfold volBox xR
    rw [prod_embeddings_eq_prod_places K.K g hconj]
    push_cast
    rw [mul_comm (Real.pi ^ _)]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.coe_toNNReal _ (hg _)]
  rw [h1, ENNReal.ofReal_coe_nnreal]
  push_cast
  rfl

/-! ## Counting with cells -/

/-- The cell `z + D`. -/
def cell (p : mixedSpace K.K) : Set (mixedSpace K.K) := (fun x => x + -p) ⁻¹' fundD K h𝔞

theorem mem_cell {p x : mixedSpace K.K} : x ∈ cell K h𝔞 p ↔ x - p ∈ fundD K h𝔞 := by
  unfold cell
  rw [Set.mem_preimage, sub_eq_add_neg]

theorem measurableSet_cell (p : mixedSpace K.K) : MeasurableSet (cell K h𝔞 p) :=
  (measurable_add_const _) (ZSpan.fundamentalDomain_measurableSet _)

theorem volume_cell (p : mixedSpace K.K) : volume (cell K h𝔞 p) = volume (fundD K h𝔞) :=
  measure_preimage_add_right volume _ _

theorem count_upper (S : Finset K.K) (hS : ∀ z ∈ S, z ∈ 𝔞) (A : Set (mixedSpace K.K))
    (hA : ∀ z ∈ S, ∀ x, x - mixedEmbedding K.K z ∈ fundD K h𝔞 → x ∈ A) :
    (S.card : ℝ≥0∞) * volume (fundD K h𝔞) ≤ volume A := by
  have hdisj : (S : Set K.K).PairwiseDisjoint fun z => cell K h𝔞 (mixedEmbedding K.K z) := by
    intro z hz z' hz' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact cell_unique K h𝔞 (hS z hz) (hS z' hz') ((mem_cell K h𝔞).1 hx) ((mem_cell K h𝔞).1 hx')
  calc (S.card : ℝ≥0∞) * volume (fundD K h𝔞)
      = ∑ z ∈ S, volume (cell K h𝔞 (mixedEmbedding K.K z)) := by
        simp only [volume_cell, Finset.sum_const, nsmul_eq_mul]
    _ = volume (⋃ z ∈ S, cell K h𝔞 (mixedEmbedding K.K z)) :=
        (measure_biUnion_finset hdisj fun z _ => measurableSet_cell K h𝔞 _).symm
    _ ≤ volume A := measure_mono (Set.iUnion₂_subset fun z hz x hx =>
        hA z hz x ((mem_cell K h𝔞).1 hx))

theorem count_lower (S : Finset K.K) (A : Set (mixedSpace K.K))
    (hA : ∀ x ∈ A, ∃ z ∈ S, x - mixedEmbedding K.K z ∈ fundD K h𝔞) :
    volume A ≤ (S.card : ℝ≥0∞) * volume (fundD K h𝔞) := by
  calc volume A ≤ volume (⋃ z ∈ S, cell K h𝔞 (mixedEmbedding K.K z)) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨z, hz, hD⟩ := hA x hx
        exact Set.mem_biUnion hz ((mem_cell K h𝔞).2 hD)
    _ ≤ ∑ z ∈ S, volume (cell K h𝔞 (mixedEmbedding K.K z)) := measure_biUnion_finset_le _ _
    _ = (S.card : ℝ≥0∞) * volume (fundD K h𝔞) := by
        simp only [volume_cell, Finset.sum_const, nsmul_eq_mul]

theorem ofReal_card_mul (n : ℕ) :
    (n : ℝ≥0∞) * ENNReal.ofReal (covolA K 𝔞) = ENNReal.ofReal (n * covolA K 𝔞) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem volBox_nonneg {g : (K.K →+* ℂ) → ℝ} (hg : ∀ σ, 0 ≤ g σ) : 0 ≤ volBox K g := by
  unfold volBox xR
  have := Finset.prod_nonneg fun σ (_ : σ ∈ Finset.univ) => hg σ
  positivity

/-- Upper bound: `|S| covol(𝔞) ≤ vol 𝔅(R + δ₁)` for every finite `S ⊆ M(𝔞, R)`. -/
theorem card_mul_covolA_le_finset {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (S : Finset K.K)
    (hS : (S : Set K.K) ⊆ modelSetK K 𝔞 R) :
    (S.card : ℝ) * covolA K 𝔞 ≤ volBox K fun σ => R σ + (cellDiam K h𝔞 + 1) := by
  have hδ := cellDiam_nonneg K h𝔞
  have hg : ∀ σ, 0 ≤ R σ + (cellDiam K h𝔞 + 1) := fun σ => by have := hR.1 σ; linarith
  have h := count_upper K h𝔞 S (fun z hz => (hS hz).1)
    (convexBodyLT K.K fun w => (R w.embedding + (cellDiam K h𝔞 + 1)).toNNReal) (by
      intro z hz x hx
      rw [mem_convexBodyLT_iff]
      intro w
      rw [Real.coe_toNNReal _ (hg _)]
      have h1 : normAtPlace w x ≤ normAtPlace w (mixedEmbedding K.K z)
          + normAtPlace w (x - mixedEmbedding K.K z) := by
        have := normAtPlace_add_le w (mixedEmbedding K.K z) (x - mixedEmbedding K.K z)
        rwa [add_sub_cancel] at this
      have h2 := (hS hz).2 w
      have h3 := fundD_bound K h𝔞 hx w
      linarith)
  rw [volume_fundD, ofReal_card_mul,
    volume_convexBodyLT_toNNReal K (fun σ => R σ + (cellDiam K h𝔞 + 1)) hg
      (fun σ => by simp only [hR.2])] at h
  exact (ENNReal.ofReal_le_ofReal_iff (volBox_nonneg K hg)).1 h

include h𝔞 in
/-- `M(𝔞, R)` is finite. -/
theorem modelSetK_finite {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    (modelSetK K 𝔞 R).Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((volBox K fun σ => R σ + (cellDiam K h𝔞 + 1)) / covolA K 𝔞)
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have h := card_mul_covolA_le_finset K h𝔞 hR S hS
  rw [hcard] at h
  rw [div_lt_iff₀ (covolA_pos K h𝔞)] at hn
  linarith

/-- Upper bound: `|M(𝔞, R)| covol(𝔞) ≤ vol 𝔅(R + δ₁)`. -/
theorem card_mul_covolA_le {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) :
    ((modelSetK K 𝔞 R).ncard : ℝ) * covolA K 𝔞
      ≤ volBox K fun σ => R σ + (cellDiam K h𝔞 + 1) := by
  have hfin := modelSetK_finite K h𝔞 hR
  have h := card_mul_covolA_le_finset K h𝔞 hR hfin.toFinset (by simp)
  rwa [← Set.ncard_eq_toFinset_card _ hfin] at h

/-- Lower bound: `vol 𝔅(R - δ) ≤ |M(𝔞, R)| covol(𝔞)` if `R_σ ≥ δ` for all `σ`. -/
theorem volBox_le_card_mul_covolA {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (hδR : ∀ σ, cellDiam K h𝔞 ≤ R σ) :
    (volBox K fun σ => R σ - cellDiam K h𝔞) ≤ ((modelSetK K 𝔞 R).ncard : ℝ) * covolA K 𝔞 := by
  have hfin := modelSetK_finite K h𝔞 hR
  have hg : ∀ σ, 0 ≤ R σ - cellDiam K h𝔞 := fun σ => sub_nonneg.2 (hδR σ)
  have h := count_lower K h𝔞 hfin.toFinset
    (convexBodyLT K.K fun w => (R w.embedding - cellDiam K h𝔞).toNNReal) (by
      intro x hx
      rw [mem_convexBodyLT_iff] at hx
      obtain ⟨y, hy, hD⟩ := exists_cell K h𝔞 x
      refine ⟨y, hfin.mem_toFinset.2 ⟨hy, fun w => ?_⟩, hD⟩
      have h1 := hx w
      rw [Real.coe_toNNReal _ (hg _)] at h1
      have h2 : normAtPlace w (mixedEmbedding K.K y) ≤ normAtPlace w x
          + normAtPlace w (-(x - mixedEmbedding K.K y)) := by
        have := normAtPlace_add_le w x (-(x - mixedEmbedding K.K y))
        rwa [show x + -(x - mixedEmbedding K.K y) = mixedEmbedding K.K y by abel] at this
      rw [normAtPlace_neg] at h2
      have h3 := fundD_bound K h𝔞 hD w
      linarith)
  rw [volume_fundD, ofReal_card_mul,
    volume_convexBodyLT_toNNReal K (fun σ => R σ - cellDiam K h𝔞) hg
      (fun σ => by simp only [hR.2]), ← Set.ncard_eq_toFinset_card _ hfin] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have := covolA_pos K h𝔞
    positivity)).1 h

/-! ## `BoxCount` -/

theorem one_add_pow_le (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h3 : (2 ^ n - 1) * (t * t) ≤ (2 ^ n - 1) * t :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.2 h2)
    calc (1 + t) ^ (n + 1) = (1 + t) ^ n * (1 + t) := pow_succ _ _
      _ ≤ (1 + (2 ^ n - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + (2 ^ (n + 1) - 1) * t := by
          rw [pow_succ]
          nlinarith [h3]

theorem add_pow_le' (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have han := pow_nonneg ha n
  have hbn := pow_nonneg hb n
  have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
  rcases le_total a b with h | h
  · calc (a + b) ^ n ≤ (2 * b) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * b ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left (by linarith) h2
  · calc (a + b) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * a ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left (by linarith) h2

theorem card_embeddings : Fintype.card (K.K →+* ℂ) = K.degree :=
  NumberField.Embeddings.card K.K ℂ

theorem volBox_eq (g : (K.K →+* ℂ) → ℝ) : volBox K g = volBox K (fun _ => 1) * xR K g := by
  unfold volBox xR
  simp

theorem volBox_one_pos : 0 < volBox K fun _ => 1 := by
  unfold volBox xR
  have := Real.pi_pos
  simp only [Finset.prod_const_one, mul_one]
  positivity

theorem balanced_pos {c : ℝ} {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (hbal : IsBalanced K c R) : 0 < c := by
  by_contra hc
  have hρ : 0 < rho K R := rho_pos K hR
  let σ : K.K →+* ℂ := (inferInstance : Nonempty (InfinitePlace K.K)).some.embedding
  have h1 : R σ ≤ c * rho K R := (hbal σ).2
  have h2 := hR.1 σ
  nlinarith [mul_nonneg (not_lt.1 hc |> neg_nonneg.2) hρ.le]

include h𝔞 in
/-- **Section `nc:sub:reductions`** (lattice points in balanced boxes): `BoxCount K 𝔞 c` for
every nonzero fractional ideal `𝔞` and every `c`. -/
theorem boxCount (c : ℝ) : BoxCount K 𝔞 c := by
  set δ := cellDiam K h𝔞 with hδdef
  have hδ : 0 ≤ δ := cellDiam_nonneg K h𝔞
  set n := Fintype.card (K.K →+* ℂ) with hn
  have hnd : n = K.degree := card_embeddings K
  set V₁ := volBox K (fun _ => 1) with hV₁def
  have hV₁ : 0 < V₁ := volBox_one_pos K
  have hcov : 0 < covolA K 𝔞 := covolA_pos K h𝔞
  constructor
  · refine ⟨max (V₁ * 2 ^ n * c ^ n) (V₁ * 2 ^ n * (δ + 1) ^ n / covolA K 𝔞),
      fun R hR hbal => ⟨modelSetK_finite K h𝔞 hR, ?_⟩⟩
    have hρ := rho_pos K hR
    have hc := balanced_pos K hR hbal
    have hx := xR_pos K hR
    have h1 := card_mul_covolA_le K h𝔞 hR
    rw [volBox_eq, ← hV₁def, ← hδdef] at h1
    have h2 : xR K (fun σ => R σ + (δ + 1)) ≤ 2 ^ n * (c ^ n * xR K R + (δ + 1) ^ n) := by
      calc xR K (fun σ => R σ + (δ + 1))
          ≤ ∏ _σ : K.K →+* ℂ, (c * rho K R + (δ + 1)) :=
            Finset.prod_le_prod₀ (fun σ _ => by have := hR.1 σ; linarith)
              (fun σ _ => by have := (hbal σ).2; unfold rho; linarith)
        _ = (c * rho K R + (δ + 1)) ^ n := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ 2 ^ n * ((c * rho K R) ^ n + (δ + 1) ^ n) :=
            add_pow_le' n (mul_pos hc hρ).le (by linarith)
        _ = 2 ^ n * (c ^ n * xR K R + (δ + 1) ^ n) := by
            rw [mul_pow, hnd, rho_pow K hR]
    have h3 : ((modelSetK K 𝔞 R).ncard : ℝ) * covolA K 𝔞
        ≤ V₁ * (2 ^ n * (c ^ n * xR K R + (δ + 1) ^ n)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hV₁.le)
    have hW : 0 ≤ WR K 𝔞 R := div_nonneg hx.le hcov.le
    have h4 : ((modelSetK K 𝔞 R).ncard : ℝ)
        ≤ V₁ * 2 ^ n * c ^ n * WR K 𝔞 R + V₁ * 2 ^ n * (δ + 1) ^ n / covolA K 𝔞 := by
      have : ((modelSetK K 𝔞 R).ncard : ℝ)
          ≤ V₁ * (2 ^ n * (c ^ n * xR K R + (δ + 1) ^ n)) / covolA K 𝔞 :=
        (le_div_iff₀ hcov).2 h3
      refine this.trans (le_of_eq ?_)
      unfold WR
      ring
    have hA := le_max_left (V₁ * 2 ^ n * c ^ n) (V₁ * 2 ^ n * (δ + 1) ^ n / covolA K 𝔞)
    have hB := le_max_right (V₁ * 2 ^ n * c ^ n) (V₁ * 2 ^ n * (δ + 1) ^ n / covolA K 𝔞)
    nlinarith [mul_le_mul_of_nonneg_right hA hW]
  · intro ε hε
    set r₀ := max (δ + 1) (max (V₁ * 2 ^ n * (δ + 1) / ε) (V₁ * n * (δ + 1) / ε)) with hr₀
    refine ⟨(c * r₀) ^ K.degree, fun R hR hbal hx₀ => ?_⟩
    have hρ := rho_pos K hR
    have hc := balanced_pos K hR hbal
    have hx := xR_pos K hR
    have hr₀1 : δ + 1 ≤ r₀ := le_max_left _ _
    have hr₀2 : V₁ * 2 ^ n * (δ + 1) / ε ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hr₀3 : V₁ * n * (δ + 1) / ε ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
    have hcr : c * r₀ ≤ rho K R := by
      by_contra hlt
      have hlt' : rho K R < c * r₀ := not_le.1 hlt
      have := pow_lt_pow_left₀ hlt' hρ.le (degree_pos K).ne'
      rw [rho_pow K hR] at this
      linarith
    set r := c⁻¹ * rho K R with hr
    have hrr : r₀ ≤ r := by
      have : c⁻¹ * (c * r₀) ≤ c⁻¹ * rho K R :=
        mul_le_mul_of_nonneg_left hcr (inv_nonneg.2 hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
    have hr0 : 0 < r := by linarith
    have hRr : ∀ σ, r ≤ R σ := fun σ => (hbal σ).1
    have ht0 : 0 ≤ (δ + 1) / r := div_nonneg (by linarith) hr0.le
    have ht1 : (δ + 1) / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have hs0 : 0 ≤ δ / r := div_nonneg hδ hr0.le
    have hs1 : δ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    -- upper bound
    have hU1 : xR K (fun σ => R σ + (δ + 1)) ≤ xR K R * (1 + (δ + 1) / r) ^ n := by
      unfold xR
      rw [hn, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun σ _ => by have := hR.1 σ; linarith) (fun σ _ => ?_)
      have h1 : (δ + 1) = r * ((δ + 1) / r) := by field_simp
      have h2 : r * ((δ + 1) / r) ≤ R σ * ((δ + 1) / r) :=
        mul_le_mul_of_nonneg_right (hRr σ) ht0
      linarith
    have hU2 : (1 + (δ + 1) / r) ^ n ≤ 1 + 2 ^ n * ((δ + 1) / r) := by
      refine (one_add_pow_le n ht0 ht1).trans ?_
      nlinarith
    have hU3 : V₁ * (2 ^ n * ((δ + 1) / r)) ≤ ε := by
      have h1 : V₁ * 2 ^ n * (δ + 1) ≤ ε * r := by
        have := hr₀2.trans hrr
        rwa [div_le_iff₀ hε, mul_comm r ε] at this
      have h2 : V₁ * (2 ^ n * ((δ + 1) / r)) = V₁ * 2 ^ n * (δ + 1) / r := by ring
      rw [h2, div_le_iff₀ hr0]
      exact h1
    have hU := card_mul_covolA_le K h𝔞 hR
    rw [volBox_eq, ← hV₁def, ← hδdef] at hU
    have hUpper : ((modelSetK K 𝔞 R).ncard : ℝ) * covolA K 𝔞 ≤ V₁ * xR K R + ε * xR K R := by
      calc ((modelSetK K 𝔞 R).ncard : ℝ) * covolA K 𝔞
          ≤ V₁ * xR K (fun σ => R σ + (δ + 1)) := hU
        _ ≤ V₁ * (xR K R * (1 + 2 ^ n * ((δ + 1) / r))) :=
            mul_le_mul_of_nonneg_left (hU1.trans (mul_le_mul_of_nonneg_left hU2 hx.le)) hV₁.le
        _ = V₁ * xR K R + V₁ * (2 ^ n * ((δ + 1) / r)) * xR K R := by ring
        _ ≤ V₁ * xR K R + ε * xR K R := by
            have := mul_le_mul_of_nonneg_right hU3 hx.le
            linarith
    -- lower bound
    have hL1 : xR K R * (1 - δ / r) ^ n ≤ xR K (fun σ => R σ - δ) := by
      unfold xR
      rw [hn, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun σ _ => mul_nonneg (hR.1 σ).le (by linarith))
        (fun σ _ => ?_)
      have h1 : δ = r * (δ / r) := by field_simp
      have h2 : r * (δ / r) ≤ R σ * (δ / r) := mul_le_mul_of_nonneg_right (hRr σ) hs0
      linarith
    have hL2 : 1 - n * (δ / r) ≤ (1 - δ / r) ^ n := by
      have := one_add_mul_le_pow (a := -(δ / r)) (by linarith) n
      simpa [sub_eq_add_neg] using this
    have hL3 : V₁ * (n * (δ / r)) ≤ ε := by
      have h1 : V₁ * n * (δ + 1) ≤ ε * r := by
        have := hr₀3.trans hrr
        rwa [div_le_iff₀ hε, mul_comm r ε] at this
      have h2 : V₁ * (n * (δ / r)) = V₁ * n * δ / r := by ring
      rw [h2, div_le_iff₀ hr0]
      have h3 : V₁ * n * δ ≤ V₁ * n * (δ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hL := volBox_le_card_mul_covolA K h𝔞 hR (fun σ => by have := hRr σ; linarith)
    rw [volBox_eq, ← hV₁def, ← hδdef] at hL
    have hLower : V₁ * xR K R - ε * xR K R ≤ ((modelSetK K 𝔞 R).ncard : ℝ) * covolA K 𝔞 := by
      calc V₁ * xR K R - ε * xR K R
          ≤ V₁ * xR K R - V₁ * (n * (δ / r)) * xR K R := by
            have := mul_le_mul_of_nonneg_right hL3 hx.le
            linarith
        _ = V₁ * (xR K R * (1 - n * (δ / r))) := by ring
        _ ≤ V₁ * xR K (fun σ => R σ - δ) :=
            mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hL2 hx.le).trans hL1) hV₁.le
        _ ≤ _ := hL
    have e1 : ((modelSetK K 𝔞 R).ncard : ℝ) - V₁ * WR K 𝔞 R
        = (((modelSetK K 𝔞 R).ncard : ℝ) * covolA K 𝔞 - V₁ * xR K R) / covolA K 𝔞 := by
      unfold WR
      field_simp
    have e2 : ε * WR K 𝔞 R = ε * xR K R / covolA K 𝔞 := by
      unfold WR
      ring
    rw [e1, e2, abs_div, abs_of_pos hcov]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hcov.le

end

end Geo
end PartIV
end ArithmeticRigidity
