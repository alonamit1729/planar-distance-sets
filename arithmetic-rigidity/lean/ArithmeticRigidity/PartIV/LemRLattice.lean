/-
# Part IV, Lemma `nc:lem:R`, item 2 of the proof: lattice points of ideal lattices in boxes

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, item 2 ("Ideal lattices"), which refers to
Lemma `cm:lem:lattice`(b), (c) of `part3.tex`.

Proved here (no `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`), for
`K : CField`:

* `cosetPts K 𝔟 x₀ Y = (x₀ + 𝔟) ∩ 𝔅(Y)` (as a subset of `K`, `x₀ ∈ K`);
* `card_cosetPts_mul_covolA_le`, `volBox_le_card_cosetPts_mul_covolA`: the cell argument of
  `GeoBoxCount.lean` for a coset of one fixed lattice;
* `bijOn_scale`: `y ↦ βy` maps `(β⁻¹x₀ + 𝔞') ∩ 𝔅(Y/|β|)` onto `(x₀ + β𝔞') ∩ 𝔅(Y)`;
* `exists_balanced_generator`: there are finitely many fractional ideals `𝔞'` (representatives of
  the ideal classes) and a constant `c₀` such that every fractional ideal `𝔟 ≠ 0` is `β𝔞'` with
  `c₀⁻¹ |N β|^{1/2g} ≤ |σ β| ≤ c₀ |N β|^{1/2g}` for all `σ` (finiteness of the class group and
  Dirichlet's unit theorem in the form `Geo.balancing`);
* **`coset_count`** (`cm:lem:lattice`(c), second statement, in the form of item 2 of the proof of
  `nc:lem:R`): for every `c` there is `C = C(K, c)` such that for every fractional ideal `𝔟 ≠ 0`,
  all radii `Y` balanced with constant `c`, and every `x₀ ∈ K`,
  `|#((x₀ + 𝔟) ∩ 𝔅(Y)) - vol 𝔅(Y)/covol(𝔟)| ≤ C (1 + (x(Y)/N𝔟)^{1 - 1/2g})`.
  With `ℓ = (N𝔟)^{1/2g}`, `ϱ = x(Y)^{1/2g}` the error term is `C (1 + ϱ^{2g-1} ℓ / N𝔟)`, the
  paper's `O(ϱ^{2g-1} ℓ / covol(𝔟))` when `ℓ ≤ ϱ`; the form here needs no condition `ℓ ≤ ϱ`.

## ISSUES

1. **The reduced basis (RB) is not needed for `cm:lem:lattice`(c).** The paper takes a reduced
   basis `b_k` of `𝔟` with `|b_k| ≤ C ℓ` (geometry of numbers). Here `𝔟 = β 𝔞'` with `𝔞'` one of
   `h_K` fixed ideals and `β` balanced by a unit; the count for `𝔟` in `𝔅(Y)` is the count for
   `𝔞'` in `𝔅(Y/|β|)`, a box that is again balanced. (The basis `β b'_k` of `𝔟` is a reduced
   basis in the paper's sense, so (RB) for ideal lattices follows from the same two facts.)
2. `x₀` is an element of `K`, not of `K_ℝ`: this is all the proof of Lemma R uses (cosets
   `ς + M𝔠𝔞` with `ς ∈ 𝔞`).
3. The first statement of `cm:lem:lattice`(c) (points near the boundary of the box) is not
   formalized here; it is needed only for Lemma `cm:lem:onelattice`.
-/
import ArithmeticRigidity.PartIV.GeoBoxCount
import ArithmeticRigidity.PartIV.SieveEquiv

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace LemR

open PartIII Geo

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- `(x₀ + 𝔟) ∩ 𝔅(Y)`, as a subset of `K`. -/
def cosetPts (𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (x₀ : K.K)
    (Y : (K.K →+* ℂ) → ℝ) : Set K.K :=
  {y | y - x₀ ∈ 𝔟 ∧ mixedEmbedding K.K y ∈ box K Y}

theorem cosetPts_zero (𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (Y : (K.K →+* ℂ) → ℝ) : cosetPts K 𝔟 0 Y = modelSetK K 𝔟 Y := by
  unfold cosetPts modelSetK
  simp

/-! ## A coset of one lattice -/

section Fixed

variable {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)

/-- Upper bound: `|S| covol(𝔞) ≤ vol 𝔅(R + δ₁)` for every finite `S ⊆ (x₀ + 𝔞) ∩ 𝔅(R)`. -/
theorem card_mul_covolA_le_finset' {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (x₀ : K.K)
    (S : Finset K.K) (hS : (S : Set K.K) ⊆ cosetPts K 𝔞 x₀ R) :
    (S.card : ℝ) * covolA K 𝔞 ≤ volBox K fun σ => R σ + (cellDiam K h𝔞 + 1) := by
  have hδ := cellDiam_nonneg K h𝔞
  have hg : ∀ σ, 0 ≤ R σ + (cellDiam K h𝔞 + 1) := fun σ => by have := hR.1 σ; linarith
  set B : Set (mixedSpace K.K) :=
    convexBodyLT K.K fun w => (R w.embedding + (cellDiam K h𝔞 + 1)).toNNReal with hB
  have hinj : Function.Injective fun z : K.K => z - x₀ := fun a b h => sub_left_injective h
  have h := count_upper K h𝔞 (S.image fun z => z - x₀)
    (fun z hz => by
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      exact (hS hz').1)
    ((fun x => x + mixedEmbedding K.K x₀) ⁻¹' B) (by
      intro z hz x hx
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      rw [Set.mem_preimage, hB, mem_convexBodyLT_iff]
      intro w
      rw [Real.coe_toNNReal _ (hg _)]
      have h1 : normAtPlace w (x + mixedEmbedding K.K x₀) ≤ normAtPlace w (mixedEmbedding K.K z')
          + normAtPlace w (x - mixedEmbedding K.K (z' - x₀)) := by
        have := normAtPlace_add_le w (mixedEmbedding K.K z') (x - mixedEmbedding K.K (z' - x₀))
        rwa [show mixedEmbedding K.K z' + (x - mixedEmbedding K.K (z' - x₀))
          = x + mixedEmbedding K.K x₀ by rw [map_sub]; abel] at this
      have h2 := (hS hz').2 w
      have h3 := fundD_bound K h𝔞 hx w
      linarith)
  rw [Finset.card_image_of_injective _ hinj, measure_preimage_add_right, volume_fundD,
    ofReal_card_mul, hB,
    volume_convexBodyLT_toNNReal K (fun σ => R σ + (cellDiam K h𝔞 + 1)) hg
      (fun σ => by simp only [hR.2])] at h
  exact (ENNReal.ofReal_le_ofReal_iff (volBox_nonneg K hg)).1 h

include h𝔞 in
/-- `(x₀ + 𝔞) ∩ 𝔅(R)` is finite. -/
theorem cosetPts_finite {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (x₀ : K.K) :
    (cosetPts K 𝔞 x₀ R).Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((volBox K fun σ => R σ + (cellDiam K h𝔞 + 1)) / covolA K 𝔞)
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have h := card_mul_covolA_le_finset' K h𝔞 hR x₀ S hS
  rw [hcard] at h
  rw [div_lt_iff₀ (covolA_pos K h𝔞)] at hn
  linarith

/-- Upper bound: `#((x₀ + 𝔞) ∩ 𝔅(R)) covol(𝔞) ≤ vol 𝔅(R + δ₁)`. -/
theorem card_cosetPts_mul_covolA_le {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (x₀ : K.K) :
    ((cosetPts K 𝔞 x₀ R).ncard : ℝ) * covolA K 𝔞
      ≤ volBox K fun σ => R σ + (cellDiam K h𝔞 + 1) := by
  have hfin := cosetPts_finite K h𝔞 hR x₀
  have h := card_mul_covolA_le_finset' K h𝔞 hR x₀ hfin.toFinset (by simp)
  rwa [← Set.ncard_eq_toFinset_card _ hfin] at h

/-- Lower bound: `vol 𝔅(R - δ) ≤ #((x₀ + 𝔞) ∩ 𝔅(R)) covol(𝔞)` if `R_σ ≥ δ` for all `σ`. -/
theorem volBox_le_card_cosetPts_mul_covolA {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R)
    (x₀ : K.K) (hδR : ∀ σ, cellDiam K h𝔞 ≤ R σ) :
    (volBox K fun σ => R σ - cellDiam K h𝔞) ≤ ((cosetPts K 𝔞 x₀ R).ncard : ℝ) * covolA K 𝔞 := by
  have hfin := cosetPts_finite K h𝔞 hR x₀
  have hg : ∀ σ, 0 ≤ R σ - cellDiam K h𝔞 := fun σ => sub_nonneg.2 (hδR σ)
  set B : Set (mixedSpace K.K) :=
    convexBodyLT K.K fun w => (R w.embedding - cellDiam K h𝔞).toNNReal with hB
  have hinj : Function.Injective fun z : K.K => z - x₀ := fun a b h => sub_left_injective h
  have h := count_lower K h𝔞 (hfin.toFinset.image fun z => z - x₀)
    ((fun x => x + mixedEmbedding K.K x₀) ⁻¹' B) (by
      intro x hx
      rw [Set.mem_preimage, hB, mem_convexBodyLT_iff] at hx
      obtain ⟨y, hy, hD⟩ := exists_cell K h𝔞 x
      refine ⟨y, Finset.mem_image.2 ⟨y + x₀, hfin.mem_toFinset.2 ⟨by simpa using hy, fun w => ?_⟩,
        by simp⟩, hD⟩
      have h1 := hx w
      rw [Real.coe_toNNReal _ (hg _)] at h1
      have h2 : normAtPlace w (mixedEmbedding K.K (y + x₀))
          ≤ normAtPlace w (x + mixedEmbedding K.K x₀)
            + normAtPlace w (-(x - mixedEmbedding K.K y)) := by
        have := normAtPlace_add_le w (x + mixedEmbedding K.K x₀) (-(x - mixedEmbedding K.K y))
        rwa [show x + mixedEmbedding K.K x₀ + -(x - mixedEmbedding K.K y)
          = mixedEmbedding K.K (y + x₀) by rw [map_add]; abel] at this
      rw [normAtPlace_neg] at h2
      have h3 := fundD_bound K h𝔞 hD w
      linarith)
  rw [Finset.card_image_of_injective _ hinj, measure_preimage_add_right, volume_fundD,
    ofReal_card_mul, hB,
    volume_convexBodyLT_toNNReal K (fun σ => R σ - cellDiam K h𝔞) hg
      (fun σ => by simp only [hR.2]), ← Set.ncard_eq_toFinset_card _ hfin] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have := covolA_pos K h𝔞
    positivity)).1 h

end Fixed

/-! ## Scaling by `β` -/

/-- The radii `Y/|β|`. -/
def scaleRadii (β : K.K) (Y : (K.K →+* ℂ) → ℝ) : (K.K →+* ℂ) → ℝ := fun σ => Y σ / ‖σ β‖

variable {K}

theorem isRadii_scaleRadii {β : K.K} (hβ : β ≠ 0) {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) :
    IsRadii K.K (scaleRadii K β Y) :=
  ⟨fun σ => div_pos (hY.1 σ) (norm_pos_iff.2 ((map_ne_zero σ).2 hβ)),
    fun σ => by unfold scaleRadii; rw [Sieve.norm_conjugate, hY.2]⟩

/-- `∏_σ |σ β|`. -/
def prodNorm (K : CField) (β : K.K) : ℝ := ∏ σ : K.K →+* ℂ, ‖σ β‖

theorem prodNorm_pos {β : K.K} (hβ : β ≠ 0) : 0 < prodNorm K β :=
  Finset.prod_pos fun σ _ => norm_pos_iff.2 ((map_ne_zero σ).2 hβ)

theorem xR_scaleRadii (β : K.K) (Y : (K.K →+* ℂ) → ℝ) :
    xR K (scaleRadii K β Y) = xR K Y / prodNorm K β := by
  unfold xR scaleRadii prodNorm
  rw [Finset.prod_div_distrib]

theorem mul_mem_box_iff {β : K.K} (hβ : β ≠ 0) (Y : (K.K →+* ℂ) → ℝ) (y : K.K) :
    mixedEmbedding K.K (β * y) ∈ box K Y ↔ mixedEmbedding K.K y ∈ box K (scaleRadii K β Y) := by
  rw [Sieve.mem_box_iff, Sieve.mem_box_iff]
  refine forall_congr' fun w => ?_
  have hw : 0 < w β := w.pos_iff.2 hβ
  unfold scaleRadii
  rw [norm_embedding_eq, map_mul, le_div_iff₀ hw, mul_comm]

/-- `y ↦ βy` is a bijection `(β⁻¹x₀ + 𝔞) ∩ 𝔅(Y/|β|) → (x₀ + β𝔞) ∩ 𝔅(Y)`. -/
theorem bijOn_scale {β : K.K} (hβ : β ≠ 0) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (x₀ : K.K) (Y : (K.K →+* ℂ) → ℝ) :
    Set.BijOn (fun y : K.K => β * y) (cosetPts K 𝔞 (β⁻¹ * x₀) (scaleRadii K β Y))
      (cosetPts K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞) x₀ Y) := by
  have key : ∀ y : K.K, β * y - x₀ ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞
      ↔ y - β⁻¹ * x₀ ∈ 𝔞 := by
    intro y
    rw [FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', h⟩
      have : y - β⁻¹ * x₀ = y' := by
        apply mul_left_cancel₀ hβ
        rw [← h]; field_simp
      rw [this]; exact hy'
    · intro h
      exact ⟨_, h, by field_simp⟩
  refine ⟨fun y hy => ⟨(key y).2 hy.1, (mul_mem_box_iff hβ Y y).2 hy.2⟩,
    fun y _ y' _ h => mul_left_cancel₀ hβ h, fun y hy => ?_⟩
  have e : β * (β⁻¹ * y) = y := by field_simp
  refine ⟨β⁻¹ * y, ⟨?_, ?_⟩, e⟩
  · rw [← key, e]; exact hy.1
  · rw [← mul_mem_box_iff hβ, e]; exact hy.2

theorem ncard_cosetPts_scale {β : K.K} (hβ : β ≠ 0)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (x₀ : K.K) (Y : (K.K →+* ℂ) → ℝ) :
    (cosetPts K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞) x₀ Y).ncard
      = (cosetPts K 𝔞 (β⁻¹ * x₀) (scaleRadii K β Y)).ncard :=
  ((bijOn_scale hβ 𝔞 x₀ Y).ncard_eq).symm

/-- `∏_σ |σ β| = |N_{K/ℚ} β|`. -/
theorem prodNorm_eq (β : K.K) : prodNorm K β = ((|Algebra.norm ℚ β| : ℚ) : ℝ) := by
  unfold prodNorm
  rw [prod_embeddings_eq_prod_places K.K (fun σ => ‖σ β‖) (fun σ => Sieve.norm_conjugate σ β),
    ← prod_eq_abs_norm]
  simp only [norm_embedding_eq]

theorem covolA_scale (β : K.K) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :
    covolA K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞)
      = prodNorm K β * covolA K 𝔞 := by
  unfold covolA
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, prodNorm_eq]
  push_cast
  ring

/-! ## Ideal classes and balanced generators -/

theorem spanSingleton_mul' (x y : K.K) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) x
      * FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) y
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) (x * y) :=
  (map_mul _ x y).symm

variable (K)

/-- Representatives of the ideal classes (integral ideals, as fractional ideals). -/
def classReps : Finset (FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :=
  Finset.univ.image fun C : ClassGroup (𝓞 K.K) =>
    (((Function.surjInv (ClassGroup.mk0_surjective (R := 𝓞 K.K)) C : nonZeroDivisors (Ideal (𝓞 K.K))) :
      Ideal (𝓞 K.K)) : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

theorem classReps_ne_zero {𝔞' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}
    (h : 𝔞' ∈ classReps K) : 𝔞' ≠ 0 := by
  obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 h
  rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
  exact nonZeroDivisors.ne_zero (Function.surjInv (ClassGroup.mk0_surjective (R := 𝓞 K.K)) C).2

/-- **Every fractional ideal is `β𝔞'` with `𝔞'` a class representative and `β` balanced**
(`cm:lem:lattice`(b) in the form used here; class group and units). -/
theorem exists_balanced_generator (𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (h𝔟 : 𝔟 ≠ 0) :
    ∃ 𝔞' ∈ classReps K, ∃ β : K.K, β ≠ 0 ∧
      𝔟 = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞' ∧
      ∀ σ : K.K →+* ℂ, (balConst K)⁻¹ * prodNorm K β ^ (1 / (K.degree : ℝ)) ≤ ‖σ β‖ ∧
        ‖σ β‖ ≤ balConst K * prodNorm K β ^ (1 / (K.degree : ℝ)) := by
  have hnum : 𝔟.num ≠ 0 := fun h => h𝔟 (FractionalIdeal.num_eq_zero_iff.1 h)
  set I : nonZeroDivisors (Ideal (𝓞 K.K)) := ⟨𝔟.num, mem_nonZeroDivisors_of_ne_zero hnum⟩ with hI
  set J : nonZeroDivisors (Ideal (𝓞 K.K)) :=
    Function.surjInv (ClassGroup.mk0_surjective (R := 𝓞 K.K)) (ClassGroup.mk0 I) with hJ
  have hJI : ClassGroup.mk0 J = ClassGroup.mk0 I := Function.surjInv_eq _ _
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 hJI
  set d : K.K := algebraMap (𝓞 K.K) K.K (𝔟.den : 𝓞 K.K) with hd
  have hd0 : d ≠ 0 := by
    rw [hd, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact nonZeroDivisors.ne_zero 𝔟.den.2
  have hx0 : (algebraMap (𝓞 K.K) K.K x) ≠ 0 := by
    rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have hy0 : (algebraMap (𝓞 K.K) K.K y) ≠ 0 := by
    rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) d * 𝔟
      = ((I : Ideal (𝓞 K.K)) : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :=
    FractionalIdeal.den_mul_self_eq_num' _ _ 𝔟
  have h2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) (algebraMap (𝓞 K.K) K.K x)
        * ((J : Ideal (𝓞 K.K)) : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
      = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) (algebraMap (𝓞 K.K) K.K y)
        * ((I : Ideal (𝓞 K.K)) : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) := by
    rw [← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, hxy]
  set 𝔞' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K := ((J : Ideal (𝓞 K.K)) :
    FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) with h𝔞'
  set β₀ : K.K := (algebraMap (𝓞 K.K) K.K y * d)⁻¹ * algebraMap (𝓞 K.K) K.K x with hβ₀
  have hβ₀0 : β₀ ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero hy0 hd0)) hx0
  have h3 : 𝔟 = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β₀ * 𝔞' := by
    rw [hβ₀, ← spanSingleton_mul', mul_assoc, h2, ← h1,
      ← mul_assoc, ← mul_assoc, spanSingleton_mul',
      spanSingleton_mul', mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hy0 hd0), map_one, one_mul]
  have hrad : IsRadii K.K fun σ => ‖σ β₀‖ :=
    ⟨fun σ => norm_pos_iff.2 ((map_ne_zero σ).2 hβ₀0), fun σ => Sieve.norm_conjugate σ β₀⟩
  obtain ⟨ε, hε⟩ := (balancing K).2 _ hrad
  refine ⟨𝔞', Finset.mem_image.2 ⟨ClassGroup.mk0 I, Finset.mem_univ _, rfl⟩,
    ((ε : 𝓞 K.K) : K.K) * β₀, mul_ne_zero (Sieve.unit_coe_ne_zero ε) hβ₀0, ?_, fun σ => ?_⟩
  · rw [h3]
    ext z
    rw [FractionalIdeal.mem_singleton_mul, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨z', hz', rfl⟩
      refine ⟨(((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * z', (Sieve.unit_mul_mem_iff _ _ _).2 hz', ?_⟩
      rw [show ((ε : 𝓞 K.K) : K.K) * β₀ * ((((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * z')
        = ((((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * ((ε : 𝓞 K.K) : K.K)) * (β₀ * z') by ring,
        Sieve.unit_inv_mul, one_mul]
    · rintro ⟨z', hz', rfl⟩
      exact ⟨((ε : 𝓞 K.K) : K.K) * z', (Sieve.unit_mul_mem_iff _ _ _).2 hz', by ring⟩
  · have h4 := hε σ
    have h5 : xR K (fun σ => ‖σ ((ε : 𝓞 K.K) : K.K)‖ * ‖σ β₀‖)
        = prodNorm K (((ε : 𝓞 K.K) : K.K) * β₀) := by
      unfold xR prodNorm
      exact Finset.prod_congr rfl fun σ _ => by rw [map_mul, norm_mul]
    rw [h5] at h4
    rw [map_mul, norm_mul]
    exact h4

/-! ## The count for one lattice and balanced radii -/

theorem xR_mono {f g : (K.K →+* ℂ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) (hfg : ∀ σ, f σ ≤ g σ) :
    xR K f ≤ xR K g := by
  unfold xR
  exact Finset.prod_le_prod₀ (fun σ _ => hf σ) fun σ _ => hfg σ

theorem xR_mul_const (f : (K.K →+* ℂ) → ℝ) (a : ℝ) :
    xR K (fun σ => f σ * a) = xR K f * a ^ K.degree := by
  unfold xR
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_embeddings]

theorem xR_const (a : ℝ) : xR K (fun _ => a) = a ^ K.degree := by
  unfold xR
  rw [Finset.prod_const, Finset.card_univ, card_embeddings]

theorem volBox_mono {f g : (K.K →+* ℂ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) (hfg : ∀ σ, f σ ≤ g σ) :
    volBox K f ≤ volBox K g := by
  rw [volBox_eq K f, volBox_eq K g]
  exact mul_le_mul_of_nonneg_left (xR_mono K hf hfg) (volBox_one_pos K).le

theorem count_aux {A B T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    A * T ≤ (A + B) * (1 + T) ∧ B ≤ (A + B) * (1 + T) := by
  constructor <;> nlinarith [mul_nonneg hB hT, mul_nonneg hA hT]

theorem count_aux2 (a V c T : ℝ) : a * (V * (c * T)) = V * (a * c) * T := by ring

/-- The count for a coset of a fixed lattice `𝔞` in a box with radii `Y_σ ≍ t`:
`|#((x₀ + 𝔞) ∩ 𝔅(Y)) covol(𝔞) - vol 𝔅(Y)| ≤ C (1 + t^{2g-1})`. -/
theorem count_fixed {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔞 : 𝔞 ≠ 0)
    {c' : ℝ} (hc' : 1 ≤ c') :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (Y : (K.K →+* ℂ) → ℝ) (t : ℝ), IsRadii K.K Y → 0 < t →
      (∀ σ, c'⁻¹ * t ≤ Y σ ∧ Y σ ≤ c' * t) → ∀ x₀ : K.K,
      |((cosetPts K 𝔞 x₀ Y).ncard : ℝ) * covolA K 𝔞 - volBox K Y|
        ≤ C₁ * (1 + t ^ (K.degree - 1)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, K.degree = d := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := hd ▸ degree_pos K
  have xR_const' : ∀ a : ℝ, xR K (fun _ => a) = a ^ d := fun a => hd ▸ xR_const K a
  have xR_mul_const' : ∀ (f : (K.K →+* ℂ) → ℝ) (a : ℝ), xR K (fun σ => f σ * a) = xR K f * a ^ d :=
    fun f a => hd ▸ xR_mul_const K f a
  rw [hd]
  set δ := cellDiam K h𝔞 with hδ
  have hδ0 : 0 ≤ δ := cellDiam_nonneg K h𝔞
  set δ₁ := δ + 1 with hδ₁
  have hδ₁1 : 1 ≤ δ₁ := by linarith
  set V₁ := volBox K (fun _ => 1) with hV₁
  have hV₁0 : 0 < V₁ := volBox_one_pos K
  have hc0 : 0 < c' := by linarith
  set B₁ := V₁ * (c' * (c' * δ₁) + δ₁) ^ d with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  set A₁ := V₁ * ((2 ^ d + d) * (c' ^ d * (c' * δ₁))) with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  refine ⟨A₁ + B₁, by positivity, fun Y t hY ht hYt x₀ => ?_⟩
  have hup := card_cosetPts_mul_covolA_le K h𝔞 hY x₀
  set N : ℝ := ((cosetPts K 𝔞 x₀ Y).ncard : ℝ) * covolA K 𝔞 with hN
  have hN0 : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (covolA_pos K h𝔞).le
  have hx0 : 0 < xR K Y := xR_pos K hY
  have htd : 0 ≤ t ^ (d - 1) := by positivity
  have hxle : xR K Y ≤ (c' * t) ^ d := by
    rw [← xR_const' (c' * t)]
    exact xR_mono K (fun σ => (hY.1 σ).le) fun σ => (hYt σ).2
  rw [volBox_eq K Y]
  by_cases hcase : c' * δ₁ ≤ t
  · -- large boxes
    set u := c' * δ₁ / t with hu
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 := (div_le_one ht).2 hcase
    have hYu : ∀ σ, δ₁ ≤ Y σ * u := by
      intro σ
      have h1 := (hYt σ).1
      have h2 : t ≤ c' * Y σ := by
        have := mul_le_mul_of_nonneg_left h1 hc0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul] at this
      rw [hu, ← mul_div_assoc, le_div_iff₀ ht]
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ δ₁)]
    have hxu : xR K Y * u ≤ c' ^ d * (c' * δ₁) * t ^ (d - 1) := by
      have e : (c' * t) ^ d * u = c' ^ d * (c' * δ₁) * t ^ (d - 1) := by
        rw [hu, mul_pow]
        have : t ^ d = t ^ (d - 1) * t := by
          rw [← pow_succ, Nat.sub_add_cancel hd1]
        rw [this]
        field_simp
      rw [← e]
      exact mul_le_mul_of_nonneg_right hxle hu0.le
    have h1 : N ≤ V₁ * (xR K Y * (1 + (2 ^ d - 1) * u)) := by
      refine hup.trans ?_
      rw [volBox_eq K]
      refine mul_le_mul_of_nonneg_left ?_ hV₁0.le
      calc xR K (fun σ => Y σ + (δ + 1)) ≤ xR K (fun σ => Y σ * (1 + u)) :=
            xR_mono K (fun σ => by have := hY.1 σ; linarith) fun σ => by
              have := hYu σ; linarith
        _ = xR K Y * (1 + u) ^ d := xR_mul_const' Y _
        _ ≤ xR K Y * (1 + (2 ^ d - 1) * u) :=
            mul_le_mul_of_nonneg_left (one_add_pow_le d hu0.le hu1) hx0.le
    have h2 : V₁ * (xR K Y * (1 - d * u)) ≤ N := by
      have hlow := volBox_le_card_cosetPts_mul_covolA K h𝔞 hY x₀ (fun σ => by
        have h1 := hYu σ
        have h2 : Y σ * u ≤ Y σ := by nlinarith [hY.1 σ]
        linarith)
      refine le_trans ?_ hlow
      rw [volBox_eq K]
      refine mul_le_mul_of_nonneg_left ?_ hV₁0.le
      calc xR K Y * (1 - d * u) ≤ xR K Y * (1 + -u) ^ d := by
            refine mul_le_mul_of_nonneg_left ?_ hx0.le
            have := one_add_mul_le_pow (a := -u) (by linarith) d
            linarith
        _ = xR K (fun σ => Y σ * (1 + -u)) := (xR_mul_const' Y _).symm
        _ ≤ xR K (fun σ => Y σ - δ) :=
            xR_mono K (fun σ => mul_nonneg (hY.1 σ).le (by linarith)) fun σ => by
              have := hYu σ; linarith
    have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hV : V₁ * (xR K Y * u) ≤ V₁ * (c' ^ d * (c' * δ₁) * t ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left hxu hV₁0.le
    set W := V₁ * (xR K Y * u) with hW
    have hxun : 0 ≤ W := by positivity
    rw [abs_le]
    have hgoal : A₁ * t ^ (d - 1) ≤ (A₁ + B₁) * (1 + t ^ (d - 1)) :=
      (count_aux hA₁0.le hB₁0.le htd).1
    have hA : (2 ^ d + (d : ℝ)) * W ≤ A₁ * t ^ (d - 1) := by
      have := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 ^ d + (d : ℝ))
      calc (2 ^ d + (d : ℝ)) * W ≤ _ := this
        _ = A₁ * t ^ (d - 1) := by rw [hA₁]; exact count_aux2 _ _ _ _
    have hW1 : (2 ^ d - 1) * W ≤ (2 ^ d + (d : ℝ)) * W :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hxun
    have hW2 : (d : ℝ) * W ≤ (2 ^ d + (d : ℝ)) * W :=
      mul_le_mul_of_nonneg_right (by linarith) hxun
    have e1 : V₁ * (xR K Y * (1 + (2 ^ d - 1) * u)) = V₁ * xR K Y + (2 ^ d - 1) * W := by
      rw [hW]; ring
    have e2 : V₁ * (xR K Y * (1 - d * u)) = V₁ * xR K Y - d * W := by rw [hW]; ring
    rw [e1] at h1
    rw [e2] at h2
    constructor <;> linarith
  · -- small boxes
    rw [not_le] at hcase
    have hct : c' * t ≤ c' * (c' * δ₁) := mul_le_mul_of_nonneg_left hcase.le hc0.le
    have h1 : N ≤ B₁ := by
      refine hup.trans ?_
      rw [volBox_eq K, hB₁]
      refine mul_le_mul_of_nonneg_left ?_ hV₁0.le
      rw [← xR_const' (c' * (c' * δ₁) + δ₁)]
      refine xR_mono K (fun σ => by have := hY.1 σ; linarith) fun σ => ?_
      have := (hYt σ).2
      linarith
    have h2 : V₁ * xR K Y ≤ B₁ := by
      rw [hB₁]
      refine mul_le_mul_of_nonneg_left (hxle.trans ?_) hV₁0.le
      refine pow_le_pow_left₀ (by positivity) ?_ d
      linarith
    have h3 : 0 ≤ V₁ * xR K Y := by positivity
    rw [abs_le]
    have : B₁ ≤ (A₁ + B₁) * (1 + t ^ (d - 1)) := (count_aux hA₁0.le hB₁0.le htd).2
    constructor <;> linarith

/-! ## The uniform count -/

/-- `N𝔟` as a real number. -/
def normR (𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : ℝ :=
  ((FractionalIdeal.absNorm 𝔟 : ℚ) : ℝ)

variable {K} in
theorem normR_pos {𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K} (h𝔟 : 𝔟 ≠ 0) :
    0 < normR K 𝔟 := by
  unfold normR
  have h1 : (0 : ℚ) ≤ FractionalIdeal.absNorm 𝔟 := FractionalIdeal.absNorm_nonneg 𝔟
  have h2 : (FractionalIdeal.absNorm 𝔟 : ℚ) ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.2 h𝔟
  exact_mod_cast lt_of_le_of_ne h1 (Ne.symm h2)

theorem normR_scale (β : K.K) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :
    normR K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞)
      = prodNorm K β * normR K 𝔞 := by
  unfold normR
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, prodNorm_eq]
  push_cast
  ring

/-- The constant of `coset_count` for one class representative. -/
def countConst (c' : ℝ) (𝔞' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : ℝ :=
  if h : 𝔞' ≠ 0 ∧ 1 ≤ c' then
    Classical.choose (count_fixed K h.1 h.2) / covolA K 𝔞'
      * max 1 (normR K 𝔞' ^ (1 - 1 / (K.degree : ℝ)))
  else 0

theorem countConst_nonneg (c' : ℝ) (𝔞' : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :
    0 ≤ countConst K c' 𝔞' := by
  unfold countConst
  split_ifs with h
  · have h1 := (Classical.choose_spec (count_fixed K h.1 h.2)).1
    have h2 := covolA_pos K h.1
    positivity
  · exact le_rfl

/-- **Lattice points of an ideal lattice in a balanced box** (`cm:lem:lattice`(c); item 2 of the
proof of Lemma `nc:lem:R`): uniformly in the fractional ideal `𝔟 ≠ 0`, the balanced radii `Y`
and `x₀ ∈ K`,
`|#((x₀ + 𝔟) ∩ 𝔅(Y)) - vol 𝔅(Y)/covol(𝔟)| ≤ C (1 + (x(Y)/N𝔟)^{1 - 1/2g})`. -/
theorem coset_count (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K), 𝔟 ≠ 0 →
      ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y → IsBalanced K c Y → ∀ x₀ : K.K,
      (cosetPts K 𝔟 x₀ Y).Finite ∧
      |((cosetPts K 𝔟 x₀ Y).ncard : ℝ) - volBox K Y / covolA K 𝔟|
        ≤ C * (1 + (xR K Y / normR K 𝔟) ^ (1 - 1 / (K.degree : ℝ))) := by
  set c₁ := max c 1 with hc₁
  have hb1 := one_le_balConst K
  set c' := c₁ * balConst K with hc'
  have hc'1 : 1 ≤ c' := by
    have : (1 : ℝ) ≤ c₁ := le_max_right _ _
    nlinarith
  have hc'0 : 0 < c' := by linarith
  refine ⟨1 + ∑ 𝔞' ∈ classReps K, countConst K c' 𝔞', ?_, fun 𝔟 h𝔟 Y hY hbal x₀ => ?_⟩
  · have := Finset.sum_nonneg fun 𝔞' (_ : 𝔞' ∈ classReps K) => countConst_nonneg K c' 𝔞'
    linarith
  refine ⟨cosetPts_finite K h𝔟 hY x₀, ?_⟩
  obtain ⟨𝔞', h𝔞'mem, β, hβ, rfl, hβbal⟩ := exists_balanced_generator K 𝔟 h𝔟
  have h𝔞' := classReps_ne_zero K h𝔞'mem
  obtain ⟨d, hd⟩ : ∃ d : ℕ, K.degree = d := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := hd ▸ degree_pos K
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [hd] at hβbal ⊢
  have hP := prodNorm_pos hβ
  set P := prodNorm K β with hPdef
  have hA' := covolA_pos K h𝔞'
  have hn' := normR_pos h𝔞'
  have hxY := xR_pos K hY
  have hc0 : 0 < c := balanced_pos K hY hbal
  -- the scaled radii
  set t := (xR K Y / P) ^ (1 / (d : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (div_pos hxY hP) _
  have hρ : t = xR K Y ^ (1 / (d : ℝ)) / P ^ (1 / (d : ℝ)) := Real.div_rpow hxY.le hP.le _
  have hρY : 0 < xR K Y ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hxY _
  have hρP : 0 < P ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hP _
  have hb0 : 0 < balConst K := by linarith
  have hc₁0 : 0 < c₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hYt : ∀ σ, c'⁻¹ * t ≤ scaleRadii K β Y σ ∧ scaleRadii K β Y σ ≤ c' * t := by
    intro σ
    have h1 := hbal σ
    rw [hd] at h1
    have h2 := hβbal σ
    have hβσ : 0 < ‖σ β‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hβ)
    have h3 : c₁⁻¹ * xR K Y ^ (1 / (d : ℝ)) ≤ Y σ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hρY.le) h1.1
      exact inv_anti₀ hc0 (le_max_left _ _)
    have h4 : Y σ ≤ c₁ * xR K Y ^ (1 / (d : ℝ)) :=
      h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρY.le)
    unfold scaleRadii
    rw [hρ, hc']
    constructor
    · rw [le_div_iff₀ hβσ]
      calc (c₁ * balConst K)⁻¹ * (xR K Y ^ (1 / (d : ℝ)) / P ^ (1 / (d : ℝ))) * ‖σ β‖
          ≤ (c₁ * balConst K)⁻¹ * (xR K Y ^ (1 / (d : ℝ)) / P ^ (1 / (d : ℝ)))
              * (balConst K * P ^ (1 / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h2.2 (by positivity)
        _ = c₁⁻¹ * xR K Y ^ (1 / (d : ℝ)) := by field_simp
        _ ≤ Y σ := h3
    · rw [div_le_iff₀ hβσ]
      calc Y σ ≤ c₁ * xR K Y ^ (1 / (d : ℝ)) := h4
        _ = c₁ * balConst K * (xR K Y ^ (1 / (d : ℝ)) / P ^ (1 / (d : ℝ)))
              * ((balConst K)⁻¹ * P ^ (1 / (d : ℝ))) := by field_simp
        _ ≤ c₁ * balConst K * (xR K Y ^ (1 / (d : ℝ)) / P ^ (1 / (d : ℝ))) * ‖σ β‖ :=
            mul_le_mul_of_nonneg_left h2.1 (by positivity)
  have hspec := (Classical.choose_spec (count_fixed K h𝔞' hc'1)).2 (scaleRadii K β Y) t
    (isRadii_scaleRadii hβ hY) ht0 hYt (β⁻¹ * x₀)
  have hC₁0 := (Classical.choose_spec (count_fixed K h𝔞' hc'1)).1
  set C₁ := Classical.choose (count_fixed K h𝔞' hc'1) with hC₁
  rw [hd] at hspec
  rw [← ncard_cosetPts_scale hβ, volBox_eq K, xR_scaleRadii, ← mul_div_assoc,
    ← volBox_eq K] at hspec
  set N : ℝ := ((cosetPts K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞')
    x₀ Y).ncard : ℝ) with hN
  -- the power of `t`
  set s : ℝ := 1 - 1 / (d : ℝ) with hs
  have hs0 : 0 ≤ s := by
    rw [hs, sub_nonneg, div_le_one hd0]
    exact_mod_cast hd1
  have htpow : t ^ (d - 1) = (xR K Y / P) ^ s := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hxY hP).le, Nat.cast_sub hd1, Nat.cast_one, hs]
    congr 1
    field_simp
  have hnorm : normR K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K.K)) β * 𝔞')
      = P * normR K 𝔞' := normR_scale K β 𝔞'
  have hxP : xR K Y / P = xR K Y / (P * normR K 𝔞') * normR K 𝔞' := by field_simp
  have hpow : (xR K Y / P) ^ s = (xR K Y / (P * normR K 𝔞')) ^ s * normR K 𝔞' ^ s := by
    conv_lhs => rw [hxP]
    rw [Real.mul_rpow (by positivity) hn'.le]
  have hcc : countConst K c' 𝔞' = C₁ / covolA K 𝔞' * max 1 (normR K 𝔞' ^ s) := by
    unfold countConst
    rw [dif_pos ⟨h𝔞', hc'1⟩, hs, ← hd]
  have hsum : countConst K c' 𝔞' ≤ 1 + ∑ 𝔞'' ∈ classReps K, countConst K c' 𝔞'' := by
    have := Finset.single_le_sum (fun 𝔞'' (_ : 𝔞'' ∈ classReps K) => countConst_nonneg K c' 𝔞'')
      h𝔞'mem
    linarith
  rw [covolA_scale, hnorm]
  set X := (xR K Y / (P * normR K 𝔞')) ^ s with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hm1 : (1 : ℝ) ≤ max 1 (normR K 𝔞' ^ s) := le_max_left _ _
  have hm2 : normR K 𝔞' ^ s ≤ max 1 (normR K 𝔞' ^ s) := le_max_right _ _
  have e : N - volBox K Y / (P * covolA K 𝔞')
      = (N * covolA K 𝔞' - volBox K Y / P) / covolA K 𝔞' := by field_simp
  rw [e, abs_div, abs_of_pos hA', div_le_iff₀ hA']
  refine hspec.trans ?_
  rw [htpow, hpow]
  calc C₁ * (1 + X * normR K 𝔞' ^ s)
      ≤ C₁ * (max 1 (normR K 𝔞' ^ s) * (1 + X)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₁0.le
        nlinarith [mul_le_mul_of_nonneg_left hm2 hX0]
    _ = countConst K c' 𝔞' * (1 + X) * covolA K 𝔞' := by
        rw [hcc]; field_simp
    _ ≤ (1 + ∑ 𝔞'' ∈ classReps K, countConst K c' 𝔞'') * (1 + X) * covolA K 𝔞' := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum ?_) hA'.le
        linarith

end

end LemR
end PartIV
end ArithmeticRigidity
