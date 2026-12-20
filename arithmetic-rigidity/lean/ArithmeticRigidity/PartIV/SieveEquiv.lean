/-
# Part IV, Lemma `nc:lem:R`, item 1 of the proof: equivariance under units

Both statements of Lemma R are equivariant under `𝒪_K^×` (`hexagon/part4.tex`, proof of
Lemma `nc:lem:R`, "1. Equivariance"): for a unit `ε`, `y ↦ εy` maps `𝔢𝔞 ∩ 𝔅(Y)` onto
`𝔢𝔞 ∩ 𝔅(εY)`, `ρ_𝒬(εy) = ρ_𝒬(y)`, `⟨φ, y⟩ = ⟨φ ε⁻¹, εy⟩`, `x(εY) = x(Y)`, and
`φ ε⁻¹ ∈ 𝔐_𝔞(Q, 𝒦; εY) ⟹ φ ∈ 𝔐_𝔞(Q, 𝒦; Y)` (`nc:eq:equiv`). Hence, with `nc:eq:balanced`
(`Geo.balancing`), Lemma R for balanced radii implies Lemma R:

* `RConcl K 𝔞 ε₁ Q₁ 𝒦₁ Y 𝒬`: the conclusion (`nc:eq:R1` and `nc:eq:R2`) for given `Y`, `𝒬`;
* `rConcl_unit`: `RConcl` for `εY` implies `RConcl` for `Y`;
* `LemmaRBalanced K 𝔞 c`: **(P)** Lemma R for radii that are balanced with constant `c`
  (items 0 and 2 to 7 of the proof of Lemma `nc:lem:R`; not proved here);
* `lemmaR_of_balanced : Balancing K c → LemmaRBalanced K 𝔞 c → LemmaR K 𝔞`,
  `lemmaR_of_balConst : LemmaRBalanced K 𝔞 (Geo.balConst K) → LemmaR K 𝔞`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.SieveUnits
import ArithmeticRigidity.PartIV.SieveBoxes

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

namespace ArithmeticRigidity
namespace PartIV
namespace Sieve

open PartIII

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The conclusion of Lemma `nc:lem:R` for radii `Y` and a set `𝒬` of primes. -/
def RConcl (ε₁ Q₁ 𝒦₁ : ℝ) (Y : (K.K →+* ℂ) → ℝ) (𝒬 : Finset (PrimeF K)) : Prop :=
  (∀ 𝔢 : Ideal (𝓞 K.K), 𝔢 ≠ ⊥ → (Ideal.absNorm 𝔢 : ℝ) ≤ Real.log (xR K Y) →
      (∀ 𝔓 : PrimeK K, (∃ 𝔭 ∈ 𝒬, LiesOver K 𝔓 𝔭) → ¬ 𝔢 ≤ 𝔓.asIdeal) →
      ∑ᶠ y ∈ {y : K.K | y ∈ (𝔢 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) * 𝔞 ∧
          mixedEmbedding K.K y ∈ box K Y}, sieveInd K 𝔞 𝒬 y
        ≤ (1 + ε₁) * sieveV K 𝒬 * (volBox K Y / (Ideal.absNorm 𝔢 * covolA K 𝔞))) ∧
    ∀ φ : mixedSpace K.K, φ ∉ majorArcs K 𝔞 Q₁ 𝒦₁ Y →
      ‖∑ᶠ y ∈ modelSetK K 𝔞 Y,
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (pairing K φ (mixedEmbedding K.K y))‖
        ≤ ε₁ * sieveV K 𝒬 * (volBox K Y / covolA K 𝔞)

theorem lemmaRAt_iff (ε₁ Q₁ 𝒦₁ γ₁ Y₀ : ℝ) : LemmaRAt K 𝔞 ε₁ Q₁ 𝒦₁ γ₁ Y₀ ↔
    ∀ (Y : (K.K →+* ℂ) → ℝ) (z : ℝ) (𝒬 : Finset (PrimeF K)), IsRadii K.K Y → Y₀ ≤ xR K Y →
      2 ≤ z → z ≤ xR K Y ^ (2 * γ₁) → (∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) →
      RConcl K 𝔞 ε₁ Q₁ 𝒦₁ Y 𝒬 := Iff.rfl

/-- **(P) Lemma `nc:lem:R` for balanced radii** (constant `c` in `nc:eq:balanced`). -/
def LemmaRBalanced (c : ℝ) : Prop :=
  ∃ cg : ℝ, 0 < cg ∧ ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 → ∃ Q₁ 𝒦₁ γ₁ Y₀ : ℝ,
    1 ≤ Q₁ ∧ 1 ≤ 𝒦₁ ∧ 0 < γ₁ ∧ γ₁ < 1 ∧ cg / Real.log (2 / ε₁) ≤ γ₁ ∧
    ∀ (Y : (K.K →+* ℂ) → ℝ) (z : ℝ) (𝒬 : Finset (PrimeF K)), IsRadii K.K Y →
      IsBalanced K c Y → Y₀ ≤ xR K Y →
      2 ≤ z → z ≤ xR K Y ^ (2 * γ₁) → (∀ 𝔭 ∈ 𝒬, IsSplitPrime K 𝔭 ∧ (qv K 𝔭 : ℝ) ≤ z) →
      RConcl K 𝔞 ε₁ Q₁ 𝒦₁ Y 𝒬

variable {K 𝔞}

/-! ## Units -/

/-- `∏_σ |σ ε| = 1` for a unit `ε`. -/
theorem prod_norm_unit (ε : (𝓞 K.K)ˣ) : ∏ σ : K.K →+* ℂ, ‖σ ((ε : 𝓞 K.K) : K.K)‖ = 1 := by
  have he0 : ((ε : 𝓞 K.K) : K.K) ≠ 0 := by
    have := ε.ne_zero
    exact_mod_cast this
  have hpos : ∀ σ : K.K →+* ℂ, 0 < ‖σ ((ε : 𝓞 K.K) : K.K)‖ := fun σ =>
    norm_pos_iff.2 ((map_ne_zero σ).2 he0)
  have h1 := sum_embeddings_eq_sum_places K.K
    (fun σ => Real.log ‖σ ((ε : 𝓞 K.K) : K.K)‖) (fun σ => by simp only [norm_conjugate])
  have h2 : ∑ w : InfinitePlace K.K, (mult w : ℝ) * Real.log ‖w.embedding ((ε : 𝓞 K.K) : K.K)‖
      = 0 := by
    simp_rw [norm_embedding_eq]
    exact NumberField.Units.sum_mult_mul_log ε
  rw [h2] at h1
  have h3 : ∏ σ : K.K →+* ℂ, ‖σ ((ε : 𝓞 K.K) : K.K)‖
      = Real.exp (∑ σ : K.K →+* ℂ, Real.log ‖σ ((ε : 𝓞 K.K) : K.K)‖) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun σ _ => (Real.exp_log (hpos σ)).symm
  rw [h3, h1, Real.exp_zero]

section Unit

variable (ε : (𝓞 K.K)ˣ) (Y : (K.K →+* ℂ) → ℝ)

/-- The radii `εY`. -/
def unitRadii : (K.K →+* ℂ) → ℝ := fun σ => ‖σ ((ε : 𝓞 K.K) : K.K)‖ * Y σ

theorem unit_coe_ne_zero : ((ε : 𝓞 K.K) : K.K) ≠ 0 := by
  have := ε.ne_zero
  exact_mod_cast this

theorem isRadii_unitRadii {Y : (K.K →+* ℂ) → ℝ} (hY : IsRadii K.K Y) :
    IsRadii K.K (unitRadii ε Y) :=
  ⟨fun σ => mul_pos (norm_pos_iff.2 ((map_ne_zero σ).2 (unit_coe_ne_zero ε))) (hY.1 σ),
    fun σ => by unfold unitRadii; rw [norm_conjugate, hY.2]⟩

theorem xR_unitRadii : xR K (unitRadii ε Y) = xR K Y := by
  unfold xR unitRadii
  rw [Finset.prod_mul_distrib, prod_norm_unit, one_mul]

theorem volBox_unitRadii : volBox K (unitRadii ε Y) = volBox K Y := by
  unfold volBox; rw [xR_unitRadii]

theorem unit_inv_mul : (((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * ((ε : 𝓞 K.K) : K.K) = 1 := by
  rw [← map_mul, ← Units.val_mul, inv_mul_cancel]
  simp

theorem unit_mul_mem_iff (I : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) (y : K.K) :
    ((ε : 𝓞 K.K) : K.K) * y ∈ I ↔ y ∈ I := by
  constructor
  · intro h
    have h1 := (I : Submodule (𝓞 K.K) K.K).smul_mem ((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) h
    rw [Algebra.smul_def] at h1
    have h2 : (algebraMap (𝓞 K.K) K.K) ((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) * (((ε : 𝓞 K.K) : K.K) * y)
        = y := by
      rw [← mul_assoc]
      have := unit_inv_mul ε
      rw [show (algebraMap (𝓞 K.K) K.K) ((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K)
        = (((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) from rfl, this, one_mul]
    rw [h2] at h1
    exact h1
  · intro h
    have h1 := (I : Submodule (𝓞 K.K) K.K).smul_mem (ε : 𝓞 K.K) h
    rwa [Algebra.smul_def] at h1

theorem unit_mul_mem_box_iff {Y : (K.K →+* ℂ) → ℝ} (y : K.K) :
    mixedEmbedding K.K (((ε : 𝓞 K.K) : K.K) * y) ∈ box K (unitRadii ε Y) ↔
      mixedEmbedding K.K y ∈ box K Y := by
  rw [mem_box_iff, mem_box_iff]
  refine forall_congr' fun w => ?_
  have hw : 0 < w ((ε : 𝓞 K.K) : K.K) := w.pos_iff.2 (unit_coe_ne_zero ε)
  unfold unitRadii
  rw [norm_embedding_eq, map_mul, mul_le_mul_iff_right₀ hw]

/-- `y ↦ εy` is a bijection `I ∩ 𝔅(Y) → I ∩ 𝔅(εY)`. -/
theorem bijOn_unit (I : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) :
    Set.BijOn (fun y : K.K => ((ε : 𝓞 K.K) : K.K) * y)
      {y : K.K | y ∈ I ∧ mixedEmbedding K.K y ∈ box K Y}
      {y : K.K | y ∈ I ∧ mixedEmbedding K.K y ∈ box K (unitRadii ε Y)} := by
  refine ⟨fun y hy => ⟨(unit_mul_mem_iff ε I y).2 hy.1, (unit_mul_mem_box_iff ε y).2 hy.2⟩,
    fun y _ y' _ h => mul_left_cancel₀ (unit_coe_ne_zero ε) h, fun y' hy' => ?_⟩
  have e1 : ((ε : 𝓞 K.K) : K.K) * ((((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * y') = y' := by
    rw [← mul_assoc, mul_comm ((ε : 𝓞 K.K) : K.K), unit_inv_mul, one_mul]
  refine ⟨(((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * y', ⟨?_, ?_⟩, e1⟩
  · rw [← unit_mul_mem_iff ε I, e1]; exact hy'.1
  · rw [← unit_mul_mem_box_iff ε (Y := Y), e1]; exact hy'.2

theorem sieveInd_unit (𝒬 : Finset (PrimeF K)) (y : K.K) :
    sieveInd K 𝔞 𝒬 (((ε : 𝓞 K.K) : K.K) * y) = sieveInd K 𝔞 𝒬 y := by
  unfold sieveInd
  refine if_congr ?_ rfl rfl
  rw [mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨_, hy⟩, h⟩
    exact ⟨hy, fun 𝔓 h𝔓 hmem => h 𝔓 h𝔓 ((unit_mul_mem_iff ε _ y).2 hmem)⟩
  · rintro ⟨hy, h⟩
    exact ⟨⟨unit_coe_ne_zero ε, hy⟩, fun 𝔓 h𝔓 hmem => h 𝔓 h𝔓 ((unit_mul_mem_iff ε _ y).1 hmem)⟩

/-- **Equivariance of Lemma R** (`nc:eq:equiv`). -/
theorem rConcl_unit {ε₁ Q₁ 𝒦₁ : ℝ} (hQ₁ : 0 ≤ Q₁) {Y : (K.K →+* ℂ) → ℝ}
    {𝒬 : Finset (PrimeF K)} (h : RConcl K 𝔞 ε₁ Q₁ 𝒦₁ (unitRadii ε Y) 𝒬) :
    RConcl K 𝔞 ε₁ Q₁ 𝒦₁ Y 𝒬 := by
  obtain ⟨hR1, hR2⟩ := h
  constructor
  · intro 𝔢 h𝔢 hN hcop
    have h1 := hR1 𝔢 h𝔢 (by rw [xR_unitRadii]; exact hN) hcop
    rw [volBox_unitRadii] at h1
    rw [finsum_mem_eq_of_bijOn _ (bijOn_unit ε Y _)
      (fun y _ => (sieveInd_unit (𝔞 := 𝔞) ε 𝒬 y).symm)]
    exact h1
  · intro φ hφ
    set einv : 𝓞 K.K := ((ε⁻¹ : (𝓞 K.K)ˣ) : 𝓞 K.K) with heinv
    have hb : einv ≠ 0 := (ε⁻¹).ne_zero
    have hφ' : φ * mixedEmbedding K.K (einv : K.K) ∉ majorArcs K 𝔞 Q₁ 𝒦₁ (unitRadii ε Y) := by
      intro hmem
      refine hφ (mem_majorArcs_of_mul hb hQ₁ ?_ (fun w => ?_) hmem)
      · have : Ideal.span {einv} = ⊤ := Ideal.span_singleton_eq_top.2 (ε⁻¹).isUnit
        rw [this, Ideal.absNorm_top]; simp
      · have hw : 0 < w ((ε : 𝓞 K.K) : K.K) := w.pos_iff.2 (unit_coe_ne_zero ε)
        have hwi : w (einv : K.K) * w ((ε : 𝓞 K.K) : K.K) = 1 := by
          rw [← map_mul, heinv, unit_inv_mul, map_one]
        have hwi' : w (einv : K.K) = (w ((ε : 𝓞 K.K) : K.K))⁻¹ := eq_inv_of_mul_eq_one_left hwi
        unfold unitRadii
        rw [norm_embedding_eq, hwi']
        refine le_of_eq ?_
        field_simp
    have h2 := hR2 _ hφ'
    rw [volBox_unitRadii] at h2
    have hsum : ∑ᶠ y ∈ modelSetK K 𝔞 Y,
          (sieveInd K 𝔞 𝒬 y : ℂ) * eC (pairing K φ (mixedEmbedding K.K y))
        = ∑ᶠ y ∈ modelSetK K 𝔞 (unitRadii ε Y), (sieveInd K 𝔞 𝒬 y : ℂ) *
            eC (pairing K (φ * mixedEmbedding K.K (einv : K.K)) (mixedEmbedding K.K y)) := by
      refine finsum_mem_eq_of_bijOn _ (bijOn_unit ε Y 𝔞) (fun y _ => ?_)
      rw [sieveInd_unit, pairing_mul, ← map_mul, ← mul_assoc, heinv, unit_inv_mul, one_mul]
    rw [hsum]
    exact h2

end Unit

/-- **Lemma R follows from Lemma R for balanced radii** (item 1 of the proof of
Lemma `nc:lem:R`). -/
theorem lemmaR_of_balanced {c : ℝ} (hB : Balancing K c) (h : LemmaRBalanced K 𝔞 c) :
    LemmaR K 𝔞 := by
  obtain ⟨cg, hcg, h⟩ := h
  refine ⟨cg, hcg, fun ε₁ hε₁ hε₁' => ?_⟩
  obtain ⟨Q₁, 𝒦₁, γ₁, Y₀, hQ₁, h𝒦₁, hγ0, hγ1, hγ, hmain⟩ := h ε₁ hε₁ hε₁'
  refine ⟨Q₁, 𝒦₁, γ₁, Y₀, hQ₁, h𝒦₁, hγ0, hγ1, hγ, fun Y z 𝒬 hY hY₀ hz hz' h𝒬 => ?_⟩
  obtain ⟨ε, hε⟩ := hB.2 Y hY
  have key := hmain (unitRadii ε Y) z 𝒬 (isRadii_unitRadii ε hY) hε
    (by rw [xR_unitRadii]; exact hY₀) hz (by rw [xR_unitRadii]; exact hz') h𝒬
  exact rConcl_unit ε (by linarith) key

theorem lemmaR_of_balConst (h : LemmaRBalanced K 𝔞 (Geo.balConst K)) : LemmaR K 𝔞 :=
  lemmaR_of_balanced (Geo.balancing K) h

end

end Sieve
end PartIV
end ArithmeticRigidity
