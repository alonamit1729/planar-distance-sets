/-
# Part IV, Proposition `nc:prop:F`, Steps 1 and 4: `κ` on `U¹` is a homomorphism; the integral
over `Γ_nc`

Paper: `hexagon/part4.tex`, lines 2545-2567 (Step 1) and 2638-2664 (Step 4).

## Results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `actGU_ext`, `kapP_mul_unit`, **`kapU : U¹ →* Γ⁺`** (`κ|U¹`; `kapU_apply`), `Nnc` (`κ(U¹)`).
* `hper_mul_kapU`: `h_𝗑(γ κ(u)) = h_𝗑(γ)`; `hper_translate`: `h_{(wg, c)}(γ) = h_{(w,c)}((g,1)γ)`.
* `gamPlus_dom`: `γ⁺(𝖣 × Γ_f) = 1`; `intC_translate`: for `f` invariant under `κ(U¹)`,
  `∫_{𝖣 × Γ_f} f(γ g) dγ⁺ = ∫_{𝖣 × Γ_f} f dγ⁺` ("every translate of `𝖣 × Γ_f` is again a
  fundamental domain"); **`intC_char`**: `∫_{𝖣 × Γ_f} ξ dγ⁺ = 0` for a character `ξ ≠ 1` of
  `Γ_nc`, and `= 1` for `ξ = 1`.
-/
import ArithmeticRigidity.PartIV.PFUUnfold

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

open PartIII PF FibP FibM Loc PartII.Fibres HaarOne PFW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## `κ` on `U¹` -/

/-- An element of `𝒪¹_{K,p}` is determined by its action on (the image of) `𝔞`. -/
theorem actGU_ext {p : ℕ} [Fact p.Prime] {g g' : GU K 𝔞 p}
    (h : ∀ y : 𝔞, actGU K 𝔞 p (diagAP K 𝔞 p y) g = actGU K 𝔞 p (diagAP K 𝔞 p y) g') :
    g = g' := by
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  have hd : diagAP K 𝔞 p (basisA K 𝔞 j) = Pi.single j 1 := by
    funext k
    simp [diagAP, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have h1 := congrFun (h (basisA K 𝔞 j)) i
  rw [hd] at h1
  simpa [actGU, Matrix.mulVec_single_one] using h1

theorem unitAt_unit (p : ℕ) [hp : Fact p.Prime] (u : PartIV.U1 K) :
    UnitAt (K := K) p (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) :=
  (unit_mem_K1M (K := K) p u.2).2 ⟨p, hp.out⟩ (dvd_refl _)

theorem relNorm_unit (u : PartIV.U1 K) : relNorm K (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) = 1 :=
  (unit_mem_K1M (K := K) 1 u.2).1

theorem kapP_mul_unit (p : ℕ) [Fact p.Prime] (u v : PartIV.U1 K) :
    kapP K 𝔞 p ((((u * v : PartIV.U1 K) : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)
      = kapP K 𝔞 p (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)
        * kapP K 𝔞 p (((v : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) := by
  refine actGU_ext fun y => ?_
  have h1 : (((v : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * (y : K.K) ∈ 𝔞 := FibAlg.unit_mul_mem K 𝔞 v y.2
  have h2 : (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * ((((v : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) * (y : K.K)) ∈ 𝔞 :=
    FibAlg.unit_mul_mem K 𝔞 u h1
  rw [actGU_mul, kapP_spec p (relNorm_unit v) (unitAt_unit p v) y ⟨_, h1⟩ rfl,
    kapP_spec p (relNorm_unit u) (unitAt_unit p u) ⟨_, h1⟩ ⟨_, h2⟩ rfl,
    kapP_spec p (relNorm_unit (u * v)) (unitAt_unit p (u * v)) y ⟨_, h2⟩ (by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      ring)]

variable (K 𝔞) in
/-- `κ` on `U¹`, as a homomorphism `U¹ → Γ⁺`. -/
def kapU (M : ℕ) (hM : 1 ≤ M) : PartIV.U1 K →* GamP K 𝔞 M hM :=
  MonoidHom.mk' (fun u => kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) (fun u v => by
    refine Prod.ext ?_ (funext fun p => ?_)
    · show kapInf K _ = kapInf K _ * kapInf K _
      rw [kapInf_unit, kapInf_unit, kapInf_unit, map_mul]
    · exact kapP_mul_unit (p : Nat.Primes) u v)

theorem kapU_apply (M : ℕ) (hM : 1 ≤ M) (u : PartIV.U1 K) :
    kapU K 𝔞 M hM u = kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) := rfl

theorem kapU_fst (M : ℕ) (hM : 1 ≤ M) (u : PartIV.U1 K) : (kapU K 𝔞 M hM u).1 = iota K u :=
  kapInf_unit K u

variable (K 𝔞) in
/-- `κ(U¹)`, a subgroup of `Γ⁺`. -/
def Nnc (M : ℕ) (hM : 1 ≤ M) : Subgroup (GamP K 𝔞 M hM) := (kapU K 𝔞 M hM).range

/-! ## The periodisation -/

theorem hper_eq {M : ℕ} (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (w : mixedSpace K.K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) (γ : GamP K 𝔞 M hM) :
    hper hM H w c γ = ∑ᶠ u : PartIV.U1 K, h0 hM H w c (γ * kapU K 𝔞 M hM u) := rfl

/-- `h_𝗑(γ κ(u)) = h_𝗑(γ)`. -/
theorem hper_mul_kapU {M : ℕ} (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (w : mixedSpace K.K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) (γ : GamP K 𝔞 M hM)
    (v : PartIV.U1 K) : hper hM H w c (γ * kapU K 𝔞 M hM v) = hper hM H w c γ := by
  rw [hper_eq, hper_eq]
  have h1 := finsum_comp_equiv (Equiv.mulLeft v)
    (f := fun u : PartIV.U1 K => h0 hM H w c (γ * kapU K 𝔞 M hM u))
  rw [← h1]
  refine finsum_congr fun u => ?_
  rw [Equiv.coe_mulLeft, map_mul, mul_assoc]

/-- `h_{(wg, c)}(γ) = h_{(w, c)}((g, 1) γ)` for `g ∈ K¹_ℝ`. -/
theorem hper_translate {M : ℕ} (hM : 1 ≤ M) (H : G K 𝔞 → ℝ) (w : mixedSpace K.K)
    (c : ∀ p : primesDvd M hM, AHatP K 𝔞 (p : Nat.Primes)) (g : G1 K) (γ : GamP K 𝔞 M hM) :
    hper hM H (w * g.1) c γ = hper hM H w c ((g, 1) * γ) := by
  rw [hper_eq, hper_eq]
  refine finsum_congr fun u => ?_
  unfold h0
  rw [mul_assoc ((g, 1) : GamP K 𝔞 M hM)]
  show H (w * g.1 * _, _) = H (w * (g.1 * _), extI _ fun p => actGU K 𝔞 _ (c p) (1 * _))
  simp only [one_mul, mul_assoc]

/-! ## The integral over `Γ_nc` -/

variable (K 𝔞) in
/-- The fundamental domain `𝖣 × Γ_f` of `κ(U¹)` in `Γ⁺`. -/
def domE (M : ℕ) (hM : 1 ≤ M) : Set (GamP K 𝔞 M hM) :=
  (domU1 K) ×ˢ (Set.univ : Set (GamF K 𝔞 M hM))

theorem measurableSet_domE (M : ℕ) (hM : 1 ≤ M) : MeasurableSet (domE K 𝔞 M hM) := by
  obtain ⟨B, hDm, -, -⟩ := domU1_spec K
  exact hDm.prod MeasurableSet.univ

/-- The translates of `(𝖣 × Γ_f) g` by `κ(U¹)` partition `Γ⁺`. -/
theorem domE_part (M : ℕ) (hM : 1 ≤ M) (g γ : GamP K 𝔞 M hM) :
    ∃! u : PartIV.U1 K, γ * (kapU K 𝔞 M hM u)⁻¹ ∈ (fun γ => γ * g⁻¹) ⁻¹' domE K 𝔞 M hM := by
  have key : ∀ u : PartIV.U1 K, γ * (kapU K 𝔞 M hM u)⁻¹ ∈ (fun γ => γ * g⁻¹) ⁻¹' domE K 𝔞 M hM ↔
      γ.1 * g.1⁻¹ * (iota K u)⁻¹ ∈ domU1 K := fun u => by
    have : (γ * (kapU K 𝔞 M hM u)⁻¹ * g⁻¹).1 = γ.1 * g.1⁻¹ * (iota K u)⁻¹ := by
      show γ.1 * (kapU K 𝔞 M hM u).1⁻¹ * g.1⁻¹ = _
      rw [kapU_fst, mul_right_comm]
    show (γ * (kapU K 𝔞 M hM u)⁻¹ * g⁻¹).1 ∈ domU1 K ∧ _ ∈ Set.univ ↔ _
    rw [this]
    exact and_iff_left trivial
  obtain ⟨u, hu, huniq⟩ := existsUnique_mul_inv_mem K (γ.1 * g.1⁻¹)
  exact ⟨u, (key u).2 hu, fun u' hu' => huniq u' ((key u').1 hu')⟩

theorem domE_part_one (M : ℕ) (hM : 1 ≤ M) (γ : GamP K 𝔞 M hM) :
    ∃! u : PartIV.U1 K, γ * (kapU K 𝔞 M hM u)⁻¹ ∈ domE K 𝔞 M hM := by
  have h := domE_part M hM (1 : GamP K 𝔞 M hM) γ
  simpa using h

/-- `γ⁺(𝖣 × Γ_f) = 1`. -/
theorem gamPlus_domE (M : ℕ) (hM : 1 ≤ M) : gamPlus K 𝔞 M hM (domE K 𝔞 M hM) = 1 := by
  obtain ⟨B, hDm, hDB, hD⟩ := domU1_spec K
  have me : MeasurableEmbedding (Subtype.val : G1 K → mixedSpace K.K) :=
    MeasurableEmbedding.subtypeVal isClosed_K1R.measurableSet
  have h1 : haarG1 K (domU1 K) = 1 := by
    unfold haarG1
    rw [me.comap_apply]
    refine (isHaarOne_haarOne K).2.2.2 _ (me.measurableSet_image.2 hDm) ?_ (isU1Domain_image hD)
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  unfold gamPlus domE
  rw [Measure.prod_prod, h1, measure_univ, one_mul]

/-- **Translation invariance of the integral over `Γ_nc`**: for `f` invariant under `κ(U¹)`,
`∫_{𝖣 × Γ_f} f(γ g) dγ⁺ = ∫_{𝖣 × Γ_f} f dγ⁺`. -/
theorem intC_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : ℕ) (hM : 1 ≤ M)
    (f : GamP K 𝔞 M hM → F) (hf : ∀ γ u, f (γ * kapU K 𝔞 M hM u) = f γ) (g : GamP K 𝔞 M hM) :
    ∫ γ in domE K 𝔞 M hM, f (γ * g) ∂(gamPlus K 𝔞 M hM)
      = ∫ γ in domE K 𝔞 M hM, f γ ∂(gamPlus K 𝔞 M hM) := by
  rw [setIntegral_mul_right _ (measurableSet_domE M hM)]
  exact setIntegral_domain_eq _ (kapU K 𝔞 M hM)
    ((measurable_mul_const _) (measurableSet_domE M hM)) (measurableSet_domE M hM)
    (domE_part M hM g) (domE_part_one M hM) f hf

theorem ncChar_mul_kapU {M : ℕ} {hM : 1 ≤ M} (ξ : NcChar K 𝔞 M hM) (γ : GamP K 𝔞 M hM)
    (u : PartIV.U1 K) : ξ.1 (γ * kapU K 𝔞 M hM u) = ξ.1 γ := by
  rw [map_mul, kapU_apply, ξ.2 u u.2, mul_one]

/-- **Orthogonality**: `∫_{Γ_nc} ξ = 0` for a character `ξ ≠ 1` of `Γ_nc`. -/
theorem intC_char {M : ℕ} {hM : 1 ≤ M} (ξ : NcChar K 𝔞 M hM) (hξ : ξ ≠ ncOne K 𝔞 M hM) :
    ∫ γ in domE K 𝔞 M hM, ((ξ.1 γ : Circle) : ℂ) ∂(gamPlus K 𝔞 M hM) = 0 := by
  have hex : ∃ g, ξ.1 g ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hξ (Subtype.ext (ContinuousMonoidHom.ext hcon))
  obtain ⟨g, hg⟩ := hex
  have h1 := intC_translate M hM (fun γ => ((ξ.1 γ : Circle) : ℂ))
    (fun γ u => by rw [ncChar_mul_kapU]) g
  simp only [map_mul, Circle.coe_mul] at h1
  rw [integral_mul_const] at h1
  have hg' : ((ξ.1 g : Circle) : ℂ) ≠ 1 := fun h => hg (Circle.ext h)
  have h2 : (∫ γ in domE K 𝔞 M hM, ((ξ.1 γ : Circle) : ℂ) ∂(gamPlus K 𝔞 M hM))
      * (((ξ.1 g : Circle) : ℂ) - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) hg'

theorem intC_one (M : ℕ) (hM : 1 ≤ M) :
    ∫ γ in domE K 𝔞 M hM, (((ncOne K 𝔞 M hM).1 γ : Circle) : ℂ) ∂(gamPlus K 𝔞 M hM) = 1 := by
  have : ∀ γ : GamP K 𝔞 M hM, (((ncOne K 𝔞 M hM).1 γ : Circle) : ℂ) = 1 := fun γ => rfl
  simp only [this]
  rw [setIntegral_const]
  simp [Measure.real, gamPlus_domE]

theorem norm_intC_le {M : ℕ} {hM : 1 ≤ M} (f : GamP K 𝔞 M hM → ℂ) {C : ℝ}
    (hf : ∀ γ, ‖f γ‖ ≤ C) : ‖∫ γ in domE K 𝔞 M hM, f γ ∂(gamPlus K 𝔞 M hM)‖ ≤ C := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := gamPlus K 𝔞 M hM)
    (s := domE K 𝔞 M hM) (by rw [gamPlus_domE]; exact ENNReal.one_lt_top) (fun γ _ => hf γ)
  simpa [Measure.real, gamPlus_domE] using h

end
end PFU
end PartIV
end ArithmeticRigidity
