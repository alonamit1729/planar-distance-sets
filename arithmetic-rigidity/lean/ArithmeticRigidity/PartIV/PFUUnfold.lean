/-
# Part IV, Proposition `nc:prop:F`, Step 1: `PFW.Unfold` (`nc:eq:unfold`)

Paper: `hexagon/part4.tex`, lines 2545-2567.

## Main result (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`PFU.unfold : PFW.Unfold K 𝔞`**: for `f` continuous with compact support on `Γ⁺`,
  `∫_{𝖣 × Γ_f} ∑_{u ∈ U¹} f(γ κ(u)) dγ⁺ = ∫_{Γ⁺} f dγ⁺`.

Proof as in the paper: the translates `(𝖣 × Γ_f) κ(u)` are disjoint and cover `Γ⁺`
(`HaarOne.exists_exactDomain`), `γ⁺` is invariant (`haarG1_map_mul`, `gamPlus_rightInvariant`),
and only finitely many `u` contribute on `𝖣 × Γ_f` (`finite_iota_mem`, from the discreteness
of `U¹`, `HaarOne.exists_nhd`, and `𝖣 ⊆ K¹_ℝ ∩ 𝔅_B`). The abstract statement is
`PFU.unfold_abstract` (`PFUAbstract.lean`).

Also: `secondCountable_GU`, `gamPlus_fmoc`, `domU1_spec`, `kapInf_unit`.

## ISSUES

1. The proof uses of `κ` only that its archimedean component on `U¹` is the embedding; the
   components at `p ∣ M` may be arbitrary (the measure of `Γ_f` is invariant under every
   translation). So the statement holds for every `𝔞`, also `𝔞 = 0`, where `PFW.kapP` is a
   junk value.
2. No issue found in the paper for Step 1.
-/
import ArithmeticRigidity.PartIV.PFWWithin
import ArithmeticRigidity.PartIV.PFUAbstract

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

open PartIII PF FibP FibM Loc PartII.Fibres HaarOne PFW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## Instances on `Γ⁺` -/

instance secondCountable_matrix (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] :
    SecondCountableTopology (Matrix n n ℤ_[p]) :=
  inferInstanceAs (SecondCountableTopology (n → n → ℤ_[p]))

instance secondCountable_matrix_op (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] :
    SecondCountableTopology (Matrix n n ℤ_[p])ᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology

instance secondCountable_matrix_units (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] :
    SecondCountableTopology (Matrix n n ℤ_[p])ˣ :=
  Units.isEmbedding_embedProduct.secondCountableTopology

instance secondCountable_GU (p : ℕ) [Fact p.Prime] : SecondCountableTopology (GU K 𝔞 p) :=
  have : SecondCountableTopology (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ :=
    secondCountable_matrix_units p _
  TopologicalSpace.Subtype.secondCountableTopology _

instance haarGU_rightInvariant (p : ℕ) [Fact p.Prime] : (haarGU K 𝔞 p).IsMulRightInvariant :=
  isMulRightInvariant_of_compact _

variable (M : ℕ) (hM : 1 ≤ M)




instance : OpensMeasurableSpace (GamP K 𝔞 M hM) := inferInstance
instance : MeasurableMul (GamP K 𝔞 M hM) := inferInstance
instance gamPlus_fmoc : IsFiniteMeasureOnCompacts (gamPlus K 𝔞 M hM) := by
  unfold gamPlus; infer_instance

/-! ## Invariance of `γ⁺` -/

/-- `Haar¹`, as a measure on the group `K¹_ℝ`, is invariant. -/
theorem haarG1_map_mul (g : G1 K) : (haarG1 K).map (fun x => g * x) = haarG1 K := by
  have me : MeasurableEmbedding (Subtype.val : G1 K → mixedSpace K.K) :=
    MeasurableEmbedding.subtypeVal isClosed_K1R.measurableSet
  have hm : Measurable fun x : G1 K => g * x := measurable_const_mul g
  have h1 : ((haarG1 K).map (fun x => g * x)).map Subtype.val = (haarG1 K).map Subtype.val := by
    rw [Measure.map_map measurable_subtypeVal hm]
    have hcomp : (Subtype.val : G1 K → mixedSpace K.K) ∘ (fun x : G1 K => g * x)
        = (fun w : mixedSpace K.K => g.1 * w) ∘ Subtype.val := rfl
    rw [hcomp, ← Measure.map_map (measurable_mulLeft K g.1) measurable_subtypeVal, haarG1_map]
    exact (isHaarOne_haarOne K).2.1 g.1 g.2
  have h2 := congrArg (fun μ => Measure.comap (Subtype.val : G1 K → mixedSpace K.K) μ) h1
  simp only [me.comap_map] at h2
  exact h2

instance haarG1_leftInvariant : (haarG1 K).IsMulLeftInvariant := ⟨haarG1_map_mul K⟩

instance gamPlus_rightInvariant : (gamPlus K 𝔞 M hM).IsMulRightInvariant := by
  unfold gamPlus
  have : (Measure.pi fun p : primesDvd M hM => haarGU K 𝔞 (p : Nat.Primes)).IsMulRightInvariant :=
    inferInstance
  infer_instance

/-! ## The fundamental domain -/

theorem domU1_spec : ∃ B : ℝ, MeasurableSet (domU1 K) ∧
    domU1 K ⊆ Subtype.val ⁻¹' K1Rbox K B ∧ HaarAbs.IsExactDomain (Gam K) (domU1 K) :=
  ⟨_, (exists_exactDomain K).choose_spec.choose_spec⟩

theorem kapInf_unit (u : PartIV.U1 K) :
    kapInf K (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) = iota K u :=
  Subtype.ext (kapInf_coe (unit_mem_K1M (K := K) 1 u.2).1)

/-- Only finitely many `u ∈ U¹` have image in a given compact subset of `K¹_ℝ`. -/
theorem finite_iota_mem {Q : Set (G1 K)} (hQ : IsCompact Q) : {u : PartIV.U1 K | iota K u ∈ Q}.Finite := by
  obtain ⟨ε, hε, hV⟩ := exists_nhd (K := K)
  have h := finite_of_discrete (Gam K) (isOpen_nhd ε) (one_mem_nhd hε) hV hQ
  refine (h.preimage (iota_injective (K := K)).injOn).subset fun u hu => ?_
  exact ⟨⟨u, rfl⟩, hu⟩

/-- The translates `𝖣 ι(u)`, `u ∈ U¹`, partition `K¹_ℝ`. -/
theorem existsUnique_mul_inv_mem (g : G1 K) : ∃! u : PartIV.U1 K, g * (iota K u)⁻¹ ∈ domU1 K := by
  obtain ⟨B, -, -, hD⟩ := domU1_spec K
  obtain ⟨⟨_, ⟨v, rfl⟩⟩, hv, huniq⟩ := hD g
  refine ⟨v⁻¹, ?_, fun u hu => ?_⟩
  · show g * (iota K v⁻¹)⁻¹ ∈ domU1 K
    rw [map_inv, inv_inv, mul_comm]; exact hv
  · have := huniq ⟨iota K u⁻¹, ⟨u⁻¹, rfl⟩⟩ (by
      show iota K u⁻¹ * g ∈ domU1 K
      rw [map_inv, mul_comm]; exact hu)
    have h2 : u⁻¹ = v := iota_injective (congrArg Subtype.val this)
    rw [← h2, inv_inv]

/-! ## `nc:eq:unfold` -/

/-- **`nc:eq:unfold`** (Step 1). -/
theorem unfold : Unfold K 𝔞 := by
  intro M hM f hf hfc
  obtain ⟨B, hDm, hDB, -⟩ := domU1_spec K
  set κ : PartIV.U1 K → GamP K 𝔞 M hM :=
    fun u => kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K) with hκ
  have hκ1 : ∀ u, (κ u).1 = iota K u := fun u => kapInf_unit K u
  have hC : IsCompact (Subtype.val ⁻¹' K1Rbox K B : Set (G1 K)) :=
    isClosedEmbedding_val.isCompact_preimage (isCompact_K1Rbox B)
  refine unfold_abstract (gamPlus K 𝔞 M hM) (hDm.prod MeasurableSet.univ) κ ?_ ?_ f hf hfc
  · intro γ
    obtain ⟨u, hu, huniq⟩ := existsUnique_mul_inv_mem K γ.1
    refine ⟨u, ⟨?_, trivial⟩, fun u' hu' => huniq u' ?_⟩
    · show γ.1 * (κ u).1⁻¹ ∈ domU1 K
      rw [hκ1]; exact hu
    · have := hu'.1
      change γ.1 * (κ u').1⁻¹ ∈ domU1 K at this
      rwa [hκ1] at this
  · intro T hT
    have hQ : IsCompact ((Subtype.val ⁻¹' K1Rbox K B : Set (G1 K))⁻¹ * (Prod.fst '' T)) :=
      hC.inv.mul (hT.image continuous_fst)
    refine (finite_iota_mem K hQ).subset ?_
    rintro u ⟨γ, hγ, hγT⟩
    refine ⟨γ.1⁻¹, Set.inv_mem_inv.2 (hDB hγ.1), γ.1 * iota K u, ⟨_, hγT, ?_⟩, ?_⟩
    · show γ.1 * (κ u).1 = _
      rw [hκ1]
    · show γ.1⁻¹ * (γ.1 * iota K u) = iota K u
      rw [inv_mul_cancel_left]

end
end PFU
end PartIV
end ArithmeticRigidity
