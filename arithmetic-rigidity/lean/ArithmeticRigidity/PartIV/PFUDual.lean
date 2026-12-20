/-
# Part IV, Proposition `nc:prop:F`, Step 4: `Γ_nc` is a compact Hausdorff abelian group;
`NcSeparates` from the general theorem on characters of compact abelian groups

Paper: `hexagon/part4.tex`, Step 1 (lines 2547-2552: "`Γ⁺` is a locally compact abelian group
... `κ(U¹)` is a discrete subgroup of `Γ⁺` with compact quotient `Γ_nc`, a compact abelian
group") and Step 4 (line 2671, (SW)).

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`GU_comm`**: the group `Loc.GU` (`𝒪¹_{K,p}` as a group of matrices) is commutative
  (its elements are `𝒪_{K,p}`-linear, `Loc.U1P_commute`, and `𝔞_p` is quasi-cyclic over
  `𝒪_{K,p}`, `Loc.Base.genA`); `gamP_comm`: `Γ⁺` is commutative; `nnc_normal`.
* `finite_nnc_inter`, **`isClosed_nnc`**: `κ(U¹)` is discrete and closed in `Γ⁺`.
* **`ncSeparates : CompactAbelianSeparates → NcSeparates K 𝔞`**.

## Hypothesis

* **(L) `CompactAbelianSeparates`**: the continuous characters of a compact Hausdorff abelian
  group separate its points. A statement about all compact abelian groups, independent of
  the paper (Peter-Weyl theorem for compact groups, or the Gelfand-Raikov theorem; part of
  Pontryagin duality). Not in Mathlib (`Mathlib/Topology/Algebra/PontryaginDual.lean` has the
  definition of the dual group only).

## ISSUES

1. None in the paper. In Lean the statement is for a `Group` with a commutativity hypothesis
   (not `CommGroup`), so that it applies to the quotient group `Γ⁺ ⧸ κ(U¹)` without a second
   group structure.
-/
import ArithmeticRigidity.PartIV.PFUApprox

open MeasureTheory NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ENNReal NNReal Pointwise Topology

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

open PartIII PF FibP FibM Loc PartII.Fibres HaarOne PFW

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-! ## `𝒪¹_{K,p}` is commutative -/

theorem actGU_ext' {p : ℕ} [Fact p.Prime] {g g' : GU K 𝔞 p}
    (h : ∀ x : AHatP K 𝔞 p, actGU K 𝔞 p x g = actGU K 𝔞 p x g') : g = g' := by
  apply Subtype.ext
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  have h1 := congrFun (h (Pi.single j 1)) i
  simpa [actGU, Matrix.mulVec_single_one] using h1

/-- The group `𝒪¹_{K,p}` (`Loc.GU`) is commutative. -/
theorem GU_comm {p : ℕ} [Fact p.Prime] (g h : GU K 𝔞 p) : g * h = h * g := by
  by_cases h0 : 𝔞 = 0
  · have := isEmpty_IdxA K 𝔞 h0
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i _ => isEmptyElim i
  obtain ⟨x₁, m, B⟩ := exists_base K 𝔞 p h0
  set u : AHatP K 𝔞 p → AHatP K 𝔞 p := fun x => actGU K 𝔞 p x g with hu
  set v : AHatP K 𝔞 p → AHatP K 𝔞 p := fun x => actGU K 𝔞 p x h with hv
  have hu' : u ∈ U1P K 𝔞 p := actGU_mem_U1P g
  have hv' : v ∈ U1P K 𝔞 p := actGU_mem_U1P h
  have hinj : ∀ {s : ℤ_[p]}, s ≠ 0 → ∀ {x y : AHatP K 𝔞 p}, s • x = s • y → x = y :=
    fun hs _ _ hxy => smul_right_injective_pi p hs hxy
  obtain ⟨b, hb⟩ := B.genA (v x₁)
  obtain ⟨c, hc⟩ := B.genA (u x₁)
  -- `u (v x₁) = v (u x₁)`
  have h1 : u (v x₁) = v (u x₁) := by
    apply hinj B.ne
    apply hinj B.ne
    have e1 : m • m • u (v x₁) = actAK K 𝔞 p (mulK K p b c) x₁ := by
      rw [← U1P_smul hu', ← hb, U1P_commute hu', ← actAK_smul_right, ← hc, ← actAK_mulK]
    have e2 : m • m • v (u x₁) = actAK K 𝔞 p (mulK K p c b) x₁ := by
      rw [← U1P_smul hv', ← hc, U1P_commute hv', ← actAK_smul_right, ← hb, ← actAK_mulK]
    rw [e1, e2, mulK_comm]
  refine actGU_ext' fun x => ?_
  rw [actGU_mul, actGU_mul]
  show u (v x) = v (u x)
  apply hinj B.ne
  obtain ⟨a, ha⟩ := B.genA x
  rw [← U1P_smul hu', ← U1P_smul hv', ← U1P_smul hv', ← U1P_smul hu', ← ha, U1P_commute hv',
    U1P_commute hu', U1P_commute hu', U1P_commute hv', h1]

/-! ## `Γ⁺` is commutative, `κ(U¹)` is closed -/

theorem gamP_comm {M : ℕ} {hM : 1 ≤ M} (γ γ' : GamP K 𝔞 M hM) : γ * γ' = γ' * γ :=
  Prod.ext (mul_comm γ.1 γ'.1) (funext fun p => GU_comm (γ.2 p) (γ'.2 p))

instance nnc_normal (M : ℕ) (hM : 1 ≤ M) : (Nnc K 𝔞 M hM).Normal :=
  ⟨fun n hn g => by rw [gamP_comm g n, mul_inv_cancel_right]; exact hn⟩

/-- `κ(U¹)` meets every compact subset of `Γ⁺` in a finite set. -/
theorem finite_nnc_inter (M : ℕ) (hM : 1 ≤ M) {T : Set (GamP K 𝔞 M hM)} (hT : IsCompact T) :
    ((Nnc K 𝔞 M hM : Set (GamP K 𝔞 M hM)) ∩ T).Finite := by
  refine ((finite_iota_mem K (hT.image continuous_fst)).image (kapU K 𝔞 M hM)).subset ?_
  rintro _ ⟨⟨u, rfl⟩, huT⟩
  exact ⟨u, ⟨_, huT, kapU_fst M hM u⟩, rfl⟩

/-- `κ(U¹)` is closed in `Γ⁺` (it is discrete). -/
instance isClosed_nnc (M : ℕ) (hM : 1 ≤ M) : IsClosed (Nnc K 𝔞 M hM : Set (GamP K 𝔞 M hM)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨C', hC', hm⟩ := exists_compact_mem_nhds x.1
  set T : Set (GamP K 𝔞 M hM) := C' ×ˢ (Set.univ : Set (GamF K 𝔞 M hM)) with hTdef
  have hT : IsCompact T := hC'.prod isCompact_univ
  have hmem : T ∈ 𝓝 x := prod_mem_nhds hm Filter.univ_mem
  have hfin := finite_nnc_inter M hM hT
  have hx' : x ∈ closure ((Nnc K 𝔞 M hM : Set (GamP K 𝔞 M hM)) ∩ T) := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨y, hyV, hyN⟩ := mem_closure_iff_nhds.1 hx (V ∩ T) (Filter.inter_mem hV hmem)
    exact ⟨y, hyV.1, hyN, hyV.2⟩
  rw [hfin.isClosed.closure_eq] at hx'
  exact hx'.1

/-! ## From the general theorem to `NcSeparates` -/

/-- **(L) The characters of a compact Hausdorff abelian group separate its points**: for
`a ≠ 1` there is a continuous homomorphism `χ : A → S¹` with `χ(a) ≠ 1` (a consequence of the
Peter-Weyl theorem, or of the Gelfand-Raikov theorem; part of Pontryagin duality; see e.g.
Hewitt-Ross, *Abstract harmonic analysis I*, §22, or Rudin, *Fourier analysis on groups*,
§1.5). The group is given as a `Group` with commutativity as a hypothesis. -/
def CompactAbelianSeparates : Prop :=
  ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [T2Space A], (∀ a b : A, a * b = b * a) → ∀ a : A, a ≠ 1 → ∃ χ : A →ₜ* Circle, χ a ≠ 1

variable (K 𝔞) in
/-- **`NcSeparates` from the general theorem**: `Γ_nc` is a compact Hausdorff abelian group
(`compactSpace_quot`, `isClosed_nnc`, `GU_comm`), and its characters are the characters of `Γ⁺`
that are trivial on `κ(U¹)`. -/
theorem ncSeparates (hL : CompactAbelianSeparates) : NcSeparates K 𝔞 := by
  intro M hM γ hγ
  by_contra hcon
  have hγN : γ ∉ Nnc K 𝔞 M hM := fun ⟨u, hu⟩ => hcon ⟨u, u.2, hu.symm⟩
  have hne : (QuotientGroup.mk γ : GamP K 𝔞 M hM ⧸ Nnc K 𝔞 M hM) ≠ 1 := fun h =>
    hγN ((QuotientGroup.eq_one_iff γ).1 h)
  have hcomm : ∀ a b : GamP K 𝔞 M hM ⧸ Nnc K 𝔞 M hM, a * b = b * a := fun a b => by
    induction a using QuotientGroup.induction_on with | _ a => ?_
    induction b using QuotientGroup.induction_on with | _ b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, gamP_comm]
  obtain ⟨χ, hχ⟩ := hL (GamP K 𝔞 M hM ⧸ Nnc K 𝔞 M hM) hcomm _ hne
  let ξ₀ : GamP K 𝔞 M hM →ₜ* Circle :=
    { toMonoidHom := χ.toMonoidHom.comp (QuotientGroup.mk' (Nnc K 𝔞 M hM))
      continuous_toFun := χ.continuous_toFun.comp QuotientGroup.continuous_mk }
  have hξ₀ : ∀ g, ξ₀ g = χ (QuotientGroup.mk g) := fun _ => rfl
  refine hχ ?_
  rw [← hξ₀]
  refine hγ ⟨ξ₀, fun u hu => ?_⟩
  rw [hξ₀]
  have : (QuotientGroup.mk (kap K 𝔞 M hM (((u : (𝓞 K.K)ˣ) : 𝓞 K.K) : K.K)) :
      GamP K 𝔞 M hM ⧸ Nnc K 𝔞 M hM) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨⟨u, hu⟩, rfl⟩
  rw [this, map_one]

end
end PFU
end PartIV
end ArithmeticRigidity
