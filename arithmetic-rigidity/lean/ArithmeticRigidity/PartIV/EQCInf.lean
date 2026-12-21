/-
# Part IV, Lemma `nc:lem:char`(i): the character at infinity

Paper: `hexagon/part4.tex`, Lemma `nc:lem:char` (proof of (i)). See `EQCMain.lean`.

* `evalC α`: the local character `α` as a homomorphism `F^× → Circle`;
* `Phi g = N(g)^{-1/g} g`: the projection `F_ℝ^× → F¹_ℝ`; `HU`: the subgroup `ℝ_{>0} U` of
  `F_ℝ^×`, as `Phi ⁻¹' (𝒪_F)`; it is closed (`isClosed_HU`: the lattice `𝒪_F` is discrete), and
  `α` defines a continuous character `chiU α` of it, trivial on `ℝ_{>0}`;
* `exists_alphaInf`: from (P) (`EQ.CharacterExtension`), a continuous character `α_∞` of `F_ℝ^×`,
  trivial on `ℝ_{>0}`, with `α_∞ = α` on `U`;
* `exists_idealChar`: a character of `F^×` that is trivial on `U` is `ν ↦ ξ((ν))` for a character
  `ξ` of `I_F` (`PFX.exists_extension`; no literature);
* `part_i`: Lemma `nc:lem:char`(i).

Hypothesis: (L) `EQ.CharacterExtension` (the paper's (P)), used once, for the closed subgroup
`ℝ_{>0} U` of the locally compact group `F_ℝ^×`. No issues.
-/
import ArithmeticRigidity.PartIV.EQCTriv
import ArithmeticRigidity.PartIV.EQTGroup
import ArithmeticRigidity.PartIV.EQXChar

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQC

open PartIII EQ EQS EQO

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-! ## `α` as a character of `F^×` -/

theorem eval_mul {V' : Finset (PrimeF K)} (α : LocalChar K V') (ν μ : K.Fˣ) :
    α.eval K (ν * μ) = α.eval K ν * α.eval K μ := by
  rw [eval_eq, eval_eq, eval_eq, ← Finset.prod_mul_distrib]
  simp [map_mul]

theorem eval_one {V' : Finset (PrimeF K)} (α : LocalChar K V') : α.eval K 1 = 1 := by
  rw [eval_eq]
  simp

/-- `α : F^× → Circle`. -/
def evalC {V' : Finset (PrimeF K)} (α : LocalChar K V') : K.Fˣ →* Circle where
  toFun ν := ⟨α.eval K ν, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    obtain ⟨n, hn, h⟩ := exists_order α
    exact Complex.norm_eq_one_of_pow_eq_one (h ν) hn.ne'⟩
  map_one' := Circle.ext (eval_one α)
  map_mul' ν μ := Circle.ext (eval_mul α ν μ)

theorem evalC_coe {V' : Finset (PrimeF K)} (α : LocalChar K V') (ν : K.Fˣ) :
    ((evalC α ν : Circle) : ℂ) = α.eval K ν := rfl

/-- `U → F^×`. -/
def uF : (𝓞 K.F)ˣ →* K.Fˣ := Units.map (algebraMap (𝓞 K.F) K.F : 𝓞 K.F →* K.F)

theorem uF_coe (u : (𝓞 K.F)ˣ) : ((uF u : K.Fˣ) : K.F) = ((u : 𝓞 K.F) : K.F) := rfl

/-! ## The projection to norm one -/

/-- `g ↦ N(g)^{-1/g} g`. -/
def Phi (g : (mixedSpace K.F)ˣ) : mixedSpace K.F :=
  (mixedEmbedding.norm (g : mixedSpace K.F)) ^ (-(1 : ℝ) / (Module.finrank ℚ K.F : ℝ)) •
    (g : mixedSpace K.F)

theorem norm_unit_pos (g : (mixedSpace K.F)ˣ) : 0 < mixedEmbedding.norm (g : mixedSpace K.F) :=
  lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm (EQT.unit_mem_Om g))

theorem Phi_mul (g h : (mixedSpace K.F)ˣ) : Phi (g * h) = Phi g * Phi h := by
  unfold Phi
  rw [Units.val_mul, map_mul, Real.mul_rpow (norm_unit_pos g).le (norm_unit_pos h).le,
    smul_mul_smul_comm]

theorem Phi_of_smul {g : (mixedSpace K.F)ˣ} {c : ℝ} (hc : 0 < c) {x : mixedSpace K.F}
    (hx : mixedEmbedding.norm x = 1) (hg : (g : mixedSpace K.F) = c • x) : Phi g = x := by
  unfold Phi
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hg, mixedEmbedding.norm_smul, hx, mul_one, abs_of_pos hc, ← Real.rpow_natCast,
    ← Real.rpow_mul hc.le, mul_div_assoc', mul_neg_one, neg_div, div_self hd, Real.rpow_neg_one,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem Phi_one : Phi (1 : (mixedSpace K.F)ˣ) = 1 := by
  exact Phi_of_smul (x := (1 : mixedSpace K.F)) one_pos (map_one _) (by simp)

theorem norm_Phi (g : (mixedSpace K.F)ˣ) : mixedEmbedding.norm (Phi g) = 1 := by
  unfold Phi
  have hy0 := norm_unit_pos g
  rw [mixedEmbedding.norm_smul, abs_of_pos (Real.rpow_pos_of_pos hy0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul hy0.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'),
    Real.rpow_neg_one, inv_mul_cancel₀ hy0.ne']

theorem continuous_Phi : Continuous (Phi : (mixedSpace K.F)ˣ → mixedSpace K.F) := by
  unfold Phi
  have h1 : Continuous fun g : (mixedSpace K.F)ˣ => mixedEmbedding.norm (g : mixedSpace K.F) :=
    (mixedEmbedding.continuous_norm K.F).comp Units.continuous_val
  have h2 : Continuous fun g : (mixedSpace K.F)ˣ => (mixedEmbedding.norm (g : mixedSpace K.F)) ^
      (-(1 : ℝ) / (Module.finrank ℚ K.F : ℝ)) :=
    h1.rpow_const fun g => Or.inl (norm_unit_pos g).ne'
  exact h2.smul Units.continuous_val

/-! ## The subgroup `ℝ_{>0} U` -/

/-- `ℝ_{>0} U ⊆ F_ℝ^×`. -/
def HU (K : CField) : Subgroup (mixedSpace K.F)ˣ where
  carrier := {g | ∃ u : (𝓞 K.F)ˣ, Phi g = mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)}
  one_mem' := ⟨1, by rw [Phi_one]; simp⟩
  mul_mem' := by
    rintro g h ⟨u, hu⟩ ⟨u', hu'⟩
    refine ⟨u * u', ?_⟩
    rw [Phi_mul, hu, hu', ← map_mul]
    simp
  inv_mem' := by
    rintro g ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    have h1 : Phi g⁻¹ * Phi g = 1 := by rw [← Phi_mul, inv_mul_cancel, Phi_one]
    have h2 : mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) *
        mixedEmbedding K.F (((u⁻¹ : (𝓞 K.F)ˣ) : 𝓞 K.F) : K.F) = 1 := by
      rw [← map_mul, ← map_mul]
      simp
    calc Phi g⁻¹ = Phi g⁻¹ * (mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) *
          mixedEmbedding K.F (((u⁻¹ : (𝓞 K.F)ˣ) : 𝓞 K.F) : K.F)) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, ← hu, h1, one_mul]

theorem mem_HU {g : (mixedSpace K.F)ˣ} :
    g ∈ HU K ↔ ∃ u : (𝓞 K.F)ˣ, Phi g = mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) := Iff.rfl

theorem HU_eq_preimage : (HU K : Set (mixedSpace K.F)ˣ) =
    Phi ⁻¹' (mixedEmbedding.integerLattice K.F : Set (mixedSpace K.F)) := by
  ext g
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(u : 𝓞 K.F), hu.symm⟩
  · rintro ⟨a, ha⟩
    have ha' : mixedEmbedding K.F ((a : 𝓞 K.F) : K.F) = Phi g := ha
    have hn : mixedEmbedding.norm (mixedEmbedding K.F ((a : 𝓞 K.F) : K.F)) = 1 := by
      rw [ha', norm_Phi]
    rw [mixedEmbedding.norm_eq_norm] at hn
    have hu : IsUnit a := by
      rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm]
      exact_mod_cast hn
    obtain ⟨u, rfl⟩ := hu
    exact ⟨u, ha'.symm⟩

theorem isClosed_HU : IsClosed (HU K : Set (mixedSpace K.F)ˣ) := by
  rw [HU_eq_preimage]
  refine IsClosed.preimage continuous_Phi ?_
  have : DiscreteTopology (mixedEmbedding.integerLattice K.F).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (mixedEmbedding.integerLattice K.F))
  exact AddSubgroup.isClosed_of_discreteTopology (U := (mixedEmbedding.integerLattice K.F).toAddSubgroup)

/-- `α` on the lattice points that are units. -/
def cfun {V' : Finset (PrimeF K)} (α : LocalChar K V') (x : mixedSpace K.F) : Circle :=
  evalC α (uF (Function.invFun (fun u : (𝓞 K.F)ˣ => mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)) x))

theorem cfun_emb {V' : Finset (PrimeF K)} (α : LocalChar K V') (u : (𝓞 K.F)ˣ) :
    cfun α (mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)) = evalC α (uF u) := by
  have hinj : Function.Injective fun u : (𝓞 K.F)ˣ => mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) :=
    fun u u' h => Units.ext (RingOfIntegers.coe_injective (mixedEmbedding_injective K.F h))
  unfold cfun
  rw [show mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) =
    (fun u : (𝓞 K.F)ˣ => mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)) u from rfl,
    Function.leftInverse_invFun hinj u]

/-- The character of `ℝ_{>0} U` defined by `α` on `U` and `1` on `ℝ_{>0}`. -/
def chiU {V' : Finset (PrimeF K)} (α : LocalChar K V') : HU K →* Circle where
  toFun h := cfun α (Phi (h : (mixedSpace K.F)ˣ))
  map_one' := by
    show cfun α (Phi (1 : (mixedSpace K.F)ˣ)) = 1
    have e : (1 : mixedSpace K.F) = mixedEmbedding K.F (((1 : (𝓞 K.F)ˣ) : 𝓞 K.F) : K.F) := by simp
    rw [Phi_one, e, cfun_emb, map_one, map_one]
  map_mul' := by
    rintro ⟨g, u, hu⟩ ⟨h, u', hu'⟩
    show cfun α (Phi (g * h)) = cfun α (Phi g) * cfun α (Phi h)
    have e : Phi (g * h) = mixedEmbedding K.F (((u * u' : (𝓞 K.F)ˣ) : 𝓞 K.F) : K.F) := by
      rw [Phi_mul, hu, hu', ← map_mul]
      simp
    rw [e, hu, hu', cfun_emb, cfun_emb, cfun_emb, map_mul, map_mul]

theorem continuous_chiU {V' : Finset (PrimeF K)} (α : LocalChar K V') : Continuous (chiU α) := by
  have hmem : ∀ h : HU K, Phi (h : (mixedSpace K.F)ˣ) ∈ mixedEmbedding.integerLattice K.F := by
    intro h
    have h1 : (h : (mixedSpace K.F)ˣ) ∈ (HU K : Set (mixedSpace K.F)ˣ) := h.2
    rw [HU_eq_preimage] at h1
    exact h1
  have h1 : Continuous fun h : HU K =>
      (⟨Phi (h : (mixedSpace K.F)ˣ), hmem h⟩ : mixedEmbedding.integerLattice K.F) :=
    Continuous.subtype_mk (continuous_Phi.comp continuous_subtypeVal) _
  have h2 : Continuous fun l : mixedEmbedding.integerLattice K.F => cfun α (l : mixedSpace K.F) :=
    continuous_of_discreteTopology
  have h3 : Continuous ((fun l : mixedEmbedding.integerLattice K.F => cfun α (l : mixedSpace K.F)) ∘
      fun h : HU K => (⟨Phi (h : (mixedSpace K.F)ˣ), hmem h⟩ : mixedEmbedding.integerLattice K.F)) :=
    h2.comp h1
  have e : (chiU α : HU K → Circle) = fun h : HU K => cfun α (Phi (h : (mixedSpace K.F)ˣ)) :=
    funext fun h => rfl
  rw [e]
  exact h3

theorem smul_emb_mem {g : (mixedSpace K.F)ˣ} {c : ℝ} (hc : 0 < c) (u : (𝓞 K.F)ˣ)
    (hg : (g : mixedSpace K.F) = c • mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)) :
    Phi g = mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) :=
  Phi_of_smul hc (mixedEmbedding.norm_unit u) hg

/-! ## `α_∞` -/

/-- **Lemma `nc:lem:char`(i), first step**: `α` restricted to `U` extends to a continuous
character of `F_ℝ^×` that is trivial on `ℝ_{>0}`. From (P). -/
theorem exists_alphaInf (hP : CharacterExtension) {V' : Finset (PrimeF K)} (α : LocalChar K V') :
    ∃ αinf : mixedSpace K.F → ℂ, IsInfChar0 K αinf ∧
      ∀ u : (𝓞 K.F)ˣ, αinf (mixedEmbedding K.F ((u : 𝓞 K.F) : K.F)) = α.eval K (uF u) := by
  obtain ⟨χ, hχc, hχ⟩ := hP (mixedSpace K.F)ˣ (HU K) isClosed_HU (chiU α) (continuous_chiU α)
  have hcoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtypeVal
  have key : ∀ (g : (mixedSpace K.F)ˣ) (c : ℝ), 0 < c → ∀ u : (𝓞 K.F)ˣ,
      (g : mixedSpace K.F) = c • mixedEmbedding K.F ((u : 𝓞 K.F) : K.F) →
      χ g = evalC α (uF u) := by
    intro g c hc u hg
    have hΦ := smul_emb_mem hc u hg
    have h1 := hχ ⟨g, u, hΦ⟩
    simp only at h1
    rw [h1]
    show cfun α (Phi g) = _
    rw [hΦ, cfun_emb]
  refine ⟨fun x => ((χ (EQT.toU K x) : Circle) : ℂ), ⟨⟨?_, fun x y hx hy => ?_, fun x _ => ?_⟩,
    fun c x hc hx => ?_⟩, fun u => ?_⟩
  · exact (hcoe.comp hχc).comp_continuousOn EQT.continuousOn_toU
  · show ((χ (EQT.toU K (x * y)) : Circle) : ℂ) = _
    rw [EQT.toU_mul hx hy, map_mul, Circle.coe_mul]
  · exact Circle.norm_coe _
  · show ((χ (EQT.toU K (c • x)) : Circle) : ℂ) = ((χ (EQT.toU K x) : Circle) : ℂ)
    have hc1 : c • (1 : mixedSpace K.F) ∈ EQT.Om K := EQT.smul_one_mem_Om hc
    have e : c • x = (c • (1 : mixedSpace K.F)) * x := by rw [smul_mul_assoc, one_mul]
    rw [e, EQT.toU_mul hc1 hx, map_mul, key (EQT.toU K (c • (1 : mixedSpace K.F))) c hc 1
      (by rw [EQT.coe_toU hc1]; simp), map_one, map_one, one_mul]
  · show ((χ (EQT.toU K _) : Circle) : ℂ) = _
    rw [key (EQT.toU K (mixedEmbedding K.F ((u : 𝓞 K.F) : K.F))) 1 one_pos u
      (by rw [EQT.coe_toU (EQT.unitEmb_mem_Om u), one_smul]), evalC_coe]

/-! ## Characters of `F^×` trivial on `U` -/

/-- A character of `F^×` that is trivial on `U` is `ν ↦ ξ((ν))` for a character `ξ` of `I_F`
(extension from the principal ideals, `PFX.exists_extension`). -/
theorem exists_idealChar (β : K.Fˣ →* Circle) (hβ : ∀ u : (𝓞 K.F)ˣ, β (uF u) = 1) :
    ∃ ξ : Ideal (𝓞 K.F) → ℂ, IsIdealChar K.F ξ ∧ ∀ (ν : K.Fˣ) (a : 𝓞 K.F),
      ((a : 𝓞 K.F) : K.F) = (ν : K.F) → ξ (Ideal.span {a}) = ((β ν : Circle) : ℂ) := by
  let P := toPrincipalIdeal (𝓞 K.F) K.F
  have wd : ∀ ν ν' : K.Fˣ, P ν = P ν' → β ν = β ν' := by
    intro ν ν' h
    have h1 : FractionalIdeal.spanSingleton (𝓞 K.F)⁰ (ν : K.F) =
        FractionalIdeal.spanSingleton (𝓞 K.F)⁰ (ν' : K.F) := by
      have := congrArg (fun I : (FractionalIdeal (𝓞 K.F)⁰ K.F)ˣ =>
        (I : FractionalIdeal (𝓞 K.F)⁰ K.F)) h
      simp [P] at this
      exact this
    obtain ⟨u, hu⟩ := (spanSingleton_eq_iff_unit ν.ne_zero).1 h1
    have e : ν' = uF u * ν := Units.ext (by rw [hu]; rfl)
    rw [e, map_mul, hβ, one_mul]
  have hch : ∀ h : P.range, ∃ ν : K.Fˣ, P ν = h := fun h => h.2
  choose rep hrep using hch
  let f : P.range →* Circle :=
    { toFun := fun h => β (rep h)
      map_one' := by
        rw [← map_one β]
        exact wd _ _ (by rw [hrep, map_one]; rfl)
      map_mul' := fun a b => by
        rw [← map_mul]
        exact wd _ _ (by rw [hrep, map_mul, hrep, hrep]; rfl) }
  obtain ⟨F, hF⟩ := PFX.exists_extension P.range f
  refine ⟨fun 𝔪 => if h : 𝔪 = ⊥ then 0 else
    ((F (Units.mk0 (𝔪 : FractionalIdeal (𝓞 K.F)⁰ K.F)
      (FractionalIdeal.coeIdeal_ne_zero.2 h)) : Circle) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · intro 𝔪 𝔫 h𝔪 h𝔫
    have hmn : 𝔪 * 𝔫 ≠ ⊥ := mul_ne_zero h𝔪 h𝔫
    simp only [hmn, h𝔪, h𝔫, ↓reduceDIte]
    rw [← Circle.coe_mul, ← map_mul]
    congr 2
    exact Units.ext (FractionalIdeal.coeIdeal_mul _ _)
  · intro 𝔪 h𝔪
    simp only [h𝔪, ↓reduceDIte]
    exact Circle.norm_coe _
  · intro ν a haν
    have ha : a ≠ 0 := by
      rintro rfl
      exact ν.ne_zero (by rw [← haν]; simp)
    have hs : Ideal.span {a} ≠ ⊥ := by simpa using ha
    simp only [hs, ↓reduceDIte]
    have hm : Units.mk0 ((Ideal.span {a} : Ideal (𝓞 K.F)) : FractionalIdeal (𝓞 K.F)⁰ K.F)
        (FractionalIdeal.coeIdeal_ne_zero.2 hs) = P ν :=
      Units.ext (by simp [P, FractionalIdeal.coeIdeal_span_singleton, haν])
    have h1 := hF ⟨P ν, ⟨_, rfl⟩⟩
    rw [hm]
    simp only at h1
    rw [h1]
    show ((β (rep _) : Circle) : ℂ) = _
    rw [wd _ _ (hrep ⟨P ν, ⟨_, rfl⟩⟩)]

/-- **Lemma `nc:lem:char`(i).** From (P). -/
theorem part_i (hP : CharacterExtension) {V' : Finset (PrimeF K)} (α : LocalChar K V') :
    ∃ (αinf : mixedSpace K.F → ℂ) (ξ : Ideal (𝓞 K.F) → ℂ), IsInfChar0 K αinf ∧ IsIdealChar K.F ξ ∧
      ∀ ν : K.Fˣ, ∀ a : 𝓞 K.F, ((a : 𝓞 K.F) : K.F) = (ν : K.F) →
        α.eval K ν = αinf (mixedEmbedding K.F (ν : K.F)) * ξ (Ideal.span {a}) := by
  obtain ⟨αinf, hinf, hU⟩ := exists_alphaInf hP α
  obtain ⟨ξ, hξ, hξ'⟩ := exists_idealChar (evalC α / EQX.omegaHom hinf.1) (fun u => by
    rw [MonoidHom.div_apply, div_eq_one]
    apply Circle.ext
    rw [evalC_coe, EQX.omegaHom_coe, uF_coe, hU])
  refine ⟨αinf, ξ, hinf, hξ, fun ν a ha => ?_⟩
  rw [hξ' ν a ha, MonoidHom.div_apply, ← EQX.omegaHom_coe hinf.1 ν, ← Circle.coe_mul,
    mul_div_cancel, evalC_coe]

end
end EQC
end PartIV
end ArithmeticRigidity
