/-
# Part IV, local theory at the finite places: fibres of the norm and the group `𝒪¹_{K,p}`

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(e) ("for `δ ∈ N(𝔞_v) ∖ {0}` the fibre
`N⁻¹(δ) ∩ 𝔞_v` is a single orbit of `𝒪¹_{K,v}` if `v` is inert or ramified; if `v` is split it is
the union of `e + 1` orbits"), in the form needed for Definition `cm:def:fibre`: the fibre over a
regular `δ` is a finite union of orbits, each of them open in the fibre.

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

For `𝔞 ≠ 0` (`Base`: a point `x₁ ∈ 𝔞_p` with `𝒪_{K,p} x₁ ⊇ m 𝔞_p`, `𝒪_{F,p} N(x₁) ⊇ m 𝔫_{0,p}` and
`N(x₁)` with trivial annihilator in `𝒪_{F,p}`; `exists_base`):

* `Base.eq_zero_of_actN_eq_zero`: a regular `δ` has trivial annihilator in `𝒪_{F,p}`.
* `Base.exists_actAK_eq`: if `N(x)` is regular with `𝒪_{F,p} N(x) ⊇ e 𝔫_{0,p}`, then
  `𝒪_{K,p} x ⊇ m² e 𝔞_p` (`x` is invertible in `K_p`).
* `Base.exists_norm_one`: if `N(x) = N(y)` is regular and `y ≡ x` modulo `m² e 𝔞_p`, then
  `y = a x` with `a ∈ 𝒪_{K,p}`, `a τ(a) = 1`.
* `actAK_mem_U1P`: multiplication by `a ∈ 𝒪_{K,p}` with `a τ(a) = 1` belongs to `U1P`
  (the model of `𝒪¹_{K,p}` in `SettingAdelic.lean`).
* `U1P_commute`, `U1P_smul`: the elements of `U1P` are `𝒪_{K,p}`-linear.
* `Base.U1P_injective`, `Base.U1P_quasi_surjective`: `u ∈ U1P` is injective and
  `u(𝔞_p) ⊇ m³ 𝔞_p`, with `m` independent of `u`.
-/
import ArithmeticRigidity.PartIV.LocRingK

open NumberField MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
set_option linter.unusedSectionVars false
open PartIII FibAd PartII.Fibres
attribute [local instance] numberField_K numberField_F

/-! ## Global preparations -/

/-- For a fractional ideal `I` of a number field `L` and `ν₁ ≠ 0` there is an integer `m ≠ 0`
with `m I ⊆ 𝒪_L ν₁`. -/
theorem exists_int_smul_subset' {L : Type*} [Field L] [NumberField L]
    (I : FractionalIdeal (nonZeroDivisors (𝓞 L)) L) {ν₁ : L} (hν₁ : ν₁ ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ ν ∈ I, ∃ a : 𝓞 L, (a : L) * ν₁ = (m : L) * ν := by
  obtain ⟨d, hd, hdI⟩ := I.isFractional
  have hd0 : (algebraMap (𝓞 L) L d) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hd
    exact fun h => this ((IsFractionRing.injective (𝓞 L) L) (by rw [h, map_zero]))
  have halg : IsAlgebraic ℤ ((algebraMap (𝓞 L) L d * ν₁)⁻¹) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨m, hm, ht⟩ := halg.exists_integral_multiple
  refine ⟨m, hm, fun ν hν => ?_⟩
  obtain ⟨b, hb⟩ := hdI ν hν
  refine ⟨⟨m • (algebraMap (𝓞 L) L d * ν₁)⁻¹, ht⟩ * b, ?_⟩
  have e1 : ((⟨m • (algebraMap (𝓞 L) L d * ν₁)⁻¹, ht⟩ * b : 𝓞 L) : L)
      = (m • (algebraMap (𝓞 L) L d * ν₁)⁻¹) * algebraMap (𝓞 L) L b := rfl
  rw [e1, hb, zsmul_eq_mul, Algebra.smul_def]
  field_simp

section Dense

variable {A : Type*} [AddCommMonoid A] [Module ℤ A] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (p : ℕ) [Fact p.Prime]

/-- If the image of a continuous map `f` on `ℤ_p^κ` contains `s · a` for all global `a`, it
contains `s · ℤ_p^ι`. -/
theorem forall_smul_mem_range (b : Module.Basis ι ℤ A) {f : (κ → ℤ_[p]) → (ι → ℤ_[p])}
    (hf : Continuous f) (s : ℤ_[p]) (h : ∀ a : A, ∃ c, f c = s • dg p b a) (z : ι → ℤ_[p]) :
    ∃ c, f c = s • z := by
  have hclosed : IsClosed {w : ι → ℤ_[p] | s • w ∈ Set.range f} :=
    (isCompact_range hf).isClosed.preimage (continuous_const_smul _)
  have hsub : Set.range (dg p b) ⊆ {w : ι → ℤ_[p] | s • w ∈ Set.range f} := by
    rintro _ ⟨a, rfl⟩
    exact h a
  exact closure_minimal hsub hclosed (denseRange_dg p b z)

end Dense

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
variable (p : ℕ) [hp : Fact p.Prime]

theorem actN_sub_left (c c' : RF K p) (δ : NHatP K 𝔞 p) :
    actN K 𝔞 p (c - c') δ = actN K 𝔞 p c δ - actN K 𝔞 p c' δ := bilExt_sub_left p _ _ _ _ _ _ _

theorem actN_zero_right (c : RF K p) : actN K 𝔞 p c 0 = 0 := bilExt_zero_right p _ _ _ _ _

theorem actN_comm (c c' : RF K p) (δ : NHatP K 𝔞 p) :
    actN K 𝔞 p c (actN K 𝔞 p c' δ) = actN K 𝔞 p c' (actN K 𝔞 p c δ) := by
  rw [← actN_mulF, ← actN_mulF, mulF_comm]

theorem actAK_comm (a a' : RK K p) (x : AHatP K 𝔞 p) :
    actAK K 𝔞 p a (actAK K 𝔞 p a' x) = actAK K 𝔞 p a' (actAK K 𝔞 p a x) := by
  rw [← actAK_mulK, ← actAK_mulK, mulK_comm]

/-! ## The base point -/

/-- A base point: `x₁ ∈ 𝔞_p` with `𝒪_{K,p} x₁ ⊇ m 𝔞_p`, `𝒪_{F,p} N(x₁) ⊇ m 𝔫_{0,p}`, and such that
`N(x₁)` has trivial annihilator in `𝒪_{F,p}`. -/
structure Base (x₁ : AHatP K 𝔞 p) (m : ℤ_[p]) : Prop where
  ne : m ≠ 0
  genA : ∀ z : AHatP K 𝔞 p, ∃ a : RK K p, actAK K 𝔞 p a x₁ = m • z
  genN : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c (normHatP K 𝔞 p x₁) = m • y
  ann : ∀ c : RF K p, actN K 𝔞 p c (normHatP K 𝔞 p x₁) = 0 → c = 0

/-- A base point exists if `𝔞 ≠ 0`. -/
theorem exists_base (h0 : 𝔞 ≠ 0) : ∃ (x₁ : AHatP K 𝔞 p) (m : ℤ_[p]), Base K 𝔞 p x₁ m := by
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ 𝔞, y ≠ 0 := by
    obtain ⟨x, hx, hxI⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger h0
    exact ⟨_, hxI, fun h => hx ((IsFractionRing.injective (𝓞 K.K) K.K) (by rw [h, map_zero]))⟩
  have hν₁ : relNorm K y ≠ 0 := fun h => hy0 ((relNorm_eq_zero K).1 h)
  obtain ⟨m₁, hm₁, hmul₁⟩ := exists_int_smul_subset' 𝔞 hy0
  obtain ⟨m₂, hm₂, hmul₂⟩ := exists_int_smul_subset' (n0 K 𝔞) hν₁
  let y' : (𝔞 : Submodule (𝓞 K.K) K.K) := ⟨y, hy⟩
  let ν₁ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) := ⟨relNorm K y, relNorm_mem_n0 K 𝔞 hy⟩
  have hN : normHatP K 𝔞 p (dg p (basisA K 𝔞) y') = dg p (basisN K 𝔞) ν₁ :=
    (normHatP_spec K 𝔞 p).2 y' ν₁ rfl
  have hm' : (((m₁ * m₂ : ℤ) : ℤ) : ℤ_[p]) ≠ 0 := by
    exact_mod_cast mul_ne_zero hm₁ hm₂
  refine ⟨dg p (basisA K 𝔞) y', ((m₁ * m₂ : ℤ) : ℤ_[p]), hm', ?_, ?_, ?_⟩
  · refine forall_smul_mem_range p (basisA K 𝔞)
      (f := fun a : RK K p => actAK K 𝔞 p a (dg p (basisA K 𝔞) y'))
      (cont_actAK K 𝔞 p continuous_id continuous_const) _ fun z => ?_
    obtain ⟨a, ha⟩ := hmul₁ z z.2
    refine ⟨dg p (basisK K) (m₂ • a), ?_⟩
    show actAK K 𝔞 p (dg p (basisK K) (m₂ • a)) (dg p (basisA K 𝔞) y') = _
    rw [actAK_diag, ← dg_zsmul]
    congr 1
    apply Subtype.ext
    have e2 : (((m₁ * m₂) • z : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K) = ((m₁ * m₂ : ℤ) : K.K) * z := by
      rw [← zsmul_eq_mul]; exact AddSubgroupClass.coe_zsmul z (m₁ * m₂)
    have e3 : (((m₂ • a : 𝓞 K.K)) : K.K) = (m₂ : K.K) * (a : K.K) := by
      show algebraMap (𝓞 K.K) K.K (m₂ • a) = _
      rw [zsmul_eq_mul, map_mul, map_intCast]
    rw [Submodule.coe_smul, Algebra.smul_def, e2]
    show algebraMap (𝓞 K.K) K.K (m₂ • a) * y = _
    have e4 : algebraMap (𝓞 K.K) K.K (m₂ • a) = (m₂ : K.K) * (a : K.K) := e3
    rw [e4, mul_assoc, ha]
    push_cast
    ring
  · rw [hN]
    refine forall_smul_mem_range p (basisN K 𝔞)
      (f := fun c : RF K p => actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁))
      (cont_actN K 𝔞 p continuous_id continuous_const) _ fun ν => ?_
    obtain ⟨a, ha⟩ := hmul₂ ν ν.2
    refine ⟨dg p (basisF K) (m₁ • a), ?_⟩
    show actN K 𝔞 p (dg p (basisF K) (m₁ • a)) (dg p (basisN K 𝔞) ν₁) = _
    rw [actN_diag, ← dg_zsmul]
    congr 1
    apply Subtype.ext
    have e2 : (((m₁ * m₂) • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F)
        = ((m₁ * m₂ : ℤ) : K.F) * ν := by
      rw [← zsmul_eq_mul]; exact AddSubgroupClass.coe_zsmul ν (m₁ * m₂)
    have e4 : algebraMap (𝓞 K.F) K.F (m₁ • a) = (m₁ : K.F) * (a : K.F) := by
      rw [zsmul_eq_mul, map_mul, map_intCast]
    rw [Submodule.coe_smul, Algebra.smul_def, e2]
    show algebraMap (𝓞 K.F) K.F (m₁ • a) * relNorm K y = _
    rw [e4, mul_assoc, ha]
    push_cast
    ring
  · -- trivial annihilator: division by `ν₁`, up to the factor `m₂`
    rw [hN]
    choose! D hD using hmul₂
    have hDadd : ∀ ν ν' : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F),
        D ((ν + ν' : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F) = D ν + D ν' := by
      intro ν ν'
      apply RingOfIntegers.ext
      apply mul_right_cancel₀ hν₁
      rw [hD _ (ν + ν').2]
      show _ = algebraMap (𝓞 K.F) K.F (D ν + D ν') * relNorm K y
      rw [map_add, add_mul]
      have h1 := hD _ ν.2
      have h2 := hD _ ν'.2
      rw [show algebraMap (𝓞 K.F) K.F (D ν) * relNorm K y = (m₂ : K.F) * ν from h1,
        show algebraMap (𝓞 K.F) K.F (D ν') * relNorm K y = (m₂ : K.F) * ν' from h2]
      rw [Submodule.coe_add]
      ring
    have hDsmul : ∀ (n : ℤ) (ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)),
        D ((n • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F) = n • D ν := by
      intro n ν
      apply RingOfIntegers.ext
      apply mul_right_cancel₀ hν₁
      rw [hD _ (n • ν).2]
      show _ = algebraMap (𝓞 K.F) K.F (n • D ν) * relNorm K y
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
      have h1 := hD _ ν.2
      rw [show algebraMap (𝓞 K.F) K.F (D ν) * relNorm K y = (m₂ : K.F) * ν from h1]
      have e2 : ((n • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F) = (n : K.F) * ν := by
        rw [← zsmul_eq_mul]; exact AddSubgroupClass.coe_zsmul ν n
      rw [e2]
      ring
    let DL : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) →ₗ[ℤ] 𝓞 K.F :=
      { toFun := fun ν => D (ν : K.F)
        map_add' := hDadd
        map_smul' := fun n ν => by simpa using hDsmul n ν }
    have key : ∀ c : RF K p, linExt p (basisN K 𝔞) (basisF K) DL
        (actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁)) = ((m₂ : ℤ) : ℤ_[p]) • c := by
      have := ext_dense₁ p (basisF K)
        (f := fun c : RF K p => linExt p (basisN K 𝔞) (basisF K) DL
          (actN K 𝔞 p c (dg p (basisN K 𝔞) ν₁)))
        (g := fun c : RF K p => ((m₂ : ℤ) : ℤ_[p]) • c)
        ((continuous_linExt p _ _ _).comp (cont_actN K 𝔞 p continuous_id continuous_const))
        (continuous_const_smul _) fun a => by
          show linExt p (basisN K 𝔞) (basisF K) DL
            (actN K 𝔞 p (dg p (basisF K) a) (dg p (basisN K 𝔞) ν₁)) = _
          rw [actN_diag, linExt_dg, ← dg_zsmul]
          congr 1
          show D ((a • ν₁ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F) = m₂ • a
          apply RingOfIntegers.ext
          apply mul_right_cancel₀ hν₁
          rw [hD _ (a • ν₁).2]
          show _ = algebraMap (𝓞 K.F) K.F (m₂ • a) * relNorm K y
          rw [zsmul_eq_mul, map_mul, map_intCast, Submodule.coe_smul, Algebra.smul_def]
          ring
      exact fun c => congrFun this c
    intro c hc
    have h1 := key c
    rw [hc] at h1
    have h2 : linExt p (basisN K 𝔞) (basisF K) DL 0 = 0 := by
      funext i; simp [linExt]
    rw [h2] at h1
    have hm2 : ((m₂ : ℤ) : ℤ_[p]) ≠ 0 := by exact_mod_cast hm₂
    exact smul_right_injective_pi p hm2 (by rw [← h1, smul_zero])

/-! ## Consequences of regularity -/

variable {K 𝔞 p}

namespace Base

variable {x₁ : AHatP K 𝔞 p} {m : ℤ_[p]} (B : Base K 𝔞 p x₁ m)
include B

/-- A `δ` with `𝒪_{F,p} δ ⊇ e 𝔫_{0,p}`, `e ≠ 0`, has trivial annihilator in `𝒪_{F,p}`. -/
theorem eq_zero_of_actN_eq_zero {δ : NHatP K 𝔞 p} {e : ℤ_[p]} (he0 : e ≠ 0)
    (he : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c δ = e • y) {c : RF K p}
    (hc : actN K 𝔞 p c δ = 0) : c = 0 := by
  obtain ⟨c', hc'⟩ := he (normHatP K 𝔞 p x₁)
  apply B.ann
  apply smul_right_injective_pi p he0
  rw [← actN_smul_right, ← hc', actN_comm, hc, actN_zero_right, smul_zero]

/-- If `𝒪_{F,p} N(x) ⊇ e 𝔫_{0,p}`, then `𝒪_{K,p} x ⊇ m² e 𝔞_p`. -/
theorem exists_actAK_eq {x : AHatP K 𝔞 p} {e : ℤ_[p]}
    (he : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c (normHatP K 𝔞 p x) = e • y)
    (z : AHatP K 𝔞 p) : ∃ a : RK K p, actAK K 𝔞 p a x = (m ^ 2 * e) • z := by
  obtain ⟨a, ha⟩ := B.genA x
  obtain ⟨c, hc⟩ := he (normHatP K 𝔞 p x₁)
  have h1 : actN K 𝔞 p (trK K p a a) (normHatP K 𝔞 p x₁)
      = (2 * m ^ 2) • normHatP K 𝔞 p x := by
    rw [← two_smul_normHatP_actAK, ha, normHatP_smul, smul_smul]
  have h2 : mulF K p c (trK K p a a) = (2 * m ^ 2 * e) • oneF K p := by
    apply sub_eq_zero.1
    apply B.ann
    rw [actN_sub_left, actN_mulF, h1, actN_smul_right, hc, actN_smul_left, actN_oneF, smul_smul,
      sub_self]
  have h3 : (2 : ℤ_[p]) • mulK K p (mulK K p (inclK K p c) (conjK K p a)) a
      = (2 : ℤ_[p]) • ((m ^ 2 * e) • oneK K p) := by
    have h := congrArg (inclK K p) h2
    rw [inclK_mulF, inclK_trK, inclK_smul, inclK_oneF, mulK_comm K p a (conjK K p a),
      ← two_smul ℤ_[p] (mulK K p (conjK K p a) a), mulK_smul_right, ← mulK_assoc] at h
    rw [h, smul_smul]
    congr 1
    ring
  have h4 := smul_right_injective_pi p (by norm_num : (2 : ℤ_[p]) ≠ 0) h3
  have h5 : actAK K 𝔞 p (mulK K p (inclK K p c) (conjK K p a)) x = (m * e) • x₁ := by
    apply smul_right_injective_pi p B.ne
    rw [← actAK_smul_right, ← ha, ← actAK_mulK, h4, actAK_smul_left, actAK_oneK, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := B.genA z
  refine ⟨mulK K p b (mulK K p (inclK K p c) (conjK K p a)), ?_⟩
  rw [actAK_mulK, h5, actAK_smul_right, hb, smul_smul]
  congr 1
  ring

/-- If `N(x) = N(y)`, `𝒪_{F,p} N(x) ⊇ e 𝔫_{0,p}` with `e ≠ 0`, and `y ≡ x` modulo `m² e 𝔞_p`,
then `y = a x` with `a τ(a) = 1`. -/
theorem exists_norm_one {x y : AHatP K 𝔞 p} {e : ℤ_[p]} (he0 : e ≠ 0)
    (he : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p, actN K 𝔞 p c (normHatP K 𝔞 p x) = e • y)
    (hN : normHatP K 𝔞 p y = normHatP K 𝔞 p x) (w : AHatP K 𝔞 p)
    (hw : y = x + (m ^ 2 * e) • w) :
    ∃ a : RK K p, mulK K p a (conjK K p a) = oneK K p ∧ actAK K 𝔞 p a x = y := by
  obtain ⟨b, hb⟩ := B.exists_actAK_eq he w
  have hy : actAK K 𝔞 p (oneK K p + b) x = y := by
    rw [actAK_add_left, actAK_oneK, hb, hw]
  refine ⟨oneK K p + b, ?_, hy⟩
  have h1 := two_smul_normHatP_actAK K 𝔞 p (oneK K p + b) x
  rw [hy, hN] at h1
  have h2 : trK K p (oneK K p + b) (oneK K p + b) = (2 : ℤ_[p]) • oneF K p := by
    apply sub_eq_zero.1
    apply B.eq_zero_of_actN_eq_zero he0 he
    rw [actN_sub_left, ← h1, actN_smul_left, actN_oneF, sub_self]
  have h3 := congrArg (inclK K p) h2
  rw [inclK_trK, inclK_smul, inclK_oneF, mulK_comm K p (conjK K p (oneK K p + b)),
    ← two_smul ℤ_[p]] at h3
  exact smul_right_injective_pi p (by norm_num : (2 : ℤ_[p]) ≠ 0) h3

end Base

/-! ## The set `U1P` -/

variable (K 𝔞 p)

theorem id_mem_U1P : (fun x : AHatP K 𝔞 p => x) ∈ U1P K 𝔞 p :=
  ⟨continuous_id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

variable {K 𝔞 p}

theorem comp_mem_U1P {u v : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p)
    (hv : v ∈ U1P K 𝔞 p) : (fun x => u (v x)) ∈ U1P K 𝔞 p := by
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
  refine ⟨hu1.comp hv1, fun x y => by simp only [hv2, hu2], fun a x => by simp only [hv3, hu3],
    fun x => by simp only [hu4, hv4]⟩

/-- Multiplication by `a ∈ 𝒪_{K,p}` with `a τ(a) = 1` belongs to `U1P`. -/
theorem actAK_mem_U1P {a : RK K p} (h : mulK K p a (conjK K p a) = oneK K p) :
    (fun x => actAK K 𝔞 p a x) ∈ U1P K 𝔞 p := by
  refine ⟨cont_actAK K 𝔞 p continuous_const continuous_id, fun x y => actAK_add_right K 𝔞 p a x y,
    fun a' x => ?_, fun x => normHatP_actAK_of_norm_one K 𝔞 p h x⟩
  show actAK K 𝔞 p a (mulHatP K 𝔞 p a' x) = mulHatP K 𝔞 p a' (actAK K 𝔞 p a x)
  rw [mulHatP_eq_actAK, mulHatP_eq_actAK, actAK_comm]

/-- The elements of `U1P` commute with `𝒪_{K,p}`. -/
theorem U1P_commute {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) (a : RK K p)
    (x : AHatP K 𝔞 p) : u (actAK K 𝔞 p a x) = actAK K 𝔞 p a (u x) := by
  obtain ⟨hu1, -, hu3, -⟩ := hu
  have := ext_dense₁ p (basisK K) (f := fun a : RK K p => u (actAK K 𝔞 p a x))
    (g := fun a : RK K p => actAK K 𝔞 p a (u x))
    (hu1.comp (cont_actAK K 𝔞 p continuous_id continuous_const))
    (cont_actAK K 𝔞 p continuous_id continuous_const) fun a' => by
      show u (actAK K 𝔞 p (dg p (basisK K) a') x) = actAK K 𝔞 p (dg p (basisK K) a') (u x)
      rw [← mulHatP_eq_actAK, ← mulHatP_eq_actAK, hu3]
  exact congrFun this a

/-- The elements of `U1P` are `ℤ_p`-linear. -/
theorem U1P_smul {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) (s : ℤ_[p])
    (x : AHatP K 𝔞 p) : u (s • x) = s • u x := by
  have h := U1P_commute hu (s • oneK K p) x
  rwa [actAK_smul_left, actAK_oneK, actAK_smul_left, actAK_oneK] at h

theorem U1P_zero {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) : u 0 = 0 := by
  have := U1P_smul hu 0 0
  rwa [zero_smul, zero_smul] at this

theorem U1P_sub {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) (x y : AHatP K 𝔞 p) :
    u (x - y) = u x - u y := by
  have h := hu.2.1 (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

namespace Base

variable {x₁ : AHatP K 𝔞 p} {m : ℤ_[p]} (B : Base K 𝔞 p x₁ m)
include B

/-- `u(𝔞_p) ⊇ m³ 𝔞_p` for every `u ∈ U1P`. -/
theorem U1P_quasi_surjective {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p)
    (z : AHatP K 𝔞 p) : ∃ w, u w = (m ^ 2 * m) • z := by
  have he : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p,
      actN K 𝔞 p c (normHatP K 𝔞 p (u x₁)) = m • y := by
    rw [hu.2.2.2]; exact B.genN
  obtain ⟨a, ha⟩ := B.exists_actAK_eq he z
  exact ⟨actAK K 𝔞 p a x₁, by rw [U1P_commute hu, ha]⟩

/-- Every `u ∈ U1P` is injective. -/
theorem U1P_injective {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) :
    Function.Injective u := by
  have hker : ∀ w, u w = 0 → w = 0 := by
    intro w hw
    have he : ∀ y : NHatP K 𝔞 p, ∃ c : RF K p,
        actN K 𝔞 p c (normHatP K 𝔞 p (u x₁)) = m • y := by
      rw [hu.2.2.2]; exact B.genN
    obtain ⟨a, ha⟩ := B.genA w
    obtain ⟨b, hb⟩ := B.exists_actAK_eq he x₁
    have h1 : actAK K 𝔞 p a (u x₁) = 0 := by
      rw [← U1P_commute hu, ha, U1P_smul hu, hw, smul_zero]
    have h2 : (m ^ 2 * m) • actAK K 𝔞 p a x₁ = 0 := by
      rw [← actAK_smul_right, ← hb, actAK_comm, h1, actAK_zero_right]
    have hm3 : (m ^ 2 * m) ≠ 0 := mul_ne_zero (pow_ne_zero _ B.ne) B.ne
    have h3 : actAK K 𝔞 p a x₁ = 0 :=
      smul_right_injective_pi p hm3 (by rw [h2, smul_zero])
    rw [ha] at h3
    exact smul_right_injective_pi p B.ne (by rw [h3, smul_zero])
  intro x y hxy
  have := hker (x - y) (by rw [U1P_sub hu, hxy, sub_self])
  exact sub_eq_zero.1 this

end Base

end
end Loc
end PartIV
end ArithmeticRigidity
