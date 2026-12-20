/-
# Part IV: the adelic objects of `SettingAdelic.lean` exist

`SettingAdelic.lean` characterises three families of maps as "the continuous extension, `0` if
there is none" and leaves existence and uniqueness open.  Here they are settled:

* `relNorm_mem_n0`     : `N(y) ∈ 𝔫₀` for `y ∈ 𝔞` (`𝒩_𝔞 ⊆ 𝔫₀`; `SettingAdelic.lean`, ISSUES 3).
* `normHatP_spec`      : `normHatP` is continuous and extends the relative norm `𝔞 → 𝔫₀`.
* `normHatP_eq`        : `normHatP = normPoly`, an explicit quadratic map with integer
  coefficients in the bases (`relNorm_eq_sum`); uniqueness by density (`denseRange_diagAP`).
* `mulHatP_spec`, `mulHatP_eq`, `mulHatNP_spec`, `mulHatNP_eq`: the same for multiplication by
  `a ∈ 𝒪_K` on `𝔞_p` and by `a ∈ 𝒪_F` on `𝔫_{0,p}` (`ℤ_p`-linear maps, `linExt`).
* `normHat_emb`        : `𝐍(d/R, d) = (t_R(ν), ν)` for `d ∈ Φ_ν` (`part4.tex`, line 2372).
* `diagNP_mem_range`, `isClosed_range_normHatP`, `normHatP_smul`, `normHatP_add_smul`.

So the `if … then … else 0` in `normHatP`, `mulHatP`, `mulHatNP` is always in its first branch,
and no statement downstream needs to be restructured because of them.

Not constructed here: `haarOne` (see `FibMeasure.lean`: parts (b) of Lemma `nc:lem:fibreprops`
and `nc:eq:sigmabox` hold whether or not it exists; part (a) needs `HaarOneNeZero`), and the
orbit measures `orbitMeasureP` (local theory at the primes of `F`).

Remark on Lean: `(ν : n0 K 𝔞)` in a binder is the coercion of a fractional ideal to a type
through `SetLike`; no instance (`Zero`, `Module ℤ`) is found on it. The definitions here use
`((n0 K 𝔞 : Submodule (𝓞 K.F) K.F))`, which is definitionally the same type.
-/
import ArithmeticRigidity.PartIV.SettingStatements

open scoped Classical Pointwise
open NumberField NumberField.mixedEmbedding

namespace ArithmeticRigidity
namespace PartIV
namespace FibAd
noncomputable section
open PartIII
attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

theorem relNorm_mem_n0 {y : K.K} (hy : y ∈ 𝔞) : relNorm K y ∈ n0 K 𝔞 := by
  have h1 : (𝔞.den : 𝓞 K.K) • y ∈ 𝔞.den • (𝔞 : Submodule (𝓞 K.K) K.K) :=
    Submodule.smul_mem_pointwise_smul _ _ _ hy
  rw [FractionalIdeal.den_mul_self_eq_num] at h1
  obtain ⟨b, hb, hby⟩ := h1
  have hden : ((𝔞.den : 𝓞 K.K) : K.K) ≠ 0 := by
    have := nonZeroDivisors.coe_ne_zero 𝔞.den
    exact_mod_cast this
  have hN : relNorm K ((𝔞.den : 𝓞 K.K) : K.K) ≠ 0 := fun h => hden ((relNorm_eq_zero K).1 h)
  have hb' : ((b : 𝓞 K.K) : K.K) = ((𝔞.den : 𝓞 K.K) : K.K) * y := by
    simpa [Algebra.smul_def] using hby
  have : relNorm K y = (relNorm K ((𝔞.den : 𝓞 K.K) : K.K))⁻¹ * ((relNormO K b : 𝓞 K.F) : K.F) := by
    rw [coe_relNormO, hb', relNorm_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  rw [this]
  unfold n0
  refine FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) ?_
  rw [FractionalIdeal.mem_coeIdeal]
  exact ⟨relNormO K b, Ideal.subset_span ⟨b, hb, rfl⟩, rfl⟩


/-! ## Linear maps -/

section Gen

variable {A B ι κ : Type*} [AddCommMonoid A] [Module ℤ A] [AddCommMonoid B] [Module ℤ B]
  [Fintype ι]
  (p : ℕ) [Fact p.Prime]

/-- The `ℤ_p`-linear extension, in coordinates, of a `ℤ`-linear map of free modules. -/
def linExt (b : Module.Basis ι ℤ A) (c : Module.Basis κ ℤ B) (L : A →ₗ[ℤ] B)
    (x : ι → ℤ_[p]) : κ → ℤ_[p] :=
  fun i => ∑ j, ((c.repr (L (b j)) i : ℤ) : ℤ_[p]) * x j

theorem continuous_linExt (b : Module.Basis ι ℤ A) (c : Module.Basis κ ℤ B) (L : A →ₗ[ℤ] B) :
    Continuous (linExt p b c L) := by
  unfold linExt
  fun_prop

theorem linExt_diag (b : Module.Basis ι ℤ A) (c : Module.Basis κ ℤ B) (L : A →ₗ[ℤ] B) (y : A) :
    linExt p b c L (fun j => ((b.repr y j : ℤ) : ℤ_[p])) = fun i => ((c.repr (L y) i : ℤ) : ℤ_[p]) := by
  funext i
  unfold linExt
  have h : c.repr (L y) i = ∑ j, c.repr (L (b j)) i * b.repr y j := by
    calc c.repr (L y) i = c.repr (L (∑ j, b.repr y j • b j)) i := by rw [b.sum_repr]
      _ = ∑ j, b.repr y j * c.repr (L (b j)) i := by
        rw [map_sum, map_sum, _root_.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul]; simp
      _ = _ := Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h]
  push_cast
  rfl

/-- The diagonal `A → ℤ_p^ι` has dense range. -/
theorem denseRange_diag (b : Module.Basis ι ℤ A) :
    DenseRange (fun y : A => fun j => ((b.repr y j : ℤ) : ℤ_[p])) := by
  have h1 : DenseRange (Pi.map (fun (_ : ι) (n : ℤ) => (n : ℤ_[p]))) :=
    DenseRange.piMap fun _ => PadicInt.denseRange_intCast
  have h2 : Function.Surjective (fun y : A => fun j => (b.repr y j : ℤ)) := by
    intro f
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm f), ?_⟩
    funext j
    simp
  exact h1.comp h2.denseRange (by fun_prop)

end Gen


/-! ## Multiplication by integers of `K` on `𝔞_p`, of `F` on `𝔫_{0,p}` -/

/-- Multiplication by `a ∈ 𝒪_K` on `𝔞`, as a `ℤ`-linear map. -/
def mulA (a : 𝓞 K.K) : 𝔞 →ₗ[ℤ] 𝔞 where
  toFun y := ⟨(a : K.K) * y, by
    have := (𝔞 : Submodule (𝓞 K.K) K.K).smul_mem a y.2
    rwa [Algebra.smul_def] at this⟩
  map_add' y z := by ext; simp [mul_add]
  map_smul' n y := by ext; simp [mul_comm, mul_assoc, mul_left_comm]

/-- Multiplication by `a ∈ 𝒪_F` on `𝔫₀`, as a `ℤ`-linear map. -/
def mulN (a : 𝓞 K.F) : n0 K 𝔞 →ₗ[ℤ] n0 K 𝔞 where
  toFun y := ⟨(a : K.F) * y, by
    have := (n0 K 𝔞 : Submodule (𝓞 K.F) K.F).smul_mem a y.2
    rwa [Algebra.smul_def] at this⟩
  map_add' y z := by ext; simp [mul_add]
  map_smul' n y := by ext; simp [mul_comm, mul_assoc, mul_left_comm]

variable (p : ℕ) [Fact p.Prime]

theorem exists_mulHatP (a : 𝓞 K.K) : ∃ f : AHatP K 𝔞 p → AHatP K 𝔞 p, Continuous f ∧
    ∀ y y' : 𝔞, (y' : K.K) = (a : K.K) * y → f (diagAP K 𝔞 p y) = diagAP K 𝔞 p y' := by
  refine ⟨linExt p (basisA K 𝔞) (basisA K 𝔞) (mulA K 𝔞 a), continuous_linExt _ _ _ _, ?_⟩
  intro y y' h
  have : y' = mulA K 𝔞 a y := Subtype.ext h
  rw [this]
  exact linExt_diag p (basisA K 𝔞) (basisA K 𝔞) (mulA K 𝔞 a) y

/-- `mulHatP` is the continuous extension of multiplication by `a` (existence). -/
theorem mulHatP_spec (a : 𝓞 K.K) : Continuous (mulHatP K 𝔞 p a) ∧
    ∀ y y' : 𝔞, (y' : K.K) = (a : K.K) * y →
      mulHatP K 𝔞 p a (diagAP K 𝔞 p y) = diagAP K 𝔞 p y' := by
  unfold mulHatP
  rw [dite_eq_left (exists_mulHatP K 𝔞 p a)]
  exact (exists_mulHatP K 𝔞 p a).choose_spec

/-- `mulHatP` in coordinates (uniqueness). -/
theorem mulHatP_eq (a : 𝓞 K.K) :
    mulHatP K 𝔞 p a = linExt p (basisA K 𝔞) (basisA K 𝔞) (mulA K 𝔞 a) := by
  refine (denseRange_diag p (basisA K 𝔞)).equalizer (mulHatP_spec K 𝔞 p a).1
    (continuous_linExt _ _ _ _) ?_
  funext y
  have h1 := (mulHatP_spec K 𝔞 p a).2 y (mulA K 𝔞 a y) rfl
  have h2 := linExt_diag p (basisA K 𝔞) (basisA K 𝔞) (mulA K 𝔞 a) y
  exact h1.trans h2.symm

theorem exists_mulHatNP (a : 𝓞 K.F) : ∃ f : NHatP K 𝔞 p → NHatP K 𝔞 p, Continuous f ∧
    ∀ ν ν' : n0 K 𝔞, (ν' : K.F) = (a : K.F) * ν → f (diagNP K 𝔞 p ν) = diagNP K 𝔞 p ν' := by
  refine ⟨linExt p (basisN K 𝔞) (basisN K 𝔞) (mulN K 𝔞 a), continuous_linExt _ _ _ _, ?_⟩
  intro y y' h
  have : y' = mulN K 𝔞 a y := Subtype.ext h
  rw [this]
  exact linExt_diag p (basisN K 𝔞) (basisN K 𝔞) (mulN K 𝔞 a) y

/-- `mulHatNP` is the continuous extension of multiplication by `a` (existence). -/
theorem mulHatNP_spec (a : 𝓞 K.F) : Continuous (mulHatNP K 𝔞 p a) ∧
    ∀ ν ν' : n0 K 𝔞, (ν' : K.F) = (a : K.F) * ν →
      mulHatNP K 𝔞 p a (diagNP K 𝔞 p ν) = diagNP K 𝔞 p ν' := by
  unfold mulHatNP
  rw [dite_eq_left (exists_mulHatNP K 𝔞 p a)]
  exact (exists_mulHatNP K 𝔞 p a).choose_spec

/-- `mulHatNP` in coordinates (uniqueness). -/
theorem mulHatNP_eq (a : 𝓞 K.F) :
    mulHatNP K 𝔞 p a = linExt p (basisN K 𝔞) (basisN K 𝔞) (mulN K 𝔞 a) := by
  refine (denseRange_diag p (basisN K 𝔞)).equalizer (mulHatNP_spec K 𝔞 p a).1
    (continuous_linExt _ _ _ _) ?_
  funext y
  have h1 := (mulHatNP_spec K 𝔞 p a).2 y (mulN K 𝔞 a y) rfl
  have h2 := linExt_diag p (basisN K 𝔞) (basisN K 𝔞) (mulN K 𝔞 a) y
  exact h1.trans h2.symm


/-! ## The norm `𝔞_p → 𝔫_{0,p}` -/

omit [Fact p.Prime] in
theorem coe_basisA_mem (j : IdxA K 𝔞) : ((basisA K 𝔞 j : 𝔞) : K.K) ∈ 𝔞 := (basisA K 𝔞 j).2

/-- An ordering of the basis of `𝔞`. -/
def ordA : IdxA K 𝔞 ≃ Fin (Fintype.card (IdxA K 𝔞)) := Fintype.equivFin _

/-- The coefficients of the norm form in the basis of `𝔞`: `N(b_j)` on the diagonal,
`N(b_j + b_k) - N(b_j) - N(b_k)` for `j < k`, and `0` for `j > k`. -/
def Tco (j k : IdxA K 𝔞) : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) :=
  if j = k then ⟨relNorm K (basisA K 𝔞 j : 𝔞), relNorm_mem_n0 K 𝔞 (basisA K 𝔞 j).2⟩
  else if ordA K 𝔞 j < ordA K 𝔞 k then
    ⟨relNorm K ((basisA K 𝔞 j + basisA K 𝔞 k : 𝔞) : K.K) - relNorm K (basisA K 𝔞 j : 𝔞)
        - relNorm K (basisA K 𝔞 k : 𝔞),
      (n0 K 𝔞 : Submodule (𝓞 K.F) K.F).sub_mem ((n0 K 𝔞 : Submodule (𝓞 K.F) K.F).sub_mem
        (relNorm_mem_n0 K 𝔞 (basisA K 𝔞 j + basisA K 𝔞 k).2) (relNorm_mem_n0 K 𝔞 (basisA K 𝔞 j).2))
        (relNorm_mem_n0 K 𝔞 (basisA K 𝔞 k).2)⟩
  else 0

omit [Fact p.Prime] in
theorem Tco_anti (j k : IdxA K 𝔞) :
    incl K (Tco K 𝔞 j k) - (basisA K 𝔞 j : K.K) * tau K (basisA K 𝔞 k : K.K)
      = -(incl K (Tco K 𝔞 k j) - (basisA K 𝔞 k : K.K) * tau K (basisA K 𝔞 j : K.K)) := by
  by_cases hjk : j = k
  · subst hjk
    simp [Tco, incl_relNorm]
  · have hkj : k ≠ j := fun h => hjk h.symm
    have hne : ordA K 𝔞 j ≠ ordA K 𝔞 k := fun h => hjk ((ordA K 𝔞).injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : ¬ ordA K 𝔞 k < ordA K 𝔞 j := not_lt.2 h.le
      simp only [Tco, ite_eq_right hjk, ite_eq_right hkj, ite_eq_left h, ite_eq_right h']
      simp only [map_sub, incl_relNorm, Submodule.coe_add, map_add, ZeroMemClass.coe_zero, map_zero]
      ring
    · have h' : ¬ ordA K 𝔞 j < ordA K 𝔞 k := not_lt.2 h.le
      simp only [Tco, ite_eq_right hjk, ite_eq_right hkj, ite_eq_left h, ite_eq_right h']
      simp only [map_sub, incl_relNorm, Submodule.coe_add, map_add, ZeroMemClass.coe_zero, map_zero]
      ring

omit [Fact p.Prime] in
theorem coe_eq_sum (y : (𝔞 : Submodule (𝓞 K.K) K.K)) :
    (y : K.K) = ∑ j, ((basisA K 𝔞).repr y j : K.K) * (basisA K 𝔞 j : K.K) := by
  have h := congrArg (fun z : (𝔞 : Submodule (𝓞 K.K) K.K) => (z : K.K))
    ((basisA K 𝔞).sum_repr y).symm
  rw [h, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul]
  rfl

omit [Fact p.Prime] in
/-- The norm is a quadratic form with coefficients in `𝔫₀` in the basis of `𝔞`. -/
theorem relNorm_eq_sum (y : (𝔞 : Submodule (𝓞 K.K) K.K)) :
    relNorm K (y : K.K) = ∑ j, ∑ k, (((basisA K 𝔞).repr y j * (basisA K 𝔞).repr y k : ℤ) : K.F) *
      (Tco K 𝔞 j k : K.F) := by
  apply (incl K).injective
  rw [incl_relNorm]
  set n := (basisA K 𝔞).repr y
  have hS : ∑ j, ∑ k, ((n j : K.K) * (n k : K.K)) * (incl K (Tco K 𝔞 j k)
      - (basisA K 𝔞 j : K.K) * tau K (basisA K 𝔞 k : K.K)) = 0 := by
    have h1 : ∑ j, ∑ k, ((n j : K.K) * (n k : K.K)) * (incl K (Tco K 𝔞 j k)
        - (basisA K 𝔞 j : K.K) * tau K (basisA K 𝔞 k : K.K))
        = - ∑ j, ∑ k, ((n j : K.K) * (n k : K.K)) * (incl K (Tco K 𝔞 j k)
        - (basisA K 𝔞 j : K.K) * tau K (basisA K 𝔞 k : K.K)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Tco_anti K 𝔞 k j]
      ring
    exact self_eq_neg.1 h1
  have hy : (y : K.K) * tau K (y : K.K) = ∑ j, ∑ k, ((n j : K.K) * (n k : K.K)) *
      ((basisA K 𝔞 j : K.K) * tau K (basisA K 𝔞 k : K.K)) := by
    conv_lhs => rw [coe_eq_sum K 𝔞 y]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast]
    ring
  rw [hy, map_sum]
  simp only [map_sum, map_mul, map_intCast, Int.cast_mul]
  symm
  rw [← sub_eq_zero, ← hS, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The norm `𝔞_p → 𝔫_{0,p}` in coordinates: a quadratic map with integer coefficients. -/
def normPoly (x : AHatP K 𝔞 p) : NHatP K 𝔞 p :=
  fun i => ∑ j, ∑ k, x j * x k * (((basisN K 𝔞).repr (Tco K 𝔞 j k) i : ℤ) : ℤ_[p])

theorem continuous_normPoly : Continuous (normPoly K 𝔞 p) := by
  unfold normPoly
  fun_prop

theorem normPoly_diag (y : (𝔞 : Submodule (𝓞 K.K) K.K))
    (ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) (h : (ν : K.F) = relNorm K y) :
    normPoly K 𝔞 p (diagAP K 𝔞 p y) = diagNP K 𝔞 p ν := by
  have hν : ν = ∑ j, ∑ k, ((basisA K 𝔞).repr y j * (basisA K 𝔞).repr y k) • Tco K 𝔞 j k := by
    apply Subtype.ext
    rw [h, relNorm_eq_sum]
    simp [zsmul_eq_mul]
  funext i
  unfold normPoly diagNP diagAP
  have h2 : (basisN K 𝔞).repr ν i = ∑ j, ∑ k, ((basisA K 𝔞).repr y j * (basisA K 𝔞).repr y k) *
      (basisN K 𝔞).repr (Tco K 𝔞 j k) i := by
    conv_lhs => rw [hν]
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]; simp
  rw [h2]
  push_cast
  rfl

theorem exists_normHatP : ∃ f : AHatP K 𝔞 p → NHatP K 𝔞 p, Continuous f ∧
    ∀ (y : 𝔞) (ν : n0 K 𝔞), (ν : K.F) = relNorm K y → f (diagAP K 𝔞 p y) = diagNP K 𝔞 p ν :=
  ⟨normPoly K 𝔞 p, continuous_normPoly K 𝔞 p, normPoly_diag K 𝔞 p⟩

/-- `normHatP` is the continuous extension of the relative norm `𝔞 → 𝔫₀` (existence). -/
theorem normHatP_spec : Continuous (normHatP K 𝔞 p) ∧
    ∀ (y : 𝔞) (ν : n0 K 𝔞), (ν : K.F) = relNorm K y →
      normHatP K 𝔞 p (diagAP K 𝔞 p y) = diagNP K 𝔞 p ν := by
  unfold normHatP
  rw [dite_eq_left (exists_normHatP K 𝔞 p)]
  exact (exists_normHatP K 𝔞 p).choose_spec

/-- `normHatP` in coordinates (uniqueness). -/
theorem normHatP_eq : normHatP K 𝔞 p = normPoly K 𝔞 p := by
  refine (denseRange_diag p (basisA K 𝔞)).equalizer (normHatP_spec K 𝔞 p).1
    (continuous_normPoly K 𝔞 p) ?_
  funext y
  have h1 := (normHatP_spec K 𝔞 p).2 y ⟨relNorm K y, relNorm_mem_n0 K 𝔞 y.2⟩ rfl
  have h2 := normPoly_diag K 𝔞 p y ⟨relNorm K y, relNorm_mem_n0 K 𝔞 y.2⟩ rfl
  exact h1.trans h2.symm


/-- `𝐍(d/R, d) = (t_R(ν), ν)` for `d ∈ Φ_ν` (Section `nc:sub:fibre`, `part4.tex` line 2372). -/
theorem normHat_emb {R : (K.K →+* ℂ) → ℝ} (hR : IsRadii K.K R) (d : 𝔞) (ν : n0 K 𝔞)
    (h : (ν : K.F) = relNorm K d) : normHat K 𝔞 (emb K 𝔞 R d) = typeOf K 𝔞 R ν := by
  unfold normHat emb typeOf
  refine Prod.ext ?_ ?_
  · show normInf K (divR K R (mixedEmbedding K.K d)) = typeAt K R ν
    rw [h, typeAt_relNorm K hR]
  · funext q
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    exact (normHatP_spec K 𝔞 q).2 d ν h

/-- The diagonal `𝔞 → 𝔞_p` has dense range. -/
theorem denseRange_diagAP : DenseRange (diagAP K 𝔞 p) := denseRange_diag p (basisA K 𝔞)

/-- The diagonal `𝔫₀ → 𝔫_{0,p}` has dense range. -/
theorem denseRange_diagNP : DenseRange (diagNP K 𝔞 p) := denseRange_diag p (basisN K 𝔞)

/-- `diagNP ν ∈ N(𝔞_p)` for `ν ∈ 𝒩_𝔞`. -/
theorem diagNP_mem_range (ν : n0 K 𝔞) (hν : (ν : K.F) ∈ normSetA K 𝔞) :
    diagNP K 𝔞 p ν ∈ Set.range (normHatP K 𝔞 p) := by
  obtain ⟨y, hy, -, hyν⟩ := hν
  exact ⟨diagAP K 𝔞 p ⟨y, hy⟩, (normHatP_spec K 𝔞 p).2 ⟨y, hy⟩ ν hyν.symm⟩


theorem isCompact_range_normHatP : IsCompact (Set.range (normHatP K 𝔞 p)) :=
  isCompact_range (normHatP_spec K 𝔞 p).1

theorem isClosed_range_normHatP : IsClosed (Set.range (normHatP K 𝔞 p)) :=
  (isCompact_range_normHatP K 𝔞 p).isClosed

/-- The norm is homogeneous of degree two. -/
theorem normHatP_smul (c : ℤ_[p]) (x : AHatP K 𝔞 p) :
    normHatP K 𝔞 p (c • x) = c ^ 2 • normHatP K 𝔞 p x := by
  rw [normHatP_eq]
  funext i
  simp only [normPoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The norm is compatible with levels: `N(x + c y) ∈ N(x) + c 𝔫_{0,p}`. -/
theorem normHatP_add_smul (c : ℤ_[p]) (x y : AHatP K 𝔞 p) :
    ∃ z : NHatP K 𝔞 p, normHatP K 𝔞 p (x + c • y) = normHatP K 𝔞 p x + c • z := by
  rw [normHatP_eq]
  refine ⟨fun i => ∑ j, ∑ k, (x j * y k + y j * x k + c * y j * y k) *
    (((basisN K 𝔞).repr (Tco K 𝔞 j k) i : ℤ) : ℤ_[p]), ?_⟩
  funext i
  simp only [normPoly, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end
end FibAd
end PartIV
end ArithmeticRigidity
