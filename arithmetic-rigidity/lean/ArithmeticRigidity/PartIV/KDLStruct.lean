/-
# Part IV, Proposition `nc:prop:F`, Step 1 (local part): the structure of `𝒪¹_{K,p}`

Paper: `hexagon/part4.tex`, lines 2541-2582 (`Γ_f`, the groups `𝒪¹_{K,v}`); `part3.tex`,
Definition `cm:def:local`.

`Loc.GU K 𝔞 p` is defined as the group of the invertible matrices on `𝔞_p` that commute with
`𝒪_K` and preserve the norm. Here:

* **`exists_actAK_of_U1P`, `exists_actAK_of_GU`**: every such map is the multiplication by an
  element `a ∈ 𝒪_{K,p}` with `a τ(a) = 1`. (Proof: `𝔞 𝔞⁻¹ = 1` gives `1 = ∑ aᵢ bᵢ`; then
  `a = ∑ bᵢ · u(aᵢ)`. No choice of a local generator of `𝔞` and no Nakayama step is needed. The
  norm of `a` is `1` by `PFO.norm_one_of_normHatP`.)
* `gOf a h : GU K 𝔞 p` for `a τ(a) = 1`, `actGU_gOf`, `exists_gOf` (`g = gOf a h`),
  **`continuous_gOf`** (`a ↦ gOf a` is continuous on `{a | a τ(a) = 1}`), `gOf_mem_nhds`
  (a neighbourhood of `gOf a` contains all `gOf a'` with `a' ≡ a` modulo `p^n`, for some `n`).

No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.KDLRing

open NumberField FractionalIdeal
open scoped Classical nonZeroDivisors Topology

namespace ArithmeticRigidity
namespace PartIV
namespace KDL

open PartIII Loc FibAd PFW

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
variable (p : ℕ) [hp : Fact p.Prime]

/-! ## Multiplication by an element of `𝔞⁻¹` -/

/-- Multiplication by `b`, as a `ℤ`-linear map `𝔞 → 𝒪_K`, when `b 𝔞 ⊆ 𝒪_K`. -/
def mulL (b : K.K)
    (H : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K), ∃ α : 𝓞 K.K, (α : K.K) = b * (y : K.K)) :
    (𝔞 : Submodule (𝓞 K.K) K.K) →ₗ[ℤ] 𝓞 K.K :=
  ({ toFun := fun y => (H y).choose
     map_zero' := by
       apply RingOfIntegers.ext
       rw [(H 0).choose_spec]; simp
     map_add' := fun y y' => by
       apply RingOfIntegers.ext
       have e : (((H y).choose + (H y').choose : 𝓞 K.K) : K.K)
           = ((H y).choose : K.K) + ((H y').choose : K.K) :=
         map_add (algebraMap (𝓞 K.K) K.K) _ _
       rw [e, (H (y + y')).choose_spec, (H y).choose_spec, (H y').choose_spec]
       simp [mul_add] } : (𝔞 : Submodule (𝓞 K.K) K.K) →+ 𝓞 K.K).toIntLinearMap

variable {K 𝔞}

theorem coe_mulL (b : K.K)
    (H : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K), ∃ α : 𝓞 K.K, (α : K.K) = b * (y : K.K))
    (y : (𝔞 : Submodule (𝓞 K.K) K.K)) : ((mulL K 𝔞 b H y : 𝓞 K.K) : K.K) = b * (y : K.K) :=
  (H y).choose_spec

variable (K 𝔞)

/-- The extension of `mulL` to `𝔞_p → 𝒪_{K,p}`. -/
def mulLp (b : K.K)
    (H : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K), ∃ α : 𝓞 K.K, (α : K.K) = b * (y : K.K))
    (x : AHatP K 𝔞 p) : RK K p :=
  linExt p (basisA K 𝔞) (basisK K) (mulL K 𝔞 b H) x

variable {K 𝔞 p}

theorem mulLp_dg (b : K.K)
    (H : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K), ∃ α : 𝓞 K.K, (α : K.K) = b * (y : K.K))
    (y : (𝔞 : Submodule (𝓞 K.K) K.K)) :
    mulLp K 𝔞 p b H (dg p (basisA K 𝔞) y) = dg p (basisK K) (mulL K 𝔞 b H y) :=
  linExt_dg p _ _ _ y

theorem continuous_mulLp (b : K.K)
    (H : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K), ∃ α : 𝓞 K.K, (α : K.K) = b * (y : K.K)) :
    Continuous (mulLp K 𝔞 p b H) := continuous_linExt p _ _ _

/-- `(b z) y = (b y) z`. -/
theorem actAK_mulLp_swap (b : K.K)
    (H : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K), ∃ α : 𝓞 K.K, (α : K.K) = b * (y : K.K))
    (z y : AHatP K 𝔞 p) :
    actAK K 𝔞 p (mulLp K 𝔞 p b H z) y = actAK K 𝔞 p (mulLp K 𝔞 p b H y) z := by
  have := ext_dense₂ p (basisA K 𝔞) (basisA K 𝔞)
    (f := fun z y => actAK K 𝔞 p (mulLp K 𝔞 p b H z) y)
    (g := fun z y => actAK K 𝔞 p (mulLp K 𝔞 p b H y) z)
    (cont_actAK K 𝔞 p ((continuous_mulLp b H).comp continuous_fst) continuous_snd)
    (cont_actAK K 𝔞 p ((continuous_mulLp b H).comp continuous_snd) continuous_fst)
    fun z₀ y₀ => by
      simp only [mulLp_dg, actAK_diag]
      congr 1
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]
      show ((mulL K 𝔞 b H z₀ : 𝓞 K.K) : K.K) * (y₀ : K.K)
        = ((mulL K 𝔞 b H y₀ : 𝓞 K.K) : K.K) * (z₀ : K.K)
      rw [coe_mulL, coe_mulL]; ring
  exact congrFun (congrFun this z) y

/-! ## Every element of `U1P` is a multiplication -/

theorem exists_actAK_of_commute (h𝔞 : 𝔞 ≠ 0) {u : AHatP K 𝔞 p → AHatP K 𝔞 p}
    (hu : u ∈ U1P K 𝔞 p) : ∃ a : RK K p, ∀ x, u x = actAK K 𝔞 p a x := by
  have h1 : (1 : K.K) ∈ 𝔞 * 𝔞⁻¹ := by
    rw [mul_inv_cancel₀ h𝔞]; exact one_mem_one _
  have key : ∃ zO : 𝓞 K.K, (zO : K.K) = 1 ∧ ∃ c : RK K p,
      ∀ y, actAK K 𝔞 p c y = actAK K 𝔞 p (dg p (basisK K) zO) (u y) := by
    refine FractionalIdeal.mul_induction_on
      (C := fun z : K.K => ∃ zO : 𝓞 K.K, (zO : K.K) = z ∧ ∃ c : RK K p,
        ∀ y, actAK K 𝔞 p c y = actAK K 𝔞 p (dg p (basisK K) zO) (u y)) h1 ?_ ?_
    · intro i hi j hj
      have H : ∀ y : (𝔞 : Submodule (𝓞 K.K) K.K), ∃ α : 𝓞 K.K, (α : K.K) = j * (y : K.K) := by
        intro y
        have : j * (y : K.K) ∈ 𝔞⁻¹ * 𝔞 := mul_mem_mul hj y.2
        rw [inv_mul_cancel₀ h𝔞] at this
        obtain ⟨α, hα⟩ := (mem_one_iff _).1 this
        exact ⟨α, hα⟩
      let i' : (𝔞 : Submodule (𝓞 K.K) K.K) := ⟨i, hi⟩
      refine ⟨mulL K 𝔞 j H i', by rw [coe_mulL]; exact mul_comm _ _,
        mulLp K 𝔞 p j H (u (dg p (basisA K 𝔞) i')), fun y => ?_⟩
      rw [actAK_mulLp_swap, ← U1P_commute hu, ← actAK_mulLp_swap, mulLp_dg, U1P_commute hu]
    · rintro x y ⟨xO, hx, c, hc⟩ ⟨yO, hy, d, hd⟩
      refine ⟨xO + yO, (map_add (algebraMap (𝓞 K.K) K.K) xO yO).trans (congrArg₂ (· + ·) hx hy), c + d,
        fun z => ?_⟩
      rw [actAK_add_left, hc, hd, dg_add, actAK_add_left]
  obtain ⟨zO, hz, c, hc⟩ := key
  have hz1 : zO = 1 := RingOfIntegers.ext (by rw [hz]; rfl)
  refine ⟨c, fun x => ?_⟩
  rw [hc, hz1]
  exact (actAK_oneK K 𝔞 p (u x)).symm

/-- **The structure of `𝒪¹_{K,p}`**: every element of `U1P` is the multiplication by an element
`a ∈ 𝒪_{K,p}` with `a τ(a) = 1`. -/
theorem exists_actAK_of_U1P {u : AHatP K 𝔞 p → AHatP K 𝔞 p} (hu : u ∈ U1P K 𝔞 p) :
    ∃ a : RK K p, mulK K p a (conjK K p a) = oneK K p ∧ ∀ x, u x = actAK K 𝔞 p a x := by
  by_cases h𝔞 : 𝔞 = 0
  · have := isEmpty_IdxA K 𝔞 h𝔞
    refine ⟨oneK K p, ?_, fun x => Subsingleton.elim _ _⟩
    have h1 : conjK K p (oneK K p) = oneK K p := (conjR K p).map_one
    rw [h1, mulK_oneK]
  obtain ⟨a, ha⟩ := exists_actAK_of_commute h𝔞 hu
  obtain ⟨x₁, m, B⟩ := exists_base K 𝔞 p h𝔞
  refine ⟨a, PFO.norm_one_of_normHatP B B.ne B.genN ?_, ha⟩
  rw [← ha]
  exact hu.2.2.2 x₁

theorem exists_actAK_of_GU (g : GU K 𝔞 p) :
    ∃ a : RK K p, mulK K p a (conjK K p a) = oneK K p ∧
      ∀ x, actGU K 𝔞 p x g = actAK K 𝔞 p a x :=
  exists_actAK_of_U1P (actGU_mem_U1P g)

/-! ## The element of `GU` of a norm-one element of `𝒪_{K,p}` -/

variable (K 𝔞 p)

/-- Multiplication by `a` on `𝔞_p`, as a `ℤ_p`-linear map. -/
def actLin (a : RK K p) : (IdxA K 𝔞 → ℤ_[p]) →ₗ[ℤ_[p]] (IdxA K 𝔞 → ℤ_[p]) where
  toFun := actAK K 𝔞 p a
  map_add' := actAK_add_right K 𝔞 p a
  map_smul' := fun s x => actAK_smul_right K 𝔞 p s a x

/-- The matrix of the multiplication by `a` on `𝔞_p`. -/
def matK (a : RK K p) : Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p] := LinearMap.toMatrix' (actLin K 𝔞 p a)

variable {K 𝔞 p}

theorem matK_mulVec (a : RK K p) (x : AHatP K 𝔞 p) :
    (matK K 𝔞 p a).mulVec x = actAK K 𝔞 p a x := by
  unfold matK
  rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  rfl

theorem matK_apply (a : RK K p) (i j : IdxA K 𝔞) :
    matK K 𝔞 p a i j = actAK K 𝔞 p a (Pi.single j 1) i := by
  unfold matK
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem matK_mul (a b : RK K p) : matK K 𝔞 p a * matK K 𝔞 p b = matK K 𝔞 p (mulK K p a b) := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, matK_mulVec, matK_mulVec, matK_mulVec, actAK_mulK]

theorem matK_one : matK K 𝔞 p (oneK K p) = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [matK_mulVec, actAK_oneK, Matrix.one_mulVec]

variable (𝔞) in
/-- The element of `𝒪¹_{K,p} = Loc.GU` given by `a ∈ 𝒪_{K,p}` with `a τ(a) = 1`. -/
def gOf (a : RK K p) (h : mulK K p a (conjK K p a) = oneK K p) : GU K 𝔞 p :=
  ⟨⟨matK K 𝔞 p a, matK K 𝔞 p (conjK K p a), by rw [matK_mul, h, matK_one],
      by rw [matK_mul, mulK_comm, h, matK_one]⟩, by
    show (fun x : AHatP K 𝔞 p => (matK K 𝔞 p a).mulVec x) ∈ U1P K 𝔞 p
    have : (fun x : AHatP K 𝔞 p => (matK K 𝔞 p a).mulVec x) = fun x => actAK K 𝔞 p a x :=
      funext fun x => matK_mulVec a x
    rw [this]
    exact actAK_mem_U1P h⟩

theorem actGU_gOf (a : RK K p) (h : mulK K p a (conjK K p a) = oneK K p) (x : AHatP K 𝔞 p) :
    actGU K 𝔞 p x (gOf 𝔞 a h) = actAK K 𝔞 p a x := matK_mulVec a x

theorem coe_gOf (a : RK K p) (h : mulK K p a (conjK K p a) = oneK K p) :
    (((gOf 𝔞 a h : GU K 𝔞 p) : (Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p])ˣ) :
      Matrix (IdxA K 𝔞) (IdxA K 𝔞) ℤ_[p]) = matK K 𝔞 p a := rfl

/-- Every element of `𝒪¹_{K,p}` is `gOf a` for some `a` with `a τ(a) = 1`. -/
theorem exists_gOf (g : GU K 𝔞 p) :
    ∃ (a : RK K p) (h : mulK K p a (conjK K p a) = oneK K p), g = gOf 𝔞 a h := by
  obtain ⟨a, h, ha⟩ := exists_actAK_of_GU g
  exact ⟨a, h, PFU.actGU_ext' fun x => (ha x).trans (actGU_gOf a h x).symm⟩

theorem continuous_matK : Continuous (matK K 𝔞 p) := by
  refine continuous_matrix fun i j => ?_
  simp only [matK_apply]
  exact (continuous_apply i).comp (cont_actAK K 𝔞 p continuous_id continuous_const)

/-- `a ↦ gOf a` is continuous on the norm-one elements of `𝒪_{K,p}`. -/
theorem continuous_gOf :
    Continuous fun a : {a : RK K p // mulK K p a (conjK K p a) = oneK K p} => gOf 𝔞 a.1 a.2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact continuous_matK.comp continuous_subtypeVal
  · exact continuous_matK.comp ((continuous_conjK K p).comp continuous_subtypeVal)

/-- A neighbourhood of `gOf a` contains every `gOf a'` with `a' ≡ a` modulo `p^n`, for some
`n`. -/
theorem gOf_mem_nhds (a : RK K p) (h : mulK K p a (conjK K p a) = oneK K p)
    {W : Set (GU K 𝔞 p)} (hW : W ∈ 𝓝 (gOf 𝔞 a h)) :
    ∃ n : ℕ, ∀ (a' : RK K p) (h' : mulK K p a' (conjK K p a') = oneK K p),
      (∃ f : RK K p, a' = a + ((p : ℤ_[p]) ^ n) • f) → gOf 𝔞 a' h' ∈ W := by
  have hΦ := continuous_gOf (K := K) (𝔞 := 𝔞) (p := p)
  have h0 := hΦ.tendsto ⟨a, h⟩
  have h1 : (fun a : {a : RK K p // mulK K p a (conjK K p a) = oneK K p} => gOf 𝔞 a.1 a.2) ⁻¹' W
      ∈ 𝓝 (⟨a, h⟩ : {a : RK K p // mulK K p a (conjK K p a) = oneK K p}) := h0 hW
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at h1
  obtain ⟨U, hU, hUW⟩ := h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨n, fun a' h' ⟨f, hf⟩ => ?_⟩
  have h2 : a' ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h3 : a' - a = ((p : ℤ_[p]) ^ n) • f := by rw [hf]; exact add_sub_cancel_left _ _
    rw [h3]
    refine (norm_pow_smul_le f n).trans_lt ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hn
  have h5 : (⟨a', h'⟩ : {a : RK K p // mulK K p a (conjK K p a) = oneK K p}) ∈ Subtype.val ⁻¹' U :=
    hball h2
  have h6 := hUW h5
  rw [Set.mem_preimage] at h6
  exact h6

end
end KDL
end PartIV
end ArithmeticRigidity
