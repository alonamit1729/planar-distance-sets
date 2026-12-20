/-
# Part IV, local theory at the finite places: the ring `𝒪_{K,p}` and its action on `𝔞_p`

Paper: `hexagon/part3.tex`, Definition `cm:def:local` (`𝒪_{K,v} = 𝒪_K ⊗ 𝒪_v`, `𝔞_v`, the norm
`N : K_v → F_v`, `𝒪¹_{K,v}`).

In the coordinates of a `ℤ`-basis of `𝒪_K`: `𝒪_{K,p} = 𝒪_K ⊗ ℤ_p = ∏_{v ∣ p} 𝒪_{K,v}` (`RK K p`),
its multiplication `mulK`, the conjugation `conjK` (extension of `τ`), the inclusion
`inclK : 𝒪_{F,p} → 𝒪_{K,p}`, the trace form `trK(a, b) = Tr(a τ(b)) ∈ 𝒪_{F,p}` and the action
`actAK` on `𝔞_p`. As in `LocRing.lean`, everything is a `ℤ_p`-(bi)linear extension of a global
map and all identities are proved by density.

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `mulK_comm`, `mulK_assoc`, `oneK_mulK`; `actAK_mulK`, `actAK_oneK`.
* `mulHatP_eq_actAK`: `mulHatP a` of `SettingAdelic.lean` is the action of the diagonal element.
* `inclK_trK`: `Tr(a τ b) = a τ(b) + τ(a) b` in `𝒪_{K,p}`; `inclK_injective`.
* `two_smul_normHatP_actAK`: `2 N(a x) = Tr(a τ a) N(x)` for `a ∈ 𝒪_{K,p}`, `x ∈ 𝔞_p`
  (the norm `a τ(a) ∈ 𝒪_{F,p}` is only used through `Tr(a τ a) = 2 a τ(a)`; `𝔫_{0,p}` has no
  `2`-torsion, so nothing is lost at `p = 2`).
* `normHatP_actAK_of_norm_one`: if `a τ(a) = 1` then `N(a x) = N(x)`.
-/
import ArithmeticRigidity.PartIV.LocRegular

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
set_option linter.unusedSectionVars false
open PartIII FibAd
attribute [local instance] numberField_K numberField_F

/-! ## Linear extensions -/

section Gen

variable {A B : Type*} [AddCommMonoid A] [Module ℤ A] [AddCommMonoid B] [Module ℤ B]
  {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℕ) [Fact p.Prime]
  (b : Module.Basis ι ℤ A) (c : Module.Basis κ ℤ B) (L : A →ₗ[ℤ] B)

theorem linExt_dg (a : A) : linExt p b c L (dg p b a) = dg p c (L a) := linExt_diag p b c L a

theorem linExt_add (x y : ι → ℤ_[p]) :
    linExt p b c L (x + y) = linExt p b c L x + linExt p b c L y := by
  funext i
  simp only [linExt, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem linExt_smul (s : ℤ_[p]) (x : ι → ℤ_[p]) :
    linExt p b c L (s • x) = s • linExt p b c L x := by
  funext i
  simp only [linExt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Gen

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-! ## Global maps -/

theorem coe_inclO (c : 𝓞 K.F) : ((inclO K c : 𝓞 K.K) : K.K) = incl K (c : K.F) := rfl

theorem coe_tauO (a : 𝓞 K.K) : ((tauO K a : 𝓞 K.K) : K.K) = tau K (a : K.K) := rfl

theorem coe_relTraceO (a : 𝓞 K.K) : ((relTraceO K a : 𝓞 K.F) : K.F) = relTrace K (a : K.K) := rfl

theorem incl_relTrace (z : K.K) : incl K (relTrace K z) = z + tau K z := Subtype.ext rfl

theorem relTrace_add (z w : K.K) : relTrace K (z + w) = relTrace K z + relTrace K w := by
  apply (incl K).injective
  simp only [incl_relTrace, map_add]
  ring

theorem relTrace_incl (c : K.F) : relTrace K (incl K c) = 2 * c := by
  apply (incl K).injective
  rw [incl_relTrace, tau_incl, map_mul, map_ofNat]
  ring

theorem coe_two_zsmul (c : 𝓞 K.F) : (((2 : ℤ) • c : 𝓞 K.F) : K.F) = 2 * (c : K.F) := by
  show algebraMap (𝓞 K.F) K.F ((2 : ℤ) • c) = 2 * algebraMap (𝓞 K.F) K.F c
  rw [two_zsmul, map_add]
  ring

/-- The relative trace `𝒪_K → 𝒪_F` as an additive map. -/
def relTraceOHom : 𝓞 K.K →+ 𝓞 K.F where
  toFun := relTraceO K
  map_zero' := by
    apply RingOfIntegers.ext
    rw [coe_relTraceO]
    apply (incl K).injective
    simp [incl_relTrace]
  map_add' x y := by
    apply RingOfIntegers.ext
    rw [coe_relTraceO]
    simp only [map_add, relTrace_add]
    rfl

/-- `T(a, b) = Tr_{K/F}(a τ(b))`, as a `ℤ`-bilinear map `𝒪_K × 𝒪_K → 𝒪_F`. -/
def bilT : 𝓞 K.K →ₗ[ℤ] 𝓞 K.K →ₗ[ℤ] 𝓞 K.F :=
  ((LinearMap.mul ℤ (𝓞 K.K)).compl₂ (tauO K).toAddMonoidHom.toIntLinearMap).compr₂
    (relTraceOHom K).toIntLinearMap

theorem bilT_apply (a b : 𝓞 K.K) : bilT K a b = relTraceO K (a * tauO K b) := rfl

/-- The action of `𝒪_K` on `𝔞`, as a `ℤ`-bilinear map. -/
def bilAK : 𝓞 K.K →ₗ[ℤ] (𝔞 : Submodule (𝓞 K.K) K.K) →ₗ[ℤ] (𝔞 : Submodule (𝓞 K.K) K.K) :=
  LinearMap.mk₂ ℤ (fun a y => a • y) (fun a a' y => add_smul a a' y)
    (fun n a y => by rw [smul_assoc]) (fun a y y' => smul_add a y y')
    (fun n a y => by rw [smul_comm])

/-! ## The ring `𝒪_{K,p}` -/

/-- The index set of a `ℤ`-basis of `𝒪_K` (`2g` elements). -/
abbrev IdxK : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 K.K)

/-- A `ℤ`-basis of `𝒪_K`. -/
def basisK : Module.Basis (IdxK K) ℤ (𝓞 K.K) := Module.Free.chooseBasis ℤ (𝓞 K.K)

/-- `𝒪_{K,p} = 𝒪_K ⊗ ℤ_p = ∏_{v ∣ p} 𝒪_{K,v}`, in the coordinates of `basisK`. -/
abbrev RK (p : ℕ) [Fact p.Prime] : Type := IdxK K → ℤ_[p]

variable (p : ℕ) [hp : Fact p.Prime]

/-- The multiplication of `𝒪_{K,p}`. -/
def mulK (x y : RK K p) : RK K p :=
  bilExt p (basisK K) (basisK K) (basisK K) (LinearMap.mul ℤ (𝓞 K.K)) x y

/-- The unit element of `𝒪_{K,p}`. -/
def oneK : RK K p := dg p (basisK K) 1

/-- The conjugation `τ` of `𝒪_{K,p}`. -/
def conjK (x : RK K p) : RK K p :=
  linExt p (basisK K) (basisK K) (tauO K).toAddMonoidHom.toIntLinearMap x

/-- The inclusion `𝒪_{F,p} → 𝒪_{K,p}`. -/
def inclK (c : RF K p) : RK K p :=
  linExt p (basisF K) (basisK K) (inclO K).toAddMonoidHom.toIntLinearMap c

/-- The trace form `Tr(a τ(b))`, with values in `𝒪_{F,p}`. -/
def trK (x y : RK K p) : RF K p :=
  bilExt p (basisK K) (basisK K) (basisF K) (bilT K) x y

/-- The action of `𝒪_{K,p}` on `𝔞_p`. -/
def actAK (a : RK K p) (x : AHatP K 𝔞 p) : AHatP K 𝔞 p :=
  bilExt p (basisK K) (basisA K 𝔞) (basisA K 𝔞) (bilAK K 𝔞) a x

theorem mulK_diag (a a' : 𝓞 K.K) :
    mulK K p (dg p (basisK K) a) (dg p (basisK K) a') = dg p (basisK K) (a * a') :=
  bilExt_diag p _ _ _ _ a a'

theorem conjK_diag (a : 𝓞 K.K) : conjK K p (dg p (basisK K) a) = dg p (basisK K) (tauO K a) :=
  linExt_dg p _ _ _ a

theorem inclK_diag (c : 𝓞 K.F) : inclK K p (dg p (basisF K) c) = dg p (basisK K) (inclO K c) :=
  linExt_dg p _ _ _ c

theorem trK_diag (a a' : 𝓞 K.K) :
    trK K p (dg p (basisK K) a) (dg p (basisK K) a')
      = dg p (basisF K) (relTraceO K (a * tauO K a')) :=
  bilExt_diag p _ _ _ _ a a'

theorem actAK_diag (a : 𝓞 K.K) (y : (𝔞 : Submodule (𝓞 K.K) K.K)) :
    actAK K 𝔞 p (dg p (basisK K) a) (dg p (basisA K 𝔞) y) = dg p (basisA K 𝔞) (a • y) :=
  bilExt_diag p _ _ _ _ a y

theorem cont_mulK {X : Type*} [TopologicalSpace X] {f g : X → RK K p} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => mulK K p (f x) (g x) := by
  unfold mulK bilExt
  fun_prop

theorem cont_trK {X : Type*} [TopologicalSpace X] {f g : X → RK K p} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => trK K p (f x) (g x) := by
  unfold trK bilExt
  fun_prop

theorem cont_actAK {X : Type*} [TopologicalSpace X] {f : X → RK K p} {g : X → AHatP K 𝔞 p}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => actAK K 𝔞 p (f x) (g x) := by
  unfold actAK bilExt
  fun_prop

theorem continuous_conjK : Continuous (conjK K p) := continuous_linExt p _ _ _

theorem continuous_inclK : Continuous (inclK K p) := continuous_linExt p _ _ _

/-! ### Linearity -/

theorem mulK_add_left (x x' y : RK K p) :
    mulK K p (x + x') y = mulK K p x y + mulK K p x' y := bilExt_add_left p _ _ _ _ _ _ _

theorem mulK_add_right (x y y' : RK K p) :
    mulK K p x (y + y') = mulK K p x y + mulK K p x y' := bilExt_add_right p _ _ _ _ _ _ _

theorem mulK_smul_left (s : ℤ_[p]) (x y : RK K p) :
    mulK K p (s • x) y = s • mulK K p x y := bilExt_smul_left p _ _ _ _ _ _ _

theorem mulK_smul_right (s : ℤ_[p]) (x y : RK K p) :
    mulK K p x (s • y) = s • mulK K p x y := bilExt_smul_right p _ _ _ _ _ _ _

theorem actAK_add_left (a a' : RK K p) (x : AHatP K 𝔞 p) :
    actAK K 𝔞 p (a + a') x = actAK K 𝔞 p a x + actAK K 𝔞 p a' x :=
  bilExt_add_left p _ _ _ _ _ _ _

theorem actAK_add_right (a : RK K p) (x x' : AHatP K 𝔞 p) :
    actAK K 𝔞 p a (x + x') = actAK K 𝔞 p a x + actAK K 𝔞 p a x' :=
  bilExt_add_right p _ _ _ _ _ _ _

theorem actAK_smul_left (s : ℤ_[p]) (a : RK K p) (x : AHatP K 𝔞 p) :
    actAK K 𝔞 p (s • a) x = s • actAK K 𝔞 p a x := bilExt_smul_left p _ _ _ _ _ _ _

theorem actAK_smul_right (s : ℤ_[p]) (a : RK K p) (x : AHatP K 𝔞 p) :
    actAK K 𝔞 p a (s • x) = s • actAK K 𝔞 p a x := bilExt_smul_right p _ _ _ _ _ _ _

theorem actAK_zero_right (a : RK K p) : actAK K 𝔞 p a 0 = 0 := bilExt_zero_right p _ _ _ _ _

theorem actAK_zero_left (x : AHatP K 𝔞 p) : actAK K 𝔞 p 0 x = 0 := bilExt_zero_left p _ _ _ _ _

theorem inclK_add (c c' : RF K p) : inclK K p (c + c') = inclK K p c + inclK K p c' :=
  linExt_add p _ _ _ _ _

theorem inclK_smul (s : ℤ_[p]) (c : RF K p) : inclK K p (s • c) = s • inclK K p c :=
  linExt_smul p _ _ _ _ _

theorem trK_smul_left (s : ℤ_[p]) (x y : RK K p) :
    trK K p (s • x) y = s • trK K p x y := bilExt_smul_left p _ _ _ _ _ _ _

/-! ### Identities by density -/

theorem mulK_comm (x y : RK K p) : mulK K p x y = mulK K p y x := by
  have := ext_dense₂ p (basisK K) (basisK K) (f := fun x y => mulK K p x y)
    (g := fun x y => mulK K p y x) (cont_mulK K p continuous_fst continuous_snd)
    (cont_mulK K p continuous_snd continuous_fst) fun a a' => by
      rw [mulK_diag, mulK_diag, mul_comm]
  exact congrFun (congrFun this x) y

theorem mulK_assoc (x y z : RK K p) : mulK K p (mulK K p x y) z = mulK K p x (mulK K p y z) := by
  have := ext_dense₃ p (basisK K) (basisK K) (basisK K)
    (f := fun x y z => mulK K p (mulK K p x y) z)
    (g := fun x y z => mulK K p x (mulK K p y z))
    (cont_mulK K p (cont_mulK K p continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd))
    (cont_mulK K p continuous_fst (cont_mulK K p (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd))) fun a a' a'' => by
      simp only [mulK_diag, mul_assoc]
  exact congrFun (congrFun (congrFun this x) y) z

theorem oneK_mulK (x : RK K p) : mulK K p (oneK K p) x = x := by
  have := ext_dense₁ p (basisK K) (f := fun x => mulK K p (oneK K p) x) (g := fun x => x)
    (cont_mulK K p continuous_const continuous_id) continuous_id fun a => by
      show mulK K p (dg p (basisK K) 1) _ = _
      rw [mulK_diag, one_mul]
  exact congrFun this x

theorem mulK_oneK (x : RK K p) : mulK K p x (oneK K p) = x := by
  rw [mulK_comm, oneK_mulK]

theorem actAK_mulK (a a' : RK K p) (x : AHatP K 𝔞 p) :
    actAK K 𝔞 p (mulK K p a a') x = actAK K 𝔞 p a (actAK K 𝔞 p a' x) := by
  have := ext_dense₃ p (basisK K) (basisK K) (basisA K 𝔞)
    (f := fun a a' x => actAK K 𝔞 p (mulK K p a a') x)
    (g := fun a a' x => actAK K 𝔞 p a (actAK K 𝔞 p a' x))
    (cont_actAK K 𝔞 p (cont_mulK K p continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd))
    (cont_actAK K 𝔞 p continuous_fst (cont_actAK K 𝔞 p (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd))) fun a a' y => by
      simp only [mulK_diag, actAK_diag, mul_smul]
  exact congrFun (congrFun (congrFun this a) a') x

theorem actAK_oneK (x : AHatP K 𝔞 p) : actAK K 𝔞 p (oneK K p) x = x := by
  have := ext_dense₁ p (basisA K 𝔞) (f := fun x => actAK K 𝔞 p (oneK K p) x) (g := fun x => x)
    (cont_actAK K 𝔞 p continuous_const continuous_id) continuous_id fun y => by
      show actAK K 𝔞 p (dg p (basisK K) 1) _ = _
      rw [actAK_diag, one_smul]
  exact congrFun this x

/-- Multiplication by `a ∈ 𝒪_K` on `𝔞_p` (`mulHatP` of `SettingAdelic.lean`) is the action of
the diagonal element. -/
theorem mulHatP_eq_actAK (a : 𝓞 K.K) (x : AHatP K 𝔞 p) :
    mulHatP K 𝔞 p a x = actAK K 𝔞 p (dg p (basisK K) a) x := by
  have := ext_dense₁ p (basisA K 𝔞) (f := fun x => mulHatP K 𝔞 p a x)
    (g := fun x => actAK K 𝔞 p (dg p (basisK K) a) x) (mulHatP_spec K 𝔞 p a).1
    (cont_actAK K 𝔞 p continuous_const continuous_id) fun y => by
      show mulHatP K 𝔞 p a (diagAP K 𝔞 p y) = _
      rw [actAK_diag]
      exact (mulHatP_spec K 𝔞 p a).2 y (a • y) (by
        show (((a • y : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K)) = ((a : 𝓞 K.K) : K.K) * y
        rw [Submodule.coe_smul, Algebra.smul_def])
  exact congrFun this x

theorem inclK_oneF : inclK K p (oneF K p) = oneK K p := by
  show inclK K p (dg p (basisF K) 1) = dg p (basisK K) 1
  rw [inclK_diag, map_one]

theorem inclK_mulF (c d : RF K p) :
    inclK K p (mulF K p c d) = mulK K p (inclK K p c) (inclK K p d) := by
  have := ext_dense₂ p (basisF K) (basisF K) (f := fun c d => inclK K p (mulF K p c d))
    (g := fun c d => mulK K p (inclK K p c) (inclK K p d))
    ((continuous_inclK K p).comp (cont_mulF K p continuous_fst continuous_snd))
    (cont_mulK K p ((continuous_inclK K p).comp continuous_fst)
      ((continuous_inclK K p).comp continuous_snd)) fun a a' => by
      simp only [mulF_diag, inclK_diag, mulK_diag, map_mul]
  exact congrFun (congrFun this c) d

/-- `Tr(a τ b) = a τ(b) + τ(a) b`. -/
theorem inclK_trK (a b : RK K p) :
    inclK K p (trK K p a b) = mulK K p a (conjK K p b) + mulK K p (conjK K p a) b := by
  have := ext_dense₂ p (basisK K) (basisK K) (f := fun a b => inclK K p (trK K p a b))
    (g := fun a b => mulK K p a (conjK K p b) + mulK K p (conjK K p a) b)
    ((continuous_inclK K p).comp (cont_trK K p continuous_fst continuous_snd))
    ((cont_mulK K p continuous_fst ((continuous_conjK K p).comp continuous_snd)).add
      (cont_mulK K p ((continuous_conjK K p).comp continuous_fst) continuous_snd))
    fun a b => by
      simp only [trK_diag, inclK_diag, conjK_diag, mulK_diag]
      rw [← dg_add]
      congr 1
      apply RingOfIntegers.ext
      rw [coe_inclO, coe_relTraceO, incl_relTrace]
      simp only [map_mul, map_add, coe_tauO, tau_tau]
  exact congrFun (congrFun this a) b

theorem trK_inclK_oneK (c : RF K p) : trK K p (inclK K p c) (oneK K p) = (2 : ℤ_[p]) • c := by
  have := ext_dense₁ p (basisF K) (f := fun c => trK K p (inclK K p c) (oneK K p))
    (g := fun c => (2 : ℤ_[p]) • c)
    (cont_trK K p (continuous_inclK K p) continuous_const) (continuous_const_smul _) fun c => by
      show trK K p (inclK K p (dg p (basisF K) c)) (dg p (basisK K) 1) = _
      rw [inclK_diag, trK_diag]
      have : relTraceO K (inclO K c * tauO K 1) = (2 : ℤ) • c := by
        apply RingOfIntegers.ext
        rw [coe_relTraceO, map_one, mul_one, coe_inclO, relTrace_incl, coe_two_zsmul]
      rw [this, dg_zsmul]
      norm_num
  exact congrFun this c

theorem inclK_injective : Function.Injective (inclK K p) := by
  intro c c' h
  have h1 := trK_inclK_oneK K p c
  rw [h, trK_inclK_oneK] at h1
  exact smul_right_injective_pi p (by norm_num) h1.symm

/-- `2 N(a x) = Tr(a τ a) N(x)` for `a ∈ 𝒪_{K,p}` and `x ∈ 𝔞_p`. -/
theorem two_smul_normHatP_actAK (a : RK K p) (x : AHatP K 𝔞 p) :
    (2 : ℤ_[p]) • normHatP K 𝔞 p (actAK K 𝔞 p a x)
      = actN K 𝔞 p (trK K p a a) (normHatP K 𝔞 p x) := by
  have := ext_dense₂ p (basisK K) (basisA K 𝔞)
    (f := fun a x => (2 : ℤ_[p]) • normHatP K 𝔞 p (actAK K 𝔞 p a x))
    (g := fun a x => actN K 𝔞 p (trK K p a a) (normHatP K 𝔞 p x))
    (show Continuous fun q : RK K p × AHatP K 𝔞 p =>
        (2 : ℤ_[p]) • normHatP K 𝔞 p (actAK K 𝔞 p q.1 q.2) from
      (continuous_const_smul (2 : ℤ_[p])).comp ((continuous_normHatP K 𝔞 p).comp
        (cont_actAK K 𝔞 p continuous_fst continuous_snd)))
    (cont_actN K 𝔞 p (cont_trK K p continuous_fst continuous_fst)
      ((continuous_normHatP K 𝔞 p).comp continuous_snd)) fun a y => by
      have hy : relNorm K (y : K.K) ∈ n0 K 𝔞 := relNorm_mem_n0 K 𝔞 y.2
      let ν₀ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) := ⟨relNorm K (y : K.K), hy⟩
      have h1 : normHatP K 𝔞 p (dg p (basisA K 𝔞) y) = dg p (basisN K 𝔞) ν₀ :=
        (normHatP_spec K 𝔞 p).2 y ν₀ rfl
      have h2 : normHatP K 𝔞 p (dg p (basisA K 𝔞) (a • y))
          = dg p (basisN K 𝔞) (relNormO K a • ν₀) :=
        (normHatP_spec K 𝔞 p).2 (a • y) (relNormO K a • ν₀) (by
          show (((relNormO K a • ν₀ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F))
              = relNorm K ((a • y : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K)
          rw [Submodule.coe_smul, Algebra.smul_def, Submodule.coe_smul, Algebra.smul_def,
            relNorm_mul]
          rfl)
      have h3 : relTraceO K (a * tauO K a) = (2 : ℤ) • relNormO K a := by
        apply RingOfIntegers.ext
        apply (incl K).injective
        rw [coe_relTraceO, incl_relTrace]
        have e : (((2 : ℤ) • relNormO K a : 𝓞 K.F) : K.F) = 2 * relNorm K (a : K.K) := by
          rw [coe_two_zsmul, coe_relNormO]
        rw [e, map_mul, incl_relNorm, map_ofNat]
        simp only [map_mul, coe_tauO, tau_tau]
        ring
      show (2 : ℤ_[p]) • normHatP K 𝔞 p (actAK K 𝔞 p (dg p (basisK K) a) (dg p (basisA K 𝔞) y))
        = actN K 𝔞 p (trK K p (dg p (basisK K) a) (dg p (basisK K) a))
          (normHatP K 𝔞 p (dg p (basisA K 𝔞) y))
      rw [actAK_diag, h2, h1, trK_diag, h3, actN_diag, smul_assoc, dg_zsmul]
      norm_num
  exact congrFun (congrFun this a) x

/-- If `a τ(a) = n` with `n ∈ 𝒪_{F,p}`, then `N(a x) = n N(x)`. -/
theorem normHatP_actAK_of_norm {a : RK K p} {n : RF K p}
    (h : mulK K p a (conjK K p a) = inclK K p n) (x : AHatP K 𝔞 p) :
    normHatP K 𝔞 p (actAK K 𝔞 p a x) = actN K 𝔞 p n (normHatP K 𝔞 p x) := by
  have h1 : trK K p a a = (2 : ℤ_[p]) • n := by
    apply inclK_injective K p
    rw [inclK_trK, mulK_comm K p (conjK K p a) a, h, inclK_smul, two_smul]
  have h2 := two_smul_normHatP_actAK K 𝔞 p a x
  rw [h1, actN_smul_left] at h2
  exact smul_right_injective_pi p (by norm_num) h2

/-- If `a τ(a) = 1`, then `N(a x) = N(x)`. -/
theorem normHatP_actAK_of_norm_one {a : RK K p} (h : mulK K p a (conjK K p a) = oneK K p)
    (x : AHatP K 𝔞 p) : normHatP K 𝔞 p (actAK K 𝔞 p a x) = normHatP K 𝔞 p x := by
  rw [normHatP_actAK_of_norm K 𝔞 p (n := oneF K p) (by rw [h, inclK_oneF]), actN_oneF]

end
end Loc
end PartIV
end ArithmeticRigidity
