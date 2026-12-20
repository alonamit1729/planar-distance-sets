/-
# Part IV, local theory at the finite places: the ring `𝒪_{F,p}` and its actions

Paper: `hexagon/part3.tex`, Definition `cm:def:local`, Lemma `cm:lem:local`; `part4.tex`,
Section `nc:sec:EQ` ("Local norm measures"), Lemma `nc:lem:localnorms`.

The adelic model of `SettingAdelic.lean` works in the coordinates of `ℤ`-bases:
`𝔞_p = ℤ_p^{2g}`, `𝔫_{0,p} = ℤ_p^g`. This file adds, in the same style, the ring
`𝒪_{F,p} = 𝒪_F ⊗ ℤ_p = ∏_{v ∣ p} 𝒪_v` (`RF K p`, coordinates of a `ℤ`-basis of `𝒪_F`), its
multiplication `mulF`, and its actions `actN` on `𝔫_{0,p}` and `actA` on `𝔞_p`. All of them are
`ℤ_p`-bilinear extensions (`bilExt`) of the global bilinear maps, and all identities are proved
by density of the global objects (`ext_dense₁`, `ext_dense₂`, `ext_dense₃`).

## Main results (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `bilExt`, `continuous_bilExt`, `bilExt_diag`, `norm_bilExt_le` (`‖β(x, y)‖ ≤ ‖x‖ ‖y‖`).
* `mulF_comm`, `mulF_assoc`, `oneF_mulF`; `actN_mulF`, `actN_oneF`; `actA_mulF`, `actA_oneF`.
* `mulHatNP_eq_actN`: multiplication by `a ∈ 𝒪_F` on `𝔫_{0,p}` is `actN (diag a)`.
* `normHatP_actA`: `N(c x) = c² N(x)` for `c ∈ 𝒪_{F,p}`, `x ∈ 𝔞_p`.
* `exists_add_smul_eq` (Hensel's lemma in the form of a contraction): for `π ∈ pℤ_p` and a
  `1`-Lipschitz `Φ`, the equation `y + π Φ(y) = e` has a solution.
* `exists_sq_eq`: `1 + 4π e` is a square `(1 + 2π y)²` in `𝒪_{F,p}` (`π ∈ pℤ_p`). This covers
  `p = 2` and all ramification: no case distinction on the primes `v ∣ p` is needed.
* `exists_inv`: `1 + π e` is a unit of `𝒪_{F,p}`.
-/
import ArithmeticRigidity.PartIV.FibAdelic

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
set_option linter.unusedSectionVars false
open PartIII FibAd
attribute [local instance] numberField_K numberField_F

/-! ## Bilinear extensions -/

section Gen

variable {A B C D : Type*} [AddCommMonoid A] [Module ℤ A] [AddCommMonoid B] [Module ℤ B]
  [AddCommMonoid C] [Module ℤ C] [AddCommMonoid D] [Module ℤ D]
  {ι κ l m : Type*} [Fintype ι] [Fintype κ] [Fintype l] [Fintype m]
  (p : ℕ) [Fact p.Prime]

/-- The diagonal `A → ℤ_p^ι` in the coordinates of a basis. -/
def dg (b : Module.Basis ι ℤ A) (a : A) : ι → ℤ_[p] := fun j => ((b.repr a j : ℤ) : ℤ_[p])

theorem denseRange_dg (b : Module.Basis ι ℤ A) : DenseRange (dg p b) := denseRange_diag p b

/-- The `ℤ_p`-bilinear extension, in coordinates, of a `ℤ`-bilinear map of free modules. -/
def bilExt (b : Module.Basis ι ℤ A) (c : Module.Basis κ ℤ B) (d : Module.Basis l ℤ C)
    (β : A →ₗ[ℤ] B →ₗ[ℤ] C) (x : ι → ℤ_[p]) (y : κ → ℤ_[p]) : l → ℤ_[p] :=
  fun i => ∑ j, ∑ k, ((d.repr (β (b j) (c k)) i : ℤ) : ℤ_[p]) * x j * y k

variable (b : Module.Basis ι ℤ A) (c : Module.Basis κ ℤ B) (d : Module.Basis l ℤ C)
  (β : A →ₗ[ℤ] B →ₗ[ℤ] C)

theorem continuous_bilExt :
    Continuous fun q : (ι → ℤ_[p]) × (κ → ℤ_[p]) => bilExt p b c d β q.1 q.2 := by
  unfold bilExt
  fun_prop

theorem continuous_bilExt_left (y : κ → ℤ_[p]) : Continuous fun x => bilExt p b c d β x y := by
  unfold bilExt
  fun_prop

theorem continuous_bilExt_right (x : ι → ℤ_[p]) : Continuous fun y => bilExt p b c d β x y := by
  unfold bilExt
  fun_prop

theorem bilExt_diag (a : A) (a' : B) :
    bilExt p b c d β (dg p b a) (dg p c a') = dg p d (β a a') := by
  funext i
  unfold bilExt dg
  have h : d.repr (β a a') i = ∑ j, ∑ k, d.repr (β (b j) (c k)) i * b.repr a j * c.repr a' k := by
    calc d.repr (β a a') i
        = d.repr (β (∑ j, b.repr a j • b j) (∑ k, c.repr a' k • c k)) i := by
          rw [b.sum_repr, c.sum_repr]
      _ = _ := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
            _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
  rw [h]
  push_cast
  rfl

theorem bilExt_add_left (x x' : ι → ℤ_[p]) (y : κ → ℤ_[p]) :
    bilExt p b c d β (x + x') y = bilExt p b c d β x y + bilExt p b c d β x' y := by
  funext i
  simp only [bilExt, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem bilExt_add_right (x : ι → ℤ_[p]) (y y' : κ → ℤ_[p]) :
    bilExt p b c d β x (y + y') = bilExt p b c d β x y + bilExt p b c d β x y' := by
  funext i
  simp only [bilExt, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem bilExt_smul_left (s : ℤ_[p]) (x : ι → ℤ_[p]) (y : κ → ℤ_[p]) :
    bilExt p b c d β (s • x) y = s • bilExt p b c d β x y := by
  funext i
  simp only [bilExt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem bilExt_smul_right (s : ℤ_[p]) (x : ι → ℤ_[p]) (y : κ → ℤ_[p]) :
    bilExt p b c d β x (s • y) = s • bilExt p b c d β x y := by
  funext i
  simp only [bilExt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem bilExt_zero_left (y : κ → ℤ_[p]) : bilExt p b c d β 0 y = 0 := by
  funext i; simp [bilExt]

theorem bilExt_zero_right (x : ι → ℤ_[p]) : bilExt p b c d β x 0 = 0 := by
  funext i; simp [bilExt]

theorem bilExt_neg_left (x : ι → ℤ_[p]) (y : κ → ℤ_[p]) :
    bilExt p b c d β (-x) y = -bilExt p b c d β x y := by
  funext i; simp [bilExt]

theorem bilExt_neg_right (x : ι → ℤ_[p]) (y : κ → ℤ_[p]) :
    bilExt p b c d β x (-y) = -bilExt p b c d β x y := by
  funext i; simp [bilExt]

theorem bilExt_sub_left (x x' : ι → ℤ_[p]) (y : κ → ℤ_[p]) :
    bilExt p b c d β (x - x') y = bilExt p b c d β x y - bilExt p b c d β x' y := by
  rw [sub_eq_add_neg, bilExt_add_left, bilExt_neg_left, ← sub_eq_add_neg]

theorem bilExt_sub_right (x : ι → ℤ_[p]) (y y' : κ → ℤ_[p]) :
    bilExt p b c d β x (y - y') = bilExt p b c d β x y - bilExt p b c d β x y' := by
  rw [sub_eq_add_neg, bilExt_add_right, bilExt_neg_right, ← sub_eq_add_neg]

theorem norm_le_one_pi (x : ι → ℤ_[p]) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => PadicInt.norm_le_one _

theorem norm_sum_le_padic {α : Type*} (s : Finset α) (f : α → ℤ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- A bilinear extension is bounded by the product of the norms. -/
theorem norm_bilExt_le (x : ι → ℤ_[p]) (y : κ → ℤ_[p]) :
    ‖bilExt p b c d β x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun i => ?_
  unfold bilExt
  refine norm_sum_le_padic p _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun j _ => ?_
  refine norm_sum_le_padic p _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k _ => ?_
  rw [norm_mul, norm_mul]
  calc ‖((d.repr (β (b j) (c k)) i : ℤ) : ℤ_[p])‖ * ‖x j‖ * ‖y k‖
      ≤ 1 * ‖x‖ * ‖y‖ := by
        gcongr
        · exact PadicInt.norm_le_one _
        · exact norm_le_pi_norm x j
        · exact norm_le_pi_norm y k
    _ = ‖x‖ * ‖y‖ := by rw [one_mul]

/-! ### Extension of identities by density -/

theorem ext_dense₁ {X : Type*} [TopologicalSpace X] [T2Space X] {f g : (ι → ℤ_[p]) → X}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a : A, f (dg p b a) = g (dg p b a)) :
    f = g :=
  (denseRange_dg p b).equalizer hf hg (funext h)

theorem ext_dense₂ {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : (ι → ℤ_[p]) → (κ → ℤ_[p]) → X}
    (hf : Continuous fun q : (ι → ℤ_[p]) × (κ → ℤ_[p]) => f q.1 q.2)
    (hg : Continuous fun q : (ι → ℤ_[p]) × (κ → ℤ_[p]) => g q.1 q.2)
    (h : ∀ (a : A) (a' : B), f (dg p b a) (dg p c a') = g (dg p b a) (dg p c a')) :
    f = g := by
  have := ((denseRange_dg p b).prodMap (denseRange_dg p c)).equalizer hf hg
    (funext fun q => h q.1 q.2)
  funext x y
  exact congrFun this (x, y)

theorem ext_dense₃ {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : (ι → ℤ_[p]) → (κ → ℤ_[p]) → (l → ℤ_[p]) → X}
    (hf : Continuous fun q : (ι → ℤ_[p]) × (κ → ℤ_[p]) × (l → ℤ_[p]) => f q.1 q.2.1 q.2.2)
    (hg : Continuous fun q : (ι → ℤ_[p]) × (κ → ℤ_[p]) × (l → ℤ_[p]) => g q.1 q.2.1 q.2.2)
    (h : ∀ (a : A) (a' : B) (a'' : C),
      f (dg p b a) (dg p c a') (dg p d a'') = g (dg p b a) (dg p c a') (dg p d a'')) :
    f = g := by
  have := ((denseRange_dg p b).prodMap ((denseRange_dg p c).prodMap
    (denseRange_dg p d))).equalizer hf hg (funext fun q => h q.1 q.2.1 q.2.2)
  funext x y z
  exact congrFun this (x, y, z)

theorem dg_injective (b : Module.Basis ι ℤ A) : Function.Injective (dg p b) := by
  intro a a' h
  apply b.repr.injective
  ext j
  have := congrFun h j
  simp only [dg] at this
  exact_mod_cast this

theorem dg_add (a a' : A) : dg p b (a + a') = dg p b a + dg p b a' := by
  funext j; simp [dg]

theorem dg_zero : dg p b 0 = 0 := by
  funext j; simp [dg]

theorem dg_zsmul (n : ℤ) (a : A) : dg p b (n • a) = (n : ℤ_[p]) • dg p b a := by
  funext j; simp [dg]

theorem linExt_eq_of_diag (L : A →ₗ[ℤ] B) {f : (ι → ℤ_[p]) → (κ → ℤ_[p])} (hf : Continuous f)
    (h : ∀ a : A, f (dg p b a) = dg p c (L a)) : f = linExt p b c L :=
  ext_dense₁ p b hf (continuous_linExt p b c L) fun a => (h a).trans (linExt_diag p b c L a).symm

end Gen

/-! ## Hensel's lemma as a contraction -/

section Hensel

variable {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]

/-- For `π ∈ pℤ_p` and a `1`-Lipschitz map `Φ` of `ℤ_p^ι`, the equation `y + π Φ(y) = e` has a
solution. -/
theorem exists_add_smul_eq (π : ℤ_[p]) (hπ : ‖π‖ < 1) (Φ : (ι → ℤ_[p]) → (ι → ℤ_[p]))
    (hΦ : ∀ y y', ‖Φ y - Φ y'‖ ≤ ‖y - y'‖) (e : ι → ℤ_[p]) : ∃ y, y + π • Φ y = e := by
  let T : (ι → ℤ_[p]) → (ι → ℤ_[p]) := fun y => e - π • Φ y
  have hT : ContractingWith ⟨‖π‖, norm_nonneg _⟩ T := by
    refine ⟨by exact_mod_cast hπ, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have : T y - T y' = -(π • (Φ y - Φ y')) := by
      simp only [T, smul_sub]; abel
    rw [this, norm_neg]
    calc ‖π • (Φ y - Φ y')‖ ≤ ‖π‖ * ‖Φ y - Φ y'‖ := norm_smul_le _ _
      _ ≤ ‖π‖ * ‖y - y'‖ := mul_le_mul_of_nonneg_left (hΦ y y') (norm_nonneg _)
  refine ⟨ContractingWith.fixedPoint T hT, ?_⟩
  have h := ContractingWith.fixedPoint_isFixedPt (f := T) hT
  have h' : e - π • Φ (ContractingWith.fixedPoint T hT) = ContractingWith.fixedPoint T hT := h
  exact (sub_eq_iff_eq_add.1 h').symm

end Hensel

/-! ## The ring `𝒪_{F,p}` and its actions -/

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- The index set of a `ℤ`-basis of `𝒪_F` (`g` elements). -/
abbrev IdxF : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 K.F)

/-- A `ℤ`-basis of `𝒪_F`. -/
def basisF : Module.Basis (IdxF K) ℤ (𝓞 K.F) := Module.Free.chooseBasis ℤ (𝓞 K.F)

/-- `𝒪_{F,p} = 𝒪_F ⊗ ℤ_p = ∏_{v ∣ p} 𝒪_v`, in the coordinates of `basisF`. -/
abbrev RF (p : ℕ) [Fact p.Prime] : Type := IdxF K → ℤ_[p]

/-- The action of `𝒪_F` on `𝔫₀`, as a `ℤ`-bilinear map. -/
def bilN : 𝓞 K.F →ₗ[ℤ] (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) →ₗ[ℤ] (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) :=
  LinearMap.mk₂ ℤ (fun a ν => a • ν) (fun a a' ν => add_smul a a' ν)
    (fun n a ν => by rw [smul_assoc]) (fun a ν ν' => smul_add a ν ν')
    (fun n a ν => by rw [smul_comm])

/-- The action of `𝒪_F` on `𝔞` (through `𝒪_F ⊆ 𝒪_K`), as a `ℤ`-bilinear map. -/
def bilA : 𝓞 K.F →ₗ[ℤ] (𝔞 : Submodule (𝓞 K.K) K.K) →ₗ[ℤ] (𝔞 : Submodule (𝓞 K.K) K.K) :=
  LinearMap.mk₂ ℤ (fun a y => inclO K a • y) (fun a a' y => by rw [map_add, add_smul])
    (fun n a y => by rw [map_zsmul, smul_assoc]) (fun a y y' => smul_add _ y y')
    (fun n a y => by rw [smul_comm])

variable (p : ℕ) [Fact p.Prime]

/-- The multiplication of `𝒪_{F,p}`. -/
def mulF (x y : RF K p) : RF K p :=
  bilExt p (basisF K) (basisF K) (basisF K) (LinearMap.mul ℤ (𝓞 K.F)) x y

/-- The unit element of `𝒪_{F,p}`. -/
def oneF : RF K p := dg p (basisF K) 1

/-- The action of `𝒪_{F,p}` on `𝔫_{0,p}`. -/
def actN (c : RF K p) (δ : NHatP K 𝔞 p) : NHatP K 𝔞 p :=
  bilExt p (basisF K) (basisN K 𝔞) (basisN K 𝔞) (bilN K 𝔞) c δ

/-- The action of `𝒪_{F,p}` on `𝔞_p`. -/
def actA (c : RF K p) (x : AHatP K 𝔞 p) : AHatP K 𝔞 p :=
  bilExt p (basisF K) (basisA K 𝔞) (basisA K 𝔞) (bilA K 𝔞) c x

theorem diagAP_eq (y : (𝔞 : Submodule (𝓞 K.K) K.K)) : diagAP K 𝔞 p y = dg p (basisA K 𝔞) y := rfl

theorem diagNP_eq (ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) :
    diagNP K 𝔞 p ν = dg p (basisN K 𝔞) ν := rfl

theorem mulF_diag (a a' : 𝓞 K.F) :
    mulF K p (dg p (basisF K) a) (dg p (basisF K) a') = dg p (basisF K) (a * a') :=
  bilExt_diag p _ _ _ _ a a'

theorem actN_diag (a : 𝓞 K.F) (ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) :
    actN K 𝔞 p (dg p (basisF K) a) (dg p (basisN K 𝔞) ν) = dg p (basisN K 𝔞) (a • ν) :=
  bilExt_diag p _ _ _ _ a ν

theorem actA_diag (a : 𝓞 K.F) (y : (𝔞 : Submodule (𝓞 K.K) K.K)) :
    actA K 𝔞 p (dg p (basisF K) a) (dg p (basisA K 𝔞) y) = dg p (basisA K 𝔞) (inclO K a • y) :=
  bilExt_diag p _ _ _ _ a y

theorem cont_mulF {X : Type*} [TopologicalSpace X] {f g : X → RF K p} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => mulF K p (f x) (g x) := by
  unfold mulF bilExt
  fun_prop

theorem cont_actN {X : Type*} [TopologicalSpace X] {f : X → RF K p} {g : X → NHatP K 𝔞 p}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => actN K 𝔞 p (f x) (g x) := by
  unfold actN bilExt
  fun_prop

theorem cont_actA {X : Type*} [TopologicalSpace X] {f : X → RF K p} {g : X → AHatP K 𝔞 p}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => actA K 𝔞 p (f x) (g x) := by
  unfold actA bilExt
  fun_prop

theorem continuous_mulF : Continuous fun q : RF K p × RF K p => mulF K p q.1 q.2 :=
  cont_mulF K p continuous_fst continuous_snd

theorem continuous_actN : Continuous fun q : RF K p × NHatP K 𝔞 p => actN K 𝔞 p q.1 q.2 :=
  cont_actN K 𝔞 p continuous_fst continuous_snd

theorem continuous_actA : Continuous fun q : RF K p × AHatP K 𝔞 p => actA K 𝔞 p q.1 q.2 :=
  cont_actA K 𝔞 p continuous_fst continuous_snd

theorem mulF_comm (x y : RF K p) : mulF K p x y = mulF K p y x := by
  have := ext_dense₂ p (basisF K) (basisF K) (f := fun x y => mulF K p x y)
    (g := fun x y => mulF K p y x) (continuous_mulF K p)
    (cont_mulF K p continuous_snd continuous_fst) fun a a' => by
      rw [mulF_diag, mulF_diag, mul_comm]
  exact congrFun (congrFun this x) y

theorem mulF_assoc (x y z : RF K p) : mulF K p (mulF K p x y) z = mulF K p x (mulF K p y z) := by
  have := ext_dense₃ p (basisF K) (basisF K) (basisF K)
    (f := fun x y z => mulF K p (mulF K p x y) z)
    (g := fun x y z => mulF K p x (mulF K p y z))
    (cont_mulF K p (cont_mulF K p continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd))
    (cont_mulF K p continuous_fst (cont_mulF K p (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd))) fun a a' a'' => by
      simp only [mulF_diag, mul_assoc]
  exact congrFun (congrFun (congrFun this x) y) z

theorem oneF_mulF (x : RF K p) : mulF K p (oneF K p) x = x := by
  have := ext_dense₁ p (basisF K) (f := fun x => mulF K p (oneF K p) x) (g := fun x => x)
    (continuous_bilExt_right p _ _ _ _ _) continuous_id fun a => by
      show mulF K p (dg p (basisF K) 1) _ = _
      rw [mulF_diag, one_mul]
  exact congrFun this x

theorem mulF_oneF (x : RF K p) : mulF K p x (oneF K p) = x := by
  rw [mulF_comm, oneF_mulF]

theorem actN_mulF (c d : RF K p) (δ : NHatP K 𝔞 p) :
    actN K 𝔞 p (mulF K p c d) δ = actN K 𝔞 p c (actN K 𝔞 p d δ) := by
  have := ext_dense₃ p (basisF K) (basisF K) (basisN K 𝔞)
    (f := fun c d δ => actN K 𝔞 p (mulF K p c d) δ)
    (g := fun c d δ => actN K 𝔞 p c (actN K 𝔞 p d δ))
    (cont_actN K 𝔞 p (cont_mulF K p continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd))
    (cont_actN K 𝔞 p continuous_fst (cont_actN K 𝔞 p (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd))) fun a a' ν => by
      simp only [mulF_diag, actN_diag, mul_smul]
  exact congrFun (congrFun (congrFun this c) d) δ

theorem actN_oneF (δ : NHatP K 𝔞 p) : actN K 𝔞 p (oneF K p) δ = δ := by
  have := ext_dense₁ p (basisN K 𝔞) (f := fun δ => actN K 𝔞 p (oneF K p) δ) (g := fun δ => δ)
    (continuous_bilExt_right p _ _ _ _ _) continuous_id fun ν => by
      show actN K 𝔞 p (dg p (basisF K) 1) _ = _
      rw [actN_diag, one_smul]
  exact congrFun this δ

theorem actA_mulF (c d : RF K p) (x : AHatP K 𝔞 p) :
    actA K 𝔞 p (mulF K p c d) x = actA K 𝔞 p c (actA K 𝔞 p d x) := by
  have := ext_dense₃ p (basisF K) (basisF K) (basisA K 𝔞)
    (f := fun c d x => actA K 𝔞 p (mulF K p c d) x)
    (g := fun c d x => actA K 𝔞 p c (actA K 𝔞 p d x))
    (cont_actA K 𝔞 p (cont_mulF K p continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd))
    (cont_actA K 𝔞 p continuous_fst (cont_actA K 𝔞 p (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd))) fun a a' y => by
      simp only [mulF_diag, actA_diag, map_mul, mul_smul]
  exact congrFun (congrFun (congrFun this c) d) x

theorem actA_oneF (x : AHatP K 𝔞 p) : actA K 𝔞 p (oneF K p) x = x := by
  have := ext_dense₁ p (basisA K 𝔞) (f := fun x => actA K 𝔞 p (oneF K p) x) (g := fun x => x)
    (continuous_bilExt_right p _ _ _ _ _) continuous_id fun y => by
      show actA K 𝔞 p (dg p (basisF K) 1) _ = _
      rw [actA_diag, map_one, one_smul]
  exact congrFun this x

/-- Multiplication by `a ∈ 𝒪_F` on `𝔫_{0,p}` (`mulHatNP` of `SettingAdelic.lean`) is the action
of the diagonal element. -/
theorem mulHatNP_eq_actN (a : 𝓞 K.F) (δ : NHatP K 𝔞 p) :
    mulHatNP K 𝔞 p a δ = actN K 𝔞 p (dg p (basisF K) a) δ := by
  have := ext_dense₁ p (basisN K 𝔞) (f := fun δ => mulHatNP K 𝔞 p a δ)
    (g := fun δ => actN K 𝔞 p (dg p (basisF K) a) δ) (mulHatNP_spec K 𝔞 p a).1
    (continuous_bilExt_right p _ _ _ _ _) fun ν => by
      show mulHatNP K 𝔞 p a (diagNP K 𝔞 p ν) = _
      rw [actN_diag]
      exact (mulHatNP_spec K 𝔞 p a).2 ν (a • ν) (by
        show (((a • ν : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F)) = (a : K.F) * ν
        rw [Submodule.coe_smul, Algebra.smul_def])
  exact congrFun this δ

/-- Multiplication by `a ∈ 𝒪_F ⊆ 𝒪_K` on `𝔞_p` (`mulHatP`) is the action of the diagonal
element. -/
theorem mulHatP_eq_actA (a : 𝓞 K.F) (x : AHatP K 𝔞 p) :
    mulHatP K 𝔞 p (inclO K a) x = actA K 𝔞 p (dg p (basisF K) a) x := by
  have := ext_dense₁ p (basisA K 𝔞) (f := fun x => mulHatP K 𝔞 p (inclO K a) x)
    (g := fun x => actA K 𝔞 p (dg p (basisF K) a) x) (mulHatP_spec K 𝔞 p (inclO K a)).1
    (continuous_bilExt_right p _ _ _ _ _) fun y => by
      show mulHatP K 𝔞 p (inclO K a) (diagAP K 𝔞 p y) = _
      rw [actA_diag]
      exact (mulHatP_spec K 𝔞 p (inclO K a)).2 y (inclO K a • y) (by
        show (((inclO K a • y : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K)) = ((inclO K a : 𝓞 K.K) : K.K) * y
        rw [Submodule.coe_smul, Algebra.smul_def])
  exact congrFun this x

theorem continuous_normHatP : Continuous (normHatP K 𝔞 p) := (normHatP_spec K 𝔞 p).1

/-- `N(c x) = c² N(x)` for `c ∈ 𝒪_{F,p}` and `x ∈ 𝔞_p`. -/
theorem normHatP_actA (c : RF K p) (x : AHatP K 𝔞 p) :
    normHatP K 𝔞 p (actA K 𝔞 p c x) = actN K 𝔞 p (mulF K p c c) (normHatP K 𝔞 p x) := by
  have := ext_dense₂ p (basisF K) (basisA K 𝔞)
    (f := fun c x => normHatP K 𝔞 p (actA K 𝔞 p c x))
    (g := fun c x => actN K 𝔞 p (mulF K p c c) (normHatP K 𝔞 p x))
    ((continuous_normHatP K 𝔞 p).comp (continuous_actA K 𝔞 p))
    (cont_actN K 𝔞 p (cont_mulF K p continuous_fst continuous_fst)
      ((continuous_normHatP K 𝔞 p).comp continuous_snd)) fun a y => by
      have hy : relNorm K (y : K.K) ∈ n0 K 𝔞 := relNorm_mem_n0 K 𝔞 y.2
      let ν₀ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F) := ⟨relNorm K (y : K.K), hy⟩
      have h1 : normHatP K 𝔞 p (dg p (basisA K 𝔞) y) = dg p (basisN K 𝔞) ν₀ :=
        (normHatP_spec K 𝔞 p).2 y ν₀ rfl
      have h2 : normHatP K 𝔞 p (dg p (basisA K 𝔞) (inclO K a • y))
          = dg p (basisN K 𝔞) ((a * a) • ν₀) :=
        (normHatP_spec K 𝔞 p).2 (inclO K a • y) ((a * a) • ν₀) (by
          show ((((a * a) • ν₀ : (n0 K 𝔞 : Submodule (𝓞 K.F) K.F)) : K.F))
              = relNorm K ((inclO K a • y : (𝔞 : Submodule (𝓞 K.K) K.K)) : K.K)
          rw [Submodule.coe_smul, Algebra.smul_def, Submodule.coe_smul, Algebra.smul_def,
            relNorm_mul]
          have : relNorm K (algebraMap (𝓞 K.K) K.K (inclO K a)) = (a : K.F) * (a : K.F) := by
            apply (incl K).injective
            rw [incl_relNorm, map_mul]
            have h3 : algebraMap (𝓞 K.K) K.K (inclO K a) = incl K (a : K.F) := rfl
            rw [h3, tau_incl]
          rw [this]
          rfl)
      show normHatP K 𝔞 p (actA K 𝔞 p (dg p (basisF K) a) (dg p (basisA K 𝔞) y))
        = actN K 𝔞 p (mulF K p (dg p (basisF K) a) (dg p (basisF K) a))
          (normHatP K 𝔞 p (dg p (basisA K 𝔞) y))
      rw [actA_diag, h2, h1, mulF_diag, actN_diag]
  exact congrFun (congrFun this c) x

/-! ### Additivity and bounds -/

theorem actN_add_left (c c' : RF K p) (δ : NHatP K 𝔞 p) :
    actN K 𝔞 p (c + c') δ = actN K 𝔞 p c δ + actN K 𝔞 p c' δ := bilExt_add_left p _ _ _ _ _ _ _

theorem actN_add_right (c : RF K p) (δ δ' : NHatP K 𝔞 p) :
    actN K 𝔞 p c (δ + δ') = actN K 𝔞 p c δ + actN K 𝔞 p c δ' := bilExt_add_right p _ _ _ _ _ _ _

theorem actN_smul_left (s : ℤ_[p]) (c : RF K p) (δ : NHatP K 𝔞 p) :
    actN K 𝔞 p (s • c) δ = s • actN K 𝔞 p c δ := bilExt_smul_left p _ _ _ _ _ _ _

theorem actN_smul_right (s : ℤ_[p]) (c : RF K p) (δ : NHatP K 𝔞 p) :
    actN K 𝔞 p c (s • δ) = s • actN K 𝔞 p c δ := bilExt_smul_right p _ _ _ _ _ _ _

theorem actA_add_left (c c' : RF K p) (x : AHatP K 𝔞 p) :
    actA K 𝔞 p (c + c') x = actA K 𝔞 p c x + actA K 𝔞 p c' x := bilExt_add_left p _ _ _ _ _ _ _

theorem actA_add_right (c : RF K p) (x x' : AHatP K 𝔞 p) :
    actA K 𝔞 p c (x + x') = actA K 𝔞 p c x + actA K 𝔞 p c x' := bilExt_add_right p _ _ _ _ _ _ _

theorem actA_smul_left (s : ℤ_[p]) (c : RF K p) (x : AHatP K 𝔞 p) :
    actA K 𝔞 p (s • c) x = s • actA K 𝔞 p c x := bilExt_smul_left p _ _ _ _ _ _ _

theorem actA_smul_right (s : ℤ_[p]) (c : RF K p) (x : AHatP K 𝔞 p) :
    actA K 𝔞 p c (s • x) = s • actA K 𝔞 p c x := bilExt_smul_right p _ _ _ _ _ _ _

theorem mulF_add_left (x x' y : RF K p) :
    mulF K p (x + x') y = mulF K p x y + mulF K p x' y := bilExt_add_left p _ _ _ _ _ _ _

theorem mulF_add_right (x y y' : RF K p) :
    mulF K p x (y + y') = mulF K p x y + mulF K p x y' := bilExt_add_right p _ _ _ _ _ _ _

theorem mulF_sub_left (x x' y : RF K p) :
    mulF K p (x - x') y = mulF K p x y - mulF K p x' y := bilExt_sub_left p _ _ _ _ _ _ _

theorem mulF_sub_right (x y y' : RF K p) :
    mulF K p x (y - y') = mulF K p x y - mulF K p x y' := bilExt_sub_right p _ _ _ _ _ _ _

theorem mulF_smul_left (s : ℤ_[p]) (x y : RF K p) :
    mulF K p (s • x) y = s • mulF K p x y := bilExt_smul_left p _ _ _ _ _ _ _

theorem mulF_smul_right (s : ℤ_[p]) (x y : RF K p) :
    mulF K p x (s • y) = s • mulF K p x y := bilExt_smul_right p _ _ _ _ _ _ _

theorem norm_mulF_le (x y : RF K p) : ‖mulF K p x y‖ ≤ ‖x‖ * ‖y‖ := norm_bilExt_le p _ _ _ _ _ _

/-! ### Squares and units of `𝒪_{F,p}` -/

/-- `1 + 4π e` is the square of `1 + 2π y` in `𝒪_{F,p}`, for `π ∈ pℤ_p`. -/
theorem exists_sq_eq (π : ℤ_[p]) (hπ : ‖π‖ < 1) (e : RF K p) :
    ∃ y : RF K p, mulF K p (oneF K p + (2 * π) • y) (oneF K p + (2 * π) • y)
      = oneF K p + (4 * π) • e := by
  obtain ⟨y, hy⟩ := exists_add_smul_eq p π hπ (fun y => mulF K p y y) (fun y y' => by
    have h : mulF K p y y - mulF K p y' y' = mulF K p (y - y') (y + y') := by
      rw [mulF_sub_left, mulF_add_right, mulF_add_right, mulF_comm K p y' y]
      abel
    rw [h]
    calc ‖mulF K p (y - y') (y + y')‖ ≤ ‖y - y'‖ * ‖y + y'‖ := norm_mulF_le K p _ _
      _ ≤ ‖y - y'‖ * 1 := mul_le_mul_of_nonneg_left (norm_le_one_pi p _) (norm_nonneg _)
      _ = ‖y - y'‖ := mul_one _) e
  refine ⟨y, ?_⟩
  rw [mulF_add_left, mulF_add_right, mulF_add_right, oneF_mulF, oneF_mulF, mulF_smul_left,
    mulF_smul_left, mulF_smul_right, mulF_oneF, ← hy]
  module

/-- `1 + π e` is a unit of `𝒪_{F,p}`, for `π ∈ pℤ_p`. -/
theorem exists_inv (π : ℤ_[p]) (hπ : ‖π‖ < 1) (e : RF K p) :
    ∃ h : RF K p, mulF K p h (oneF K p + π • e) = oneF K p := by
  obtain ⟨h, hh⟩ := exists_add_smul_eq p π hπ (fun h => mulF K p h e) (fun y y' => by
    rw [← mulF_sub_left]
    calc ‖mulF K p (y - y') e‖ ≤ ‖y - y'‖ * ‖e‖ := norm_mulF_le K p _ _
      _ ≤ ‖y - y'‖ * 1 := mul_le_mul_of_nonneg_left (norm_le_one_pi p _) (norm_nonneg _)
      _ = ‖y - y'‖ := mul_one _) (oneF K p)
  refine ⟨h, ?_⟩
  rw [mulF_add_right, mulF_oneF, mulF_smul_right]
  exact hh

end
end Loc
end PartIV
end ArithmeticRigidity
