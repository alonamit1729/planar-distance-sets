/-
# Part IV, Proposition `nc:prop:F`, Step 1 (local part): the ring `𝒪_{K,p}` as a `CommRing`,
and Hilbert 90 with precision

Paper: `hexagon/part4.tex`, lines 2572-2582 (Step 1 of the proof of `nc:prop:F`: weak
approximation and Hilbert 90 at the places above `M`).

The coordinate model `Loc.RK K p = 𝒪_K ⊗ ℤ_p` of `LocRingK.lean` has its multiplication as a
function `mulK`; the type itself is a function type and carries the pointwise ring structure.
Here: a type synonym `Rr K p` with the `CommRing` structure of `mulK`, so that `ring` and
`linear_combination` are available, the conjugation `conjR` as a ring homomorphism, the diagonal
`dgR : 𝒪_K →+* Rr`, the element `PP = p`, and

* `h90_abs` (any commutative ring with an involution): **Hilbert 90 with precision**. If
  `x w = t` with `t` regular, `x - a σ(x) = q t e` and `1 - q e w` is a unit, then there is `a'`
  with `a' σ(a') = 1`, `a' σ(x) = x` and `a' - a ∈ q R`. (The norm of `a` is not used.)
* `exists_inv_one_sub`: `1 - p z` is a unit of `𝒪_{K,p}`.
* `exists_dg_approx`: `𝒪_K` is dense in `𝒪_{K,p}`, in the form `α = a + p^N e`.

No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFXKappa
import ArithmeticRigidity.PartIV.PFOLocal
import ArithmeticRigidity.PartIV.PFUDual

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace KDL

open PartIII Loc FibAd

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance] numberField_K numberField_F

/-! ## Hilbert 90 with precision, abstractly -/

/-- **Hilbert 90 with precision.** In a commutative ring with an involution `σ`: if `x w = t`
with `t` regular, `x ≡ a σ(x)` modulo `q t`, and `1 - q e w` is invertible (`e` the quotient),
then `x = a' σ(x)` with `a'` of norm one and `a' ≡ a` modulo `q`. -/
theorem h90_abs {R : Type*} [CommRing R] (σ : R →+* R) (hσ : ∀ z, σ (σ z) = z)
    {a x w e q t η : R} (hreg : ∀ z, z * t = 0 → z = 0) (hxw : x * w = t)
    (hcong : x - a * σ x = q * t * e) (hη : (1 - q * e * w) * η = 1) :
    ∃ a' : R, a' * σ a' = 1 ∧ a' * σ x = x ∧ a' - a = q * (a * η * e * w) := by
  have h2 : a * η * σ x = x := by
    linear_combination (-η) * hcong + (η * q * e) * hxw + x * hη
  refine ⟨a * η, ?_, h2, by linear_combination a * hη⟩
  have h3 : σ (a * η) * x = σ x := by
    have := congrArg σ h2
    rwa [map_mul, hσ] at this
  have h4 : (a * η * σ (a * η) - 1) * t = 0 := by
    rw [← hxw]
    linear_combination (a * η * w) * h3 + w * h2
  exact sub_eq_zero.1 (hreg _ h4)

variable (K : CField) (p : ℕ) [hp : Fact p.Prime]

/-! ## The ring -/

/-- `𝒪_{K,p}` (`Loc.RK K p`) as a type of its own, with the ring structure of `Loc.mulK`. -/
def Rr : Type := RK K p

instance : AddCommGroup (Rr K p) := inferInstanceAs (AddCommGroup (IdxK K → ℤ_[p]))

instance : Module ℤ_[p] (Rr K p) := inferInstanceAs (Module ℤ_[p] (IdxK K → ℤ_[p]))

instance : CommRing (Rr K p) :=
  { (inferInstance : AddCommGroup (Rr K p)) with
    mul := mulK K p
    one := oneK K p
    left_distrib := mulK_add_right K p
    right_distrib := mulK_add_left K p
    zero_mul := fun x => bilExt_zero_left p _ _ _ _ x
    mul_zero := fun x => bilExt_zero_right p _ _ _ _ x
    mul_assoc := mulK_assoc K p
    one_mul := oneK_mulK K p
    mul_one := mulK_oneK K p
    mul_comm := mulK_comm K p }

variable {K p}

/-- An element of `Loc.RK K p` as an element of the ring. -/
def toR (x : RK K p) : Rr K p := x

/-- An element of the ring as an element of `Loc.RK K p`. -/
def ofR (x : Rr K p) : RK K p := x

theorem mul_def (x y : Rr K p) : x * y = toR (mulK K p (ofR x) (ofR y)) := rfl

theorem one_def : (1 : Rr K p) = oneK K p := rfl

theorem smul_mul' (c : ℤ_[p]) (x y : Rr K p) : (c • x) * y = c • (x * y) :=
  mulK_smul_left K p c x y

theorem mul_smul' (c : ℤ_[p]) (x y : Rr K p) : x * (c • y) = c • (x * y) :=
  mulK_smul_right K p c x y

variable (K p)

/-- The element `p` of `𝒪_{K,p}`. -/
def PP : Rr K p := (p : ℤ_[p]) • (1 : Rr K p)

variable {K p}

theorem PP_pow (k : ℕ) : (PP K p) ^ k = ((p : ℤ_[p]) ^ k) • (1 : Rr K p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, PP, smul_mul', mul_smul', mul_one, smul_smul, pow_succ]

theorem PP_pow_mul (k : ℕ) (z : Rr K p) : (PP K p) ^ k * z = ((p : ℤ_[p]) ^ k) • z := by
  rw [PP_pow, smul_mul', one_mul]

theorem PP_pow_regular (k : ℕ) (z : Rr K p) (h : z * (PP K p) ^ k = 0) : z = 0 := by
  rw [mul_comm, PP_pow_mul] at h
  exact smul_right_injective_pi p (pow_ne_zero k (p_ne_zero p)) (h.trans (smul_zero _).symm)

/-! ## The diagonal and the conjugation -/

variable (K p)

/-- The diagonal `𝒪_K → 𝒪_{K,p}` as a ring homomorphism. -/
def dgR : 𝓞 K.K →+* Rr K p where
  toFun a := dg p (basisK K) a
  map_one' := rfl
  map_mul' a b := (mulK_diag K p a b).symm
  map_zero' := dg_zero p _
  map_add' a b := dg_add p _ a b

variable {K p}

theorem dgR_apply (a : 𝓞 K.K) : dgR K p a = dg p (basisK K) a := rfl

theorem dgR_injective : Function.Injective (dgR K p) := dg_injective p (basisK K)

theorem dgR_natCast (m : ℕ) : dgR K p (m : 𝓞 K.K) = (m : ℤ_[p]) • (1 : Rr K p) := by
  have h : (m : 𝓞 K.K) = (m : ℤ) • (1 : 𝓞 K.K) := by simp
  rw [h, dgR_apply, dg_zsmul]
  norm_cast

theorem dgR_p_pow (k : ℕ) : dgR K p ((p : 𝓞 K.K) ^ k) = (PP K p) ^ k := by
  rw [map_pow, dgR_natCast]; rfl

theorem tauO_tauO (a : 𝓞 K.K) : tauO K (tauO K a) = a := by
  apply RingOfIntegers.ext
  rw [coe_tauO, coe_tauO, tau_tau]

theorem conjK_mulK (x y : RK K p) :
    conjK K p (mulK K p x y) = mulK K p (conjK K p x) (conjK K p y) := by
  have := ext_dense₂ p (basisK K) (basisK K) (f := fun x y => conjK K p (mulK K p x y))
    (g := fun x y => mulK K p (conjK K p x) (conjK K p y))
    ((continuous_conjK K p).comp (cont_mulK K p continuous_fst continuous_snd))
    (cont_mulK K p ((continuous_conjK K p).comp continuous_fst)
      ((continuous_conjK K p).comp continuous_snd)) fun a b => by
      simp only [mulK_diag, conjK_diag, map_mul]
  exact congrFun (congrFun this x) y

theorem conjK_conjK (x : RK K p) : conjK K p (conjK K p x) = x := by
  have := ext_dense₁ p (basisK K) (f := fun x => conjK K p (conjK K p x)) (g := fun x => x)
    ((continuous_conjK K p).comp (continuous_conjK K p)) continuous_id fun a => by
      simp only [conjK_diag, tauO_tauO]
  exact congrFun this x

variable (K p)

/-- The conjugation of `𝒪_{K,p}` as a ring homomorphism. -/
def conjR : Rr K p →+* Rr K p where
  toFun := conjK K p
  map_one' := by
    show conjK K p (dg p (basisK K) 1) = dg p (basisK K) 1
    rw [conjK_diag, map_one]
  map_mul' := conjK_mulK
  map_zero' := by
    have := linExt_smul p (basisK K) (basisK K) (tauO K).toAddMonoidHom.toIntLinearMap 0 0
    rw [zero_smul, zero_smul] at this
    exact this
  map_add' := linExt_add p _ _ _

variable {K p}

theorem conjR_apply (x : Rr K p) : conjR K p x = conjK K p x := rfl

theorem conjR_conjR (x : Rr K p) : conjR K p (conjR K p x) = x := conjK_conjK x

theorem conjR_dgR (a : 𝓞 K.K) : conjR K p (dgR K p a) = dgR K p (tauO K a) := conjK_diag K p a

theorem conjR_smul (c : ℤ_[p]) (x : Rr K p) : conjR K p (c • x) = c • conjR K p x :=
  linExt_smul p _ _ _ c x

theorem conjR_PP : conjR K p (PP K p) = PP K p := by
  rw [PP, conjR_smul, map_one]

/-! ## Units `1 - p z` -/

theorem exists_inv_RK (z : RK K p) :
    ∃ y : RK K p, y + (p : ℤ_[p]) • mulK K p y z = oneK K p :=
  exists_add_smul_eq p (p : ℤ_[p]) (norm_p_lt_one p)
    (fun y : RK K p => mulK K p y z) (fun y y' => by
      have : mulK K p y z - mulK K p y' z = mulK K p (y - y') z :=
        (bilExt_sub_left p _ _ _ _ y y' z).symm
      rw [this]
      calc ‖mulK K p (y - y') z‖ ≤ ‖y - y'‖ * ‖z‖ := norm_bilExt_le p _ _ _ _ _ _
        _ ≤ ‖y - y'‖ * 1 := mul_le_mul_of_nonneg_left (norm_le_one_pi p _) (norm_nonneg _)
        _ = ‖y - y'‖ := mul_one _) (oneK K p)

theorem exists_inv_one_sub (z : Rr K p) : ∃ η : Rr K p, (1 - PP K p * z) * η = 1 := by
  obtain ⟨y', hy⟩ := exists_inv_RK (K := K) (p := p) (ofR (-z))
  generalize hy' : toR y' = y
  have hy : ofR y + (p : ℤ_[p]) • mulK K p (ofR y) (ofR (-z)) = oneK K p := by rw [← hy']; exact hy
  refine ⟨y, ?_⟩
  have h1 : y + (p : ℤ_[p]) • (y * (-z)) = 1 := hy
  have h2 : (p : ℤ_[p]) • (y * (-z)) = PP K p * (y * (-z)) := by
    unfold PP
    rw [smul_mul', one_mul]
  rw [h2] at h1
  linear_combination h1

/-! ## Congruences modulo `p^N` and density -/

theorem exists_eq_pow_smul {ι : Type*} [Fintype ι] {z : ι → ℤ_[p]} {N : ℕ}
    (h : ‖z‖ ≤ (p : ℝ) ^ (-(N : ℤ))) : ∃ e : ι → ℤ_[p], z = ((p : ℤ_[p]) ^ N) • e := by
  have h1 : ∀ i, ∃ c : ℤ_[p], z i = (p : ℤ_[p]) ^ N * c := by
    intro i
    have h2 : ‖z i‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := (norm_le_pi_norm z i).trans h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h2)
    exact ⟨c, by rw [← hc, mul_comm]⟩
  choose e he using h1
  exact ⟨e, funext fun i => by rw [he i]; rfl⟩

theorem norm_pow_smul_le {ι : Type*} [Fintype ι] (e : ι → ℤ_[p]) (N : ℕ) :
    ‖((p : ℤ_[p]) ^ N) • e‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2
    (Ideal.mem_span_singleton'.2 ⟨e i, mul_comm _ _⟩)

/-- `𝒪_K` is dense in `𝒪_{K,p}`. -/
theorem exists_dg_approx (a : Rr K p) (N : ℕ) :
    ∃ (α : 𝓞 K.K) (e : Rr K p), dgR K p α = a + (PP K p) ^ N * e := by
  have hε : (0 : ℝ) < (p : ℝ) ^ (-(N : ℤ)) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 K.K, ‖dg p (basisK K) α - ofR a‖ < (p : ℝ) ^ (-(N : ℤ)) := by
    obtain ⟨α, hα⟩ := (denseRange_dg p (basisK K)).exists_dist_lt (ofR a) hε
    rw [dist_comm, dist_eq_norm] at hα
    exact ⟨α, hα⟩
  obtain ⟨e, he⟩ := exists_eq_pow_smul hα.le
  refine ⟨α, toR e, ?_⟩
  rw [PP_pow_mul]
  have : dgR K p α - a = ((p : ℤ_[p]) ^ N) • toR e := he
  rw [← this]; abel

end
end KDL
end PartIV
end ArithmeticRigidity
