/-
Part IV, Section `nc:sub:packing`: proof of Theorem `nc:thm:packing` (`Reg.PackingCovolume`).

The paper packs translates of a set `V` in the group `K¹_ℝ` with its Haar measure (Lemma
`nc:lem:vol`). Here `K¹_ℝ` is replaced by the real vector space `ℝ^I` of logarithms and
arguments, `I = Fix ⊕ (S_real ⊕ (S_cx ⊕ S_cx))`:
`θ_w` (argument at a fixed place), `log|σ u|` (real `σ ∈ S`), and `(log|σ u|, arg σ u)`
(complex `σ ∈ S`); a unit `u ∈ U¹₊` is *represented* by the vectors `p` with `Ex p = uval u`
(`Rep p u`). The lattice `Γ₀` spanned by representatives of a basis of `U¹₊` modulo torsion
and by `2π e_i` (angle coordinates) has covolume `(2π)^{e+s} 2^{-s} covol(Λ'₊)`, and
Blichfeldt's theorem (Mathlib) is applied to the union of the translates of `V` by
representatives of the roots of unity in `U¹₊`. The set `V` is open (strict inequalities), so
that no limit `α' → α` is needed. For `l ≥ 1` the positive units `U¹₊` are used, with
Lemma `nc:lem:plus` (a).

* `avoid_pack`, `key_avoid` : Lemma `nc:lem:avoid` in these coordinates: no unit `u ≠ 1` of
  `U¹₊` is represented in `V - V`.
* `abs_det_rowI`, `volume_fundamentalDomain_rowBasis` : the covolume of `Γ₀`.
* `volume_Vset` : the volume of `V`, `(2α)^e (2c)^l (π b²)^s` (Lemma `nc:lem:vol`).
* `card_mul_le_covolume` : `|T| (α/π)^e c^l b^{2s} ≤ covol(Λ'₊)` for a set `T` of roots of
  unity in `U¹₊`.
* `packingCovolume` : **Theorem `nc:thm:packing`** (`Reg.PackingCovolume`); for `l ≥ 1` with
  `T = {1}`, `w_K = 2` and Lemma `nc:lem:plus` (a), for `l = 0` with `T` all roots of unity.
* `packingRegulator` : the statement `NonCM.PackingRegulator` of `GapNonCM.lean`.

No `sorry`. ISSUES: none.
-/
import Mathlib
import ArithmeticRigidity.PartIII.RegMinkowski
import ArithmeticRigidity.PartIII.RegPacking

open NumberField NumberField.InfinitePlace NumberField.Units MeasureTheory

namespace ArithmeticRigidity
namespace PartIII
namespace Reg

attribute [local instance] numberField_K numberField_F
attribute [local instance] Classical.propDecidable

/-! ## Inequalities -/

theorem cosh_sub_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x - x ^ 2 / 2 ≤ Real.cosh y - y ^ 2 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.cosh t - t ^ 2 / 2) (Real.sinh t - t) t := by
    intro t
    have h := (Real.hasDerivAt_cosh t).sub ((hasDerivAt_pow 2 t).div_const 2)
    convert h using 1
    ring
  have hmono : MonotoneOn (fun t => Real.cosh t - t ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    linarith [Real.self_le_sinh_iff.2 (le_of_lt ht)]
  exact hmono hx (hx.trans hxy) hxy

/-- `cosh a - cos φ ≤ cosh √(a² + φ²) - 1`. -/
theorem cosh_sub_cos_le (a φ : ℝ) :
    Real.cosh a - Real.cos φ ≤ Real.cosh (Real.sqrt (a ^ 2 + φ ^ 2)) - 1 := by
  have h0 : 0 ≤ a ^ 2 + φ ^ 2 := by positivity
  have h1 : |a| ≤ Real.sqrt (a ^ 2 + φ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg φ])
  have h2 := cosh_sub_sq_mono (abs_nonneg a) h1
  rw [Real.sq_sqrt h0, Real.cosh_abs, sq_abs] at h2
  have h3 := Real.one_sub_sq_div_two_le_cos (x := φ)
  linarith

theorem two_cosh_sub_two (ρ : ℝ) : 2 * Real.cosh ρ - 2 = (2 * Real.sinh (ρ / 2)) ^ 2 := by
  have h1 := Real.cosh_two_mul (ρ / 2)
  have h2 := Real.cosh_sq (ρ / 2)
  rw [show 2 * (ρ / 2) = ρ by ring] at h1
  nlinarith

theorem norm_exp_sub_one_sq (z : ℂ) :
    ‖Complex.exp z - 1‖ ^ 2 =
      Real.exp z.re * (2 * Real.cosh z.re - 2 * Real.cos z.im) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_re,
    Complex.exp_im, Complex.one_re, Complex.one_im, Real.cosh_eq, Real.exp_neg]
  have hE : Real.exp z.re ≠ 0 := (Real.exp_pos _).ne'
  have hs := Real.sin_sq_add_cos_sq z.im
  field_simp
  nlinarith

theorem norm_exp_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
  rw [norm_exp_sub_one_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, Real.exp_zero, Real.cosh_zero, Complex.mul_im,
    add_zero, one_mul]
  have h1 := Real.cos_two_mul (θ / 2)
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1
  nlinarith

theorem sin_half_sq_lt {θ α : ℝ} (hα' : α ≤ Real.pi / 2) (h : |θ| < 2 * α) :
    (2 * Real.sin (θ / 2)) ^ 2 < (2 * Real.sin α) ^ 2 := by
  have e : (2 * Real.sin (θ / 2)) ^ 2 = (2 * Real.sin (|θ| / 2)) ^ 2 := by
    rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, neg_div, Real.sin_neg]; ring
  rw [e]
  have h0 : 0 ≤ Real.sin (|θ| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [abs_nonneg θ, Real.pi_pos])
  have h1 : Real.sin (|θ| / 2) < Real.sin α :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg θ, Real.pi_pos]) hα'
      (by linarith)
  exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)

theorem eq_zero_of_exp_I_eq_one {θ : ℝ} (h : Complex.exp (θ * Complex.I) = 1)
    (hθ : |θ| < 2 * Real.pi) : θ = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h1 : θ = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hπ := Real.pi_pos
  have h2 : |(n : ℝ)| < 1 := by
    rw [h1, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hθ
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have h3 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [h1, h3]; simp

/-! ## Logarithms and arguments: the space `ℝ^I` -/

variable (K : CField)

/-- The index set of the coordinates: arguments at the fixed places, logarithms at the real
places of `S`, logarithms and arguments at the complex places of `S`. -/
abbrev IX : Type := {w : InfinitePlace K.K // IsFix w} ⊕ (SRe K ⊕ (SCx K ⊕ SCx K))

variable {K}

/-- The exponential of a vector of logarithms and arguments. -/
noncomputable def Ex (p : IX K → ℝ) : IX K → ℂ
  | Sum.inl w => Complex.exp (p (Sum.inl w) * Complex.I)
  | Sum.inr (Sum.inl σ) => Complex.exp (p (Sum.inr (Sum.inl σ)))
  | Sum.inr (Sum.inr (Sum.inl σ)) => Complex.exp (p (Sum.inr (Sum.inr (Sum.inl σ))) +
      p (Sum.inr (Sum.inr (Sum.inr σ))) * Complex.I)
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

/-- The values of a unit at the places. -/
noncomputable def uval (u : (𝓞 K.K)ˣ) : IX K → ℂ
  | Sum.inl w => w.1.embedding ((u : 𝓞 K.K) : K.K)
  | Sum.inr (Sum.inl σ) => ((σ.1.1 ((u : 𝓞 K.K) : K.K) : ℝ) : ℂ)
  | Sum.inr (Sum.inr (Sum.inl σ)) => σ.1.1.embedding ((u : 𝓞 K.K) : K.K)
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

/-- The vector `p` represents the unit `u`. -/
def Rep (p : IX K → ℝ) (u : (𝓞 K.K)ˣ) : Prop := Ex p = uval u

theorem Ex_ne_zero (p : IX K → ℝ) (i : IX K) : Ex p i ≠ 0 := by
  rcases i with w | σ | σ | σ <;> simp [Ex, Complex.exp_ne_zero]

theorem Ex_add (p q : IX K → ℝ) : Ex (p + q) = Ex p * Ex q := by
  funext i
  rcases i with w | σ | σ | σ
  · simp only [Ex, Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
  · simp only [Ex, Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, Complex.exp_add]
  · simp only [Ex, Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, ← Complex.exp_add]
    congr 1; ring
  · simp [Ex]

theorem Ex_zero : Ex (0 : IX K → ℝ) = 1 := by
  funext i
  rcases i with w | σ | σ | σ <;> simp [Ex]

theorem uval_mul (u v : (𝓞 K.K)ˣ) : uval (u * v) = uval u * uval v := by
  funext i
  rcases i with w | σ | σ | σ <;> simp [uval]

theorem uval_one : uval (1 : (𝓞 K.K)ˣ) = (1 : IX K → ℂ) := by
  funext i
  rcases i with w | σ | σ | σ <;> simp [uval]

theorem uval_injective : Function.Injective (uval : (𝓞 K.K)ˣ → IX K → ℂ) := by
  intro u v h
  have h1 := congrFun h (Sum.inl ⟨w₁ K, isFix_w₁⟩)
  have h2 : ((u : 𝓞 K.K) : K.K) = ((v : 𝓞 K.K) : K.K) := (w₁ K).embedding.injective h1
  exact Units.ext (RingOfIntegers.ext h2)

theorem Rep.zero : Rep (0 : IX K → ℝ) 1 := by rw [Rep, Ex_zero, uval_one]

theorem Rep.add {p q : IX K → ℝ} {u v : (𝓞 K.K)ˣ} (hp : Rep p u) (hq : Rep q v) :
    Rep (p + q) (u * v) := by
  rw [Rep, Ex_add, uval_mul, hp, hq]

theorem Rep.sub {p q : IX K → ℝ} {u v : (𝓞 K.K)ˣ} (hp : Rep p u) (hq : Rep q v) :
    Rep (p - q) (u * v⁻¹) := by
  have h1 : Ex (p - q) * Ex q = uval (u * v⁻¹) * Ex q := by
    rw [← Ex_add, sub_add_cancel, hq, ← uval_mul, inv_mul_cancel_right, hp]
  funext i
  exact mul_right_cancel₀ (Ex_ne_zero q i) (congrFun h1 i)

theorem Rep.neg {p : IX K → ℝ} {u : (𝓞 K.K)ˣ} (hp : Rep p u) : Rep (-p) u⁻¹ := by
  have := Rep.sub Rep.zero hp
  rwa [zero_sub, one_mul] at this

theorem Rep.unique {p : IX K → ℝ} {u v : (𝓞 K.K)ˣ} (hp : Rep p u) (hq : Rep p v) : u = v :=
  uval_injective (hp.symm.trans hq)

theorem Rep.log_real {p : IX K → ℝ} {u : (𝓞 K.K)ˣ} (hp : Rep p u) (σ : SRe K) :
    p (Sum.inr (Sum.inl σ)) = Real.log (σ.1.1 ((u : 𝓞 K.K) : K.K)) := by
  have h := congrFun hp (Sum.inr (Sum.inl σ))
  simp only [Ex, uval] at h
  rw [← Complex.ofReal_exp] at h
  rw [← Complex.ofReal_injective h, Real.log_exp]

theorem Rep.log_cx {p : IX K → ℝ} {u : (𝓞 K.K)ˣ} (hp : Rep p u) (σ : SCx K) :
    p (Sum.inr (Sum.inr (Sum.inl σ))) = Real.log (σ.1.1 ((u : 𝓞 K.K) : K.K)) := by
  have h := congrFun hp (Sum.inr (Sum.inr (Sum.inl σ)))
  simp only [Ex, uval] at h
  have h2 := congrArg norm h
  rw [Complex.norm_exp, norm_embedding_eq] at h2
  rw [← h2]
  simp

/-- A vector that represents `1` and has small angle coordinates is `0`. -/
theorem Rep.eq_zero {p : IX K → ℝ} (hp : Rep p 1)
    (h1 : ∀ w, |p (Sum.inl w)| < 2 * Real.pi)
    (h3 : ∀ σ : SCx K, |p (Sum.inr (Sum.inr (Sum.inr σ)))| < 2 * Real.pi) : p = 0 := by
  have ha : ∀ σ : SCx K, p (Sum.inr (Sum.inr (Sum.inl σ))) = 0 := by
    intro σ; rw [hp.log_cx σ]; simp
  funext i
  rcases i with w | σ | σ | σ
  · have h := congrFun hp (Sum.inl w)
    simp only [Ex, uval, Units.val_one, map_one] at h
    exact eq_zero_of_exp_I_eq_one h (h1 w)
  · rw [hp.log_real σ]; simp
  · exact ha σ
  · have h := congrFun hp (Sum.inr (Sum.inr (Sum.inl σ)))
    simp only [Ex, uval, Units.val_one, map_one, ha σ, Complex.ofReal_zero, zero_add] at h
    exact eq_zero_of_exp_I_eq_one h (h3 σ)

/-! ## Avoidance -/

theorem pair_eq {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) (σ : SPl K) :
    σ.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1 * tw σ.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1) =
      (σ.1 (((u : 𝓞 K.K) : K.K) - 1) ^ 2 / σ.1 ((u : 𝓞 K.K) : K.K)) ^ mult σ.1 := by
  rw [mult_tw (not_isFix_of_inS σ.2)]
  have hr : 0 < σ.1 ((u : 𝓞 K.K) : K.K) := Units.pos_at_place _ _
  have h1 := tw_sub_one hu σ.1
  have htw : tw σ.1 (((u : 𝓞 K.K) : K.K) - 1) =
      σ.1 (((u : 𝓞 K.K) : K.K) - 1) / σ.1 ((u : 𝓞 K.K) : K.K) := by
    rw [eq_div_iff hr.ne', h1]
  rw [htw, ← mul_pow, ← mul_div_assoc, sq]

/-- **Lemma `nc:lem:avoid` in coordinates**, as used in the proof of Theorem
`nc:thm:packing`: a unit `u ≠ 1` of `U¹₊` has no representative in the difference set `V - V`. -/
theorem avoid_pack {u : (𝓞 K.K)ˣ} (hu : u ∈ U1plus K) (hne : u ≠ 1) {p : IX K → ℝ}
    (hp : Rep p u) {α c b : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hc : 0 < c) (hb : 0 < b)
    (h1 : ∀ w, |p (Sum.inl w)| < 2 * α) (h2 : ∀ σ : SRe K, |p (Sum.inr (Sum.inl σ))| < c)
    (h3 : ∀ σ : SCx K, ‖(⟨p (Sum.inr (Sum.inr (Sum.inl σ))),
      p (Sum.inr (Sum.inr (Sum.inr σ)))⟩ : ℂ)‖ < 2 * b)
    (hcond : (2 * Real.sin α) ^ sigE K * (2 * Real.sinh (c / 2)) ^ sigL K *
      (2 * Real.sinh b) ^ (2 * sigS K) ≤ 1) : False := by
  have hN := NonCM.one_le_prod_sub_one K.K u hne
  rw [prod_places K (fun w => w (((u : 𝓞 K.K) : K.K) - 1) ^ mult w),
    ← Fintype.prod_subtype_mul_prod_subtype (fun σ : SPl K => IsReal σ.1)] at hN
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hshc : 0 < Real.sinh (c / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hshb : 0 < Real.sinh b := Real.sinh_pos_iff.2 hb
  -- the fixed places
  have hfix : ∀ w : {w : InfinitePlace K.K // IsFix w},
      w.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult w.1 < (2 * Real.sin α) ^ 2 := by
    intro w
    have h := congrFun hp (Sum.inl w)
    simp only [Ex, uval] at h
    rw [(mult_of_isFix w.2).1, ← norm_embedding_eq, map_sub, map_one, ← h, norm_exp_I_sub_one_sq]
    exact sin_half_sq_lt hα' (h1 w)
  have hF : ∏ w : {w : InfinitePlace K.K // IsFix w},
      w.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult w.1 < ((2 * Real.sin α) ^ 2) ^ sigE K := by
    have hne' : (Finset.univ : Finset {w : InfinitePlace K.K // IsFix w}).Nonempty :=
      ⟨⟨w₁ K, isFix_w₁⟩, Finset.mem_univ _⟩
    by_cases hz : ∃ w : {w : InfinitePlace K.K // IsFix w},
        w.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult w.1 = 0
    · obtain ⟨w, hw⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ w) hw]
      positivity
    · push Not at hz
      have := Finset.prod_lt_prod₀ (s := Finset.univ)
        (fun w _ => lt_of_le_of_ne (by positivity) (hz w).symm) (fun w _ => (hfix w).le)
        ⟨⟨w₁ K, isFix_w₁⟩, Finset.mem_univ _, hfix _⟩
      rwa [Finset.prod_const, Finset.card_univ, card_Fix] at this
  -- the real places
  have hR : ∏ σ : SRe K, (σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1.1 *
      tw σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1.1)) ≤
        ((2 * Real.sinh (c / 2)) ^ 2) ^ sigL K := by
    rw [← card_SRe K, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun σ _ => by positivity) fun σ _ => ?_
    refine (pair_le hu σ.1).trans ?_
    have hx : pos K (Additive.ofMul u) σ.1 = p (Sum.inr (Sum.inl σ)) := by
      rw [hp.log_real σ, pos_apply]
      simp [mult, σ.2]
    unfold gfac
    rw [if_pos σ.2, hx]
    refine pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.2 (by positivity)))
      (mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.2 ?_) zero_le_two) 2
    linarith [h2 σ]
  -- the complex places
  have hC : ∏ σ : SCx K, (σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1.1 *
      tw σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1.1)) ≤
        (((2 * Real.sinh b) ^ 2) ^ 2) ^ sigS K := by
    rw [← card_SCx K, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun σ _ => by positivity) fun σ _ => ?_
    rw [pair_eq hu.1 σ.1, show mult σ.1.1 = 2 by simp [mult, σ.2]]
    have h := congrFun hp (Sum.inr (Sum.inr (Sum.inl σ)))
    simp only [Ex, uval] at h
    set z : ℂ := ⟨p (Sum.inr (Sum.inr (Sum.inl σ))), p (Sum.inr (Sum.inr (Sum.inr σ)))⟩ with hz
    have hze : Complex.exp z = σ.1.1.embedding ((u : 𝓞 K.K) : K.K) := by
      rw [← h, hz]
      congr 1
      apply Complex.ext <;> simp
    have hr : σ.1.1 ((u : 𝓞 K.K) : K.K) = Real.exp z.re := by
      rw [← norm_embedding_eq, ← hze, Complex.norm_exp]
    have hq : σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ 2 / σ.1.1 ((u : 𝓞 K.K) : K.K) =
        2 * Real.cosh z.re - 2 * Real.cos z.im := by
      rw [← norm_embedding_eq, map_sub, map_one, ← hze, norm_exp_sub_one_sq, hr,
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    have hρ : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
    have h5 := cosh_sub_cos_le z.re z.im
    rw [hρ] at h5
    have h6 := two_cosh_sub_two ‖z‖
    have h7 : (2 * Real.sinh (‖z‖ / 2)) ^ 2 ≤ (2 * Real.sinh b) ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.2 (by positivity)))
        (mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.2 ?_) zero_le_two) 2
      linarith [h3 σ]
    rw [hq]
    refine pow_le_pow_left₀ ?_ (by linarith) 2
    rw [← hq]; positivity
  -- conclusion
  set A := (2 * Real.sin α) ^ sigE K with hA
  set B := (2 * Real.sinh (c / 2)) ^ sigL K with hB
  set C := (2 * Real.sinh b) ^ (2 * sigS K) with hC'
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hC0 : 0 < C := by positivity
  have e1 : ((2 * Real.sin α) ^ 2) ^ sigE K = A ^ 2 := by
    rw [hA]; exact pow_right_comm _ _ _
  have e2 : ((2 * Real.sinh (c / 2)) ^ 2) ^ sigL K = B ^ 2 := by
    rw [hB]; exact pow_right_comm _ _ _
  have e3 : (((2 * Real.sinh b) ^ 2) ^ 2) ^ sigS K = C ^ 2 := by
    rw [hC', ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [e1] at hF; rw [e2] at hR; rw [e3] at hC
  have hP0 : 0 ≤ ∏ w : {w : InfinitePlace K.K // IsFix w},
      w.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult w.1 := Finset.prod_nonneg fun w _ => by positivity
  have hR0 : 0 ≤ ∏ σ : SRe K, (σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1.1 *
      tw σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1.1)) :=
    Finset.prod_nonneg fun σ _ => by positivity
  have hC0' : 0 ≤ ∏ σ : SCx K, (σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1.1 *
      tw σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1.1)) :=
    Finset.prod_nonneg fun σ _ => by positivity
  have hRC := mul_le_mul hR hC hC0' (by positivity)
  have hlt : (∏ w : {w : InfinitePlace K.K // IsFix w},
      w.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult w.1) * ((∏ σ : SRe K,
      (σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1.1 *
      tw σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1.1))) * ∏ σ : SCx K,
      (σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult σ.1.1 *
      tw σ.1.1 (((u : 𝓞 K.K) : K.K) - 1) ^ mult (tw σ.1.1))) < A ^ 2 * (B ^ 2 * C ^ 2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRC hP0)
      (mul_lt_mul_of_pos_right hF (by positivity))
  have hfin : A ^ 2 * (B ^ 2 * C ^ 2) ≤ 1 := by
    have : A ^ 2 * (B ^ 2 * C ^ 2) = (A * B * C) ^ 2 := by ring
    rw [this]
    exact pow_le_one₀ (by positivity) hcond
  linarith

variable (K)

/-! ## A basis of `U¹₊` modulo torsion and representatives -/

/-- A `ℤ`-basis of `Λ'₊`, indexed by `S`. -/
noncomputable def posBasisPlus : Module.Basis (SPl K) ℤ (posLatticePlus K) :=
  haveI := ZLattice.module_free ℝ (posLatticePlus K)
  haveI := ZLattice.module_finite ℝ (posLatticePlus K)
  (Module.Free.chooseBasis ℤ (posLatticePlus K)).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ,
      Module.finrank_fintype_fun_eq_card]))

theorem exists_unit_posBasisPlus (σ : SPl K) :
    ∃ u ∈ U1plus K, pos K (Additive.ofMul u) = (posBasisPlus K σ : SPl K → ℝ) :=
  mem_posLatticePlus.1 (posBasisPlus K σ).2

/-- Units of `U¹₊` whose images are the basis of `Λ'₊`. -/
noncomputable def vb (σ : SPl K) : (𝓞 K.K)ˣ := Classical.choose (exists_unit_posBasisPlus K σ)

theorem vb_mem (σ : SPl K) : vb K σ ∈ U1plus K :=
  (Classical.choose_spec (exists_unit_posBasisPlus K σ)).1

theorem pos_vb (σ : SPl K) : pos K (Additive.ofMul (vb K σ)) = (posBasisPlus K σ : SPl K → ℝ) :=
  (Classical.choose_spec (exists_unit_posBasisPlus K σ)).2

/-- The product of powers of the basis units. -/
noncomputable def vprod (n : SPl K → ℤ) : (𝓞 K.K)ˣ := ∏ σ, vb K σ ^ n σ

theorem vprod_mem (n : SPl K → ℤ) : vprod K n ∈ U1plus K :=
  Subgroup.prod_mem _ fun σ _ => Subgroup.zpow_mem _ (vb_mem K σ) _

theorem vprod_add (n m : SPl K → ℤ) : vprod K (n + m) = vprod K n * vprod K m := by
  simp only [vprod, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem vprod_neg (n : SPl K → ℤ) : vprod K (-n) = (vprod K n)⁻¹ := by
  simp only [vprod, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem vprod_zero : vprod K 0 = 1 := by simp [vprod]

theorem vprod_single (σ : SPl K) : vprod K (Pi.single σ 1) = vb K σ := by
  unfold vprod
  rw [Finset.prod_eq_single σ]
  · simp
  · intro τ _ h; simp [Pi.single_eq_of_ne h]
  · simp

/-- A product of powers of the basis units with trivial logarithms is `1`. -/
theorem vprod_eq_one {n : SPl K → ℤ} (h : pos K (Additive.ofMul (vprod K n)) = 0) :
    vprod K n = 1 := by
  have h1 : pos K (Additive.ofMul (vprod K n)) =
      ((∑ σ, n σ • posBasisPlus K σ : posLatticePlus K) : SPl K → ℝ) := by
    unfold vprod
    rw [ofMul_prod, map_sum]
    simp only [ofMul_zpow, map_zsmul, pos_vb]
    simp
  have h2 : (∑ σ, n σ • posBasisPlus K σ : posLatticePlus K) = 0 :=
    Subtype.ext (by rw [← h1, h]; rfl)
  have h3 := (Fintype.linearIndependent_iff.1 (posBasisPlus K).linearIndependent) n h2
  have : n = 0 := funext h3
  rw [this, vprod_zero]

variable {K}

/-- The standard representative of a unit: logarithms and principal arguments. -/
noncomputable def rep0 (u : (𝓞 K.K)ˣ) : IX K → ℝ
  | Sum.inl w => Complex.arg (w.1.embedding ((u : 𝓞 K.K) : K.K))
  | Sum.inr (Sum.inl σ) => Real.log (σ.1.1 ((u : 𝓞 K.K) : K.K))
  | Sum.inr (Sum.inr (Sum.inl σ)) => Real.log (σ.1.1 ((u : 𝓞 K.K) : K.K))
  | Sum.inr (Sum.inr (Sum.inr σ)) => Complex.arg (σ.1.1.embedding ((u : 𝓞 K.K) : K.K))

theorem rep_rep0 {u : (𝓞 K.K)ˣ} (hu : u ∈ U1 K) : Rep (rep0 u) u := by
  funext i
  rcases i with w | σ | σ | σ
  · simp only [Ex, uval, rep0]
    have h := Complex.norm_mul_exp_arg_mul_I (w.1.embedding ((u : 𝓞 K.K) : K.K))
    rw [norm_embedding_eq, place_eq_one_of_isFix hu w.2] at h
    simpa using h
  · simp only [Ex, uval, rep0]
    rw [← Complex.ofReal_exp, Real.exp_log (Units.pos_at_place _ _)]
  · simp only [Ex, uval, rep0]
    have h := Complex.norm_mul_exp_arg_mul_I (σ.1.1.embedding ((u : 𝓞 K.K) : K.K))
    rw [norm_embedding_eq] at h
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (Units.pos_at_place _ _)]
    exact h
  · rfl

/-- A vector with a single angle coordinate `2π` represents `1`. -/
theorem rep_two_pi_inl (w : {w : InfinitePlace K.K // IsFix w}) :
    Rep ((2 * Real.pi) • Pi.single (Sum.inl w) (1 : ℝ) : IX K → ℝ) 1 := by
  rw [Rep, uval_one]
  funext i
  rcases i with w' | σ | σ | σ
  · by_cases h : w' = w
    · subst h; simp [Ex, Complex.exp_two_pi_mul_I]
    · have : (Sum.inl w' : IX K) ≠ Sum.inl w := fun h' => h (Sum.inl.inj h')
      simp [Ex, Pi.single_eq_of_ne this]
  · simp [Ex]
  · simp [Ex]
  · simp [Ex]

theorem rep_two_pi_inr (τ : SCx K) :
    Rep ((2 * Real.pi) • Pi.single (Sum.inr (Sum.inr (Sum.inr τ))) (1 : ℝ) : IX K → ℝ) 1 := by
  rw [Rep, uval_one]
  funext i
  rcases i with w' | σ | σ | σ
  · simp [Ex]
  · simp [Ex]
  · by_cases h : σ = τ
    · subst h; simp [Ex, Complex.exp_two_pi_mul_I]
    · have : (Sum.inr (Sum.inr (Sum.inr σ)) : IX K) ≠ Sum.inr (Sum.inr (Sum.inr τ)) :=
        fun h' => h (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h')))
      simp [Ex, Pi.single_eq_of_ne this]
  · simp [Ex]

/-! ## The lattice `Γ₀` and its covolume -/

variable (K) in
/-- The angle coordinates. -/
abbrev Ang : Type := {w : InfinitePlace K.K // IsFix w} ⊕ SCx K

/-- The coordinate of the logarithm at `σ ∈ S`. -/
noncomputable def logIdx (σ : SPl K) : IX K :=
  if h : IsReal σ.1 then Sum.inr (Sum.inl ⟨σ, h⟩) else Sum.inr (Sum.inr (Sum.inl ⟨σ, h⟩))

/-- The coordinate of an angle. -/
def angIdx : Ang K → IX K
  | Sum.inl w => Sum.inl w
  | Sum.inr σ => Sum.inr (Sum.inr (Sum.inr σ))

/-- The coordinates, sorted into angles and logarithms. -/
noncomputable def eI : Ang K ⊕ SPl K ≃ IX K where
  toFun := Sum.elim angIdx logIdx
  invFun
    | Sum.inl w => Sum.inl (Sum.inl w)
    | Sum.inr (Sum.inl σ) => Sum.inr σ.1
    | Sum.inr (Sum.inr (Sum.inl σ)) => Sum.inr σ.1
    | Sum.inr (Sum.inr (Sum.inr σ)) => Sum.inl (Sum.inr σ)
  left_inv := by
    rintro ((w | σ) | σ)
    · rfl
    · rfl
    · by_cases h : IsReal σ.1 <;> simp [logIdx, h]
  right_inv := by
    rintro (w | σ | σ | σ)
    · rfl
    · simp [logIdx, σ.2]
    · simp [logIdx, σ.2]
    · rfl

theorem rep0_logIdx (u : (𝓞 K.K)ˣ) (σ : SPl K) :
    rep0 u (logIdx σ) = Real.log (σ.1 ((u : 𝓞 K.K) : K.K)) := by
  by_cases h : IsReal σ.1 <;> simp [logIdx, h, rep0]

/-- The generators of `Γ₀`: `2π e_a` for the angle coordinates and representatives of the
basis units. -/
noncomputable def rowA : Ang K ⊕ SPl K → IX K → ℝ
  | Sum.inl a => (2 * Real.pi) • Pi.single (angIdx a) (1 : ℝ)
  | Sum.inr σ => rep0 (vb K σ)

theorem rep_rowA (i : Ang K ⊕ SPl K) : ∃ n : SPl K → ℤ, Rep (rowA i) (vprod K n) := by
  rcases i with (w | τ) | σ
  · exact ⟨0, by rw [vprod_zero]; exact rep_two_pi_inl w⟩
  · exact ⟨0, by rw [vprod_zero]; exact rep_two_pi_inr τ⟩
  · exact ⟨Pi.single σ 1, by rw [vprod_single]; exact rep_rep0 (vb_mem K σ).1⟩

/-- The generators, indexed by the coordinates. -/
noncomputable def rowI (i : IX K) : IX K → ℝ := rowA (eI.symm i)

theorem prod_mult_SPl : ∏ σ : SPl K, (mult σ.1 : ℝ) = 2 ^ sigS K := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ : SPl K => IsReal σ.1)]
  have h1 : ∏ σ : {σ : SPl K // IsReal σ.1}, (mult σ.1.1 : ℝ) = 1 :=
    Finset.prod_eq_one fun σ _ => by simp [mult, σ.2]
  have h2 : ∏ σ : {σ : SPl K // ¬ IsReal σ.1}, (mult σ.1.1 : ℝ) = 2 ^ sigS K := by
    rw [← card_SCx K, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun σ _ => by simp [mult, σ.2]
  rw [h1, h2, one_mul]

theorem abs_det_rowI : |(Matrix.of (rowI (K := K))).det| =
    (2 * Real.pi) ^ (sigE K + sigS K) / 2 ^ sigS K * ZLattice.covolume (posLatticePlus K) := by
  have hM : (Matrix.of (rowI (K := K))).submatrix eI eI =
      Matrix.fromBlocks ((2 * Real.pi) • (1 : Matrix (Ang K) (Ang K) ℝ)) 0
        (Matrix.of fun σ a => rep0 (vb K σ) (angIdx a))
        (Matrix.of (Subtype.val ∘ posBasisPlus K) *
          Matrix.diagonal fun τ : SPl K => ((mult τ.1 : ℝ))⁻¹) := by
    ext i j
    rcases i with a | σ <;> rcases j with a' | τ
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, rowI, Equiv.symm_apply_apply, rowA,
        Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply]
      by_cases h : a = a'
      · subst h; simp [eI]
      · have : (eI (Sum.inl a') : IX K) ≠ angIdx a := fun h' =>
          h (Sum.inl.inj (eI.injective (h'.trans (rfl : angIdx a = eI (Sum.inl a))))).symm
        simp [h, Pi.single_eq_of_ne this]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, rowI, Equiv.symm_apply_apply, rowA,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Pi.smul_apply]
      have : (eI (Sum.inr τ) : IX K) ≠ angIdx a := fun h' =>
        Sum.inr_ne_inl (eI.injective (h'.trans (rfl : angIdx a = eI (Sum.inl a))))
      simp [Pi.single_eq_of_ne this]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, rowI, Equiv.symm_apply_apply, rowA,
        Matrix.fromBlocks_apply₂₁]
      rfl
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, rowI, Equiv.symm_apply_apply, rowA,
        Matrix.fromBlocks_apply₂₂, Matrix.mul_diagonal, Function.comp_apply]
      have h1 : (eI (Sum.inr τ) : IX K) = logIdx τ := rfl
      rw [h1, rep0_logIdx, ← pos_vb, pos_apply]
      have hm : (mult τ.1 : ℝ) ≠ 0 := by exact_mod_cast mult_ne_zero
      field_simp
  have hdet := Matrix.det_submatrix_equiv_self (eI (K := K)) (Matrix.of (rowI (K := K)))
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_mul,
    Matrix.det_diagonal, Finset.prod_inv_distrib, prod_mult_SPl] at hdet
  rw [← hdet, ZLattice.covolume_eq_det (posLatticePlus K) (posBasisPlus K)]
  have hc : Fintype.card (Ang K) = sigE K + sigS K := by
    rw [Fintype.card_sum, card_Fix, card_SCx]
  rw [hc, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 * Real.pi) ^ (sigE K + sigS K)),
    abs_of_pos (by positivity : (0:ℝ) < (2 ^ sigS K)⁻¹)]
  ring

theorem det_rowI_ne_zero : (Matrix.of (rowI (K := K))).det ≠ 0 := by
  rw [← abs_pos, abs_det_rowI]
  have := ZLattice.covolume_pos (posLatticePlus K) volume
  positivity

variable (K) in
/-- The generators of `Γ₀` as a basis of `ℝ^I`. -/
noncomputable def rowBasis : Module.Basis (IX K) ℝ (IX K → ℝ) :=
  have h : LinearIndependent ℝ (rowI (K := K)) ∧ Submodule.span ℝ (Set.range (rowI (K := K))) = ⊤ :=
    (Pi.basisFun ℝ (IX K)).is_basis_iff_det.2 (by
      rw [Pi.basisFun_det_apply]; exact (isUnit_iff_ne_zero.2 det_rowI_ne_zero))
  Module.Basis.mk h.1 h.2.ge

theorem rowBasis_apply : (rowBasis K : IX K → IX K → ℝ) = rowI := by
  unfold rowBasis; exact Module.Basis.coe_mk _ _

theorem volume_fundamentalDomain_rowBasis :
    volume (ZSpan.fundamentalDomain (rowBasis K)) = ENNReal.ofReal
      ((2 * Real.pi) ^ (sigE K + sigS K) / 2 ^ sigS K * ZLattice.covolume (posLatticePlus K)) := by
  rw [ZSpan.volume_fundamentalDomain, rowBasis_apply, abs_det_rowI]

/-- Every element of `Γ₀` represents a product of powers of the basis units. -/
theorem rep_of_mem_span {z : IX K → ℝ}
    (hz : z ∈ Submodule.span ℤ (Set.range (rowBasis K))) :
    ∃ n : SPl K → ℤ, Rep z (vprod K n) := by
  let R : AddSubgroup (IX K → ℝ) :=
    { carrier := {p | ∃ n : SPl K → ℤ, Rep p (vprod K n)}
      zero_mem' := ⟨0, by rw [vprod_zero]; exact Rep.zero⟩
      add_mem' := by
        rintro p q ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨n + m, by rw [vprod_add]; exact hn.add hm⟩
      neg_mem' := by
        rintro p ⟨n, hn⟩
        exact ⟨-n, by rw [vprod_neg]; exact hn.neg⟩ }
  have hle : Submodule.span ℤ (Set.range (rowBasis K)) ≤ AddSubgroup.toIntSubmodule R := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [rowBasis_apply]
    exact rep_rowA (eI.symm i)
  exact hle hz

/-! ## The set `V` and its volume (Lemma `nc:lem:vol`) -/

/-- The set `V` in logarithmic coordinates: angles less than `α` at the fixed places,
`|log|σ u|| < c` at the real places, `|log σ u| < b` at the complex places of `S`. -/
def Vset (α c b : ℝ) : Set (IX K → ℝ) :=
  {p | (∀ w, |p (Sum.inl w)| < α) ∧ (∀ σ : SRe K, |p (Sum.inr (Sum.inl σ))| < c) ∧
    ∀ σ : SCx K, ‖(⟨p (Sum.inr (Sum.inr (Sum.inl σ))), p (Sum.inr (Sum.inr (Sum.inr σ)))⟩ : ℂ)‖ < b}

/-- The discs, in the coordinates `SCx ⊕ SCx`. -/
def Dset (b : ℝ) : Set (SCx K ⊕ SCx K → ℝ) :=
  {q | ∀ σ : SCx K, ‖(⟨q (Sum.inl σ), q (Sum.inr σ)⟩ : ℂ)‖ < b}

theorem measurableSet_Dset (b : ℝ) : MeasurableSet (Dset (K := K) b) := by
  have : Dset (K := K) b = ⋂ σ : SCx K,
      (fun q : SCx K ⊕ SCx K → ℝ => (⟨q (Sum.inl σ), q (Sum.inr σ)⟩ : ℂ)) ⁻¹' Metric.ball 0 b := by
    ext q; simp [Dset]
  rw [this]
  refine MeasurableSet.iInter fun σ => ?_
  refine measurableSet_ball.preimage ?_
  have h : (fun q : SCx K ⊕ SCx K → ℝ => (⟨q (Sum.inl σ), q (Sum.inr σ)⟩ : ℂ)) =
      fun q => Complex.measurableEquivRealProd.symm (q (Sum.inl σ), q (Sum.inr σ)) := rfl
  rw [h]
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem volume_Dset (b : ℝ) :
    volume (Dset (K := K) b) = (ENNReal.ofReal b ^ 2 * NNReal.pi) ^ sigS K := by
  have e1 : Dset (K := K) b = MeasurableEquiv.sumPiEquivProdPi (fun _ : SCx K ⊕ SCx K => ℝ) ⁻¹'
      ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (SCx K)).symm ⁻¹'
        ((fun (a : SCx K → ℝ × ℝ) (i : SCx K) => Complex.measurableEquivRealProd.symm (a i)) ⁻¹'
          (Set.univ.pi fun _ : SCx K => Metric.ball (0 : ℂ) b))) := by
    ext q
    simp only [Dset, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, mem_ball_zero_iff]
    rfl
  have hmp : MeasurePreserving
      (fun (a : SCx K → ℝ × ℝ) (i : SCx K) => Complex.measurableEquivRealProd.symm (a i)) :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_real_prod.symm)
  rw [e1, (volume_measurePreserving_sumPiEquivProdPi _).measure_preimage_equiv,
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (SCx K)).symm.measure_preimage_equiv,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_ball).nullMeasurableSet,
    volume_pi_pi]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, card_SCx]

theorem measurableSet_Vset (α c b : ℝ) : MeasurableSet (Vset (K := K) α c b) := by
  have : Vset (K := K) α c b =
      (⋂ w, (fun p : IX K → ℝ => p (Sum.inl w)) ⁻¹' Set.Ioo (-α) α) ∩
      ((⋂ σ : SRe K, (fun p : IX K → ℝ => p (Sum.inr (Sum.inl σ))) ⁻¹' Set.Ioo (-c) c) ∩
        (fun (p : IX K → ℝ) (j : SCx K ⊕ SCx K) => p (Sum.inr (Sum.inr j))) ⁻¹' Dset b) := by
    ext p; simp [Vset, Dset, abs_lt]
  rw [this]
  refine (MeasurableSet.iInter fun w => measurableSet_Ioo.preimage (measurable_pi_apply _)).inter
    ((MeasurableSet.iInter fun σ => measurableSet_Ioo.preimage (measurable_pi_apply _)).inter
      ((measurableSet_Dset b).preimage ?_))
  exact measurable_pi_iff.2 fun j => measurable_pi_apply _

theorem volume_Vset {α c b : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    volume (Vset (K := K) α c b) = ENNReal.ofReal
      ((2 * α) ^ sigE K * (2 * c) ^ sigL K * (Real.pi * b ^ 2) ^ sigS K) := by
  have e1 : Vset (K := K) α c b = MeasurableEquiv.sumPiEquivProdPi (fun _ : IX K => ℝ) ⁻¹'
      ((Set.univ.pi fun _ => Set.Ioo (-α) α) ×ˢ
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : SRe K ⊕ (SCx K ⊕ SCx K) => ℝ) ⁻¹'
          ((Set.univ.pi fun _ => Set.Ioo (-c) c) ×ˢ Dset b))) := by
    ext p
    simp only [Vset, Dset, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Ioo, ← abs_lt]
    rfl
  rw [e1, (volume_measurePreserving_sumPiEquivProdPi _).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod,
    (volume_measurePreserving_sumPiEquivProdPi _).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi, volume_Dset]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, card_Fix, card_SRe]
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hpi, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_pow hb]
  rw [show α - -α = 2 * α by ring, show c - -c = 2 * c by ring]
  ring

/-! ## The packing argument -/

theorem pos_torsion {ζ : (𝓞 K.K)ˣ} (h : ζ ∈ torsion K.K) : pos K (Additive.ofMul ζ) = 0 := by
  funext σ
  rw [pos_apply, (NumberField.Units.mem_torsion K.K).1 h σ.1]
  simp

/-- Two points of `V` whose difference represents a unit of `U¹₊` are equal, and the unit
is `1` (Lemma `nc:lem:avoid`). -/
theorem key_avoid {v₁ v₂ : IX K → ℝ} {α c b : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi / 2)
    (hc : 0 < c) (hb : 0 < b) (hb' : b < Real.pi / 2)
    (hcond : (2 * Real.sin α) ^ sigE K * (2 * Real.sinh (c / 2)) ^ sigL K *
      (2 * Real.sinh b) ^ (2 * sigS K) ≤ 1)
    (h₁ : v₁ ∈ Vset α (c / 2) b) (h₂ : v₂ ∈ Vset α (c / 2) b) {u : (𝓞 K.K)ˣ}
    (hu : u ∈ U1plus K) (hr : Rep (v₁ - v₂) u) : u = 1 ∧ v₁ = v₂ := by
  have hA : ∀ w, |(v₁ - v₂) (Sum.inl w)| < 2 * α := fun w => by
    have a1 := abs_lt.1 (h₁.1 w)
    have a2 := abs_lt.1 (h₂.1 w)
    rw [Pi.sub_apply, abs_lt]
    constructor <;> linarith
  have hB : ∀ σ : SRe K, |(v₁ - v₂) (Sum.inr (Sum.inl σ))| < c := fun σ => by
    have a1 := abs_lt.1 (h₁.2.1 σ)
    have a2 := abs_lt.1 (h₂.2.1 σ)
    rw [Pi.sub_apply, abs_lt]
    constructor <;> linarith
  have hC : ∀ σ : SCx K, ‖(⟨(v₁ - v₂) (Sum.inr (Sum.inr (Sum.inl σ))),
      (v₁ - v₂) (Sum.inr (Sum.inr (Sum.inr σ)))⟩ : ℂ)‖ < 2 * b := fun σ => by
    have e : (⟨(v₁ - v₂) (Sum.inr (Sum.inr (Sum.inl σ))),
        (v₁ - v₂) (Sum.inr (Sum.inr (Sum.inr σ)))⟩ : ℂ) =
        (⟨v₁ (Sum.inr (Sum.inr (Sum.inl σ))), v₁ (Sum.inr (Sum.inr (Sum.inr σ)))⟩ : ℂ) -
        (⟨v₂ (Sum.inr (Sum.inr (Sum.inl σ))), v₂ (Sum.inr (Sum.inr (Sum.inr σ)))⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2.2 σ, h₂.2.2 σ])
  have hu1 : u = 1 := by
    by_contra hne
    exact avoid_pack hu hne hr hα hα' hc hb hA hB hC hcond
  refine ⟨hu1, ?_⟩
  rw [hu1] at hr
  have h0 := hr.eq_zero (fun w => (hA w).trans (by linarith [Real.pi_pos])) fun σ => by
    refine lt_of_le_of_lt ?_ ((hC σ).trans (by linarith [Real.pi_pos]))
    exact Complex.abs_im_le_norm (⟨(v₁ - v₂) (Sum.inr (Sum.inr (Sum.inl σ))),
      (v₁ - v₂) (Sum.inr (Sum.inr (Sum.inr σ)))⟩ : ℂ)
  exact sub_eq_zero.1 h0

/-- **Theorem `nc:thm:packing`** for the lattice `Λ'₊`: the packing bound, with a set `T` of
roots of unity in `U¹₊`. -/
theorem card_mul_le_covolume (T : Finset (𝓞 K.K)ˣ)
    (hT : ∀ ζ ∈ T, ζ ∈ U1plus K ∧ ζ ∈ torsion K.K) {α c b : ℝ} (hα : 0 < α)
    (hα' : α ≤ Real.pi / 2) (hc : 0 < c) (hb : 0 < b) (hb' : b < Real.pi / 2)
    (hcond : (2 * Real.sin α) ^ sigE K * (2 * Real.sinh (c / 2)) ^ sigL K *
      (2 * Real.sinh b) ^ (2 * sigS K) ≤ 1) :
    (T.card : ℝ) * (α / Real.pi) ^ sigE K * c ^ sigL K * (b ^ 2) ^ sigS K ≤
      ZLattice.covolume (posLatticePlus K) := by
  set Sζ : (𝓞 K.K)ˣ → Set (IX K → ℝ) :=
    fun ζ => (fun h => h + -rep0 ζ) ⁻¹' Vset α (c / 2) b with hSζ
  have hdisj : ∀ ζ₁ ∈ T, ∀ ζ₂ ∈ T, ∀ q, q ∈ Sζ ζ₁ → q ∈ Sζ ζ₂ → ζ₁ = ζ₂ := by
    intro ζ₁ h1 ζ₂ h2 q hq1 hq2
    have e : (q + -rep0 ζ₁) - (q + -rep0 ζ₂) = rep0 ζ₂ - rep0 ζ₁ := by abel
    have hr : Rep ((q + -rep0 ζ₁) - (q + -rep0 ζ₂)) (ζ₂ * ζ₁⁻¹) := by
      rw [e]; exact (rep_rep0 (hT ζ₂ h2).1.1).sub (rep_rep0 (hT ζ₁ h1).1.1)
    obtain ⟨hu, -⟩ := key_avoid hα hα' hc hb hb' hcond hq1 hq2
      (mul_mem (hT ζ₂ h2).1 (inv_mem (hT ζ₁ h1).1)) hr
    exact (mul_inv_eq_one.1 hu).symm
  have hmeas : ∀ ζ, MeasurableSet (Sζ ζ) := fun ζ =>
    (measurableSet_Vset _ _ _).preimage (measurable_id.add_const _)
  have hvolS : volume (⋃ ζ ∈ T, Sζ ζ) = T.card * ENNReal.ofReal
      ((2 * α) ^ sigE K * (2 * (c / 2)) ^ sigL K * (Real.pi * b ^ 2) ^ sigS K) := by
    rw [measure_biUnion_finset (fun ζ₁ h1 ζ₂ h2 hne => Set.disjoint_left.2 fun q hq1 hq2 =>
      hne (hdisj ζ₁ h1 ζ₂ h2 q hq1 hq2)) (fun ζ _ => hmeas ζ)]
    simp only [hSζ, measure_preimage_add_right, volume_Vset hα.le (by positivity : 0 ≤ c / 2) hb.le,
      Finset.sum_const, nsmul_eq_mul]
  by_contra hlt
  rw [not_le] at hlt
  have fund : IsAddFundamentalDomain (Submodule.span ℤ (Set.range (rowBasis K))).toAddSubgroup
      (ZSpan.fundamentalDomain (rowBasis K)) (volume : Measure (IX K → ℝ)) :=
    ZSpan.isAddFundamentalDomain (rowBasis K) volume
  have hcount : Countable (Submodule.span ℤ (Set.range (rowBasis K))).toAddSubgroup :=
    (inferInstance : Countable (Submodule.span ℤ (Set.range (rowBasis K))))
  have hcovpos : 0 < ZLattice.covolume (posLatticePlus K) := ZLattice.covolume_pos _ _
  have hvol : volume (ZSpan.fundamentalDomain (rowBasis K)) < volume (⋃ ζ ∈ T, Sζ ζ) := by
    rw [volume_fundamentalDomain_rowBasis, hvolS, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_lt_ofReal_iff (by
        refine mul_pos ?_ (by positivity)
        by_contra h0
        have : (T.card : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
        rw [this] at hlt; simp at hlt; linarith)]
    have e1 : (2 * Real.pi) ^ (sigE K + sigS K) / 2 ^ sigS K =
        (2 * Real.pi) ^ sigE K * Real.pi ^ sigS K := by
      rw [pow_add, mul_pow 2 Real.pi (sigS K)]; field_simp
    have e2 : (T.card : ℝ) * ((2 * α) ^ sigE K * (2 * (c / 2)) ^ sigL K *
        (Real.pi * b ^ 2) ^ sigS K) = (2 * Real.pi) ^ sigE K * Real.pi ^ sigS K *
          ((T.card : ℝ) * (α / Real.pi) ^ sigE K * c ^ sigL K * (b ^ 2) ^ sigS K) := by
      rw [show 2 * (c / 2) = c by ring, mul_pow Real.pi, div_pow, mul_pow, mul_pow]
      field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left hlt (by positivity)
  obtain ⟨x, y, hxy, hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd fund
    (Finset.measurableSet_biUnion _ (fun ζ _ => hmeas ζ)).nullMeasurableSet hvol
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨p, ⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, hq⟩⟩ := hnd
  simp only [Set.mem_iUnion, exists_prop] at hq₁ hq₂
  obtain ⟨ζ₁, hζ₁, hv₁⟩ := hq₁
  obtain ⟨ζ₂, hζ₂, hv₂⟩ := hq₂
  have hq' : (y : IX K → ℝ) + q₂ = (x : IX K → ℝ) + q₁ := hq
  obtain ⟨n, hn⟩ := rep_of_mem_span (K := K) (z := ((y - x :
    (Submodule.span ℤ (Set.range (rowBasis K))).toAddSubgroup) : IX K → ℝ)) (y - x).2
  have e : (q₁ + -rep0 ζ₁) - (q₂ + -rep0 ζ₂) =
      ((y - x : (Submodule.span ℤ (Set.range (rowBasis K))).toAddSubgroup) : IX K → ℝ) +
        rep0 ζ₂ - rep0 ζ₁ := by
    have h3 : q₁ = (y : IX K → ℝ) + q₂ - x := by rw [hq']; abel
    rw [h3, AddSubgroup.coe_sub]; abel
  have hr : Rep ((q₁ + -rep0 ζ₁) - (q₂ + -rep0 ζ₂)) (vprod K n * ζ₂ * ζ₁⁻¹) := by
    rw [e]
    exact (hn.add (rep_rep0 (hT ζ₂ hζ₂).1.1)).sub (rep_rep0 (hT ζ₁ hζ₁).1.1)
  obtain ⟨hu, hv⟩ := key_avoid hα hα' hc hb hb' hcond hv₁ hv₂
    (mul_mem (mul_mem (vprod_mem K n) (hT ζ₂ hζ₂).1) (inv_mem (hT ζ₁ hζ₁).1)) hr
  have hvp : vprod K n = ζ₁ * ζ₂⁻¹ := eq_mul_inv_of_mul_eq (mul_inv_eq_one.1 hu)
  have hp : pos K (Additive.ofMul (vprod K n)) = 0 := by
    rw [hvp]; exact pos_torsion (mul_mem (hT ζ₁ hζ₁).2 (inv_mem (hT ζ₂ hζ₂).2))
  have h1 := vprod_eq_one K hp
  have hζ : ζ₁ = ζ₂ := by
    rw [h1] at hvp; exact mul_inv_eq_one.1 hvp.symm
  subst hζ
  have hqq : q₁ = q₂ := add_right_cancel hv
  subst hqq
  exact hxy (Subtype.ext (add_right_cancel hq').symm)

/-- **Theorem `nc:thm:packing`** (Part IV): the statement `PackingCovolume`. -/
theorem packingCovolume : PackingCovolume := by
  intro K α c b hα hα' hc hb hb' hcond
  have hπ := Real.pi_pos
  by_cases hl : 1 ≤ sigL K
  · have hcard : 0 < Fintype.card (SRe K) := by rw [card_SRe]; omega
    obtain ⟨σ⟩ := Fintype.card_pos_iff.1 hcard
    have hw : torsionOrder K.K = 2 := by
      apply torsionOrder_eq_two_of_nrRealPlaces_pos
      unfold nrRealPlaces
      exact Fintype.card_pos_iff.2 ⟨⟨σ.1.1, σ.2⟩⟩
    have h1 := card_mul_le_covolume (K := K) {1}
      (by intro ζ hζ; rw [Finset.mem_singleton.1 hζ]; exact ⟨one_mem _, one_mem _⟩)
      hα hα' hc hb hb' hcond
    have h2 := h1.trans (covolume_posLatticePlus_le K hl)
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at h2
    have h9 : (2 : ℝ) ^ sigL K = 2 * 2 ^ (sigL K - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, sigL K = m + 1 := ⟨sigL K - 1, by omega⟩
      rw [hm, pow_succ]; simp [mul_comm]
    rw [hw]
    calc 2 ^ sigS K * ((2 : ℕ) : ℝ) * (α / Real.pi) ^ sigE K * (c / 2) ^ sigL K *
          (b ^ 2 / 2) ^ sigS K
        = (α / Real.pi) ^ sigE K * c ^ sigL K * (b ^ 2) ^ sigS K / 2 ^ (sigL K - 1) := by
          rw [div_pow c, div_pow (b ^ 2), h9]; push_cast; field_simp
      _ ≤ regOne K := by
          rw [div_le_iff₀ (by positivity)]; linarith
  · have hl0 : sigL K = 0 := by omega
    have hempty : IsEmpty (SRe K) := Fintype.card_eq_zero_iff.1 ((card_SRe K).trans hl0)
    have hU : U1 K ≤ U1plus K := fun u hu =>
      ⟨hu, MonoidHom.mem_ker.2 (funext fun σ => (hempty.false σ).elim)⟩
    have hle : posLattice K ≤ posLatticePlus K := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_posLattice.1 hx
      exact mem_posLatticePlus.2 ⟨u, hU hu, rfl⟩
    have hcov : ZLattice.covolume (posLatticePlus K) = regOne K := by
      have h := ZLattice.covolume_div_covolume_eq_relIndex (posLatticePlus K) (posLattice K)
        (posLatticePlus_le K)
      change _ / regOne K = _ at h
      rw [AddSubgroup.relIndex_eq_one.2 (show (posLattice K).toAddSubgroup ≤
        (posLatticePlus K).toAddSubgroup from hle), Nat.cast_one,
        div_eq_one_iff_eq (regOne_pos K).ne'] at h
      exact h
    have : Fintype (torsion K.K) := Fintype.ofFinite _
    have h1 := card_mul_le_covolume (K := K)
      ((Finset.univ : Finset (torsion K.K)).map ⟨Subtype.val, Subtype.val_injective⟩)
      (by
        intro ζ hζ
        obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hζ
        exact ⟨hU (torsion_le_U1 z.2), z.2⟩)
      hα hα' hc hb hb' hcond
    rw [Finset.card_map, Finset.card_univ, hcov] at h1
    have hw : (Fintype.card (torsion K.K) : ℝ) = (torsionOrder K.K : ℝ) := by
      rw [torsionOrder, Nat.card_eq_fintype_card]
    rw [hw, hl0, pow_zero, mul_one] at h1
    calc 2 ^ sigS K * (torsionOrder K.K : ℝ) * (α / Real.pi) ^ sigE K * (c / 2) ^ sigL K *
          (b ^ 2 / 2) ^ sigS K
        = (torsionOrder K.K : ℝ) * (α / Real.pi) ^ sigE K * (b ^ 2) ^ sigS K := by
          rw [hl0, pow_zero, mul_one, div_pow (b ^ 2)]; field_simp
      _ ≤ regOne K := h1

/-- **The statement `PackingRegulator`** of `GapNonCM.lean`, proved. -/
theorem packingRegulator : NonCM.PackingRegulator := packingRegulator_of_covolume packingCovolume

end Reg
end PartIII
end ArithmeticRigidity
