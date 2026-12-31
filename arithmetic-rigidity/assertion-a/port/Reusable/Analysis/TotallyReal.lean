module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.RCLike.Extend

/-!
# Transfer from complex disks to real slabs

A totally real subspace of a complex vector space has zero intersection
with its rotation by `I`. It need not meet its rotation at a controlled
angle. To bound slab counts from disk counts we only need a lower bound
on the norm of an extending functional.
-/

public section

open Complex

variable {E V : Type*}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A real functional on the domain of a totally real injection
extends along the injection to a complex functional without an angle hypothesis.
The extension takes real values on the image of the injection. -/
theorem ContinuousLinearMap.exists_extension_along_totally_real
    (g : E →L[ℝ] ℝ) (u : E →ₗ[ℝ] V)
    (hi : ∀ x y, u x + I • u y = 0 → x = 0 ∧ y = 0) :
    ∃ f : V →L[ℂ] ℂ, ∀ x, f (u x) = (g x : ℂ) := by
  let A := u.coprod (I • u)
  have hA : LinearMap.ker A = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ h
    exact Prod.ext (hi x y h).1 (hi x y h).2
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective hA
  let p := g.toLinearMap.comp ((LinearMap.fst ℝ E E).comp B)
  have hp (x y : E) : p (u x + I • u y) = g x := by
    change g (B (A (x,y))).1 = g x
    have e : B (A (x,y)) = (x,y) := DFunLike.congr_fun hB (x,y)
    rw [e]
  let f := (Module.Dual.extendRCLike (𝕜 := ℂ) p).toContinuousLinearMap
  have hf (x : E) : f (u x) = (g x : ℂ) := by
    have h₁ := hp x 0
    have h₂ := hp 0 x
    rw [map_zero, smul_zero, add_zero] at h₁
    rw [map_zero, zero_add, map_zero] at h₂
    change (p (u x) : ℂ) - I * (p (I • u x) : ℂ) = _
    rw [h₁, h₂, ofReal_zero, mul_zero, sub_zero]
  exact ⟨f,hf⟩

/-- A real functional on the domain of a contractive totally real injection
extends along the injection to a complex functional with at least the original
norm. The extension takes real values on the image of the injection. -/
theorem ContinuousLinearMap.exists_complex_extension_of_totally_real
    (g : E →L[ℝ] ℝ) (u : E →ₗ[ℝ] V) (hu : ∀ x, ‖u x‖ ≤ ‖x‖)
    (hi : ∀ x y, u x + I • u y = 0 → x = 0 ∧ y = 0) :
    ∃ f : V →L[ℂ] ℂ, ‖g‖ ≤ ‖f‖ ∧ ∀ x, f (u x) = (g x : ℂ) := by
  obtain ⟨f,hf⟩ := g.exists_extension_along_totally_real u hi
  refine ⟨f,g.opNorm_le_bound (norm_nonneg _) ?_,hf⟩
  intro x
  rw [← norm_real, ← hf]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _))

/-- Disk bounds in a finite-dimensional complex space imply slab bounds
of the same width and count on any translated totally real subspace in
coordinates whose inverse map is contractive. Points are counted with
multiplicity and may be repeated. -/
theorem Finset.card_slab_le_of_card_disk {Y : Type*} (S : Finset Y)
    (w : Y → E) (v : Y → V) (c : V) (u : E →ₗ[ℝ] V)
    (hu : ∀ x, ‖u x‖ ≤ ‖x‖)
    (hi : ∀ x y, u x + I • u y = 0 → x = 0 ∧ y = 0)
    (he : ∀ x ∈ S, v x = u (w x) + c)
    {r b : ℝ} (hd : ∀ f : V →L[ℂ] ℂ, ‖f‖ = 1 → ∀ a : ℂ,
      ((S.filter fun x => ‖f (v x)-a‖ ≤ r).card:ℝ) ≤ b)
    (g : E →L[ℝ] ℝ) (hg : ‖g‖ = 1) (t : ℝ) :
    ((S.filter fun x => |g (w x)-t| ≤ r).card:ℝ) ≤ b := by
  obtain ⟨f,hf,hfg⟩ := g.exists_complex_extension_of_totally_real u hu hi
  rw [hg] at hf
  have hp := zero_lt_one.trans_le hf
  let k := (‖f‖:ℂ)⁻¹
  have hk : ‖k‖ = ‖f‖⁻¹ := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg hp.le]
  have hkf : ‖k • f‖ = 1 := by rw [norm_smul, hk, inv_mul_cancel₀ hp.ne']
  refine le_trans ?_ (hd (k • f) hkf (k • ((t:ℂ)+f c)))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  refine S.monotone_filter_right ?_
  intro x hx h
  rw [smul_apply, ← smul_sub, he x hx, map_add, add_sub_add_right_eq_sub,
    hfg, ← ofReal_sub, norm_smul, hk, norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hf)).trans h
