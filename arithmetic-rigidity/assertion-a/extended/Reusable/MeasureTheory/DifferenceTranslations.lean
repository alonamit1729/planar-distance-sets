module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# From random translations along differences to all translations

The scalar need not have a specified distribution. Nonsingular maps
of its parameter space realizing each prescribed increment suffice.
The passage to the difference span uses the algebraic dual, and does
not require measurability of the translation group.
-/

public section

namespace MeasureTheory.Measure
variable {V : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]

private theorem map_add_left_ac_add {ν : Measure V} {x y : V}
    (hx : ν.map (fun z => x + z) ≪ ν) (hy : ν.map (fun z => y + z) ≪ ν) :
    ν.map (fun z => x + y + z) ≪ ν := by
  have hm (u : V) : Measurable (fun z => u + z) := measurable_const_add _
  have h := (hy.map (hm x)).trans hx
  rw [map_map (hm x) (hm y)] at h
  simpa only [Function.comp_def, add_assoc] using h

/-- Translation absolute continuity along almost every random difference
implies absolute continuity under every translation if the difference
law spans, and the random coefficient admits nonsingular shifts.
This applies even when the coefficient is defined only almost everywhere
and is extended arbitrarily on an exceptional set. -/
theorem map_add_left_ac_of_differences {K W : Type*} [DivisionRing K] [Module K V]
    [MeasurableSpace W] {σ : Measure W} [NeZero σ]
    {μ ν : Measure V} [SFinite μ] [NeZero μ] {r : W → K}
    (hspan : ∀ f : V →ₗ[K] K, f ≠ 0 → ∀ c, ¬ ∀ᵐ x ∂μ, f x = c)
    (hshift : ∀ c : K, ∃ A : W → W, QuasiMeasurePreserving A σ σ ∧
      ∀ᵐ w ∂σ, r (A w) = r w + c)
    (h : ∀ᵐ p ∂μ.prod μ, ∀ᵐ w ∂σ,
      ν.map (fun z => r w • (p.1 - p.2) + z) ≪ ν) :
    ∀ t : V, ν.map (fun z => t + z) ≪ ν := by
  let U : Submodule K V := {
    carrier := {x | ∀ c : K, ν.map (fun z => c • x + z) ≪ ν}
    zero_mem' := by
      intro c
      simp only [smul_zero, zero_add]
      exact absolutelyContinuous_of_eq map_id
    add_mem' := by
      intro x y hx hy c
      simp only [smul_add]
      exact map_add_left_ac_add (hx c) (hy c)
    smul_mem' := by
      intro a x hx c
      simp only [smul_smul]
      exact hx (c * a) }
  have hd : ∀ᵐ p ∂μ.prod μ, p.1 - p.2 ∈ U := by
    filter_upwards [h, measurePreserving_swap.quasiMeasurePreserving.ae h] with p hp hq
    intro c
    obtain ⟨A,hA,hr⟩ := hshift c
    obtain ⟨w,hw,h₁,h₂⟩ := (hr.and ((hA.ae hp).and hq)).exists
    have e := map_add_left_ac_add h₁ h₂
    change ν.map (fun z => r (A w) • (p.1 - p.2) + r w • (p.2 - p.1) + z) ≪ ν at e
    rw [hw, ← neg_sub p.1 p.2, smul_neg, ← sub_eq_add_neg, ← sub_smul,
      add_sub_cancel_left] at e
    exact e
  have hu : U = ⊤ := by
    by_contra hne
    obtain ⟨f,hf,hker⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    obtain ⟨x,hx⟩ := (ae_ae_of_ae_prod hd).exists
    apply hspan f hf (f x)
    filter_upwards [hx] with y hy
    exact (sub_eq_zero.mp ((map_sub f x y).symm.trans (LinearMap.mem_ker.mp (hker hy)))).symm
  intro t
  have ht : ∀ c : K, ν.map (fun z => c • t + z) ≪ ν := Submodule.eq_top_iff'.mp hu t
  simpa only [one_smul] using ht 1

end MeasureTheory.Measure
