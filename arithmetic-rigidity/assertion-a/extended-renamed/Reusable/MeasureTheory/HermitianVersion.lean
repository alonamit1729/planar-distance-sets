module

public import Reusable.LinearAlgebra.Matrix.ShiftedPolarization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Ring

/-!
# Regular representatives of Hermitian matrix fields

For a conull family of directions suppose the scalar quadratic forms
admit versions in a real vector space of functions. Then every matrix
entry has such versions in both components. We do not choose directions
from a given basis or assume that any particular direction is good.
-/

public section

open MeasureTheory MeasureTheory.Measure RCLike Filter
namespace Matrix

variable {Ω n K : Type*} [MeasurableSpace Ω] [Fintype n] [RCLike K]
local notation "V" => EuclideanSpace K n

/-- Reconstruct all coordinates from shifted polarizations. The direction
measure need only be nonzero and translation invariant. No measurability
in the choice of scalar representatives is required. -/
theorem exists_version_of_ae_realForm [MeasurableSpace V] [MeasurableAdd V]
    {τ : Measure V} [NeZero τ] [τ.IsAddRightInvariant]
    {μ : Measure Ω} (D : Submodule ℝ (Ω → ℝ)) {A : Ω → Matrix n n K}
    (ha : ∀ᵐ y ∂μ, (A y).IsHermitian)
    (h : ∀ᵐ u ∂τ, ∃ f ∈ D, ∀ᵐ y ∂μ, (A y).realForm u.ofLp = f y) :
    ∃ C : Ω → Matrix n n K, A =ᵐ[μ] C ∧
      ∀ i j, (fun y => re (C y i j)) ∈ D ∧ (fun y => im (C y i j)) ∈ D := by
  classical
  have step (a b : V) (g : Ω → ℝ) (hg : ∀ᵐ y ∂μ, ∀ x : n → K,
      g y = ((A y).realForm (x + a.ofLp + b.ofLp) - (A y).realForm (x + a.ofLp) -
        (A y).realForm (x + b.ofLp) + (A y).realForm x) / 2) :
      ∃ f ∈ D, ∀ᵐ y ∂μ, g y = f y := by
    obtain ⟨x,⟨f,hf,ef⟩,⟨p,hp,ep⟩,⟨q,hq,eq⟩,r,hr,er⟩ :=
      (h.and (((measurePreserving_add_right τ a).quasiMeasurePreserving.ae h).and
        (((measurePreserving_add_right τ b).quasiMeasurePreserving.ae h).and
          ((measurePreserving_add_right τ a).quasiMeasurePreserving.ae
            ((measurePreserving_add_right τ b).quasiMeasurePreserving.ae h))))).exists
    refine ⟨(2 : ℝ)⁻¹ • (r - p - q + f),
      D.smul_mem _ (D.add_mem (D.sub_mem (D.sub_mem hr hp) hq) hf), ?_⟩
    filter_upwards [hg,ef,ep,eq,er] with y hy h₀ h₁ h₂ h₃
    simp only [WithLp.ofLp_add] at h₁ h₂ h₃
    rw [hy x.ofLp, h₁, h₂, h₃, h₀]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hre (i j : n) := step (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))
    (fun y => re (A y i j)) (ha.mono fun _ hy x => hy.re_apply_eq_shift x i j)
  have him (i j : n) := step (WithLp.toLp 2 (Pi.single i I)) (WithLp.toLp 2 (Pi.single j 1))
    (fun y => im (A y i j)) (ha.mono fun _ hy x => hy.im_apply_eq_shift x i j)
  choose f hf ef using hre
  choose g hg eg using him
  let C (y : Ω) : Matrix n n K := Matrix.of fun i j => (f i j y : K) + (g i j y : K) * I
  refine ⟨C, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (ef i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (eg i))] with y hy hz
    ext i j
    simp only [C, of_apply, ← hy i j, ← hz i j, re_add_im]
  · intro i j
    constructor
    · simpa [C] using hf i j
    · have hmem := D.smul_mem (im (I : K)) (hg i j)
      simpa [C, Pi.smul_def, smul_eq_mul, mul_comm] using hmem

end Matrix
