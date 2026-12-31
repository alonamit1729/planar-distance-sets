module

public import Reusable.Analysis.CloseProjections
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Orthogonal coordinates for integrals over affine fibers

An integral on the translate of a subspace through a given point is independent
of the choice of orthogonal coordinates. For close subspaces we can first
align the frames by a small isometry of the ambient space.
-/

@[expose] public section

open MeasureTheory

namespace LinearIsometryEquiv

variable {X T N : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N]

/-- The subspace identified with the first factor of an orthogonal splitting. -/
noncomputable def firstSubspace (e : X ≃ₗᵢ[ℝ] WithLp 2 (T × N)) : Submodule ℝ X :=
  LinearMap.ker ((WithLp.sndL 2 ℝ T N).toLinearMap.comp e.toLinearEquiv.toLinearMap)

variable (e f : X ≃ₗᵢ[ℝ] WithLp 2 (T × N))

theorem mem_firstSubspace (x : X) : x ∈ e.firstSubspace ↔ (e x).snd = 0 := Iff.rfl

/-- Keep the first coordinates fixed and change the other splitting's
frames so the two inverse coordinate maps differ by at most twice the
operator distance bound for the subspace projections. -/
theorem exists_aligned_split [FiniteDimensional ℝ X] {ε : ℝ} (h₁ : ε < 1)
    (h : ‖e.firstSubspace.starProjection - f.firstSubspace.starProjection‖ ≤ ε) :
    ∃ g : X ≃ₗᵢ[ℝ] WithLp 2 (T × N), g.firstSubspace = f.firstSubspace ∧
      ∀ v, ‖e.symm v - g.symm v‖ ≤ 2 * ε * ‖v‖ := by
  obtain ⟨U,hU,hb⟩ := Submodule.exists_linearIsometryEquiv_of_close_starProjection _ _ h₁ h
  refine ⟨U.symm.trans e, ?_, ?_⟩
  · ext x
    change U.symm x ∈ e.firstSubspace ↔ x ∈ f.firstSubspace
    rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff,
      ← U.injective.eq_iff, hU, U.apply_symm_apply]
  intro v
  change ‖e.symm v - U (e.symm v)‖ ≤ _
  rw [norm_sub_rev]
  exact (hb (e.symm v)).trans_eq (by rw [e.symm.norm_map])

variable [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

private theorem integral_shift_fiber (W : X → ℝ) (x : X) :
    (∫ t, W (e.symm (WithLp.toLp 2 (t,(e x).snd)))) =
      ∫ t : T, W (x + e.symm (WithLp.toLp 2 (t,(0:N)))) := by
  rw [← integral_add_left_eq_self (fun t => W (e.symm (WithLp.toLp 2 (t,(e x).snd))))
    (e x).fst]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  have hz : ((e x).fst + t, (e x).snd) = (e x).ofLp + (t, (0:N)) := by
    ext <;> simp
  dsimp only
  rw [hz, WithLp.toLp_add, WithLp.toLp_ofLp, map_add, e.symm_apply_apply]

/-- Integrating over a fixed affine fiber with two orthogonal coordinate
systems gives the same result. No measurability or integrability assumptions
are needed for this identity of Bochner integrals. -/
theorem integral_orthogonal_fiber_eq (h : e.firstSubspace = f.firstSubspace)
    (W : X → ℝ) (x : X) :
    (∫ t, W (e.symm (WithLp.toLp 2 (t,(e x).snd)))) =
      ∫ t, W (f.symm (WithLp.toLp 2 (t,(f x).snd))) := by
  rw [integral_shift_fiber, integral_shift_fiber]
  let i : T →ₗ[ℝ] WithLp 2 (T × N) :=
    { toFun := fun t => WithLp.toLp 2 (t,(0:N))
      map_add' := fun t u => by rw [← WithLp.toLp_add]; simp [Prod.mk_add_mk]
      map_smul' := fun r t => by
        change WithLp.toLp 2 (r • t, (0:N)) = r • WithLp.toLp 2 (t,(0:N))
        rw [← WithLp.toLp_smul]
        simp }
  let L := (WithLp.fstL 2 ℝ T N).toLinearMap.comp
    ((e.symm.trans f).toLinearEquiv.toLinearMap.comp i)
  have he (t : T) : f (e.symm (i t)) = i (L t) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change (f (e.symm (i t))).snd = 0
    rw [← mem_firstSubspace, ← h, mem_firstSubspace, e.apply_symm_apply]
    rfl
  have hi (t : T) : ‖i t‖ = ‖t‖ := WithLp.norm_toLp_fst 2 T N t
  have hn (t : T) : ‖L t‖ = ‖t‖ := by
    rw [← hi (L t), ← he, f.norm_map, e.symm.norm_map, hi]
  let O : T →ₗᵢ[ℝ] T := ⟨L, hn⟩
  let U := LinearIsometryEquiv.ofSurjective O (LinearMap.surjective_of_injective (f:=L) O.injective)
  refine Eq.trans ?_ (U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding
    (fun t => W (x + f.symm (i t))))
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change W (x + e.symm (i t)) = W (x + f.symm (i (L t)))
  rw [← he, f.symm_apply_apply]

end LinearIsometryEquiv
