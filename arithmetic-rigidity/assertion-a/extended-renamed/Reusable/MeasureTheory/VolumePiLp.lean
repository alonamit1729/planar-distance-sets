module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Volume on finite orthogonal sums

The canonical volume on a finite orthogonal sum of finite-dimensional real
inner product spaces is the product of the canonical volumes, including
for dependent families. This extends the real-coordinate result
`PiLp.volume_preserving_ofLp` and complements `WithLp.volume_preserving_ofLp`
for two factors.
-/

public section

open MeasureTheory Module WithLp

variable {ι : Type*} [Fintype ι] {E : ι → Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]

namespace Module.Basis

/-- The parallelepiped of the basis of a finite dependent product is the product
of the parallelepipeds of the component bases. -/
theorem pi_parallelepiped [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (b : ∀ i, Basis (κ i) ℝ (E i)) :
    _root_.parallelepiped ℝ (Pi.basis b) =
      Set.univ.pi fun i => _root_.parallelepiped ℝ (b i) := by
  ext x
  simp only [parallelepiped_basis_eq, Set.mem_ofPred_eq, Pi.basis_repr,
    Set.mem_pi, Set.mem_univ, forall_true_left, Sigma.forall]

/-- Haar measure normalized by the basis of a finite dependent product
is product Haar measure with the component basis normalizations. -/
theorem pi_addHaar [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    (b : ∀ i, Basis (κ i) ℝ (E i)) :
    (Pi.basis b).addHaar = Measure.pi fun i => (b i).addHaar := by
  rw [addHaar_eq_iff, coe_parallelepiped, pi_parallelepiped, Measure.pi_pi]
  simp [addHaar_self]

end Module.Basis

namespace PiLp

variable (E) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

/-- Passing from a dependent product with product volume to its Hilbert sum
preserves volume. No positivity or equality of dimensions is required. -/
theorem volume_preserving_toLp_pi : MeasurePreserving (@toLp 2 (∀ i, E i)) := by
  let b := fun i => stdOrthonormalBasis ℝ (E i)
  have h : (Pi.basis fun i => (b i).toBasis).addHaar = volume := by
    rw [Basis.pi_addHaar, volume_pi]
    simp only [OrthonormalBasis.addHaar_eq_volume]
  refine ⟨(MeasurableEquiv.toLp 2 _).measurable, ?_⟩
  rw [← h, ← coe_symm_continuousLinearEquiv 2 ℝ, Basis.map_addHaar,
    ← (Pi.orthonormalBasis b).addHaar_eq_volume, Pi.orthonormalBasis.toBasis]
  rfl

/-- Passing from a finite Hilbert sum with canonical volume to the dependent
product of the underlying spaces preserves volume. -/
theorem volume_preserving_ofLp_pi : MeasurePreserving (@ofLp 2 (∀ i, E i)) :=
  MeasurePreserving.symm (MeasurableEquiv.toLp 2 _) (volume_preserving_toLp_pi E)

end PiLp
