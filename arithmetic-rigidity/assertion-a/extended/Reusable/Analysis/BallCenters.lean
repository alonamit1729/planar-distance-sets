module

public import Reusable.Analysis.ProjectionNet

/-!
# A finite cover of a closed norm ball

Compactness supplies a first net with no size control. Compress that
net inside the original ball using the finite packing estimate.
-/

public section

namespace Metric

/-- A radius-R ball in a real normed space of dimension d can be covered
by at most (1 + 4R/ε)^d balls of radius ε. -/
theorem exists_closedBall_centers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ F : Finset E, (F.card : ℝ) ≤ (1 + 4 * R / ε) ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ ≤ R → ∃ f ∈ F, ‖x - f‖ ≤ ε := by
  classical
  have := FiniteDimensional.proper ℝ E
  obtain ⟨s, hs, hfin, hcover⟩ :=
    (isCompact_closedBall (0 : E) R).finite_cover_balls (half_pos hε)
  let := hfin.fintype
  let v : s → E := Subtype.val
  have hv (i : s) : ‖v i‖ ≤ R := by
    rw [← dist_zero_right, ← mem_closedBall]
    exact hs i.property
  obtain ⟨c, hc, hd, _⟩ := exists_code_of_norm_le v hR hε hv
  refine ⟨(Finset.univ.image c).image v, (Nat.cast_le.mpr Finset.card_image_le).trans hc, ?_⟩
  intro x hx
  have hmem : x ∈ closedBall (0 : E) R := by rwa [mem_closedBall, dist_zero_right]
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hmem)
  let i : s := ⟨y, hy⟩
  refine ⟨v (c i), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle x (v i) (v (c i))).trans
    ((add_le_add (mem_ball.mp hxy).le (hd i)).trans_eq (add_halves ε))

end Metric
