module

public import Application.CubicalGrid
public import Application.PointBlock
import Mathlib.Tactic.Linarith

/-!
# From explicit cubical labels and affine planes to the tests of §4

The input grid is described by ordinary half-open intervals. An occupied
group records the coarse cell and the tangent label. The initial point
coordinates and the orthogonal endpoint maps determine the observations.
-/

@[expose] public section
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 6000000

variable {α γ Y Λ : Type} [Fintype α] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]

/-- A geometric realization of the auxiliary data. The finite label
records a coarse cube and a tangent class. Differences of the tangent
projectors inside a group are bounded by a fixed multiple of exp (−J).
No estimate of the fine entropy is included. -/
structure CubicalLayout {K : ℕ → Type} [∀ n, RCLike (K n)] {Q : ℝ}
    (p : ∀ n, PointBlock (K n) Y γ Q) (L : ℕ) (J V C₀ C₁ : ℝ)
    (t : α → γ) (z : α → (Y × Y) × (Y × Y))
    (M : γ → Finset (Y × Y)) (S : Finset Y)
    (group : α → Λ) (m : ℕ)
    (fine : α → Fin (Module.finrank ℝ (Past K L)) → Fin (m ^ 2)) where
  point_bound : ∀ x ∈ S, ‖pointPrefix p L x‖ ≤ exp V
  e : γ → AffineFrame K L
  b : γ → TangentSum K L
  on_plane : ∀ j, ∀ a ∈ M j ∩ (S ×ˢ S), (e j (pairPrefix p L a)).snd = b j
  comparison : ∀ j, ‖(e j).firstSubspace.starProjection -
      (comparisonFrame p L j).firstSubspace.starProjection‖ ≤ exp (-3 * J)
  intercept : ∀ n : Fin L, γ → BlockCol (K n.val)
  slope : ∀ n : Fin L, γ → Past K n.val →L[ℝ] BlockCol (K n.val)
  residual : ∀ n : Fin L, ∀ i, ‖offset ((p n.val).u (t i)) ((p n.val).pair (z i).1) -
    (intercept n (t i) + slope n (t i) (pairPrefix p n.val (z i).1))‖ ≤ C₀ * exp (-2 * J)
  small : ∀ n j, ‖slope n j‖ ≤ exp (-2 * J)
  cube : Past K L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (Past K L)))
  lower : Λ → Fin (Module.finrank ℝ (Past K L)) → ℝ
  width : exp J = m
  index : ∀ i r,
    lower (group i) r + (fine i r).val * exp (-J) ≤ cube (pairPrefix p L (z i).1) r ∧
    cube (pairPrefix p L (z i).1) r < lower (group i) r + ((fine i r).val + 1 : ℝ) * exp (-J)
  occupied : Function.Surjective group
  rounding : ∀ i j, group i = group j → ‖(e (t i)).firstSubspace.starProjection -
    (e (t j)).firstSubspace.starProjection‖ ≤ C₁ * exp (-J)

variable {K : ℕ → Type} [∀ n, RCLike (K n)] {L : ℕ} {Q J V C₀ C₁ : ℝ}
  {p : ∀ n, PointBlock (K n) Y γ Q} {t : α → γ} {z : α → (Y × Y) × (Y × Y)}
  {M : γ → Finset (Y × Y)} {S : Finset Y} {group : α → Λ} {m : ℕ}
local notation "D" => Module.finrank ℝ (Past K L)
variable {fine : α → (Fin (Module.finrank ℝ (Past K L)) → Fin (m ^ 2))}

/-- The actual half-open labels determine the deficit exactly. Use the
tangent frame of one atom in each occupied group as representative. -/
theorem CubicalLayout.realize
    (P : CubicalLayout p L J V C₀ C₁ t z M S group m fine)
    (hr : (L : ℝ) ≤ 10 * Q ^ 2) (h₁ : C₁ ≤ exp (Q ^ 8) / 2)
    {d : α → ℝ} (hd : ∀ i, 0 < d i) :
    Nonempty (AffineCoordinates K L Q J V C₀ d t z M (S ×ˢ S)
      (univ : Finset (Λ × (Fin (Module.finrank ℝ (Past K L)) → Fin (m ^ 2)))) Prod.fst (fun i => (group i, fine i))) ∧
    NestedGrid.deficit D J univ Prod.fst univ d (fun i => (group i, fine i)) =
      4 * (Module.finrank ℝ (TangentSum K L) : ℝ) * J -
        (-(∑ i, d i * log ((∑ j with group j = group i ∧ fine j = fine i, d j) /
          ∑ j with group j = group i, d j))) := by
  classical
  have hd' : ((D) : ℝ) ≤ 80 * Q ^ 2 := (past_dimension_le K L).trans (by linarith only [hr])
  let Z i := pairPrefix p L (z i).1
  obtain ⟨g,-,-,hmem,hcover⟩ := NestedGrid.exists_cubical P.cube P.lower hd' P.width
  have occ (i) : Z i ∈ g.region (group i, fine i) := (hmem _ _ _).mpr (P.index i)
  have hc (i) := (hcover (group i) (Z i)).mpr
    ⟨fine i,occ i,fun k hk => by
      by_contra hne
      have hdj : Disjoint (g.region (group i,k)) (g.region (group i,fine i)) := by
        apply g.disjoint (group i)
        all_goals simp [hne]
      exact Set.disjoint_left.mp hdj hk (occ i)⟩
  obtain ⟨grid,k,hk,hcell,heq⟩ := NestedGrid.exists_cubical_labels P.cube P.lower hd'
    P.width group Z P.occupied hc
  have he : k = fine := funext fun i => ((hcover _ _).mp (hc i)).unique
    ((hmem _ _ _).mpr (hcell i)) (occ i)
  subst k
  obtain ⟨hm,hh⟩ := heq d hd
  choose a ha using P.occupied
  constructor
  · refine ⟨{
      Z := pairPrefix p L
      loc := fun n i => (p n).pair (z i).1
      center := fun _ => rfl
      bounded := fun v hv => pairPrefix_bound p L V v (P.point_bound _ (mem_product.mp hv).1)
        (P.point_bound _ (mem_product.mp hv).2)
      u := fun n => (p n).u
      unit := fun n => (p n).unit
      X := fun n => matrixLeft (p n).basis
      C := fun n => matrixRight (p n).basis
      ξ := fun n => (p n).point
      χ := fun n => (p n).point
      left := fun n i => (p n).pair_left _
      right := fun n i => (p n).pair_right _
      orthogonal := fun n => (p n).orthogonal
      left_det := fun n => (p n).left_det
      right_det := fun n => (p n).right_det
      intercept := fun n => if h : n < L then P.intercept ⟨n,h⟩ else 0
      slope := fun n => if h : n < L then P.slope ⟨n,h⟩ else 0
      residual := ?_
      small := ?_
      e := P.e
      b := P.b
      on_plane := P.on_plane
      comparison := P.comparison
      grid := grid
      used := fun _ => mem_univ _
      contains := hk
      occupied := hm
      rep := fun j => P.e (t (a j))
      rounding := ?_ }⟩
    · intro n hn i
      rw [dite_eq_left hn,dite_eq_left hn]
      exact P.residual ⟨n,hn⟩ i
    · intro n hn j
      rw [dite_eq_left hn]
      exact P.small ⟨n,hn⟩ j
    · intro i
      refine (P.rounding i (a (group i)) (ha _).symm).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
  · rw [hh]
    congr 1
    rw [paired_dimension]
    push_cast
    ring

end PriceEntropy
