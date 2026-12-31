module

public import Reusable.Analysis.ColumnNormalization
public import Reusable.MeasureTheory.ConcentrationColumns
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

/-!
# Centering and normalizing the columns of a random linear map

Suppose two independent copies of the map differ by an injection almost
surely. Choose a basis from the set of inputs for which a fixed fraction
of the output distribution fits into a ball of prescribed radius. Column
normalization excludes concentration at a smaller radius in every unit
direction. The centers of the chosen balls extend to a single linear map,
so after translation the columns are simultaneously small with an explicit
probability bound.
-/

public section

open Real Set EuclideanGeometry

namespace MeasureTheory

variable {Ω K F ι : Type*} [MeasurableSpace Ω] [RCLike K]
  [NormedAddCommGroup F] [NormedSpace K F] [MeasurableSpace F] [OpensMeasurableSpace F]
  [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]

local notation "V" => EuclideanSpace K ι

omit [DecidableEq ι] in
private theorem measureReal_forall_ge {t : ι → Set Ω} (ht : ∀ i, MeasurableSet (t i))
    {q : ℝ} (h : ∀ i, q ≤ μ.real (t i)) :
    1 - Fintype.card ι * (1 - q) ≤ μ.real (⋂ i, t i) := by
  have hbound : μ.real (⋂ i, t i)ᶜ ≤ Fintype.card ι * (1 - q) := by
    rw [compl_iInter]
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ _ : ι, (1 - q) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [measureReal_compl (ht i), probReal_univ]
        exact sub_le_sub_left (h i) _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [measureReal_compl (MeasurableSet.iInter ht), probReal_univ] at hbound
  exact sub_le_comm.mp hbound

/-- Normalize a random real or complex linear map by an invertible right factor
and a translation. For any probability threshold `q` strictly between zero and
one, and any positive radius `r`, each translated column lies in the ball of
radius `r` with probability at least `q`. Their joint probability is bounded
below by the union bound. In every unit direction the probability of every ball
of radius `r / c` is strictly below `q`, for a chosen `c` exceeding the square
root of the dimension. -/
theorem exists_right_normalization_of_threshold {A : Ω → V →L[K] F}
    (hm : ∀ v, Measurable (fun y => A y v))
    (hi : ∀ᵐ p ∂μ.prod μ, Function.Injective (A p.1 - A p.2))
    {q r c : ℝ} (hq : 0 < q) (hq' : q < 1) (hr : 0 < r) (hc : √(Fintype.card ι) < c) :
    ∃ (R : Matrix ι ι K) (L : V →L[K] F), R.det ≠ 0 ∧
      (∀ i, q ≤ μ.real {y | ‖A y (R.toEuclideanLin (EuclideanSpace.single i 1)) -
        L (EuclideanSpace.single i 1)‖ ≤ r}) ∧
      (1 - Fintype.card ι * (1 - q) ≤ μ.real {y | ∀ i,
        ‖A y (R.toEuclideanLin (EuclideanSpace.single i 1)) - L (EuclideanSpace.single i 1)‖ ≤ r}) ∧
      ∀ v : V, ‖v‖ = 1 → ∀ z : F,
        μ.real {y | ‖A y (R.toEuclideanLin v) - L v - z‖ ≤ r / c} < q := by
  obtain ⟨R, hd, hR, he⟩ := exists_column_normalization
    (isBounded_concentrationColumns μ hm hi hq r)
    (concentrationColumns_mem_nhds_zero μ A hq' hr) hc
  choose b hb using hR
  let L : V →L[K] F := ((EuclideanSpace.basisFun ι K).toBasis.constr K b).toContinuousLinearMap
  have hL (i : ι) : L (EuclideanSpace.single i 1) = b i := by
    change ((EuclideanSpace.basisFun ι K).toBasis.constr K b) (EuclideanSpace.single i 1) = _
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun ι K).toBasis.constr_basis K b i
  let t := fun i => {y | ‖A y (R.toEuclideanLin (EuclideanSpace.single i 1)) -
    L (EuclideanSpace.single i 1)‖ ≤ r}
  have ht (i : ι) : q ≤ μ.real (t i) := by
    unfold t
    rw [hL]
    exact hb i
  refine ⟨R, L, hd, ht, ?_, fun v hv z => ?_⟩
  · rw [ofPred_forall]
    apply measureReal_forall_ge μ _ ht
    intro i
    simpa only [t, preimage, Metric.mem_closedBall, dist_eq_norm] using
      (hm (R.toEuclideanLin (EuclideanSpace.single i 1)))
        (measurableSet_closedBall (x := L (EuclideanSpace.single i 1)) (ε := r))
  · by_contra! hn
    have hc₀ := (sqrt_nonneg _).trans_lt hc
    apply he v hv
    refine ⟨(c : K) • (L v + z), hn.trans (measureReal_mono ?_)⟩
    intro y hy
    change ‖A y ((c : K) • R.toEuclideanLin v) - (c : K) • (L v + z)‖ ≤ r
    rw [map_smul, ← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_pos hc₀, ← sub_sub]
    exact (le_div_iff₀' hc₀).mp hy

/-- In two input dimensions one can center the two columns in the unit ball
simultaneously with probability at least one half, while no ball of radius
one half captures three quarters of the output in any unit direction. -/
theorem exists_right_normalization {A : Ω → EuclideanSpace K (Fin 2) →L[K] F}
    (hm : ∀ v, Measurable (fun y => A y v))
    (hi : ∀ᵐ p ∂μ.prod μ, Function.Injective (A p.1 - A p.2)) :
    ∃ (R : Matrix (Fin 2) (Fin 2) K) (L : EuclideanSpace K (Fin 2) →L[K] F), R.det ≠ 0 ∧
      (1 / 2 ≤ μ.real {y | ∀ i,
        ‖A y (R.toEuclideanLin (EuclideanSpace.single i 1)) - L (EuclideanSpace.single i 1)‖ ≤ 1}) ∧
      ∀ v : EuclideanSpace K (Fin 2), ‖v‖ = 1 → ∀ z : F,
        μ.real {y | ‖A y (R.toEuclideanLin v) - L v - z‖ ≤ 1 / 2} < 3 / 4 := by
  have hc : √(Fintype.card (Fin 2)) < (2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  obtain ⟨R, L, hd, _, h, he⟩ := exists_right_normalization_of_threshold μ hm hi
    (q := 3 / 4) (r := 1) (by norm_num) (by norm_num) zero_lt_one hc
  refine ⟨R, L, hd, le_trans ?_ h, he⟩
  norm_num

end MeasureTheory
