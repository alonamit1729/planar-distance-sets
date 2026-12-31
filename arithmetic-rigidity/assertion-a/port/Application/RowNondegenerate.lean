module

public import Application.RowEquivalence
public import Application.RowSpan
import Application.AngularSingleton
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Full difference span for the bare row laws

For each given direction we can choose an auxiliary typical pair of
directions avoiding it. Hence the bare pushforwards have full difference
span in every direction. No simultaneous selection is required.
-/

public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

open MeasureTheory Metric
namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "σ" => (uniformDirections K : Measure Z)

/-- Each fixed-direction projection is a probability, including at
directions in the exceptional set of a disintegration. -/
theorem rowLaw_prob (ν : Measure Y) [IsProbabilityMeasure ν] (u : Z) :
    IsProbabilityMeasure (rowLaw ν u) :=
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_planeRow K).comp measurable_prodMk_left).aemeasurable).mpr inferInstance

/-- A nonzero linear functional of a row is never almost surely constant
under its unweighted marginal, even in an exceptional fixed direction. -/
theorem rowLaw_not_constant {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ)
    (hn : ∀ a : V, a ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂ν, columnOperator y a = z)
    (w : Z) (a : V) (ha : a ≠ 0) (c : K) :
    ¬ ∀ᵐ b ∂rowLaw ν w, b 0 * a 0 + b 1 * a 1 = c := by
  intro hc
  have := nullSingletonClass_uniformDirections K
  have hw : ∀ᵐ z ∂σ, w ≠ z :=
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton w)).mono fun _ he => Ne.symm he
  obtain ⟨⟨u,v⟩,hprod,huv,hwu,hwv⟩ := ((ae_twoRowLaw_equiv hν hi).and
    ((ae_distinct_pair K).and ((Measure.quasiMeasurePreserving_fst.ae hw).and
      (Measure.quasiMeasurePreserving_snd.ae hw)))).exists
  obtain ⟨s,t,_,ht,he⟩ := row_combination huv hwu hwv
  let f (b : V) := b 0 * a 0 + b 1 * a 1
  have hm (z : Z) : Measurable (fun y : Y => planeRow (z,y)) :=
    (measurable_planeRow K).comp measurable_prodMk_left
  have hc' : ∀ᵐ y ∂ν, f (planeRow (w,y)) = c := ae_of_ae_map (hm w).aemeasurable hc
  have he' (y : Y) : f (planeRow (w,y)) = s * f (planeRow (u,y)) + t * f (planeRow (v,y)) := by
    rw [he]
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hj : ∀ᵐ p ∂twoRowLaw ν u v, s * f p.1 + t * f p.2 = c := by
    have hfm : Continuous f := by unfold f; fun_prop
    have hset : MeasurableSet {p : Y | s * f p.1 + t * f p.2 = c} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    exact (ae_map_iff ((hm u).prodMk (hm v)).aemeasurable hset).mpr
      (hc'.mono fun y hy => (he' y).symm.trans hy)
  have hu := rowLaw_prob ν u
  have hv := rowLaw_prob ν v
  have hp : ∀ᵐ p ∂(rowLaw ν u).prod (rowLaw ν v), s * f p.1 + t * f p.2 = c :=
    hprod.2.ae_le hj
  obtain ⟨b,hb⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  have hd : ∀ᵐ y ∂ν, s * f b + t * f (planeRow (v,y)) = c :=
    ae_of_ae_map (hm v).aemeasurable hb
  obtain ⟨y₀,h₀,h₁⟩ := (hc'.and hd).exists
  apply hn a ha (columnOperator y₀ a)
  filter_upwards [hc',hd] with y hy hy'
  exact column_eq_of_rows (u := w) (v := v) hwv (hy.trans h₀.symm)
    (mul_left_cancel₀ ht (add_left_cancel (hy'.trans h₁.symm)))

/-- Full difference span stated in terms of the algebraic dual. -/
theorem rowLaw_span {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ)
    (hn : ∀ a : V, a ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂ν, columnOperator y a = z)
    (w : Z) (f : V →ₗ[K] K) (hf : f ≠ 0) (c : K) : ¬ ∀ᵐ b ∂rowLaw ν w, f b = c := by
  let a : V := !₂[f !₂[1,0], f !₂[0,1]]
  have h (b : V) : f b = b 0 * a 0 + b 1 * a 1 := by
    have e : b = b 0 • (!₂[1,0] : V) + b 1 • (!₂[0,1] : V) := by
      ext i
      fin_cases i <;> simp
    calc
      f b = f (b 0 • (!₂[1,0] : V) + b 1 • (!₂[0,1] : V)) := congrArg f e
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have ha : a ≠ 0 := by
    intro hz
    apply hf
    ext b
    rw [h, hz]
    simp
  intro hc
  apply rowLaw_not_constant hν hi hn w a ha c
  exact hc.mono fun b hb => (h b).symm.trans hb

end PriceEntropy
