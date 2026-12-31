module

public import Reusable.MeasureTheory.FiberDensityMap

/-!
# Simultaneous changes of coordinates for a weighted pair

If each marginal change contributes a density and the interaction kernel
itself transforms by one more copy of each density, the joint density
contains both squares. This does not divide by the interaction kernel.
-/

public section

namespace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Transport a weighted square of a measure by applying a single map to
both coordinates. The interaction weight can vanish, including on a
diagonal of positive mass. -/
theorem map_weighted_square {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X → Y} {j : Y → ENNReal} {k : X × X → ENNReal} {b : Y × Y → ENNReal}
    (hf : Measurable f) (hj : Measurable j) (hb : Measurable b)
    (hmap : μ.map f = ν.withDensity j)
    (hk : ∀ x y, k (x,y) = b (f x, f y) * j (f x) * j (f y)) :
    ((μ.prod μ).withDensity k).map (Prod.map f f) =
      (ν.prod ν).withDensity (fun p => b p * j p.1 ^ 2 * j p.2 ^ 2) := by
  let d : Y × Y → ENNReal := fun p => b p * j p.1 * j p.2
  have hd : Measurable d := (hb.mul (hj.comp measurable_fst)).mul (hj.comp measurable_snd)
  have he : k = d ∘ Prod.map f f := funext fun x => hk x.1 x.2
  have hj' : Measurable fun p : Y × Y => j p.1 * j p.2 :=
    (hj.comp measurable_fst).mul (hj.comp measurable_snd)
  rw [he, map_withDensity_comp _ (hf.prodMap hf) hd,
    ← map_prod_map _ _ hf hf, hmap, prod_withDensity hj hj, ← withDensity_mul _ hj' hd]
  congr 1
  funext p
  simp only [Pi.mul_apply,d,pow_two]
  ac_rfl

end MeasureTheory.Measure
