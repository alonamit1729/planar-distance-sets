module

public import Application.OffsetPair
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases

/-!
# Transverse partners for a conull family of offsets

The four evaluations entering polarization can be chosen simultaneously
with an invertible pair of offset coordinates.
-/

public section

open MeasureTheory Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K] [MeasurableSpace K] [BorelSpace K]
local notation "V" => EuclideanSpace K (Fin 2)

/-- For almost every base row, choose a transverse partner such that it
and both the sum and difference belong to the prescribed conull set.
The two offsets then realize arbitrary column pairs. -/
theorem ae_offset_partner {p : V → Prop} (h : ∀ᵐ u ∂(volume : Measure V), p u) :
    ∀ᵐ u ∂(volume : Measure V), ∃ v, p v ∧ p (u + v) ∧ p (u - v) ∧
      ∀ x z, ∃ y, offset u y = x ∧ offset v y = z := by
  filter_upwards [(volume : Measure V).ae_ne 0] with u hu
  have ha := (measurePreserving_add_left volume u).quasiMeasurePreserving.ae h
  have hs := (Measure.measurePreserving_sub_left volume u).quasiMeasurePreserving.ae h
  have hd := Measure.dense_of_ae (h.and (ha.and hs))
  let U := {v : V | u 0 * v 1 - u 1 * v 0 ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hn : U.Nonempty := by
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h1
        apply hu
        ext i
        fin_cases i <;> simp [h0, h1]
      exact ⟨!₂[1, 0], by simp [U, h1]⟩
    · exact ⟨!₂[0, 1], by simp [U, h0]⟩
  obtain ⟨v, hv, hp, ha, hs⟩ := hd.inter_open_nonempty U ho hn
  refine ⟨v, hp, ha, hs, ?_⟩
  have hk : 0 < directionKernel id u v := pow_pos (norm_pos_iff.mpr hv) _
  obtain ⟨e, he⟩ := exists_offset_pair_equiv hk
  intro x z
  obtain ⟨y, hy⟩ := e.surjective (x, z)
  rw [he] at hy
  exact ⟨y, Prod.mk.inj hy⟩

end PriceEntropy
