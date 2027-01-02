import ArithmeticRigidity.PartIV.EQClassical
import ArithmeticRigidity.PartIV.PFUDual

/-!
# The characters of a compact abelian group separate its points, from their density

`PFU.compactAbelianSeparates_of_charactersDense` proves `PFU.CompactAbelianSeparates` (the
continuous characters of a compact Hausdorff abelian group separate its points) from
`EQ.CharactersDense` (their finite linear combinations are uniformly dense in the continuous
functions). So only the second one needs to be assumed.

The proof: for `a ≠ 1`, Urysohn's lemma gives a continuous `f` with `f a = 0` and `f 1 = 1`. A
linear combination of characters within `1/3` of `f` takes different values at `a` and at `1`, so
one of its characters does.
-/

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

theorem compactAbelianSeparates_of_charactersDense (hD : EQ.CharactersDense) :
    CompactAbelianSeparates := by
  intro A _ _ _ _ _ hcomm a ha
  let _ : CommGroup A := { toGroup := ‹Group A›, mul_comm := hcomm }
  obtain ⟨f, hfa, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := a)) (isClosed_singleton (x := (1 : A)))
    (Set.disjoint_singleton.2 ha)
  obtain ⟨s, c, hs, happrox⟩ := hD A (fun x => (f x : ℂ))
    (Complex.continuous_ofReal.comp f.continuous) (1 / 3) (by norm_num)
  by_contra hno
  push Not at hno
  have hsum : ∑ χ ∈ s, c χ * (χ a : ℂ) = ∑ χ ∈ s, c χ * (χ 1 : ℂ) := by
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have h1 := hno ⟨χ, hs χ hχ⟩
    have h2 : χ a = 1 := h1
    rw [h2, map_one]
  have h0 := happrox a
  have h1 := happrox 1
  have hfa' : f a = 0 := hfa (Set.mem_singleton a)
  have hf1' : f 1 = 1 := hf1 (Set.mem_singleton 1)
  simp only [hfa', hf1', Complex.ofReal_zero, Complex.ofReal_one, zero_sub, norm_neg] at h0 h1
  rw [hsum] at h0
  have key : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - ∑ χ ∈ s, c χ * (χ 1 : ℂ)‖ + ‖∑ χ ∈ s, c χ * (χ 1 : ℂ)‖ := by
    have := norm_add_le ((1 : ℂ) - ∑ χ ∈ s, c χ * (χ 1 : ℂ)) (∑ χ ∈ s, c χ * (χ 1 : ℂ))
    rwa [sub_add_cancel] at this
  rw [norm_one] at key
  linarith

end PFU
end PartIV
end ArithmeticRigidity

section AxiomCheck
#print axioms ArithmeticRigidity.PartIV.PFU.compactAbelianSeparates_of_charactersDense
end AxiomCheck
