/-
Part IV, Section 12: the arithmetic input of the packing argument, Lemma `nc:lem:avoid`.

For a unit `u ≠ 1` of `K`, `∏_w |u - 1|_w^{n_w} = |N_{K/ℚ}(u - 1)| ≥ 1`. For `u ∈ U¹`
(`u τu = 1`) the left side is the paper's `Φ(u)²`: with `x = (u - 1)(u⁻¹ - 1) ∈ 𝒪_F`,
`N_{K/ℚ}(u - 1) = N_{F/ℚ}(N_{K/F}(u - 1)) = N_{F/ℚ}(x)`. This is the only arithmetic fact
that Theorem `nc:thm:packing` and Lemma `nc:lem:plus` (b) use besides Kronecker's theorem.
It is not yet connected to `PackingRegulator`, `MinkowskiRegulator` (`GapNonCM.lean`).
-/
import ArithmeticRigidity.PartIII.Statements

open NumberField

namespace ArithmeticRigidity
namespace PartIII
namespace NonCM

/-- **Lemma `nc:lem:avoid`** in the form `|N_{K/ℚ}(u - 1)| ≥ 1`. -/
theorem one_le_prod_sub_one (K : Type*) [Field K] [NumberField K] (u : (𝓞 K)ˣ) (hu : u ≠ 1) :
    1 ≤ ∏ w : InfinitePlace K, w ((u : K) - 1) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm]
  have hx : ((u : 𝓞 K) - 1) ≠ 0 := sub_ne_zero.2 (fun h => hu (Units.ext h))
  have h0 : Algebra.norm ℤ ((u : 𝓞 K) - 1) ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ ((u : 𝓞 K) - 1)| := Int.one_le_abs h0
  have e : ((u : K) - 1) = (((u : 𝓞 K) - 1 : 𝓞 K) : K) := by simp
  rw [e, ← Algebra.coe_norm_int]
  exact_mod_cast h1

end NonCM
end PartIII
end ArithmeticRigidity
