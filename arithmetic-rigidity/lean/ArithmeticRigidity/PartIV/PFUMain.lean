/-
# Part IV, Proposition `nc:prop:F`, Steps 1 and 4: summary of the `PFU` package

* `PFUAbstract.lean`: unfolding over a fundamental domain (`unfold_abstract`), independence of
  the fundamental domain (`setIntegral_domain_eq`), discreteness (`finite_of_discrete`).
* `PFUUnfold.lean`: **`PFU.unfold : PFW.Unfold K 𝔞`** (`nc:eq:unfold`), proved outright.
* `PFUStone.lean`: Stone-Weierstrass on a coset space (`density`), finite nets (`finite_net`).
* `PFUGroup.lean`: `κ|U¹` is a homomorphism (`kapU`), `h_𝗑(γκ(u)) = h_𝗑(γ)`, orthogonality of the
  characters of `Γ_nc` (`intC_char`).
* `PFUApprox.lean`: **`PFU.approx : NcSeparates K 𝔞 → PFW.Approx K 𝔞`** (`nc:eq:approx`).
* `PFUDual.lean`: `Γ_nc` is a compact Hausdorff abelian group (`GU_comm`, `isClosed_nnc`);
  **`PFU.ncSeparates : CompactAbelianSeparates → NcSeparates K 𝔞`**.

Here: **`approx' : CompactAbelianSeparates → PFW.Approx K 𝔞`**, and `withinPattern`,
`propFTypical`, `propositionF` with `Unfold` and `Approx` discharged.

Remaining hypotheses of `PF.WithinPattern`: (L) `PFW.HeckeThick`, (L)
`PFU.CompactAbelianSeparates` (characters of compact abelian groups separate points; no
reference to `K`); (P) `PFW.XiAvgStep`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.PFUDual
import ArithmeticRigidity.PartIV.PFWMain

open NumberField
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace PFU

open PartIII PF PFW

attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **`nc:eq:approx`** (Step 4) from the theorem that the characters of a compact abelian
group separate points. -/
theorem approx' (hL : CompactAbelianSeparates) : Approx K 𝔞 := approx (ncSeparates K 𝔞 hL)

/-- **`PF.WithinPattern`** (Steps 1-6 of Proposition `nc:prop:F`, first half) from Hecke's
theorem, `nc:eq:xiavg` and the separation of points by characters. -/
theorem withinPattern (hHecke : HeckeThick K 𝔞) (hX : XiAvgStep K 𝔞)
    (hL : CompactAbelianSeparates) : WithinPattern K 𝔞 :=
  withinPattern_of K 𝔞 hHecke hX (unfold K 𝔞) (approx' K 𝔞 hL)

/-- **Steps 1-6 of Proposition `nc:prop:F`**. -/
theorem propFTypical (hHecke : HeckeThick K 𝔞) (hX : XiAvgStep K 𝔞)
    (hL : CompactAbelianSeparates) (hC : PatternCount K 𝔞) (hO : OrbitsOccur K 𝔞) :
    FibF.PropFTypical K 𝔞 :=
  propFTypical_of K 𝔞 hHecke hX (unfold K 𝔞) (approx' K 𝔞 hL) hC hO

/-- **Proposition `nc:prop:F`**, with `Unfold` and `Approx` discharged. -/
theorem propositionF {CG : ℝ} (hCG : 0 ≤ CG) (hHecke : HeckeThick K 𝔞) (hX : XiAvgStep K 𝔞)
    (hL : CompactAbelianSeparates) (hC : PatternCount K 𝔞) (hO : OrbitsOccur K 𝔞)
    (hMaj : Sieve.FibreMajorant K 𝔞 CG) (hM : Sieve.SplitMertens K) (hLR : LemmaR K 𝔞) :
    PropositionF K 𝔞 :=
  propositionF_of K 𝔞 hCG hHecke hX (unfold K 𝔞) (approx' K 𝔞 hL) hC hO hMaj hM hLR

end PFU
end PartIV
end ArithmeticRigidity
