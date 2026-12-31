module

public import Application.MarkedPartition

/-! # Partition estimate for the slope argument with a common plane cap -/
public section
open Real Finset
namespace PriceEntropy.MiddleGeometry
variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
  {M : G → Finset Y} {T : Finset G} {n K C H R r : ℝ}

/-- A weighted second moment for a partition of an arbitrary set of lines.
The mass floor `n/R` avoids any need for a sharper plane bound in small cells. -/
theorem partition_estimate {ι : Type*} [DecidableEq ι] (h : MiddleGeometry M T n K C)
    (E : Finset Y) (U : Finset G) (f : Y → ι) (w : ι → ℝ) (hH : 8*C ≤ H)
    (hK : H ≤ K) (hk : K^2 ≤ n) (hR : 0 < R) (_hr : 0 ≤ r) (hw : ∀ i, n/R ≤ w i)
    (hs : ∀ i, √((E.filter fun p => f p = i).card : ℝ) ≤ √r * w i)
    (hsum : ∀ g ∈ U, ∑ i ∈ ((M g ∩ E).image f), w i ≤ 20000*n) :
    ∑ g ∈ U, ((M g ∩ E).card : ℝ)^2 ≤
      20000*n*(12*log (2*n)*(8*C)^3*(√r + R/H)*n^2 + R*H/n*(80*C^2*(n^3*log (2*n)))/K) :=
  h.partition_estimate_marked E U (fun g => M g ∩ E) f w hH hK hk hR _hr hw hs
    (fun _ _ => Subset.refl _) hsum

end PriceEntropy.MiddleGeometry
