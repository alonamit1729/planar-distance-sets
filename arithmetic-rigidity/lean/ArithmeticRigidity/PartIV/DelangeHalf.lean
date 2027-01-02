import ArithmeticRigidity.PartIV.EQClassical
import ArithmeticRigidity.PartII.Classical

/-!
# Delange's theorem for the exponent `1/2`, from the general statement

`EQ.delangeTauberianHalf_of_delange` proves `PartII.Classical.DelangeTauberianHalf`, the case
`ϖ = 1/2` that the proof of Prachar's theorem for `ℤ[ω]` uses, from `EQ.Delange`, Delange's
theorem for every exponent `ϖ > 0`. The two conclusions agree because `Γ(1/2) = √π` and
`y (log y)^(-1/2) = y / √(log y)` for `y > 1`.
-/

namespace ArithmeticRigidity
namespace PartIV
namespace EQ

open Filter Topology

theorem delangeTauberianHalf_of_delange (hD : Delange) :
    PartII.Classical.DelangeTauberianHalf := by
  intro a g h ha hsum hg hh hg1 hL
  have hL' : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (a n : ℂ)) s = (s - 1) ^ (-(((1 / 2 : ℝ)) : ℂ)) * g s + h s := by
    intro s hs
    rw [hL s hs]
    push_cast
    ring_nf
  have hlim := hD a (1 / 2) g h ha (by norm_num) hsum hg hh hg1 hL'
  rw [Real.Gamma_one_half_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with y hy
  have hy1 : 1 < y := lt_trans (by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith) hy
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have hy0 : 0 < y := lt_trans one_pos hy1
  have hpow : Real.log y ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (Real.log y))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hlog.le, Real.sqrt_eq_rpow]
  rw [hpow]
  have hsq : 0 < Real.sqrt (Real.log y) := Real.sqrt_pos.2 hlog
  field_simp

end EQ
end PartIV
end ArithmeticRigidity

section AxiomCheck
#print axioms ArithmeticRigidity.PartIV.EQ.delangeTauberianHalf_of_delange
end AxiomCheck
