module

public import Application.PointBlock

/-! # The two possible ground fields of a box block -/
@[expose] public section
namespace PriceEntropy

/-- Real blocks model real or compact pairs, complex blocks the remaining quartets. -/
def boxScalar : Bool → Type
  | false => ℝ
  | true => ℂ

/-- Choose the standard real or complex structure after fixing the block type. -/
@[instance_reducible] noncomputable def boxRCLike (b : Bool) : RCLike (boxScalar b) :=
  match b with
  | false => inferInstanceAs (RCLike ℝ)
  | true => inferInstanceAs (RCLike ℂ)

end PriceEntropy
