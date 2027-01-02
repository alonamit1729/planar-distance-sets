import ArithmeticRigidity.PriceB
import PlanarDistinctDistances.Defs.Assertions
open Lean Elab Command

def depthOneRoots : List Name := [
  `ArithmeticRigidity.distSet, `ArithmeticRigidity.D, `ArithmeticRigidity.FewDistances,
  `ArithmeticRigidity.Lof, `ArithmeticRigidity.Wof, `ArithmeticRigidity.ConjStable,
  `ArithmeticRigidity.numberFieldOfFinite, `ArithmeticRigidity.IsRadii, `ArithmeticRigidity.IsBoxData,
  `ArithmeticRigidity.AdmitsBoxWithField, `ArithmeticRigidity.AdmitsBox, `ArithmeticRigidity.AdmitsBoxDegLE,
  `ArithmeticRigidity.LiesInFieldOfDegLE, `ArithmeticRigidity.PriceP2, `ArithmeticRigidity.PriceP3,
  `ArithmeticRigidity.PriceB,
  `PlanarDistinctDistances.distSet, `PlanarDistinctDistances.D, `PlanarDistinctDistances.DistBound,
  `PlanarDistinctDistances.ConjStable, `PlanarDistinctDistances.simil, `PlanarDistinctDistances.PriceBoxIn,
  `PlanarDistinctDistances.Prop45]

elab "#depth_one" : command => do
  let env ← getEnv
  let mut acc : Array Name := #[]
  let mut todo : Array Name := depthOneRoots.toArray
  let mut seen : Array Name := #[]
  -- follow our own and Goel's auxiliary definitions, collect every other constant once
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.push n
    let some ci := env.find? n | throwError m!"unknown {n}"
    let mut used : Array Name := ci.type.getUsedConstants
    if let some v := ci.value? then used := used ++ v.getUsedConstants
    for c in used do
      let r := c.getRoot
      if r == `ArithmeticRigidity || r == `PlanarDistinctDistances then
        todo := todo.push c
      else if !acc.contains c then
        acc := acc.push c
  let sorted := acc.qsort (fun a b => a.toString < b.toString)
  for c in sorted do
    logInfo m!"{c}"
  logInfo m!"followed {seen.size} of ours and Goel's, {sorted.size} other constants"
#depth_one
