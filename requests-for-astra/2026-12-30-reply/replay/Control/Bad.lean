import Lean
open Lean Elab Command

/-!
# Positive control for the kernel checkers

This file is NOT part of the proof. It is a test of the checkers.

It adds a "theorem" `ReplayControl.bad : False` whose proof term is `True.intro`, which has the
wrong type, with Lean's kernel check switched off (`debug.skipKernelTC`). Lean compiles the file,
and `#print axioms` reports no axioms for it, and none for `0 = 1`, which follows from it.

So a clean `#print axioms` alone does not show that a proof was checked. A kernel replay does:
`leanchecker Control.Bad` must reject this module, and so must any checker that reads its export.
-/

set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl <| Declaration.thmDecl {
    name := `ReplayControl.bad
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }

theorem ReplayControl.zero_eq_one : (0 : Nat) = 1 := ReplayControl.bad.elim

#print axioms ReplayControl.bad
#print axioms ReplayControl.zero_eq_one
