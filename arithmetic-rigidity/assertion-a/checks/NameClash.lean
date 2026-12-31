import Lean
open Lean

/-!
Which declaration names do two sets of Lean files share?

Written by Claude, 31 December 2026, for the check of `../README.md`: Astra's package and D. Goel's
package with Tau Ceti cannot be imported into one file if they declare two different things under one
name. Run it in `../../lean` after `lake build`:

    lake env lean --run ../assertion-a/checks/NameClash.lean \
        Application.PriceObstruction PlanarDistinctDistances Application,Reusable PlanarDistinctDistances,TauCeti

Arguments: the modules to load for side A, the modules to load for side B, the root names of the files
that count as side A, the same for side B. Each side is loaded into an environment of its own. A shared
name is harmless only if both sides declare a theorem with the same universe parameters and the same
statement (`SAME-THEOREM`); that is the test Lean applies when it imports two files. Anything else is a
`CLASH`. The output of the run of 31 December is `name-clash.txt`.
-/

/-- All constants of the environment that come from modules whose root is in `roots`. -/
def collect (env : Environment) (roots : List Name) : Std.HashMap Name (ConstantInfo × Name) :=
  env.constants.fold (init := ({} : Std.HashMap Name (ConstantInfo × Name))) fun s n ci =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if roots.contains m.getRoot then s.insert n (ci, m) else s
    | none => s

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def sameThm (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.type == b.type && a.levelParams == b.levelParams &&
  match a, b with
  | .thmInfo x, .thmInfo y => x.all == y.all
  | _, _ => false

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modsA := (args.getD 0 "").splitOn "," |>.map String.toName
  let modsB := (args.getD 1 "").splitOn "," |>.map String.toName
  let rootsA := (args.getD 2 "").splitOn "," |>.map String.toName
  let rootsB := (args.getD 3 "").splitOn "," |>.map String.toName
  let envA ← importModules (modsA.toArray.map ({module := ·})) {} (loadExts := false)
  let a := collect envA rootsA
  IO.println s!"A: {a.size} names declared in files under {rootsA}, loaded through {modsA}"
  let envB ← importModules (modsB.toArray.map ({module := ·})) {} (loadExts := false)
  let b := collect envB rootsB
  IO.println s!"B: {b.size} names declared in files under {rootsB}, loaded through {modsB}"
  let mut common := 0
  let mut bad := 0
  for (n, (ci, m)) in a.toList do
    if let some (cj, m') := b[n]? then
      common := common + 1
      let ok := sameThm ci cj
      if !ok then bad := bad + 1
      IO.println s!"{if ok then "SAME-THEOREM" else "CLASH"}\t{n}\t{kind ci}\t{m}\t{kind cj}\t{m'}"
  IO.println s!"shared names: {common}; clashes: {bad}"
