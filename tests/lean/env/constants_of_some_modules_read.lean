import Lean
/-!
spec 012 FR45: Lean code that reads the constants of some of the imports' modules finds what's theirs: of four modules alone, of a loop
over all of them that ends early, which reads the first ones again behind that, and of all of them by a task each, which read a
module's fields in different orders. (An import makes them one by one as they're asked for, or all at once where a program goes through the modules.)
-/
open Lean Elab Command

def ofNames (ns : Array Name) : UInt64 := ns.foldl (fun h n => mixHash h (hash n)) 7
/-- The same whatever order they have: that of a module's functions isn't stock Lean's in slean. -/
def ofFunctions (ns : Array Name) : UInt64 := ns.foldl (fun h n => h + mixHash 7 (hash n)) 7
def ofConstants (cs : Array ConstantInfo) : UInt64 :=
  cs.foldl (fun h c => mixHash (mixHash h (hash c.name)) (hash c.levelParams.length)) 7

/-- A module's three fields, the one that's read first by `k`. -/
@[noinline] def read (k : Nat) (d : ModuleData) : UInt64 × UInt64 × UInt64 :=
  match k % 3 with
  | 0 => let n := ofNames d.constNames; (n, ofConstants d.constants, ofFunctions d.extraConstNames)
  | 1 => let c := ofConstants d.constants; (ofNames d.constNames, c, ofFunctions d.extraConstNames)
  | _ => let f := ofFunctions d.extraConstNames; (ofNames d.constNames, ofConstants d.constants, f)

-- Four modules, one of which has no constant of its own.
run_cmd do
  let env ← getEnv
  let four := #[`Lean, `Std.Data.HashMap.Basic, `Init.Data.List.Basic, `Init.Prelude]
  for n in four, k in [0:4] do
    let some i := env.getModuleIdx? n | throwError "no {n}"
    logInfo m!"{n}: {read k env.header.moduleData[i.toNat]!}"

-- The first modules of a loop, then those again and the last one.
run_cmd do
  let all := (← getEnv).header.moduleData
  let mut sum : UInt64 := 7
  for d in all, k in [0:all.size] do
    if k == 100 then break
    sum := mixHash sum (hash (read k d))
  for k in [0:100] do sum := mixHash sum (hash (read (k + 1) all[k]!))
  logInfo m!"{sum} {read 0 all.back!}"

-- All of them, by a task each.
run_cmd do
  let all := (← getEnv).header.moduleData
  let tasks := all.mapIdx fun k d => Task.spawn fun _ => read k d
  let one := all.map (read 1)
  logInfo m!"{tasks.size == all.size} {(tasks.map (·.get)) == one} {hash one}"
