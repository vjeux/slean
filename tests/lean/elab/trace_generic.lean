import Lean
open Lean Meta

/-! Trace's monad-generic API, RBMap's generic operations, the persistent hash map iterator and
`Expr.forEachWhere`, run through the interpreter (so through their compiled, generic entries). -/

abbrev M := ReaderT Nat MetaM

def traced (x : Nat) : M Bool := do
  trace[Meta.debug] "plain {x}"
  trace[Meta.debug] (m!"term {x}" : MessageData)
  withTraceNode `Meta.debug (fun r => return m!"node {x} {r.toOption}") do
    addTrace `Meta.debug m!"inside {x}"
    return x % 2 == 0

def tracedBefore (x : Nat) : M (Option Nat) :=
  withTraceNodeBefore `Meta.debug (fun _ => return m!"before {x}") do
    if x == 3 then throwError "three" else return some x

def tracedPrime (x : Nat) : M Nat :=
  withTraceNode' `Meta.debug do
    return (x + 1, m!"prime {x}")

set_option trace.Meta.debug true in
#eval show MetaM Unit from do
  for x in [1, 2, 3] do
    let b ← (traced x).run 0
    let o ← try (tracedBefore x).run 0 catch _ => pure none
    let p ← (tracedPrime x).run 0
    logInfo m!"{x}: {b} {o} {p}"

def rb : RBMap Nat String compare := RBMap.ofList [(3, "c"), (1, "a"), (2, "b")]

#eval show IO Unit from do
  let mut acc := ""
  for (k, v) in rb do
    if k == 3 then break
    acc := acc ++ s!"{k}{v} "
  IO.println acc
  IO.println (repr rb)
  let mapped := rb.val.mapM (M := Option) fun k v => if k < 10 then some (v ++ v) else none
  IO.println (mapped.map fun t => t.revFold (fun ps k v => (k, v) :: ps) [])

#eval show IO Unit from do
  let m : PersistentHashMap Nat String := (List.range 40).foldl (fun m i => m.insert i s!"v{i}") {}
  let mut n := 0
  let mut sum := 0
  for (k, _) in m.iter do
    n := n + 1
    sum := sum + k
  IO.println s!"{n} {sum}"

def collectFVarsW (e : Expr) : StateRefT (Array Expr) MetaM Unit :=
  e.forEachWhere Expr.isFVar fun f => modify (·.push f)

def countW (e : Expr) : StateRefT Nat MetaM Unit :=
  e.forEachWhere (fun _ => true) (fun _ => modify (· + 1)) (stopWhenVisited := true)

#eval show MetaM Unit from do
  let e ← withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let e := mkApp2 (mkConst ``Nat.add) x (mkApp2 (mkConst ``Nat.add) y x)
    let (_, fvars) ← (collectFVarsW e).run #[]
    let (_, all) ← (countW e).run 0
    let names ← fvars.mapM (·.fvarId!.getUserName)
    return m!"{names} {all}"
  logInfo e
