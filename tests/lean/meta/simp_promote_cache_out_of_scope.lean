import Lean
open Lean Meta Elab Tactic

/-!
spec 027 FR27: a call whose `Simp.State` cache holds a result with a variable out of the call's
local context (an earlier call's hypothesis: `mvcgen`'s calls share their state) answers a
cache hit with that result, as Lean's does; the native engine takes such entries as they are.
In a child process with `SLEAN_DEBUG=simp-native-stats`, every call is answered natively.
(The reference prints no stats.)
-/

opaque c : Nat
opaque d : Nat

elab "cachetest" : tactic => do
  let eq ← mkEq (mkConst ``c) (mkConst ``d)
  let e := mkConst ``c
  -- Under a hypothesis `h : c = d`, simp rewrites `c` with it: its cache keeps the result, whose
  -- proof is `h`.
  let s ← withLocalDeclD `h eq fun h => do
    let thms ← SimpTheoremsArray.addTheorem #[← getSimpTheorems] (.fvar h.fvarId!) h
    let ctx ← Simp.mkContext (simpTheorems := thms) (congrTheorems := ← getSimpCongrTheorems)
    let (r, s) ← Simp.mainCore e ctx {} (methods := Simp.mkDefaultMethodsCore #[])
    logInfo m!"under h: {r.expr}"
    return s
  -- The same state, outside `h`'s scope: the cached result answers.
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.mainCore e ctx s (methods := Simp.mkDefaultMethodsCore #[])
  logInfo m!"outside: {r.expr}"

/--
info: under h: d
---
info: outside: d
-/
#guard_msgs in
example : True := by
  cachetest
  trivial

def dir : System.FilePath := "simp_promote_cache_out_of_scope_dir"

def src : String := "
import Lean
open Lean Meta Elab Tactic

opaque c : Nat
opaque d : Nat

elab \"cachetest\" : tactic => do
  let eq ← mkEq (mkConst ``c) (mkConst ``d)
  let e := mkConst ``c
  let s ← withLocalDeclD `h eq fun h => do
    let thms ← SimpTheoremsArray.addTheorem #[← getSimpTheorems] (.fvar h.fvarId!) h
    let ctx ← Simp.mkContext (simpTheorems := thms) (congrTheorems := ← getSimpCongrTheorems)
    let (_, s) ← Simp.mainCore e ctx {} (methods := Simp.mkDefaultMethodsCore #[])
    return s
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.mainCore e ctx s (methods := Simp.mkDefaultMethodsCore #[])
  logInfo m!\"outside: {r.expr}\"

example : True := by
  cachetest
  trivial
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CacheOutOfScope.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  IO.println out.stdout
  match notNative out.stderr with
  | [] => IO.println "every simp call native"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
