import Lean
/-!
spec 002 FR24: a documented `builtin_initialize registerBuiltinAttribute …` registers its doc
comment for the initFn's own hygienic name (the initFn's `_regBuiltin…docString_1` step), which
`findDocString?` returns: `cases_eliminator`, `induction_eliminator`, `refl`, `symm` and
`partial_fixpoint_monotone`.
-/
open Lean

def mkHyg (mods : List String) (decl : List String) (ctx hyg : Nat) : Name :=
  let m := mods.foldl (fun n s => Name.str n s) `_private
  let n := decl.foldl (fun n s => Name.str n s) (Name.num m 0)
  let n := Name.str n "_@"
  let n := mods.foldl (fun n s => Name.str n s) n
  Name.num (Name.str (Name.str (Name.num n ctx) "_hygCtx") "_hyg") hyg

#eval show CoreM Unit from do
  for (mods, decl, ctx) in [(["Lean","Meta","Tactic","ElimInfo"], ["Lean","Meta","initFn"], 913872705),
      (["Lean","Meta","Tactic","ElimInfo"], ["Lean","Meta","initFn"], 2729305610),
      (["Lean","Meta","Tactic","Rfl"], ["Lean","Meta","Rfl","initFn"], 914023288),
      (["Lean","Meta","Tactic","Symm"], ["Lean","Meta","Symm","initFn"], 3447505512),
      (["Lean","Elab","Tactic","Monotonicity"], ["Lean","Meta","Monotonicity","initFn"], 1250514167)] do
    let n := mkHyg mods decl ctx 2
    IO.println s!"{n}:\n{repr (← findDocString? (← getEnv) n)}"
