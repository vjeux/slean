import Lean
open Lean Meta
set_option linter.all false

/-! The number of parameters that an inductive declaration says it has, which only a metaprogram can write past 32 bits: Lean v4.37 reads
it whole, and Lean v4.36 in 32 bits (`check_uniform_ind_occs`, `elim_nested_inductive_fn` and `add_inductive_fn`, src/kernel/inductive.cpp).
2^63 and more is too big for both. -/

run_meta do
  let type := mkSort 1
  let ask (what : String) (type : Expr) (ctors : List Expr) : MetaM Unit := do
    for n in [0, 1, 2^32 - 1, 2^32, 2^32 + 1, 2^63 - 1, 2^63, 2^64 + 1] do
      let ctors := ctors.map fun t => { name := `T.mk, type := t }
      let decl := .inductDecl [] n [{ name := `T, type, ctors }] false
      let answer := match (← getEnv).toKernelEnv.addDecl {} decl with
        | .ok env => match env.find? `T with
          | some (.inductInfo i) => s!"accept, with {i.numParams}"
          | _ => "accept"
        | .error (.other m) => s!"refuse ({m})"
        | .error _ => "refuse"
      IO.println s!"{what}, {n}: {answer}"
  let t := mkConst `T
  let nat := mkConst ``Nat
  ask "no parameter" type [t]
  ask "no parameter, no constructor" type []
  ask "one parameter" (.forallE `x nat type .default) [.forallE `x nat (.app t (.bvar 0)) .default]
  ask "a nested occurrence" type [.forallE `x (.app (mkConst ``List [0]) t) t .default]
