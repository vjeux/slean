import Lean
open Lean
set_option linter.all false

/-! A value beside its structure's constructor applied to its fields, where the constructor's file says other numbers of parameters and fields than its type has. No kernel
makes such a file, and `leanchecker` refuses it. Lean v4.37 gives a constructor the arguments that its type still wants, whatever the numbers say, and compares each argument
behind so many parameters with a field: none where there are no more, and with an error where there's no such field. Lean up to v4.36 counts the arguments first, and leaves
it where the numbers say another count (`try_eta_struct_core`, src/kernel/type_checker.cpp). -/

structure Pair where
  first : Nat
  second : Nat
structure Alone (α : Type) where
  only : α
structure Marked (h : True) : Type where
  mark : True

run_meta do
  let env ← getEnv
  let (nat, true_, intro) := (mkConst ``Nat, mkConst ``True, mkConst ``True.intro)
  let (pair, alone, marked) := (mkConst ``Pair, mkApp (mkConst ``Alone) nat, mkApp (mkConst ``Marked) intro)
  let x := Expr.bvar 0
  -- for each `x` of the type: `x`, and what it is by its fields; the last two are functions, beside constructors that lack their last argument
  let asked := #[("two fields", pair, mkApp2 (mkConst ``Pair.mk) (.proj ``Pair 0 x) (.proj ``Pair 1 x)),
    ("a parameter", alone, mkApp2 (mkConst ``Alone.mk) nat (.proj ``Alone 0 x)),
    ("a parameter like the field", marked, mkApp2 (mkConst ``Marked.mk) intro (.proj ``Marked 0 x)),
    ("a function", .forallE `h true_ marked .default, mkApp (mkConst ``Marked.mk) intro),
    ("a function without a parameter", .forallE `n nat pair .default, mkApp (mkConst ``Pair.mk) (mkRawNatLit 0))]
  for params in [0, 1, 2, 3] do
    for fields in [0, 1, 2, 3] do
      let of (n : Name) := (`Pair).isPrefixOf n || (`Alone).isPrefixOf n || (`Marked).isPrefixOf n
      let its := env.constants.map₂.toList.toArray.filterMap fun (n, c) => if of n then some c else none
      let its := its.filterMap fun
        | .ctorInfo v => some (.ctorInfo { v with numParams := params, numFields := fields })
        | c@(.inductInfo _) | c@(.recInfo _) => some c
        | _ => none
      let over ← IO.FS.withTempDir fun dir => do
        let m := Name.mkSimple s!"P{params}F{fields}"
        -- (with the tree of names by which Lean 4.37 finds the constants: `saveModuleData` would leave it out)
        let data : ModuleData :=
          { isModule := false, imports := #[{ module := `Init }], constNames := its.map (·.name), constants := its, extraConstNames := #[], entries := #[] }
        saveModuleDataParts m #[(dir / s!"{m}.olean", data)]
        searchPathRef.modify (dir :: ·)
        importModules #[{ module := m }] {}
      let ask (type a b : Expr) : String :=
        match Kernel.isDefEq over {} (.lam `x type a .default) (.lam `x type b .default) with
        | .ok true => "equal"
        | .ok false => "different"
        | .error (.invalidProj ..) => "no such field"
        | .error _ => "another error"
      let says := asked.map fun (what, type, b) =>
        let (one, other) := (ask type x b, ask type b x)
        s!"{what}: {if one == other then one else s!"{one}, {other}"}"
      IO.println s!"{params} and {fields}: {"; ".intercalate says.toList}"
