import Lean

/-! spec 010 FR81: what `diagnostics` counted has the order that Lean's own counters have, in which two names on one place stand as they
were counted first: a program can list them, and `linter.tacticCheckInstances` does. -/

open Lean Meta Elab Command

-- 60 definitions, each the next one's
run_cmd
  elabCommand (← `(command| def $(mkIdent `D60) : Type := Nat))
  for i in (List.range 60).reverse do
    elabCommand (← `(command| def $(mkIdent (.mkSimple s!"D{i}")) : Type := $(mkIdent (.mkSimple s!"D{i + 1}"))))

/-- Does `k` and prints what it had to unfold, and what it compared by the arguments first. -/
def counted (k : MetaM Unit) : MetaM Unit := withOptions (diagnostics.set · true) do
  k
  let diag := (← get).diag
  logInfo m!"{diag.unfoldCounter.toList}\n{diag.heuristicCounter.toList}"

run_meta counted do discard <| whnf (.const `D0 [])
run_meta counted do discard <| whnf (.const `D31 []); discard <| whnf (.const `D7 [])
run_meta counted do logInfo m!"{← isDefEq (.const `D3 []) (.const ``Nat [])}"

-- and types that hide each other in functions' arguments
def f (_ : Type) : Type := Nat
def g (a b : Type) : Type := f a × f b
def h (a b : Type) : Type := g a b × g b a
run_meta counted do
  let of (n : Name) (a b : Name) := mkApp2 (.const n []) (.const a []) (.const b [])
  logInfo m!"{← isDefEq (of `h `D0 `D9) (of `h `D20 `D29)} {← isDefEq (of `g `D11 `D40) (of `g `D12 `D41)}"

-- what `simp` unfolds counts, too
run_meta counted do
  let e := mkApp3 (.const ``Eq [1]) (.sort 1) (.const `D33 []) (.const `D58 [])
  let thms ← ((List.range 60).foldlM (init := ({} : SimpTheorems)) fun s i => s.addDeclToUnfold (.mkSimple s!"D{i}"))
  let (r, _) ← simp e (← Simp.mkContext {} (simpTheorems := #[thms]))
  logInfo r.expr

-- the definitions that a goal needs unfolded
theorem hidden (x : D0) (y : D25) (hx : (x : Nat) = y) : (y : Nat) = x := hx.symm
set_option linter.tacticCheckInstances true in
example (x : D0) (y : D25) (hx : @Eq Nat x y) : @Eq Nat y x := by
  exact hidden x y hx
