module
public import Lean
public meta import Lean
open Lean Meta

/-! spec 027 FR39: Meta's questions about one constant from both sides of a module in turn (`withExporting`): the public
side has the type alone of a definition that isn't exposed. Between them constants are declared, taken back, and declared
again as something else, while proofs are still being checked on other threads. Each answer is that of the side and of the
declarations at that moment. -/

public def hidden (n : Nat) : Nat := n + 1
@[expose] public def shown (n : Nat) : Nat := n + 1
@[expose, reducible] public def alias : Nat → Nat := shown
def mine (n : Nat) : Nat := n + 1
public structure Pt where
  x : Nat
  y : Fin (x + 1)
public instance : Add Pt := ⟨fun a b => ⟨a.x + b.x, 0⟩⟩
public instance : Inhabited Pt := ⟨⟨7, 3⟩⟩
@[expose] public def matched : Option Nat → Nat
  | some n => n + 2
  | none => 5
public def matchedHidden : Option Nat → Nat
  | some n => n + 2
  | none => 5
public theorem late (n : Nat) : hidden n = n + 1 := by unfold hidden; rfl

meta def says (k : MetaM MessageData) : MetaM String := do
  try return (← (← k).toString).replace "\n" " " catch ex => return "threw " ++ (← ex.toMessageData.toString).replace "\n" " "

/-- What Meta says of `c 2` and of `c` itself. -/
meta def asked (c : Name) (arg : Expr) (value : Expr) : MetaM String := do
  let e := mkApp (.const c []) arg
  let r := #[← says (return m!"{← whnf e}"), ← says (return m!"{← isDefEq e value}"),
    ← says (return m!"{← withReducible <| whnf e}"), ← says (return m!"{← inferType (.const c [])}"),
    ← says (return m!"{← unfoldDefinition? e}")]
  return ", ".intercalate r.toList

meta def sides (what : String) (k : MetaM String) : MetaM Unit := do
  for exporting in [false, true, true, false, true, false] do
    IO.println s!"{what} {if exporting then "outside" else "inside"}: {← withExporting (isExporting := exporting) k}"

run_meta do
  let two := mkNatLit 2
  let some2 ← mkAppM ``some #[two]
  for c in [``hidden, ``shown, ``alias, ``mine] do
    sides s!"{c}" (asked c two (mkNatLit 3))
  for c in [``matched, ``matchedHidden] do
    sides s!"{c}" (asked c some2 (mkNatLit 4))
  sides "projections" do
    let d ← mkAppOptM ``default #[mkConst ``Pt, none]
    says (return m!"{← whnf (← mkAppM ``Pt.x #[d])}, {← synthInstance (← mkAppM ``Add #[mkConst ``Pt])}, {← isDefEq (← mkAppM ``Pt.x #[d]) (mkNatLit 7)}")
  sides "late" (says do return m!"{← isDefEq (← inferType (mkApp (.const ``late []) two)) (← mkEq (mkApp (.const ``hidden []) two) (mkNatLit 3))}")

/-- Adds `n := v`, whose value the public side sees where `exposed`. -/
meta def define (n : Name) (v : Expr) (exposed : Bool) : MetaM Unit := do
  let decl := .defnDecl { name := n, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
  withExporting (isExporting := exposed) (addDecl decl)

/-! Constants that come and go. -/
run_meta do
  for i in [1, 2, 3] do
    for exposed in [true, false] do
      withoutModifyingEnv do
        define `new (mkNatLit i) exposed
        define `newer (.app (.const ``hidden []) (.const `new [])) (!exposed)
        for c in [`new, `newer] do
          sides s!"{c} {i} {exposed}" do
            let e := Expr.const c []
            says (return m!"{← whnf e}, {← isDefEq e (mkNatLit 2)}, {← unfoldDefinition? e}")
    sides s!"without {i}" (says (return m!"{← whnf (.const `new [])}"))

/-! And while theorems are being proved. -/
run_meta do
  let n := mkNatLit 2000
  let t ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HPow.hPow #[mkNatLit 3, n], mkNatLit 2]) (mkNatLit 1)
  for i in [0:6] do
    let name := (`slow).appendIndexAfter i
    addDecl (.thmDecl { name, levelParams := [], type := t, value := ← mkDecideProof t })
    sides s!"{name}" do
      let e := mkApp (.const ``hidden []) (mkNatLit i)
      says (return m!"{← inferType (.const name [])}, {← whnf e}, {← isDefEq e (mkNatLit (i + 1))}")
