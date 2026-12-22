import Lean
-- olean/db, Dec 21 2026 (main 64541aa8b): the kind of error the kernel gives. Run on stock 4.36.0 and on slean and
-- compare. Different today: `unknown type`, `unknown value`, `declared name`, `inductive again`, `ctor name`,
-- `mutual same name`, `axiom again`, `opaque unknown` (stock: `unknownConstant` or `alreadyDeclared`; slean: `other`),
-- the text for `bvar`, and `isDefEq`/`whnf`/`check` on `unknown`, `mvar` and `bvar`.
open Lean Elab Command
def kindOf : Kernel.Exception → String
  | .unknownConstant e n => s!"unknownConstant {n} {(e.find? n).isSome} {(e.constants.find? ``Nat).isSome}"
  | .alreadyDeclared e n => s!"alreadyDeclared {n} {(e.constants.find? ``Nat).isSome}"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other m => s!"other {m}"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"
def show' (r : Except Kernel.Exception Environment) : String := match r with | .ok _ => "ok" | .error e => kindOf e
def nat := mkConst ``Nat
def defn (type value : Expr) (levels : List Name := []) (n : Name := `fresh) : Declaration := .defnDecl { name := n, levelParams := levels, type, value, hints := .abbrev, safety := .safe }
def thm (type value : Expr) : Declaration := .thmDecl { name := `fresh, levelParams := [], type, value }
def cases : List (String × Declaration) := [
  ("unknown type", defn (mkConst `nowhere) (mkNatLit 1)),
  ("unknown value", defn nat (mkConst `nowhere)),
  ("declared name", defn nat (mkNatLit 1) [] ``Nat.add),
  ("type mismatch", defn nat (mkStrLit "a")),
  ("mvar", defn nat (mkMVar ⟨`m⟩)),
  ("fvar", defn nat (mkFVar ⟨`f⟩)),
  ("fun expected", defn nat (mkApp (mkNatLit 1) (mkNatLit 2))),
  ("type expected", defn (mkNatLit 1) (mkNatLit 2)),
  ("let", defn nat (.letE `x nat (mkStrLit "a") (mkNatLit 1) false)),
  ("app mismatch", defn nat (mkApp (mkConst ``Nat.succ) (mkStrLit "a"))),
  ("proj", defn nat (.proj ``Nat 0 (mkNatLit 1))),
  ("proj index", defn nat (.proj ``Prod 5 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (mkNatLit 1) (mkNatLit 2)))),
  ("thm not prop", thm nat (mkNatLit 1)),
  ("dup level", defn nat (mkNatLit 1) [`u, `u]),
  ("level param", defn (mkSort (.param `v)) nat),
  ("level count", defn nat (mkApp2 (mkConst ``id []) nat (mkNatLit 1))),
  ("bvar", defn nat (.bvar 3)),
  ("quot", .quotDecl),
  ("inductive again", .inductDecl [] 0 [{ name := ``Nat, type := mkSort 1, ctors := [] }] false),
  ("inductive bad type", .inductDecl [] 0 [{ name := `I, type := nat, ctors := [] }] false),
  ("inductive bad ctor", .inductDecl [] 0 [{ name := `I, type := mkSort 1, ctors := [{ name := `I.a, type := nat }] }] false),
  ("inductive negative", .inductDecl [] 0 [{ name := `I, type := mkSort 1, ctors := [{ name := `I.a, type := .forallE `x (.forallE `y (mkConst `I) nat .default) (mkConst `I) .default }] }] false),
  ("ctor name", .inductDecl [] 0 [{ name := `I, type := mkSort 1, ctors := [{ name := ``Nat.add, type := mkConst `I }] }] false),
  ("mutual same name", .inductDecl [] 0 [{ name := `I, type := mkSort 1, ctors := [] }, { name := `I, type := mkSort 1, ctors := [] }] false),
  ("params", .inductDecl [] 2 [{ name := `I, type := mkSort 1, ctors := [] }] false),
  ("axiom again", .axiomDecl { name := ``Nat.add, levelParams := [], type := nat, isUnsafe := false }),
  ("opaque unknown", .opaqueDecl { name := `o, levelParams := [], type := nat, value := mkConst `nowhere, isUnsafe := false, all := [`o] })
]
run_cmd do
  let env ← getEnv
  for (n, d) in cases do
    logInfo m!"{n}: {show' (env.addDeclCore 0 1000 d none)}"
  for (n, a, b) in [("ok", nat, nat), ("unknown", mkConst `nowhere, nat), ("mvar", mkMVar ⟨`m⟩, nat), ("fvar", mkFVar ⟨`f⟩, nat), ("bvar", mkBVar 0, nat)] do
    let r := match Kernel.isDefEq env {} a b with | .ok b => s!"{b}" | .error e => kindOf e
    let w := match Kernel.whnf env {} a with | .ok b => s!"{b}" | .error e => kindOf e
    let c := match Kernel.check env {} a with | .ok b => s!"{b}" | .error e => kindOf e
    logInfo m!"{n}: isDefEq {r}, whnf {w}, check {c}"
