import Lean
open Lean

/-! Which of `Kernel.Exception`'s constructors Lean's kernel rejects a declaration with, for its
names above all: a program that matches on the exception takes the case it takes on Lean's kernel. -/

def kind : Kernel.Exception → String
  | .unknownConstant _ n => s!"unknownConstant {n}"
  | .alreadyDeclared _ n => s!"alreadyDeclared {n}"
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars _ n _ => s!"declHasMVars {n}"
  | .declHasFVars _ n _ => s!"declHasFVars {n}"
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch _ _ n .. => s!"letTypeMismatch {n}"
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp _ n _ => s!"thmTypeIsNotProp {n}"
  | .other m => s!"other: {m}"
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

def answer (what : String) (d : Declaration) : CoreM Unit := do
  match (← getEnv).addDeclCore 0 512 d none with
  | .ok _ => IO.println s!"{what}: accepted"
  | .error e => IO.println s!"{what}: {kind e}"

axiom Taken : Nat
axiom Taken.mk : Nat
axiom Rec.rec : Nat
axiom Nested.rec_1 : Nat

def nat := mkConst ``Nat
def zero := mkConst ``Nat.zero
def true' := mkConst ``True
def type := mkSort 1
def arrow (a b : Expr) := Expr.forallE `a a b .default

def ax (n : Name) (t : Expr) (us : List Name := []) : Declaration :=
  .axiomDecl { name := n, levelParams := us, type := t, isUnsafe := false }
def defn (n : Name) (t v : Expr) (s : DefinitionSafety := .safe) : DefinitionVal :=
  { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := s }
def thm (n : Name) (t v : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := [], type := t, value := v }
def opaq (n : Name) (t v : Expr) : Declaration :=
  .opaqueDecl { name := n, levelParams := [], type := t, value := v, isUnsafe := false }
/-- Types without parameters, each its name, its type and its constructors. -/
def ind (ts : List (Name × Expr × List (Name × Expr))) : Declaration :=
  .inductDecl [] 0 (ts.map fun (n, t, cs) =>
    { name := n, type := t, ctors := cs.map fun (c, t) => { name := c, type := t } }) false

run_meta do
  -- a name the environment has: before anything else of the declaration
  answer "an axiom of a taken name" (ax `Taken nat)
  answer "one whose type has an error too" (ax `Taken (mkApp zero zero))
  answer "one with two levels of a name too" (ax `Taken nat [`u, `u])
  answer "a definition" (.defnDecl (defn `Taken nat zero))
  answer "an unsafe one" (.defnDecl (defn `Taken nat zero .unsafe))
  answer "a partial one" (.defnDecl (defn `Taken nat zero .partial))
  answer "a theorem" (thm `Taken true' (mkConst ``True.intro))
  answer "an opaque constant" (opaq `Taken nat zero)
  -- a mutual block: each member in turn
  let mutualOf (ds : List DefinitionVal) := Declaration.mutualDefnDecl ds
  answer "a mutual block, its second name taken"
    (mutualOf [defn `a nat zero .unsafe, defn `Taken nat zero .unsafe])
  answer "one whose second type names the first"
    (mutualOf [defn `a type nat .unsafe, defn `b (mkConst `a) zero .unsafe])
  answer "one whose first type names the second"
    (mutualOf [defn `a (mkConst `b) zero .unsafe, defn `b type nat .unsafe])
  answer "one of a name twice"
    (mutualOf [defn `a nat zero .unsafe, defn `a nat zero .unsafe])
  answer "one of two safeties"
    (mutualOf [defn `a nat zero .unsafe, defn `b nat zero .partial])
  answer "an empty one" (mutualOf [])
  -- an inductive block: each name among the block's other checks
  let x := mkConst `X
  answer "a type of a taken name" (ind [(`Taken, type, [])])
  answer "a type whose recursor's name is taken" (ind [(`Rec, type, [])])
  answer "a constructor of a taken name" (ind [(`X, type, [(`Taken.mk, x)])])
  answer "a constructor of the type's recursor's name" (ind [(`X, type, [(`X.rec, x)])])
  answer "one not positive too" (ind [(`X, type, [(`X.rec, arrow (arrow x nat) x)])])
  answer "a constructor of the type's name" (ind [(`X, type, [(`X, x)])])
  answer "two constructors of a name" (ind [(`X, type, [(`X.mk, x), (`X.mk, x)])])
  answer "two of a taken name" (ind [(`X, type, [(`Taken.mk, x), (`Taken.mk, x)])])
  answer "two types of a name" (ind [(`X, type, []), (`X, type, [])])
  answer "two types' constructors of a name"
    (ind [(`X, type, [(`c, x)]), (`Y, type, [(`c, mkConst `Y)])])
  answer "a type that is none before a taken name"
    (ind [(`X, zero, []), (`Taken, type, [])])
  answer "a constructor's type that is none before one of a taken name"
    (ind [(`X, type, [(`X.mk, mkApp zero zero), (`Taken.mk, x)])])
  answer "a metavariable after a taken name"
    (ind [(`Taken, type, []), (`X, type, [(`X.mk, .mvar ⟨`m⟩)])])
  let nested := arrow (mkApp (mkConst ``List [0]) (mkConst `Nested)) (mkConst `Nested)
  answer "a nested type whose second recursor's name is taken"
    (ind [(`Nested, type, [(`Nested.mk, nested)])])
  answer "one whose constructor has its recursor's name"
    (ind [(`Nested, type, [(`Nested.rec, nested)])])
  -- the other kinds
  answer "an unknown constant" (ax `a (mkConst `nowhere))
  answer "one under a binder" (ax `a (arrow nat (mkApp (mkConst `nowhere) (.bvar 0))))
  answer "one in a value" (.defnDecl (defn `a nat (mkConst `nowhere)))
  answer "one in an unsafe value, which names itself too"
    (.defnDecl (defn `a nat (mkApp2 (mkConst ``Nat.add) (mkConst `a) (mkConst `nowhere)) .unsafe))
  answer "the definition itself in a safe value" (.defnDecl (defn `a nat (mkConst `a)))
  answer "one in a mutual block's value"
    (mutualOf [defn `a nat (mkConst `b) .unsafe, defn `b nat (mkConst `nowhere) .unsafe])
  answer "one in a constructor's type"
    (ind [(`X, type, [(`X.mk, arrow (mkConst `nowhere) x)])])
  answer "one as a projection's structure" (.defnDecl (defn `a nat (.proj `nowhere 0 zero)))
  answer "a metavariable" (ax `a (.mvar ⟨`m⟩))
  answer "a free variable" (.defnDecl (defn `a nat (.fvar ⟨`f⟩)))
  answer "two levels of a name" (ax `a nat [`u, `u])
  answer "a type that is none" (ax `a zero)
  answer "a value of another type" (.defnDecl (defn `a nat type))
  answer "a function that is none" (.defnDecl (defn `a nat (mkApp zero zero)))
  answer "an argument of another type" (.defnDecl (defn `a nat (mkApp (mkConst ``Nat.succ) nat)))
  answer "a `let` value of another type"
    (.defnDecl (defn `a nat (.letE `v nat nat zero false)))
  answer "a projection of no structure" (.defnDecl (defn `a nat (.proj ``Nat 0 zero)))
  answer "a theorem of data" (thm `a nat zero)
  answer "a level that is not declared" (ax `a (mkSort (.param `u)))
  answer "the wrong number of levels" (ax `a (mkConst ``List [0, 0]))
