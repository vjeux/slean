import Lean
/-!
spec 027 FR43: what the engine knows of a term holds in the environment it was found in, and no longer. One name, declared,
undone and declared otherwise: with another value, another type, as an axiom, as another class's instance. Each time it's asked
about in a new `Meta` state, whose own caches are empty, so nobody but the engine could still give the last answer.
-/
open Lean Meta

def sorted (n : Nat) : Expr := mkSort (.ofNat n)
def nat := mkConst ``Nat
def nats : Nat → Expr
  | 0 => nat
  | n + 1 => .forallE `x nat (nats n) .default
def constantly (n v : Nat) : Expr := n.fold (fun _ _ e => .lam `x nat e .default) (mkNatLit v)

/-- `ask` in a new `Meta` state, `c` declared for it alone. -/
def declaring (what : String) (d : Declaration) (ask : MetaM MessageData) : CoreM Unit := do
  let env ← getEnv
  addDecl d
  let said ← (do addMessageContext (← ask)).run'
  setEnv env
  logInfo m!"{what}: {said}"

def value (n v : Nat) : Declaration :=
  .defnDecl { name := `named, levelParams := [], type := nats n, value := constantly n v, hints := .abbrev, safety := .safe }

def c := mkConst `named
def say (x : MetaM MessageData) : MetaM MessageData := try x catch e => return m!"throws {e.toMessageData}"

def questions : List (String × MetaM MessageData) := [
  ("whnf c", do return m!"{← whnf c}"),
  ("whnf (c 1)", do return m!"{← whnf (mkApp c (mkNatLit 1))}"),
  ("whnfCore ((fun _ => c) 1)", do return m!"{← whnfCore (mkApp (.lam `x nat c .default) (mkNatLit 1))}"),
  ("reducible", do return m!"{← withReducible <| whnf c}"),
  ("type of c", do return m!"{← inferType c}"),
  ("type of c 1", do return m!"{← inferType (mkApp c (mkNatLit 1))}"),
  ("is c 1 a type", do return m!"{← isType (mkApp c (mkNatLit 1))}"),
  ("arguments", do return m!"{(← getFunInfo c).paramInfo.size}"),
  ("arguments of c 1", do return m!"{(← getFunInfo (mkApp c (mkNatLit 1))).paramInfo.size}"),
  ("c + 1 =?= 6", do return m!"{← isDefEq (← mkAdd c (mkNatLit 1)) (mkNatLit 6)}"),
  ("c 1 =?= 6", do return m!"{← isDefEq (mkApp c (mkNatLit 1)) (mkNatLit 6)}")]

run_meta
  for (what, q) in questions do
    for (how, d) in [("5", value 0 5), ("6", value 0 6), ("fun _ => 6", value 1 6), ("fun _ _ => 7", value 2 7),
        ("an axiom", .axiomDecl { name := `named, levelParams := [], type := nat, isUnsafe := false }),
        ("an axiom for a function", .axiomDecl { name := `named, levelParams := [], type := nats 1, isUnsafe := false }),
        ("opaque", .opaqueDecl { name := `named, levelParams := [], type := nat, value := mkNatLit 5, isUnsafe := false, all := [`named] }),
        ("5", value 0 5)] do
      declaring s!"{what}, c := {how}" d (say q)

-- The same for what's known of a class and its instance.
class K (α : Type) where k : Nat
def instances : List (String × MetaM MessageData) := [
  ("whnf (K.k Nat c)", do return m!"{← whnf (mkApp2 (mkConst ``K.k) nat c)}"),
  ("K.k Nat c =?= 1", do return m!"{← withReducibleAndInstances <| isDefEq (mkApp2 (mkConst ``K.k) nat c) (mkNatLit 1)}"),
  ("whnfR (K.k Nat c)", do return m!"{← whnfR (mkApp2 (mkConst ``K.k) nat c)}")]

run_meta
  for (what, q) in instances do
    for v in [1, 2, 1] do
      let d := .defnDecl { name := `named, levelParams := [], type := mkApp (mkConst ``K) nat, value := mkApp2 (mkConst ``K.mk) nat (mkNatLit v), hints := .abbrev, safety := .safe }
      declaring s!"{what}, k := {v}" d (say q)
      declaring s!"{what}, k := {v}, reducible" d (do setReducibilityStatus `named .reducible; say q)
