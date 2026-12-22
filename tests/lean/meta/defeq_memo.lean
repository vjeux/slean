import Lean

/-!
spec 027 FR13: without a heartbeat limit (or with an eighth of one left), `isExprDefEqAux` of two
terms with free variables and no metavariables may return an answer recorded on the same thread. Unification problems on
free-variable terms that take real work are asked again and again: in one local context, in an
extended one, after a let-variable's value is changed in place (the answer must follow the
declaration, not a recorded entry), and under a heartbeat limit, where the memo runs while an
eighth of it is left. The answers are reference Lean's.
-/

/-- `walk n x` unfolds `n` times to `x`: real work for the unifier on a free variable. -/
def walk : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => walk n x

def pick : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, _, b => b

set_option maxHeartbeats 0

open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `w (mkConst ``Nat) fun w => do
    let t := mkApp2 (mkConst ``walk) (mkNatLit 300) x
    for _ in [0:5] do
      logInfo m!"{← isDefEq t x} {← isDefEq t w}"
    -- An extended local context: the problem's variables keep their declarations.
    withLocalDeclD `z (mkConst ``Nat) fun _ => do
      for _ in [0:3] do
        logInfo m!"{← isDefEq t x} {← isDefEq t w}"

open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => do
  withLocalDeclD `b (mkConst ``Nat) fun b => do
  withLetDecl `y (mkConst ``Nat) (mkNatLit 0) fun y => do
    let t := mkApp2 (mkConst ``walk) (mkNatLit 300) (mkApp3 (mkConst ``pick) y a b)
    for _ in [0:4] do
      logInfo m!"{← isDefEq t a} {← isDefEq t b}"
    -- The same variable, its value changed in place: the answer follows the declaration.
    let lctx := (← getLCtx).modifyLocalDecl y.fvarId! fun d => d.setValue (mkNatLit 1)
    withLCtx lctx (← getLocalInstances) do
      for _ in [0:4] do
        logInfo m!"{← isDefEq t a} {← isDefEq t b}"
    -- And back.
    for _ in [0:2] do
      logInfo m!"{← isDefEq t a} {← isDefEq t b}"

-- Under a heartbeat limit the memo runs while an eighth of it is left; the answers are the same.
set_option maxHeartbeats 200000 in
open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let t := mkApp2 (mkConst ``walk) (mkNatLit 300) x
    for _ in [0:4] do
      logInfo m!"{← isDefEq t x}"
