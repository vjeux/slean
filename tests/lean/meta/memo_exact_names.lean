import Lean

/-!
spec 027 FR12, FR13: a replayed call moves the name generator exactly as the real call would.
`h x =?= h' x` opens a binder (a fresh name) and reduces `walk` on both sides; `f x =?= g x`
unfolds to it. Without a heartbeat limit, both are asked again and again, inside a pair and
alone, so the replay memos record and replay them; a fresh name follows each question, and the
names printed are reference Lean's.
-/

def walk : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => walk n x

def h (x : Nat) : Nat → Nat := fun y => walk 200 (y + x)
def h' (x : Nat) : Nat → Nat := fun z => walk 150 (z + x)
def f (x : Nat) : Nat → Nat := h x
def g (x : Nat) : Nat → Nat := h' x

set_option maxHeartbeats 0

open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let hx := mkApp (mkConst ``h) x
    let hx' := mkApp (mkConst ``h') x
    let fx := mkApp (mkConst ``f) x
    let gx := mkApp (mkConst ``g) x
    let ty ← inferType hx
    let pair (a b : Expr) := mkApp4 (mkConst ``Prod.mk [1, 1]) ty ty a b
    for _ in [0:4] do
      let r ← isDefEq (pair hx fx) (pair hx' gx)
      logInfo m!"pair {r} {← mkFreshId}"
    for _ in [0:4] do
      let r ← isDefEq fx gx
      logInfo m!"alone {r} {← mkFreshId}"
