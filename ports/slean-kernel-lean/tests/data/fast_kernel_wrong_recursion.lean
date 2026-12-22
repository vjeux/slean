import Lean
open Lean Meta

/-! A wrong definition and a theorem that computes with it, both waiting behind a slow check. Lean's
kernel rejects `count`, then checks `late` with `count` an axiom (the elaborator adds it so after its
error). Computing with `count`'s value (`count n = r Nat.succ`, `r` the number before) never ends. -/

inductive P (n : Nat) : Prop where
  | intro : P n

def nat := mkConst ``Nat

/-- `fun n => Nat.rec Nat.zero (fun n r => r Nat.succ) n`, ill-typed. -/
def countValue : Expr :=
  .lam `n nat (mkApp4 (mkConst ``Nat.rec [1]) (.lam `x nat nat .default) (mkConst ``Nat.zero)
    (.lam `n nat (.lam `r nat (mkApp (.bvar 0) (mkConst ``Nat.succ)) .default) .default) (.bvar 0)) .default

/-- `P (count (2 ^ 96 - k))` -/
def big (k : Nat) : Expr := mkApp (mkConst ``P) (mkApp (mkConst `count) (mkRawNatLit (2 ^ 96 - k)))

def loop (n : Nat) : Nat := Nat.rec 0 (fun _ r => (r + 1) % 7) n
def slowN := 100000

run_meta do
  let e := mkApp (mkConst ``loop) (mkNatLit slowN)
  let r := mkNatLit (slowN % 7)
  addDecl <| .thmDecl {
    name := `slow, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) nat e r, value := mkApp2 (mkConst ``Eq.refl [1]) nat r }
  addDecl <| .defnDecl {
    name := `count, levelParams := [], type := .forallE `n nat nat .default
    value := countValue, hints := .regular 1, safety := .safe }
  addDecl <| .thmDecl {
    name := `late, levelParams := [], type := .forallE `h (big 1) (big 0) .default
    value := .lam `h (big 1) (.bvar 0) .default }

theorem fine : 2 + 2 = 4 := rfl
#print axioms fine
