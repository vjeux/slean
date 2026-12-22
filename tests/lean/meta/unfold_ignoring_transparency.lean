import Lean
/-!
spec 027 FR52: `unfoldDefinition? e (ignoreTransparency := true)` unfolds a definition at every
transparency, alone or applied; without it, where the transparency allows. For each term, at none,
reducible, instances, implicit, default and all: whether it unfolded or threw and the unfoldings
counted, then the term at `all`.
-/
open Lean Meta

def semi (n : Nat) : Nat := n + 1
@[reducible] def red (n : Nat) : Nat := n + 1
@[irreducible] def irr (n : Nat) : Nat := n + 1
def rec1 : Nat → Nat
  | 0 => 0
  | n + 1 => rec1 n
theorem thm : semi 1 = 2 := rfl
axiom ax : Nat → Nat
opaque op : Nat → Nat
def lvl.{u} (α : Sort u) : Sort u := α

def terms : List Expr :=
  let c (n : Name) : Expr := mkConst n
  let on3 (e : Expr) := mkApp e (mkRawNatLit 3)
  let lt := mkConst ``LT.lt [0]
  [c ``semi, on3 (c ``semi), c ``red, on3 (c ``red), c ``irr, on3 (c ``irr), c ``rec1, on3 (c ``rec1), c ``thm,
    c ``ax, on3 (c ``ax), c ``op, on3 (c ``op), lt, mkApp2 lt (c ``Nat) (c ``instLTNat), c ``instLTNat,
    mkConst ``lvl [1], mkConst ``lvl [], mkApp (mkConst ``lvl [1]) (c ``Nat), mkConst ``OfNat.ofNat [0],
    c `missing, on3 (c `missing), c ``Nat, on3 (c ``Nat.succ), mkMData {} (c ``semi), on3 (mkMData {} (c ``semi)),
    mkConst ``Nat.rec [1], mkBVar 0, mkRawNatLit 3, mkSort 1]

def ask (e : Expr) (ignore : Bool) (mode : TransparencyMode) : MetaM (String × Option Expr) := do
  let count : MetaM Nat := return (← get).diag.unfoldCounter.foldl (fun a _ n => a + n) 0
  let before ← count
  let (what, r) ←
    try
      let r ← withTransparency mode <| withOptions (diagnostics.set · true) <|
        unfoldDefinition? e (ignoreTransparency := ignore)
      pure (if r.isSome then "some" else "none", r)
    catch _ => pure ("threw", none)
  return (s!"{what}+{(← count) - before}", r)

run_meta
  for ignore in [true, false] do
    for e in terms do
      let mut out := ""
      let mut last := none
      for mode in [TransparencyMode.none, .reducible, .instances, .implicit, .default, .all] do
        let (s, r) ← ask e ignore mode
        out := out ++ " " ++ s
        last := r
      IO.println s!"{if ignore then "ignoring" else "obeying"} {e}:{out}{last.elim "" fun r => s!" {r}"}"
