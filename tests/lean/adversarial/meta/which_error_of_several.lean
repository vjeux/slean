import Lean
/-!
spec 002 FR36: `generalize` with several terms that have no type: the first one's error, as Lean asks for the types from the first to the last.
-/
open Lean Meta
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let s ← saveState
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
  s.restore
run_meta do
  let nat := mkConst ``Nat
  let nn ← mkArrow nat nat
  withLocalDeclD `x nat fun x => withLocalDeclD `f nn fun f => withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) nat (mkApp f x) x) fun h => do
    let bad : List (String × Expr) := [("#0", .bvar 0), ("x x", mkApp x x), ("no.such", mkConst `no.such), ("?u", .mvar ⟨`nowhere⟩), ("x.1", .proj ``Prod 0 x), ("@id.{0,0}", mkConst ``id [0, 0]), ("f x", mkApp f x), ("x", x), ("a", .fvar ⟨`gone⟩)]
    for (s, a) in bad do for (t, b) in bad do
      say s!"generalize {s}, {t}" (do
        let g ← mkFreshExprMVar (← mkEq (mkApp f x) x)
        let (xs, g) ← g.mvarId!.generalize #[{ expr := a, xName? := `y }, { expr := b, hName? := `h' }]
        return s!"{xs.size} {(← g.getType)}")
      say s!"generalizeHyp {s}, {t}" (do
        let g ← mkFreshExprMVar (← mkEq (mkApp f x) x)
        let (_, xs, g) ← g.mvarId!.generalizeHyp #[{ expr := a, xName? := `y }, { expr := b }] #[h.fvarId!]
        return s!"{xs.size} {(← g.getType)}")
