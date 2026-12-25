import Lean
/-!
spec 002 FR36: what `Meta` answers of terms with a loose bound variable: `whnf`, `simp` and a head's index panic there and go on or throw, `inferType` throws,
and `isDefEq` drops a `let` only where its body has no loose variable at all.
-/
open Lean Meta
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => withLetDecl `y (mkConst ``Nat) x fun y => do
    let n := mkNatLit 2
    let id := Expr.lam `a (mkConst ``Nat) (.bvar 0) .default
    let md := Expr.mdata {}
    let terms : List (String × Expr) := [("#0", .bvar 0), ("#1", .bvar 1), ("#70000", .bvar 70000), ("x", x), ("y", y), ("2", n), ("succ #0", mkApp (mkConst ``Nat.succ) (.bvar 0)),
      ("succ x", mkApp (mkConst ``Nat.succ) x), ("(#0 x)", mkApp (.bvar 0) x), ("id #0", mkApp id (.bvar 0)), ("Nat", mkConst ``Nat), ("Prop", mkSort 0), ("md #0", md (.bvar 0)), ("(#0).1", .proj ``Prod 0 (.bvar 0)),
      ("let #1", .letE `a (mkConst ``Nat) n (.bvar 1) false), ("fun #1", .lam `a (mkConst ``Nat) (.bvar 1) .default), ("∀ #1", .forallE `a (mkConst ``Nat) (.bvar 1) .default), ("∀ a, #0 = a", .forallE `a (mkConst ``Nat) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (.bvar 1) (.bvar 0)) .default)]
    for (s, a) in terms do
      say s!"whnf {s}" (return s!"{← whnf a}")
      say s!"whnfR {s}" (return s!"{← whnfR a}")
      say s!"whnfCore {s}" (return s!"{← whnfCore a}")
      say s!"inferType {s}" (return s!"{← inferType a}")
      say s!"isProp {s}" (return s!"{← isProp a}")
      say s!"isProof {s}" (return s!"{← isProof a}")
      say s!"isType {s}" (return s!"{← isType a}")
      say s!"reduce {s}" (return s!"{← reduce a}")
      say s!"instantiateMVars {s}" (return s!"{← instantiateMVars a}")
      say s!"unfoldDefinition? {s}" (return s!"{← unfoldDefinition? a}")
      say s!"getLevel {s}" (return s!"{← getLevel a}")
      say s!"check {s}" (do check a; return "ok")
      say s!"dsimp {s}" (do let (r, _) ← dsimp a (← Simp.mkContext); return s!"{r}")
      say s!"simp {s}" (do let (r, _) ← simp a (← Simp.mkContext); return s!"{r.expr}")
      say s!"synthInstance? {s}" (return s!"{← synthInstance? a}")
      say s!"mkEqRefl {s}" (return s!"{← mkEqRefl a}")
      for (t, b) in terms do
        say s!"isDefEq {s}, {t}" (return s!"{← isDefEq a b}")
        say s!"kabstract {s}, {t}" (return s!"{← kabstract a b}")
        say s!"kabstract instances {s}, {t}" (withTransparency .instances do return s!"{← kabstract a b}")

/-! `let`s on either side of `isDefEq` -/
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => withLetDecl `y nat x fun y => do
    let n := mkNatLit 2
    let aLet (v b : Expr) (nd := false) : Expr := .letE `a nat v b nd
    let sides : List (String × Expr) := [("#0", .bvar 0), ("#1", .bvar 1), ("x", x), ("2", n), ("let 2 #0", aLet n (.bvar 0)), ("let 2 #1", aLet n (.bvar 1)), ("let 2 #2", aLet n (.bvar 2)), ("let 2 x", aLet n x), ("have 2 #1", aLet n (.bvar 1) true),
      ("let 2 (succ #1)", aLet n (mkApp (mkConst ``Nat.succ) (.bvar 1))), ("succ #0", mkApp (mkConst ``Nat.succ) (.bvar 0)), ("let #0 #0", aLet (.bvar 0) (.bvar 0)), ("(fun #1) 2", mkApp (.lam `a nat (.bvar 1) .default) n), ("(fun #0) #0", mkApp (.lam `a nat (.bvar 0) .default) (.bvar 0)),
      ("md #0", .mdata {} (.bvar 0)), ("y", y), ("let 2 y", aLet n y)]
    for (s, a) in sides do for (t, b) in sides do
      say s!"isDefEq {s}, {t}" (return s!"{← isDefEq a b}")
      say s!"isExprDefEqGuarded {s}, {t}" (return s!"{← isDefEqGuarded a b}")
      say s!"instances {s}, {t}" (withTransparency .instances do return s!"{← isDefEq a b}")

/-! `kabstract` with a pattern headed by a loose variable: the index of its head is that of a variable without a name -/
#eval repr (default : HeadIndex)
run_meta do
  let v : Expr := .fvar ⟨.anonymous⟩
  let t := mkApp2 (mkConst ``Nat.add) v (mkNatLit 1)
  let lctx := (← getLCtx).mkLocalDecl ⟨.anonymous⟩ `x (mkConst ``Nat)
  let show' (s : String) (x : MetaM Expr) : MetaM Unit := do
    let r ← try pure s!"{← x}" catch e => pure s!"error: {← e.toMessageData.toString}"
    IO.println s!"{s}: {r}"
  show' "outside" (kabstract t (.bvar 0))
  withLCtx lctx #[] do
    show' "inside" (kabstract t (.bvar 0))
    show' "inside, all" (kabstract v (.bvar 0))
    show' "inside, with args" (kabstract t (mkApp (.bvar 0) v))
    show' "inside, args" (kabstract (mkApp v v) (mkApp (.bvar 0) v))
    show' "itself" (kabstract t v)
    show' "itself, 1" (kabstract t v (.pos [1]))
