import Lean
/-!
spec 027 FR59: `Meta.isExprDefEqAux` asked by a program itself. No checkpoint is around it: what it assigned stays where it
says no, a universe constraint it postponed stays postponed, and it finds the answers of the question before it in `Meta`'s
caches, where `isDefEq` empties them. Seven questions, each after each, on 44 pairs of terms: 2,156 lines, one number for the
seven after a first question.
-/
open Lean Meta

opaque f : Nat → Nat → Nat
opaque g : Nat → Nat
opaque P : Nat → Prop
@[irreducible] def hid : Nat := 5
def semi : Nat := 5
def two (n : Nat) : Nat := n + 1
structure Pt where (x y : Nat)
universe u v

def nat := mkConst ``Nat
def nl := mkNatLit
def F (a b : Expr) := mkApp2 (mkConst ``f) a b
def G (a : Expr) := mkApp (mkConst ``g) a

/-- Whether every answer is printed. -/
def whole := false

/-- `s` with the metavariables of the program called by their names, and others without their numbers. -/
def named (us : List (Level × String)) (s : String) : String :=
  let s := us.foldl (init := s) fun s (l, n) => s.replace (toString l) n
  let ps := s.splitOn "_mvar."
  "_mvar.".intercalate (ps.head! :: ps.tail!.map fun p => (p.dropWhile Char.isDigit).toString)

/-- The state a question leaves: the metavariables' values, the universe metavariables', what is postponed. -/
def left (ms : Array Expr) (us : Array Level) : MetaM String := do
  let vs ← ms.mapM fun m => do
    let v ← instantiateMVars m
    if v == m then return "?" else return (toString (← ppExpr v)).replace "\n" " "
  let ls ← us.mapM fun l => do return toString (← instantiateLevelMVars l)
  return s!"{vs} {ls} postponed {(← getPostponed).size} depth {(← getMCtx).depth}"

def said (x : MetaM Bool) : MetaM String := do
  try return toString (← x) catch e => return s!"throws({(← e.toMessageData.toString).replace "\n" " "})"

run_meta do
  let a ← mkFreshExprMVar nat (userName := `a)
  let b ← mkFreshExprMVar nat (userName := `b)
  let o ← mkFreshExprMVar nat .syntheticOpaque (userName := `o)
  let fn ← mkFreshExprMVar (← mkArrow nat nat) (userName := `fn)
  let ty ← mkFreshExprMVar (mkSort 1) (userName := `ty)
  let u ← mkFreshLevelMVar; let v ← mkFreshLevelMVar; let w ← mkFreshLevelMVar
  let s0 ← get
  withLocalDeclD `x nat fun x => withLocalDeclD `h (mkApp (mkConst ``P) x) fun h => do
    let ts : List (String × Expr × Expr) := [
      ("no after an assignment", F a (nl 1), F (nl 2) (nl 3)), ("no after two", F (F a (nl 1)) (nl 1), F (F (nl 2) b) (nl 3)), ("yes", F a b, F (nl 1) x), ("twice", F a a, F (nl 1) (nl 2)), ("twice the same", F a a, F (nl 1) (nl 1)),
      ("offset", mkApp6 (mkConst ``HAdd.hAdd [0,0,0]) nat nat nat (mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)) a (nl 1), nl 4), ("pattern", mkApp fn x, G x), ("pattern, no", F (mkApp fn x) (nl 1), F (G x) (nl 2)),
      ("imitation", mkApp fn (nl 1), G (nl 1)), ("opaque", F o (nl 1), F (nl 1) (nl 1)), ("occurs", a, G a), ("occurs, after another", F b a, F (nl 1) (G a)),
      ("out of scope", ty, mkApp (mkConst ``P) x), ("a proof", h, h), ("levels", mkSort (.max u v), mkSort (.max (.succ .zero) w)), ("levels, no", mkSort (.succ u), mkSort .zero), ("levels, imax", mkSort (.imax u v), mkSort (.succ .zero)),
      ("levels, postponed", mkSort (.max u v), mkSort (.max v (.succ u))), ("levels in a constant", mkApp (mkConst ``List [u]) (mkSort u), mkApp (mkConst ``List [.succ v]) (mkSort (.succ v))), ("definitions", mkApp (mkConst ``two) a, mkApp (mkConst ``two) (nl 1)), ("definitions, no", F (mkApp (mkConst ``two) a) (nl 1), F (mkApp (mkConst ``two) (nl 1)) (nl 7)),
      ("eta", fn, .lam `y nat (G (.bvar 0)) .default), ("eta structure", mkApp2 (mkConst ``Pt.mk) (.proj ``Pt 0 (mkApp2 (mkConst ``Pt.mk) a (nl 2))) b, mkApp2 (mkConst ``Pt.mk) (nl 1) (nl 1)), ("unknown", F a (mkConst `nowhere), F (nl 1) (nl 2)),
      ("binders, no", .forallE `y ty (mkApp (mkConst ``P) (nl 1)) .default, .forallE `y nat (mkApp (mkConst ``P) (nl 2)) .default), ("binders", .forallE `y ty (mkApp (mkConst ``P) a) .default, .forallE `y nat (mkApp (mkConst ``P) (nl 2)) .default),
      ("functions, no", .lam `y ty (G (nl 1)) .default, .lam `y nat (G (nl 2)) .default), ("functions, two", .lam `y nat (.lam `z ty (G a) .default) .default, .lam `y nat (.lam `z nat (G (.bvar 1)) .default) .default),
      ("levels of a constant, no", mkConst ``Prod [u, .zero], mkConst ``Prod [.succ .zero, .succ .zero]), ("levels of a constant", mkConst ``Prod [u, v], mkConst ``Prod [.succ .zero, .zero]), ("levels of a constant, stuck", mkConst ``Prod [.max u v, .succ u], mkConst ``Prod [.max v .zero, .zero]),
      ("application of levels, no", mkApp2 (mkConst ``Prod [u, v]) ty nat, mkApp2 (mkConst ``Prod [.zero, .zero]) nat (mkConst ``Bool)), ("projections, no", .proj ``Pt 0 (mkApp2 (mkConst ``Pt.mk) a (nl 1)), .proj ``Pt 0 (mkApp2 (mkConst ``Pt.mk) (nl 3) (nl 1))),
      ("lists of binders, no", .forallE `y ty (.forallE `z nat (mkApp (mkConst ``P) (.bvar 0)) .default) .default, .forallE `y nat (.forallE `z nat (mkApp (mkConst ``P) (.bvar 1)) .default) .default),
      ("under metadata, no", .mdata {} (.lam `y ty (G (nl 1)) .default), .lam `y nat (G (nl 2)) .default), ("beta, no", mkApp (.lam `y nat (.lam `z ty (.bvar 1) .default) .default) (nl 1), .lam `z nat (nl 2) .default),
      ("let, no", .letE `y nat (nl 1) (.lam `z ty (.bvar 1) .default) false, .lam `z nat (nl 2) .default), ("eta, no", fn, .lam `y nat x .default), ("function with args, no", mkApp2 (mkConst ``Function.const [.succ .zero, .succ .zero]) ty a, .lam `y nat (nl 2) .default),
      ("proofs of a pattern", mkApp (mkConst ``g) a, mkApp (.lam `q (mkApp (mkConst ``P) x) (G x) .default) h),
      ("types", ty, nat), ("a closed one, no", G (nl 1), G (nl 2)), ("a closed one", mkConst ``semi, nl 5), ("a hidden one", mkConst ``hid, nl 5)]
    let ops : List (String × (Expr → Expr → MetaM Bool)) := [("isDefEq", isDefEq), ("aux", Meta.isExprDefEqAux), ("aux flipped", fun t s => Meta.isExprDefEqAux s t), ("level", fun t s => match t, s with | .sort a, .sort b => isLevelDefEq a b | _, _ => return true),
      ("aux at reducible", fun t s => withReducible <| Meta.isExprDefEqAux t s), ("aux without assigning", fun t s => withNewMCtxDepth <| Meta.isExprDefEqAux t s), ("aux, stuck allowed", fun t s => withConfig ({ · with isDefEqStuckEx := true }) <| Meta.isExprDefEqAux t s)]
    let named := named [(u, "?u"), (v, "?v"), (w, "?w")]
    for (what, t, s) in ts do
      for (o1, q1) in ops do
        let mut answers := #[]
        for (o2, q2) in ops do
          set s0
          let r1 ← said (q1 t s)
          let l1 ← left #[a, b, o, fn, ty] #[u, v, w]
          let r2 ← said (q2 t s)
          let l2 ← left #[a, b, o, fn, ty] #[u, v, w]
          answers := answers.push s!"{what} | {o1} then {o2} | {named r1} {named l1} | {named r2} {named l2}"
        IO.println s!"{what} | {o1} | {answers.size} answers, {hash answers}"
        if whole then answers.forM (IO.println ·)
