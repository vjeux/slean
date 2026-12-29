import Lean
open Lean

/-! spec 014 FR111: a closed `Bool` that's compared with `true` is left by slean's kernel once it has done as much for it as for all of the check
before, and run as a program. What Lean's kernel finds on its way to `true` decides what it says of a comparison behind it: once it has reduced a
projection in full it no longer sees that it's one definition on equal arguments with another one.

Each line is one theorem given to the kernel alone, whose proof compares one thing after the other: a closed `Bool` that computes for long, by itself, or
one that computes `A` at its end or looks at two proofs there; then `A` with `0`; and last `A` with `B`. All of them are true, and which ones are accepted
is decided by what was compared before. `A` and `B` are a field of `s1` on two proofs of one proposition, and one of `s2`, a pair that's cast along an
equation of two functions; that equation is found one way round alone. (By adversarial-tests, Dec 29, 2026: a form that went on with what it had found itself
accepted 15 of these that Lean's kernel refuses.) -/

def nat := mkConst ``Nat
def boolT := mkConst ``Bool
def yes := mkConst ``true
def zero := mkRawNatLit 0
def unit := mkConst ``Unit
def star := mkConst ``Unit.unit
def eqNat (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
def eqBool (a b : Expr) := mkApp3 (mkConst ``Eq [1]) boolT a b
def reflNat (a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) nat a
def arrow (a b : Expr) := mkForall `x .default a b

/-- `b`, after 3,000 steps by a recursor and as many `and`s. -/
def slowly (b : Expr) : Expr :=
  mkApp4 (mkConst ``Nat.rec [1]) (mkLambda `x .default nat boolT) b
    (mkLambda `k .default nat (mkLambda `r .default boolT (mkApp2 (mkConst ``and) (.bvar 0) yes))) (mkRawNatLit 3000)
/-- `Acc R ()`, and two proofs of it: by a constructor, and an axiom. -/
def acc := mkApp3 (mkConst ``Acc [1]) unit (mkConst `H.R) star
def Q := mkApp4 (mkConst ``Acc.intro [1]) unit (mkConst `H.R) star (mkLambda `y .default unit
  (mkLambda `h .default (mkApp2 (mkConst `H.R) (.bvar 0) star)
    (mkApp2 (mkConst ``False.elim [0]) (mkApp3 (mkConst ``Acc [1]) unit (mkConst `H.R) (.bvar 1)) (.bvar 0))))
def ax := mkConst `H.ax
def gQ := mkApp (mkConst `H.g) Q
def funs := arrow (eqNat gQ zero) nat
/-- Two equal functions, of which `t0` computes on a proof of `H.g Q = 0` alone: `s0 = t0` is found, `t0 = s0` isn't. -/
def s0 := mkLambda `x .default (eqNat (mkApp (mkConst `H.g) ax) zero) zero
def t0 := mkLambda `x .default (eqNat gQ zero) (mkAppN (mkConst ``Eq.rec [1, 1])
  #[nat, gQ, mkLambda `y .default nat (mkLambda `h .default (eqNat gQ (.bvar 0)) nat), zero, zero, .bvar 0])
def eqFuns (a b : Expr) := mkApp3 (mkConst ``Eq [1]) funs a b
def eqAcc (a b : Expr) := mkApp3 (mkConst ``Eq [0]) acc a b
/-- `v` by a recursion on `p`, a proof of `Acc R ()`. -/
def accRec (motive v p : Expr) :=
  let below (x : Nat) (type : Expr) := mkForall `y .default unit (arrow (mkApp2 (mkConst `H.R) (.bvar 0) (.bvar x)) type)
  mkAppN (mkConst ``Acc.rec [1, 1]) #[unit, mkConst `H.R,
    mkLambda `a .default unit (mkLambda `t .default (mkApp3 (mkConst ``Acc [1]) unit (mkConst `H.R) (.bvar 0)) motive),
    mkLambda `x .default unit (mkLambda `h .default (below 1 (mkApp3 (mkConst ``Acc [1]) unit (mkConst `H.R) (.bvar 1)))
      (mkLambda `ih .default (below 2 motive) v)), star, p]

run_meta do
  let s := mkConst `H.S
  let pair := mkApp2 (mkConst `H.S.mk) zero zero
  let define (name : Name) (type value : Expr) : Declaration :=
    .defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe }
  let axm (name : Name) (type : Expr) : Declaration := .axiomDecl { name, levelParams := [], type, isUnsafe := false }
  for d in [.inductDecl [] 0 [{ name := `H.S, type := mkSort 1, ctors := [{ name := `H.S.mk, type := arrow nat (arrow nat s) }] }] false,
      define `H.R (arrow unit (arrow unit (mkSort 0))) (mkLambda `a .default unit (mkLambda `b .default unit (mkConst ``False))),
      axm `H.ax acc, axm `H.QisAx (eqAcc Q ax), axm `H.axIsQ (eqAcc ax Q),
      define `H.g (arrow acc nat) (mkLambda `p .default acc (accRec nat zero (.bvar 0))),
      define `H.s1 (arrow acc s) (mkLambda `p .default acc (accRec s pair (.bvar 0))),
      axm `H.ss (eqFuns s0 s0), axm `H.st (eqFuns s0 t0), axm `H.tt (eqFuns t0 t0), axm `H.ts (eqFuns t0 s0),
      define `H.s2 (mkForall `a .default funs (mkForall `b .default funs (arrow (eqFuns (.bvar 1) (.bvar 0)) s)))
        (mkLambda `a .default funs (mkLambda `b .default funs (mkLambda `h .default (eqFuns (.bvar 1) (.bvar 0)) (mkAppN (mkConst ``Eq.rec [1, 1])
          #[funs, .bvar 2, mkLambda `b .default funs (mkLambda `h .default (eqFuns (.bvar 3) (.bvar 0)) s), pair, .bvar 1, .bvar 0]))))] do
    match (← getEnv).addDeclCore 0 0 d none with
    | .ok env => setEnv env
    | .error e => throwError e.toMessageData {}

/-- A statement and its proof. -/
abbrev Step := Expr × Expr

/-- Says what the kernel says of `True`, whose proof takes the steps one after the other. -/
def check (label : String) (steps : List Step) : CoreM Unit := do
  let f := steps.foldr (fun (type, _) e => mkLambda `q .default type e) (mkConst ``True.intro)
  let value := steps.foldl (fun e (_, proof) => mkApp e proof) f
  let r := (← getEnv).addDeclCore 0 0 (.thmDecl { name := `thm, levelParams := [], type := mkConst ``True, value }) none
  IO.println s!"{label}: {match r with | .ok _ => "accept" | .error _ => "reject"}"

run_meta do
  let field1 (p : Expr) := Expr.proj `H.S 0 (mkApp (mkConst `H.s1) p)
  let field2 (a b : Expr) (h : Name) := Expr.proj `H.S 0 (mkApp3 (mkConst `H.s2) a b (mkConst h))
  let pairs := [("two proofs", field1 Q, field1 ax), ("ss/st", field2 s0 s0 `H.ss, field2 s0 t0 `H.st), ("tt/ts", field2 t0 t0 `H.tt, field2 t0 s0 `H.ts),
    ("ss/ts", field2 s0 s0 `H.ss, field2 t0 s0 `H.ts), ("tt/st", field2 t0 t0 `H.tt, field2 s0 t0 `H.st), ("st/ts", field2 s0 t0 `H.st, field2 t0 s0 `H.ts)]
  let isTrue (b : Expr) : Step := (eqBool b yes, mkApp2 (mkConst ``Eq.refl [1]) boolT yes)
  let after (b : Expr) := isTrue (mkApp2 (mkConst ``and) (slowly yes) b)
  -- `true`, cast along a proof of `a = b`, two proofs of `Acc R ()`
  let cast (a b h : Expr) := mkAppN (mkConst ``Eq.rec [1, 0])
    #[acc, a, mkLambda `b .default acc (mkLambda `h .default (eqAcc a (.bvar 0)) boolT), yes, b, h]
  let long := isTrue (slowly yes)
  let one := after (cast Q ax (mkConst `H.QisAx))
  let other := after (cast ax Q (mkConst `H.axIsQ))
  for (name, a, b) in pairs do
    let full := after (mkApp2 (mkConst ``Nat.beq) a zero)
    let red : Step := (eqNat a zero, reflNat zero)
    for (what, steps) in [("nothing", []), ("a long one", [long]), ("A", [red]), ("a long one, A", [long, red]), ("a `Bool` of A", [full]),
        ("a cast along Q = ax", [one]), ("a cast along ax = Q", [other]), ("a cast along Q = ax, A", [one, red]), ("a cast along ax = Q, A", [other, red]),
        ("A, a cast along Q = ax", [red, one]), ("A, a cast along ax = Q", [red, other]), ("a `Bool` of A, a cast along Q = ax", [full, one]),
        ("a cast along Q = ax, a `Bool` of A", [one, full]), ("a cast along ax = Q, a `Bool` of A", [other, full]),
        ("both casts, a `Bool` of A", [one, other, full])] do
      for (last, step) in [("A = B by B", (eqNat a b, reflNat b)), ("B = A by A", (eqNat b a, reflNat a)), ("A = B by A", (eqNat a b, reflNat a))] do
        check s!"{name}: {what}; {last}" (steps ++ [step])
