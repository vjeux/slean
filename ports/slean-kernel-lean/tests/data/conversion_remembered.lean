import Lean
open Lean

/-! spec 014 FR85: what Lean's kernel remembers within one check decides some verdicts. It
keeps the form it reduced a term to in full, the type it found for a term, checked and inferred apart, and the
pairs of terms it found equal; each in a table of its own, and not in every case. A term whose form is kept is
met reduced from then on, and one whose form is not is reduced again, which can give another form by then.

Each line is one theorem given to the kernel alone, whose steps are questions asked one after the other; and,
`at i`, the same steps as two `partial` definitions of one block, whose values one checker checks. All
of them are true: only what was asked before decides which are accepted. Two equations here are found or not
by what came before. `s = t`, of two functions of a proof, is found one way round alone, and is then known
both ways: `t` computes for a proof that `g Q = 0`, not for one that `g ax = 0`, and the variable of the
comparison has the type of the right one's binder. And `(s1 Q).1 = (s1 ax).1` is found once the left side was
reduced in full. A cast along either computes once its equation is found, and stays while it is not. -/
set_option linter.unusedVariables false

noncomputable section
structure S where
  a : Nat
  b : Nat
def R (_ _ : Unit) : Prop := False
axiom ax : Acc R ()
/-- `0` by a recursion on a proof. -/
def g (p : Acc R ()) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) p
def s1 (p : Acc R ()) : S := Acc.rec (motive := fun _ _ => S) (fun _ _ _ => ⟨0, 0⟩) p
def skip (_ n : Nat) : Nat := n
end

def nat := mkConst ``Nat
def zero := mkRawNatLit 0
def one := mkRawNatLit 1
def fn := mkForall `n .default nat nat
def eqn (a b : Expr) := mkApp3 (mkConst ``Eq [1]) nat a b
/-- `Acc R ()`, by a constructor as it stands: a recursor on a proof looks into no theorem from Lean 4.37 on. -/
def Q := mkApp4 (mkConst ``Acc.intro [1]) (mkConst ``Unit) (mkConst ``R) (mkConst ``Unit.unit) (mkLambda `y .default (mkConst ``Unit)
  (mkLambda `h .default (mkApp2 (mkConst ``R) (.bvar 0) (mkConst ``Unit.unit))
    (mkApp2 (mkConst ``False.elim [0]) (mkApp3 (mkConst ``Acc [1]) (mkConst ``Unit) (mkConst ``R) (.bvar 1)) (.bvar 0))))
/-- It computes, and `g ax` does not. -/
def gQ := mkApp (mkConst ``g) Q
def gx := mkApp (mkConst ``g) (mkConst ``ax)
/-- `(x : g Q = 0) → Nat`, the type of `s` and `t`. -/
def funs := mkForall `x .default (eqn gQ zero) nat
/-- `fun (x : g ax = 0) => 0` -/
def s := mkLambda `x .default (eqn gx zero) zero
/-- `fun (x : g Q = 0) => x ▸ 0` -/
def t := mkLambda `x .default (eqn gQ zero) (mkAppN (mkConst ``Eq.rec [1, 1])
  #[nat, gQ, mkLambda `y .default nat (mkLambda `h .default (eqn gQ (.bvar 0)) nat), zero, zero, .bvar 0])
def eqFuns (a b : Expr) := mkApp3 (mkConst ``Eq [1]) funs a b
/-- `(s1 p).1` -/
def field (p : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``s1) p)

/-- A statement and its proof. -/
abbrev Step := Expr × Expr
/-- One after the other. -/
def steps (l : List Step) : Step :=
  l.dropLast.foldr (fun x y => (mkApp2 (mkConst ``And) x.1 y.1, mkApp4 (mkConst ``And.intro) x.1 y.1 x.2 y.2)) l.getLast!
def equal (a b : Expr) : Step := (eqn a b, mkApp2 (mkConst ``Eq.refl [1]) nat a)
/-- `s` and `t` compared the way round they are found equal. -/
def learn : Step := (eqFuns s t, mkApp2 (mkConst ``Eq.refl [1]) funs s)
/-- `a` compared with `b`, whatever comes of it: `skip a 0 = skip b 0`. -/
def compared (a b : Expr) : Step := equal (mkApp2 (mkConst ``skip) a zero) (mkApp2 (mkConst ``skip) b zero)
/-- `e` reduced in full, by a comparison of `e + 1` with a numeral. -/
def full (e : Expr) : Step := compared (mkApp2 (mkConst ``Nat.add) e one) zero
/-- `e` reduced as a side of a comparison is, a projection's structure not unfolded. -/
def cheap (e : Expr) : Step := compared e zero

/-- `x` cast along `s = t`: `x` once `t` is found equal to `s`. -/
def castFuns (x : Expr) (type : Expr := nat) := mkAppN (mkConst ``Eq.rec [1, 1])
  #[funs, s, mkLambda `y .default funs (mkLambda `h .default (eqFuns s (.bvar 0)) type), x, t, mkConst `st]

def check (label : String) (l : List Step) : CoreM Unit := do
  let (type, value) := steps l
  let tell (label : String) (d : Declaration) : CoreM Unit := do
    let r := (← getEnv).addDeclCore 200000000 10000 d none
    IO.println s!"{label}: {match r with | .ok _ => "accept" | .error _ => "reject"}"
  tell label (.thmDecl { name := `thm, levelParams := [], type, value })
  for i in [1:l.length] do
    let member (n : Name) (l : List Step) : DefinitionVal :=
      let (type, value) := steps l
      { name := n, levelParams := [], type, value, hints := .opaque, safety := .partial, all := [`m1, `m2] }
    tell s!"{label} at {i}" (.mutualDefnDecl [member `m1 (l.take i), member `m2 (l.drop i)])
def axm (n : Name) (type : Expr) : CoreM Unit :=
  addDecl (.axiomDecl { name := n, levelParams := [], isUnsafe := false, type })

run_meta do
  axm `st (eqFuns s t)
  for (n, type, value) in [(`atZero, fn, mkLambda `n .default nat (castFuns gQ)), (`alone, nat, castFuns gQ)] do
    addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-! ## The forms terms were reduced to

`whnf_core` keeps what a full reduction made of a term whose head is a lambda, a `let` or a projection, not of
a recursor's or a quotient's application, nor what a side of a comparison was reduced to. -/

/-- A cast by itself, and inside of what `whnf_core` reduces. -/
def inside : List (String × (Expr → Expr)) := [
  ("a cast", castFuns),
  ("a cast in a lambda's body", fun x => mkApp (mkLambda `n .default nat (castFuns x)) zero),
  ("a cast in a `let`'s body", fun x => mkLet `n nat zero (castFuns x)),
  ("a cast in a field", fun x => .proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (castFuns x) zero)),
  ("a cast in a recursor's rule", fun x => mkAppN (mkConst ``Nat.rec [1])
    #[mkLambda `n .default nat nat, zero, mkLambda `n .default nat (mkLambda `i .default nat (castFuns x)), one])]

run_meta do
  check "g Q = g ax" [equal gQ gx]
  for (label, f) in inside do
    let e := f gQ
    check s!"{label}" [equal e gx]
    check s!"{label}: learned" [learn, equal e gx]
    check s!"{label}: compared, learned" [cheap e, learn, equal e gx]
    check s!"{label}: compared the other way round, learned" [compared zero e, learn, equal e gx]
    check s!"{label}: compared, learned, turned" [cheap e, learn, equal gx e]
  let goal := equal (field Q) (field (mkConst ``ax))
  check "two fields" [goal]
  check "two fields: the left one reduced in full" [full (field Q), goal]
  for (label, f) in inside.drop 1 do
    let e := f (field Q)
    check s!"two fields, {label}: compared, learned, in full" [cheap e, learn, full e, goal]
    check s!"two fields, {label}: learned, in full" [learn, full e, goal]

/-- The steps under a `let` of the variable they are about. -/
def underLet (type value : Expr) (l : Expr → List Step) : List Step :=
  let (statement, proof) := steps (l (.bvar 0))
  [(mkLet `x type value statement, mkLet `x type value proof)]

run_meta do
  let inLet := underLet nat (castFuns gQ)
  check "a `let`'s variable: in full, learned" (inLet fun x => [full x, learn, equal x gx])
  check "a `let`'s variable: compared, learned" (inLet fun x => [cheap x, learn, equal x gx])
  check "a `let`'s variable: learned" (inLet fun x => [learn, equal x gx])
  let r := mkLambda `a .default nat (mkLambda `b .default nat (mkConst ``False))
  let f := castFuns (mkLambda `n .default nat gQ) fn
  let respects := mkLambda `a .default nat (mkLambda `b .default nat (mkLambda `h .default (mkConst ``False)
    (mkApp2 (mkConst ``False.elim [0]) (eqn (mkApp f (.bvar 2)) (mkApp f (.bvar 1))) (.bvar 0))))
  let e := mkAppN (mkConst ``Quot.lift [1, 1]) #[nat, r, nat, f, respects, mkApp3 (mkConst ``Quot.mk [1]) nat r zero]
  check "a quotient's function: learned" [learn, equal e gx]
  check "a quotient's function: compared, learned" [cheap e, learn, equal e gx]
  check "a quotient's function: in full, learned" [full e, learn, equal e gx]
  let e := mkApp (mkConst `atZero) zero
  check "a definition: learned" [learn, equal e gx]
  check "a definition: compared, learned" [cheap e, learn, equal e gx]
  check "a definition: in full, learned" [full e, learn, equal e gx]
  check "a definition without arguments: learned" [learn, equal (mkConst `alone) gx]
  check "a definition without arguments: in full, learned" [full (mkConst `alone), learn, equal (mkConst `alone) gx]
  let inner := mkLambda `y .default nat (castFuns gQ)
  let outer := mkApp2 (mkLambda `f .default fn (.bvar 0)) inner zero
  let inner := mkApp inner zero
  check "a redex another becomes: learned" [learn, equal inner gx]
  check "a redex another becomes: that one in full, learned" [full outer, learn, equal inner gx]
  check "a redex another becomes: in full, learned" [full inner, learn, equal inner gx]

/-! ## The types terms were found to have

A type an inference is asked for is one another inference found, never the one a check did: under a binder, an
inference makes a variable of its own, and what is asked about that one is asked again. Here `f x : C x`, which
is a function's type only once `(s1 Q).1 = (s1 (… x)).1` is found, and `p` and `L` are two proofs. -/

/-- `(s1 Q).1`, and `(s1 ax).1` as a function of `x`. -/
def A := field Q
def B (x : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``s1) (mkApp (mkLambda `u .default nat (mkConst ``ax)) x))
/-- `e` cast along `A = B x`. -/
def castAt (u : Level) (type e x : Expr) := mkAppN (mkConst ``Eq.rec [u, 1])
  #[nat, A, mkLambda `y .default nat (mkLambda `h .default (eqn A (.bvar 0)) type), e, B x, mkApp (mkConst `AB) x]

run_meta do
  axm `AB (mkForall `x .default nat (eqn A (B (.bvar 0))))
  axm `aProp (mkSort 0)
  let P := mkForall `x .default nat (mkConst `aProp)
  axm `f (mkForall `x .default nat (castAt 1 (mkSort 0) P (.bvar 0)))
  axm `p P
  axm `use (mkForall `h .default P nat)
  let L := mkApp (mkConst `use) (mkLambda `x .default nat (mkApp2 (mkConst `f) (.bvar 0) zero))
  let p := mkApp (mkConst `use) (mkConst `p)
  check "two proofs" [equal L p]
  check "two proofs: one side of the equation in full" [equal L L, full A]
  check "two proofs: in full, then compared" [equal L L, full A, equal L p]
  check "two proofs: in full, then compared the other way round" [equal L L, full A, equal p L]

/-! ## The pairs found equal

A function compared with one that is no lambda is compared with `fun x => h x`, a term like any other: once
found equal, the two are when that term is written out. -/

run_meta do
  axm `h fn
  let equal (a b : Expr) : Step := (mkApp3 (mkConst ``Eq [1]) fn a b, mkApp2 (mkConst ``Eq.refl [1]) fn a)
  let e := mkLambda `x .default nat (mkApp (mkConst `h) (castAt 1 nat (.bvar 0) (.bvar 0)))
  let written := mkLambda `x .default nat (mkApp (mkConst `h) (.bvar 0))
  check "a function's expansion" [equal e (mkConst `h)]
  check "a function's expansion, written out" [equal e written]
  check "a function's expansion: in full, written out" [full A, equal e written]
  check "a function's expansion: compared, in full, written out" [equal e (mkConst `h), full A, equal e written]

/-! ## A `let`'s variable that is a structure

Its form is not kept, and a field of it that stays is. -/

run_meta do
  let value := castFuns (mkApp2 (mkConst ``S.mk) zero one) (mkConst ``S)
  let inLet := underLet (mkConst ``S) value
  let field (i : Nat) (x : Expr) := Expr.proj ``S i x
  check "a field of a variable: learned" (inLet fun x => [learn, equal (field 1 x) one])
  check "a field of a variable: the other in full, learned" (inLet fun x => [full (field 0 x), learn, equal (field 1 x) one])
  check "a field of a variable: in full, learned" (inLet fun x => [full (field 1 x), learn, equal (field 1 x) one])
  check "a field of a variable: the other compared, learned" (inLet fun x => [cheap (field 0 x), learn, equal (field 1 x) one])
  check "a field of a variable: compared, learned" (inLet fun x => [cheap (field 1 x), learn, equal (field 1 x) one])
  check "a field of its value: the other compared, learned" [cheap (field 0 value), learn, equal (field 1 value) one]

/-! ## What a reduction passes

A lambda applied to arguments that a step of a reduction makes is a term like any other, whose form is kept. Asked for after that as it's written
here, it's met reduced: as it was before `s = t` was found. -/

run_meta do
  let f := mkLambda `n .default nat (castFuns gQ)
  let two := mkLambda `n .default nat (mkApp f (.bvar 0))
  for (n, value) in [(`passes, f), (`passesTwo, two)] do
    addDecl (.defnDecl { name := n, levelParams := [], type := fn, value, hints := .abbrev, safety := .safe })
  let step := mkLambda `n .default nat (mkLambda `i .default nat (castFuns gQ))
  let recursion (n : Expr) := mkAppN (mkConst ``Nat.rec [1]) #[mkLambda `n .default nat nat, zero, step, n]
  let r := mkLambda `a .default nat (mkLambda `b .default nat (mkConst ``False))
  let respects := mkLambda `a .default nat (mkLambda `b .default nat (mkLambda `h .default (mkConst ``False)
    (mkApp2 (mkConst ``False.elim [0]) (eqn (mkApp f (.bvar 2)) (mkApp f (.bvar 1))) (.bvar 0))))
  let quotient := mkAppN (mkConst ``Quot.lift [1, 1]) #[nat, r, nat, f, respects, mkApp3 (mkConst ``Quot.mk [1]) nat r zero]
  -- what makes such a term, a term whose reduction passes it, and the one that's passed
  let ways := [
    ("an unfolding", mkApp (mkConst `passes) zero, mkApp f zero),
    ("an unfolding, the first of two", mkApp (mkConst `passesTwo) zero, mkApp two zero),
    ("an unfolding, the second of two", mkApp (mkConst `passesTwo) zero, mkApp f zero),
    ("a lambda's body", mkApp (mkLambda `g .default fn (mkApp (.bvar 0) zero)) f, mkApp f zero),
    ("a recursor's rule", recursion one, mkApp2 step zero (recursion zero)),
    ("a quotient's function", quotient, mkApp f zero)]
  for (label, e, passed) in ways do
    check s!"passed by {label}: in full" [full e, equal passed gx]
    check s!"passed by {label}: in full, learned" [full e, learn, equal passed gx]
    check s!"passed by {label}: compared, learned" [cheap e, learn, equal passed gx]
    check s!"passed by {label}: learned, in full" [learn, full e, equal passed gx]

/-! The same before other recursors of propositions with one constructor without fields: each asks whether two types are equal. -/

/-- A proposition of its own, with a function as its index. -/
inductive Same {A : Type} (a : A) : A → Prop where
  | same : Same a a

run_meta do
  axm `sameSt (mkApp3 (mkConst ``Same) funs s t)
  axm `heqSt (mkApp4 (mkConst ``HEq [1]) funs s funs t)
  let bySame (e : Expr) := mkAppN (mkConst ``Same.rec [1])
    #[funs, s, mkLambda `y .default funs (mkLambda `h .default (mkApp3 (mkConst ``Same) funs s (.bvar 0)) nat), e, t, mkConst `sameSt]
  let byHEq (e : Expr) := mkAppN (mkConst ``HEq.rec [1, 1])
    #[funs, s, mkLambda `B .default (.sort 1) (mkLambda `y .default (.bvar 0)
        (mkLambda `h .default (mkApp4 (mkConst ``HEq [1]) funs s (.bvar 1) (.bvar 0)) nat)),
      e, funs, t, mkConst `heqSt]
  let byCases (e : Expr) := mkAppN (mkConst ``Eq.casesOn [1, 1])
    #[funs, s, mkLambda `y .default funs (mkLambda `h .default (eqFuns s (.bvar 0)) nat), t, mkConst `st, e]
  -- the cast gives a function, which is applied to one argument more
  let toFunction (e : Expr) := mkApp (castFuns (mkLambda `n .default nat e) fn) zero
  for (label, cast) in [("a proposition of its own", bySame), ("`HEq`", byHEq), ("`Eq.casesOn`", byCases), ("a function that's cast", toFunction)] do
    let f := mkLambda `n .default nat (cast gQ)
    let name := (`passesBy).str label
    addDecl (.defnDecl { name, levelParams := [], type := fn, value := f, hints := .abbrev, safety := .safe })
    let (e, passed) := (mkApp (mkConst name) zero, mkApp f zero)
    check s!"passed before {label}: learned" [learn, equal passed gx]
    check s!"passed before {label}: in full, learned" [full e, learn, equal passed gx]
    check s!"passed before {label}: compared, learned" [cheap e, learn, equal passed gx]
