import Lean
open Lean

/-! spec 014 FR101: definitions that unfold to themselves, one or several of them on a way, for the kernel to compare with something else. Lean's kernel
counts each step of such a comparison, also one that it made before, so its limits end it, and so does who cancels it. No text of a user's gets there: the
elaborator refuses such a definition first. A program that gives the kernel its own terms does. -/

axiom T : Type
axiom t : T
axiom P : T → Prop
axiom p (x : T) : P x
structure S where
  one : T
  other : T
axiom s : S

def says : Except Kernel.Exception Environment → String
  | .ok _ => "it is accepted"
  | .error .deepRecursion => "deep recursion"
  | .error .deterministicTimeout => "deterministic timeout"
  | .error .interrupted => "interrupted"
  | .error (.other why) => why
  | .error (.unknownConstant _ n) => s!"unknown constant {n}"
  | .error (.alreadyDeclared _ n) => s!"{n} is there"
  | .error (.appTypeMismatch ..) => "another type"
  | .error _ => "another error"

def T' := mkConst ``T
def S' := mkConst ``S
def m1 := mkConst `first
def m2 := mkConst `second
def one (e : Expr) := Expr.proj ``S 0 e
/-- `t`, by a function on proofs of `P a` that is given one of `P b`. -/
def compares (a b : Expr) : Expr := mkApp (mkLambda `h .default (mkApp (mkConst ``P) a) (mkConst ``t)) (mkApp (mkConst ``p) b)
/-- The definitions `first : type := first` and `second : T := second`, in one block. -/
def block (type first second : Expr) (hints := ReducibilityHints.opaque) (safety := DefinitionSafety.partial) : Declaration :=
  let d (n : Name) (type value : Expr) : DefinitionVal := { name := n, levelParams := [], type, value, hints, safety, all := [`first, `second] }
  .mutualDefnDecl [d `first type first, d `second T' second]

/-- Each block, and what it is. -/
def blocks : List (String × Declaration) := [
  ("itself, with an axiom", block T' m1 (compares m1 (mkConst ``t))),
  ("the other way round", block T' m1 (compares (mkConst ``t) m1)),
  ("itself, `unsafe`", block T' m1 (compares m1 (mkConst ``t)) (safety := .unsafe)),
  ("itself, reducible", block T' m1 (compares m1 (mkConst ``t)) .abbrev),
  ("one that is the other", block T' m2 (compares m1 (mkConst ``t))),
  ("two that are each other", block T' m2 (compares m1 m2)),
  ("by a step in between", block T' (mkApp (mkLambda `x .default T' (.bvar 0)) m1) (compares m1 (mkConst ``t))),
  ("a function on an argument", block (mkForall `x .default T' T') m1 (compares (mkApp m1 (mkConst ``t)) (mkConst ``t))),
  ("a function that gives itself another argument", block (mkForall `x .default T' T')
    (mkLambda `x .default T' (mkApp m1 (mkConst ``t))) (compares (mkApp m1 (mkConst ``t)) (mkConst ``t))),
  ("fields of it and of an axiom", block S' m1 (compares (one m1) (one (mkConst ``s))))]

run_meta do
  let env ← getEnv
  for (what, d) in blocks do
    for heartbeats in [1000, 1000000] do
      IO.println s!"{what}, in {heartbeats} heartbeats: {says (env.addDeclCore heartbeats 0 d none)}"

/-! Without a limit, until somebody has enough of it. -/

run_meta do
  let env ← getEnv
  for (what, d) in [blocks.head!, blocks.getLast!] do
    let enough ← IO.CancelToken.new
    let _ ← IO.asTask (do IO.sleep 200; enough.set)
    IO.println s!"{what}, cancelled: {says (env.addDeclCore 0 0 d (some enough))}"
