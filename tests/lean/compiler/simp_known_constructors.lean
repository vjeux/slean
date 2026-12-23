import Lean

/-!
What the LCNF simplifier takes a variable to be inside an alternative of a `cases` on it
(`Lean/Compiler/LCNF/Simp/DiscrM.lean`, `findCtor?`), and which alternatives of a `cases` it turns
into a `default` (`Simp/DefaultAlt.lean`, `addDefaultAlt`). Both rules changed in Lean v4.36.0: this
file's code differs between versions, and slean's is its own version's. A function whose compiled code
differs can also take its parameters with other owners, or lose one.
-/

set_option trace.Compiler.saveMono true
set_option trace.Compiler.result true

/-- `Nat.decLe a b` is asked once, and its second `cases` stands in the `true` alternative of the
first. The variable is bound to a call, which is no constructor. -/
def askedTwice (a b : Nat) (f : Nat → Nat) : Nat :=
  if a ≤ b then f (if a ≤ b then a else b) else 0

/-- The same with the variable a parameter: what the alternative says of it is known. -/
def parameterTwice (c : Bool) (f : Nat → Nat) (a b : Nat) : Nat :=
  match c with
  | true => f (match c with | true => a | false => b)
  | false => 0

/-- As `Lean.Expr.instantiateBetaRevRange` uses its `stop`: whose owner the code decides. -/
def ownedStop (start stop : Nat) (args : Array Nat) : Bool :=
  if stop ≤ args.size then args.any (· == 0) start stop else panic! "out of range"

inductive C where
  | a | b | c | d | e (n : Nat)

/-- The code most alternatives share is not the first one shared. -/
def mostShared (c : C) (n : Nat) : Nat :=
  match c with
  | .a => 1
  | .b => n + 1
  | .c => n + 1
  | .d => 1
  | .e _ => n + 1

/-- One alternative has the code of the `default` that is there already. -/
def withDefault (c : C) (n : Nat) : Nat :=
  match c with
  | .a => n
  | .b => n + 1
  | _ => n + 1

/-- The code of `e` names its field, so no other alternative has it. -/
def namesField (c : C) (n : Nat) : Nat :=
  match c with
  | .a => 7
  | .e k => k + n
  | .b => 7
  | .c => n
  | .d => n

/-- No two are the same. -/
def allDifferent (c : C) : Nat :=
  match c with
  | .a => 1
  | .b => 2
  | .c => 3
  | .d => 4
  | .e n => n
