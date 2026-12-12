/-!
spec 001 FR6 (same traces): `Compiler.elimDeadBranches` traces of `UnreachableBranches.elimDead`,
ported to Rust: "Eliminating ... with" prints the assignment through `repr` of `(String × Value)`
pairs (`Array.repr`'s fill, `Value.toFormat`, choices included), and each alternative the analysis
proves unreachable is "Threw away".
-/

def f (b : Bool) (n : Nat) : Nat :=
  let x := if b then 1 else 2
  match x with
  | 0 => n + 10
  | 1 => n + 1
  | _ => n * 3

inductive T where | a | b | c

def mk (n : Nat) : T := if n == 0 then .a else .b

set_option trace.Compiler.elimDeadBranches true in
def h (n : Nat) : Nat :=
  match mk n with
  | .a => 1
  | .b => 2
  | .c => 3

set_option trace.Compiler.elimDeadBranches true in
def g (b : Bool) (n : Nat) : Nat := f b n + 1
