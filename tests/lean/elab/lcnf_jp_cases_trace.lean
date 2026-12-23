/-!
spec 002 FR16, spec 023 FR116: LCNF's `simpJpCases?` runs in Rust (`compiler/lcnf/arena/jp_cases.rs`), its
`trace.Compiler.simp.jpCases` included: the candidates and their constructors print as Lean's do,
which the oracle's comparison with Lean checks.
-/

set_option trace.Compiler.simp.jpCases true in
def f (b : Bool) (x : Nat) (xs : List Nat) : Nat :=
  let ys := if b then x :: xs else []
  match ys with
  | [] => 0
  | y :: _ => y + 1

set_option trace.Compiler.simp.jpCases true in
def g (n : Nat) (o : Option Nat) : Nat :=
  let p := match o with
    | some v => some (v + n)
    | none => if n > 3 then some n else none
  match p with
  | some w => w * 2
  | none => n
