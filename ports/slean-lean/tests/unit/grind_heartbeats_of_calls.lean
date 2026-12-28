module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.DvdCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.ReorderVars
/-!
What `LeCnstr.norm` and the four `reorder`s of `cutsat` take in heartbeats where a program calls them by themselves, 40 times each, for `grind_heartbeats.rs`: a line
for each kind of call. The numbers have 1, 12 or 200 digits: one past 32 bits is an object, and slean makes each of a constraint's numbers again.
-/
open Lean Meta Grind Arith.Cutsat

meta section

abbrev P := Int.Internal.Linear.Poly

/-- So that no call is left out: the first number of what it gives. (And each has an argument of its own: of two that are the same, the compiler makes one.) -/
@[noinline] def used (p : P) : Bool := match p with | .num k => k == 1 | .add k _ _ => k == 1

run_meta do
  let e : Lean.Expr := mkConst ``trivial
  let ask (what : String) (x : Nat → Bool) : IO Unit := do
    -- (once before: what the interpreter looks up at a first call isn't the call's)
    let mut c := if x 40 then 1 else 0
    let h0 ← IO.getNumHeartbeats
    for i in [0:40] do if x i then c := c + 1
    let h1 ← IO.getNumHeartbeats
    IO.println s!"{what}: {h1 - h0}"
    if c > 41 then IO.println "more calls than there are"
  for digits in [1, 12, 200] do
    for vars in [2, 6, 12] do
      let k (i : Nat) : Int := (10 ^ digits - 1) - 2 * i
      let sorted (m : Int) : P := (List.range vars).foldl (fun (p : P) x => .add (m * k x) x p) (.num (k 40))
      let turned (m : Int) : P := (List.range vars).foldr (fun x (p : P) => .add (m * k x) x p) (.num (k 40))
      let old2new : Array Grind.Var := (Array.range vars).reverse
      for (how, p) in [("sorted", sorted 1), ("sorted, divided", sorted 6), ("turned", turned 1), ("turned, divided", turned 6)] do
        let of := s!"{digits} digits, {vars} variables, {how}"
        let le : LeCnstr := { p, h := .core e }
        ask s!"{of}: LeCnstr.norm" fun _ => used le.norm.p
        if vars == 6 then
          let eq : EqCnstr := { p, h := .core0 e e }
          let ne : DiseqCnstr := { p, h := .core0 e e }
          let dvd : DvdCnstr := { d := 6, p, h := .core e }
          ask s!"{of}: LeCnstr.reorder" fun _ => used (le.reorder old2new).p
          ask s!"{of}: DvdCnstr.reorder" fun _ => used (dvd.reorder old2new).p
          ask s!"{of}: EqCnstr.reorder" fun _ => used (eq.reorder old2new).p
          ask s!"{of}: DiseqCnstr.reorder" fun _ => used (ne.reorder old2new).p
end
