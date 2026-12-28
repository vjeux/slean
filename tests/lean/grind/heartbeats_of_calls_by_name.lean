module
public meta import Lean
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.DvdCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr
import all Lean.Meta.Tactic.Grind.Arith.Cutsat.ReorderVars
/-!
spec 001 FR5: what `LeCnstr.norm` and the four `reorder`s of `cutsat` take in heartbeats where a program calls them by themselves, 40 times each: no more
than in stock Lean, whose counts (4.37.0's) are in the file. The numbers have 1, 12 or 200 digits: one past 32 bits is an object, and slean makes each of a
constraint's numbers again. (On Dec 28, 2026 `reorder` would have counted 1.9 times stock Lean's.)
-/
open Lean Meta Grind Arith.Cutsat

meta section

abbrev P := Int.Internal.Linear.Poly

/-- So that no call is left out: the first number of what it gives. (And each has an argument of its own: of two that are the same, the compiler makes one.) -/
@[noinline] def used (p : P) : Bool := match p with | .num k => k == 1 | .add k _ _ => k == 1

/-- Stock Lean's counts in this file, in the order of the calls. -/
def leans : Array Nat := #[
  66, 242, 202, 402, 42, 682, 1122, 682, 682, 402, 1042, 882, 682, 682, 362, 362, 802, 362, 362, 722, 722, 562, 362, 362, 42,
  642, 602, 1202, 42, 442, 202, 602, 42, 682, 1242, 682, 682, 762, 1402, 922, 682, 682, 362, 362, 922, 362, 362, 1082, 1082, 602,
  362, 362, 42, 1242, 602, 1802, 122, 522, 282, 682, 122, 762, 1522, 682, 682, 1002, 1642, 1202, 682, 682, 442, 442, 1202, 362,
  362, 1322, 1322, 882, 362, 362, 122, 1722, 682, 2282]

run_meta do
  let e : Lean.Expr := mkConst ``trivial
  let asked ← IO.mkRef (0, 0)
  let ask (what : String) (x : Nat → Bool) : IO Unit := do
    -- (once before: what the interpreter looks up at a first call isn't the call's)
    let mut c := if x 40 then 1 else 0
    let h0 ← IO.getNumHeartbeats
    for i in [0:40] do if x i then c := c + 1
    let h1 ← IO.getNumHeartbeats
    let (n, above) ← asked.get
    let most := leans[n]?.getD 0
    if h1 - h0 > most then IO.println s!"{what}: {h1 - h0}, and in stock Lean {most} {c}"
    asked.set (n + 1, above + if h1 - h0 > most then 1 else 0)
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
  let (n, above) ← asked.get
  IO.println s!"{n} kinds of calls, {above} above stock Lean's"
end
