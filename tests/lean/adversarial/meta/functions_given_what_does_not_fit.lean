-- min-lean: 4.35.0 (`printRecursor` is new there)
module
public meta import Lean
import all Lean.Compiler.LCNF.PullFunDecls
import all Lean.Compiler.LCNF.ToLCNF
import all Lean.Elab.PreDefinition.Structural.BRecOn
import all Lean.Elab.Print
import all Lean.Elab.ConfigEval.Util
import all Lean.Meta.Constructions.BRecOn
import all Lean.Elab.Tactic.Conv.Congr
import all Lean.Meta.Tactic.Split
/-!
spec 002 FR36: functions of the compiler and of the elaborator with arguments that don't belong together: too short a list of the visited declarations, more
parameters than a type has, a projection of a constant that isn't there, a recursor's numbers that aren't its own.
-/
open Lean Meta Elab
meta section
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try withoutModifyingEnv x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
def nat := mkConst ``Nat
public def ofNat (n : Nat) : Nat := match n with | 0 => 1 | n+1 => n
/-! `PullFunDecls.attach`: `visited` of another length than the declarations -/
open Compiler LCNF PullFunDecls in
run_meta do
  let ty := mkConst ``Nat
  let mk (n : Name) (used : List Name) (isFun : Bool) : ToPull :=
    { isFun, decl := .mk ⟨n⟩ n #[] ty (.return ⟨`x⟩), used := used.foldl (init := {}) fun s n => s.insert ⟨n⟩ }
  let show' (k : Code .pure) : CoreM String := return toString (← ppCode k |>.run {})
  let sets : List (String × Array ToPull) := [("none", #[]), ("one", #[mk `f [] true]), ("two", #[mk `f [] true, mk `g [`f] false]), ("three", #[mk `f [`h] true, mk `g [`f] false, mk `h [`g] true]), ("in a row", #[mk `a [] true, mk `b [`a] true, mk `c [`b] true, mk `d [`a, `c] false])]
  for (s, ps) in sets do
    say s!"attach {s}" (do show' (attach ps (.return ⟨`r⟩)))
    for visited in [#[], #[false], #[true], #[false, false], #[true, false], #[false, true, false], #[false, false, false, false, false]] do
      -- (three that use each other in a circle, and too short a list of the visited: Lean has no end)
      if s == "three" && visited.size < 3 then continue
      for i in [0, 1, 2, 7, 2^64] do
        say s!"visit {s} {visited} {i}" (do let ((), (k, v)) := (attach.visit ps i).run (.return ⟨`r⟩, visited); return s!"{v} {← show' k}")
        say s!"visited {s} {visited} {i}" (do let (b, (_, v)) := (attach.visited i).run ((.return ⟨`r⟩ : Code .pure), visited); return s!"{b} {v}")
/-! `toBelow` with more parameters than the type has, and positions that name others -/
run_meta do
  let motive := Expr.lam `n nat nat .default
  let below := mkApp2 (mkConst ``Nat.below [1]) motive (mkNatLit 3)
  let tys : List (String × Expr) := [("Nat.below", below), ("Nat", nat), ("Nat × Nat", mkApp2 (mkConst ``Prod [0, 0]) nat nat), ("Eq", mkApp3 (mkConst ``Eq [1]) nat (mkNatLit 1) (mkNatLit 1))]
  for (s, ty) in tys do withLocalDeclD `b ty fun b => do
    for n in [0, 1, 2, 3, 2^64 - 1, 2^64, 2^65] do
      for (ps : Array (Array Nat)) in [#[], #[#[]], #[#[0]], #[#[1]], #[#[0], #[1]], #[#[0, 1]], #[#[2^64]], #[#[], #[], #[]]] do
        for i in [0, 1, 2^64] do
          say s!"toBelow {s} {n} {ps} {i}" (return s!"{(← Structural.toBelow b n ps i (mkNatLit 2)).replaceFVar b (mkConst `b)}")
/-! A projection of a constant that isn't there -/
open Compiler LCNF ToLCNF in
run_meta do
  let infos : List (String × ProjectionFunctionInfo) := [("Prod", { ctorName := ``Prod.mk, numParams := 2, i := 0, fromClass := false }), ("UInt32", { ctorName := ``UInt32.ofBitVec, numParams := 0, i := 0, fromClass := false }), ("none", { ctorName := .anonymous, numParams := 0, i := 0, fromClass := false })]
  let p := mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (mkNatLit 1) (mkNatLit 2)
  let terms : List (String × Expr) := [("Prod.fst", mkApp3 (mkConst ``Prod.fst [0, 0]) nat nat p), ("no.such", mkApp3 (mkConst `no.such) nat nat p), ("nothing", mkApp (mkConst .anonymous) p), ("a number", mkNatLit 1), ("a function", mkApp (.lam `x nat (.bvar 0) .default) (mkNatLit 1)), ("Prod.fst, no levels", mkApp3 (mkConst ``Prod.fst) nat nat p), ("propext", mkConst ``propext)]
  for (s, i) in infos do for (t, e) in terms do
    say s!"visitProjFn {s} {t}" (do let (a, st) ← CompilerM.run (((toLCNF.visitProjFn i e).run { expectedType := nat }).run {}); return s!"{match a with | .erased => "erased" | .type t _ => s!"type {t}" | .fvar _ => "a variable"} {st.seq.size}")
/-! Rules of a recursor that say something else -/
open Command in
run_meta do
  for n in [``Nat.rec, ``List.rec, ``Eq.rec, ``Acc.rec] do
    let .recInfo r ← getConstInfo n | continue
    let changes : List (String × RecursorVal) := [("as it is", r), ("no indices", { r with numIndices := 0 }), ("an index more", { r with numIndices := r.numIndices + 1 }), ("many", { r with numIndices := 2^64 }), ("a parameter more", { r with numParams := r.numParams + 1 }), ("no motives", { r with numMotives := 0 }), ("another name", { r with name := `no.such }), ("many minors", { r with numMinors := 2^64 })]
    for (s, r) in changes do for rule in r.rules do
      say s!"mkRuleMsg {n} {s} {rule.ctor}" (do let m ← (printRecursor.mkRuleMsg r rule).run'; m.toString)
      say s!"mkRuleMsg {n} {s} {rule.ctor} for nothing" (do let m ← (printRecursor.mkRuleMsg r { rule with ctor := .anonymous, rhs := mkNatLit 1 }).run'; m.toString)
/-! `mkBRecOnFromRec` with other parameters and types than the recursor's -/
run_meta do
  for (n, ps) in [(``Nat, 0), (``List, 1), (``Eq, 2), (``Acc, 2), (``Lean.Syntax, 0)] do
    for p in [0, 1, 2, 3, 2^64] do for all in [#[], #[n], #[n, `other], #[.anonymous]] do
      say s!"mkBRecOnFromRec {n} {p} {all}" (do
        mkBRecOnFromRec (n ++ `rec) p all (n ++ `made)
        return s!"{ps} {((← getEnv).find? (n ++ `made)).map (·.type)}")
/-! `arg` of a `∀` that's none, and `split` by a match that's none -/
run_meta do
  let g ← mkFreshExprMVar (mkConst ``True)
  let all := .forallE `n nat nat .default
  for (s, l) in [("Nat", nat), ("a ∀", all), ("a number", mkNatLit 1), ("a function", .lam `n nat (.bvar 0) .default), ("a ∀ in metadata", .mdata {} all)] do
    for (domain : Bool) in [true, false] do
      say s!"congrArgForall {s} {domain}" (do let gs ← Tactic.Conv.congrArgForall "arg" domain g.mvarId! l (← mkFreshExprMVar (mkSort 1)); return s!"{gs.length}")
  withLocalDeclD `n nat fun n => do
    for m in [``Nat, `no.such, .anonymous, ``ofNat.match_1, ``Nat.casesOn] do
      for (s, ds) in [("nothing", #[]), ("a variable", #[n]), ("a number", #[mkNatLit 1]), ("both", #[n, mkNatLit 1])] do
        for (t, ty) in [("Nat", nat), ("Nat → Nat", all)] do
          say s!"generalizeMatchDiscrs {m} {s} {t}" (do
            let g ← mkFreshExprMVar (mkConst ``True)
            let (xs, eqs, g) ← Split.generalizeMatchDiscrs g.mvarId! m ty ds
            return s!"{xs.size} {eqs.size} {← g.getType}")
end
