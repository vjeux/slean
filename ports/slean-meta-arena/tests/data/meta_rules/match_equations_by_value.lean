import Lean

/-!
From v4.37.0 on, `simp` doesn't try the equation of a `match` whose pattern is another value than the discriminant
(`skipMatchEqn` of src/Lean/Meta/Tactic/Simp/Rewrite.lean). Before, it tried them in order.
-/

open Lean Meta Elab Command Term

def word : String → Nat
  | "a" => 1 | "b" => 2 | "c" => 3 | _ => 4
def number : Nat → Nat
  | 10 => 1 | 20 => 2 | 30 => 3 | _ => 4
def pair : String → Nat → Nat
  | "a", 10 => 1 | "b", 20 => 2 | "c", _ => 3 | _, _ => 4
def letter : Char → Nat
  | 'a' => 1 | 'b' => 2 | _ => 3

/-- What `simp only` makes of `term`, a call of `f` unfolded, and the equations of its `match` that it tries. -/
def ask (what : String) (f : Name) (term : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let term ← instantiateMVars (← term)
  let some unfolded ← delta? term (· == f) | throwError "no call of {f}"
  withOptions (diagnostics.set · true) do
    let ctx ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
    let (r, stats) ← simp unfolded.headBeta ctx #[← Simp.getSimprocs]
    let tried := stats.diag.triedThmCounter.toList.map fun (origin, n) => (origin.key.getString!, n)
    let tried := tried.toArray.qsort (·.1 < ·.1)
    IO.println s!"{what}: {← ppExpr r.expr}, tried {tried}"

#eval ask "word \"a\"" ``word (do elabTerm (← `(word "a")) none)
#eval ask "word \"c\"" ``word (do elabTerm (← `(word "c")) none)
#eval ask "word \"z\"" ``word (do elabTerm (← `(word "z")) none)
#eval ask "number 30" ``number (do elabTerm (← `(number 30)) none)
#eval ask "number 40" ``number (do elabTerm (← `(number 40)) none)
#eval ask "pair \"b\" 20" ``pair (do elabTerm (← `(pair "b" 20)) none)
#eval ask "pair \"c\" 20" ``pair (do elabTerm (← `(pair "c" 20)) none)
#eval ask "letter 'b'" ``letter (do elabTerm (← `(letter 'b')) none)
