import Lean
/-!
`Lean.collectFVars`, `CollectFVars.main`, `visit` and `State.add` on terms of every kind, shared ones and equal ones that
are other objects, and on states that have met something already (spec 023 FR53).
-/
open Lean CollectFVars

/-- The terms that a state has met, by address: a private field. -/
elab "met_by " s:term:max : term => do
  Meta.mkAppM (mkPrivateNameCore `Lean.Util.CollectFVars ``Lean.CollectFVars.State |>.str "visited") #[← Elab.Term.elabTerm s none]

def x (i : Nat) : Expr := .fvar ⟨.num `x i⟩
def f (es : List Expr) : Expr := mkAppN (.const `f []) es.toArray
/-- `s`, as a program sees it. -/
def shown (s : State) : String :=
  s!"ids {s.fvarIds.map (·.name)}, set {s.fvarSet.toList.map (·.name)}, met {(met_by s).size}"
-- the functions of Lean's library, called by name
@[noinline, nospecialize] def collected (s : State) (e : Expr) : State := collectFVars s e
@[noinline, nospecialize] def mainOf (e : Expr) (s : State) : State := CollectFVars.main e s
@[noinline, nospecialize] def visited (e : Expr) (s : State) : State := CollectFVars.visit e s

def terms : List (String × Expr) := [
  ("nothing in it", f [.bvar 0, .sort 1, .lit (.natVal 3), .mvar ⟨`m⟩]), ("a variable", x 1),
  ("in order", f [x 3, x 1, x 2]), ("twice", f [x 2, x 1, x 2, f [x 2, x 1]]),
  ("under binders", .lam `a (x 1) (.forallE `b (x 2) (f [.bvar 0, x 3]) .default) .default),
  ("let", .letE `a (x 3) (x 2) (f [x 1, .bvar 0]) false), ("have", .letE `a (x 3) (x 2) (f [x 1, .bvar 0]) true),
  ("metadata", Expr.mdata {} (Expr.mdata (({} : MData).insert `k (1 : Nat)) (f [x 1]))), ("projection", .proj `S 1 (f [x 2, x 1])),
  ("the function first", .app (.app (x 2) (x 1)) (x 0)),
  ("binder names only", f [.lam `a (x 1) (x 2) .default, .lam `b (x 1) (x 2) .implicit, x 3]),
  ("names of numbers", f [.fvar ⟨.num .anonymous 0⟩, .fvar ⟨.anonymous⟩, .fvar ⟨.str .anonymous "0"⟩, .fvar ⟨.num (.num `x 1) 0⟩])]

#eval show IO Unit from do
  for (name, e) in terms do
    IO.println s!"{name}: {shown (collected {} e)}"
    IO.println s!"  main {shown (mainOf e {})}, visit {shown (visited e {})}"
    -- a state that has some of them, one that has met the very term, and one with ids alone
    let s := collected {} (f [x 1, x 9])
    IO.println s!"  after: {shown (collected s e)}; again: {shown (visited e (visited e s))}"
    let odd : State := .ofFVarSet {} #[⟨`z⟩, ⟨.num `x 1⟩]
    IO.println s!"  odd: {shown (mainOf e odd)}; added {shown ((odd.add ⟨.num `x 1⟩).add ⟨`z⟩)}"

/-- `e` with `n` layers over it, each of the one below twice: 2^n ways to a variable. -/
def doubled (e : Expr) : Nat → Expr
  | 0 => e
  | n + 1 => let d := doubled e n; .app (.app (.const `g []) d) d
#eval shown (collected {} (doubled (f [x 4, x 2]) 200))
-- the same, each layer made anew: equal terms that are other objects
def anew (n : Nat) : Expr := match n with
  | 0 => f [x 4, x 2]
  | n + 1 => .app (.app (.const `g []) (anew n)) (.mdata {} (anew n))
#eval shown (collected {} (anew 8))
-- many variables, in an order of their own
#eval let s := collected {} (f ((List.range 3000).map fun i => x (i * 7919 % 3001)))
  (s.fvarIds.size, s.fvarIds.back?.map (·.name), s.fvarSet.size, s.fvarIds.foldl (fun h i => mixHash h (hash i)) 7)
-- a state that somebody else holds stays as it is
#eval let s := collected {} (f [x 1]); let t := collected s (f [x 2]); (shown s, shown t)
