import Lean
/-! `whnf` looks for each unfolding of a definition in its cache, and keeps each one's result, as Lean's
`whnfImp` calls itself (spec 027 FR49): a reduction that meets a term reduced before stops there, so it stays
within `maxRecDepth` where one from the start would not. GitHub #34: `cd 600` after `cd 300`, with the default
limit of 512. -/

@[reducible] def cd : Nat → Bool
  | 0 => true
  | n+1 => cd n

class K (b : Bool) : Prop where
  t : True

instance : K true := ⟨trivial⟩

/-! In one type class search, and from one to the next. -/

theorem in_one_search : True := by
  have _ : K (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false true (cd 600)) (cd 300)) := inferInstance
  trivial

@[reducible] noncomputable def cr : Nat → Bool
  | 0 => @Bool.rec (fun _ => Bool) false true (cd 300)
  | n+1 => cr n

theorem from_one_to_the_next : True := by
  have _ : K (@Bool.rec (fun _ => Bool) false (true) (cd 300)) := inferInstance
  have _ : K (@Bool.rec (fun _ => Bool) false (true) (cr 300)) := inferInstance
  trivial

/-! Where the limit's error was hidden, a theorem was lost without a word. -/

theorem boom : False := ?h
where finally
  first
  | (have _ : K (@Bool.rec (fun _ => Bool) false true (cd 300)) := inferInstance
     have _ : K (@Bool.rec (fun _ => Bool) false true (cd 600)) := inferInstance)
  | apply (Or.inl trivial : True ∨ sorryAx Prop true)
  contradiction

#print axioms boom

axiom cheat : False

theorem boom' : False := ?h
where finally
  first
  | (have _ : K (@Bool.rec (fun _ => Bool) false true (cd 300)) := inferInstance
     have _ : K (@Bool.rec (fun _ => Bool) false true (cd 600)) := inferInstance
     exact cheat)
  | apply (Or.inl trivial : True ∨ sorryAx Prop true)

#print axioms boom'

/-! Every kind of question after every other: which second ones reach the limit. -/

open Lean Meta

/-- `Bool.rec false true (cd n)`, and `cd n` itself. -/
def under (n : Nat) : Expr :=
  mkApp4 (mkConst ``Bool.rec [1]) (.lam `x (mkConst ``Bool) (mkConst ``Bool) .default) (mkConst ``false)
    (mkConst ``true) (mkApp (mkConst ``cd) (mkNatLit n))
def bare (n : Nat) : Expr := mkApp (mkConst ``cd) (mkNatLit n)

/-- A function whose type is one only once its argument is reduced. -/
@[reducible] def Ty : Bool → Type
  | true => Nat → Nat
  | false => Nat
axiom fn (b : Bool) : Ty b

def questions : List (String × (Nat → MetaM Unit)) :=
  [("search", fun n => discard <| synthInstance (mkApp (mkConst ``K) (under n))),
   ("unify", fun n => discard <| isDefEq (under n) (mkConst ``true)),
   ("unify bare", fun n => discard <| isDefEq (bare n) (mkConst ``true)),
   ("whnf", fun n => discard <| whnf (under n)),
   ("whnfR", fun n => discard <| whnfR (under n)),
   ("whnfI", fun n => discard <| whnfI (under n)),
   ("whnf bare", fun n => discard <| whnf (bare n)),
   ("reduce", fun n => discard <| reduce (bare n)),
   ("decide", fun n => do discard <| whnf (← mkDecide (← mkEq (bare n) (mkConst ``true)))),
   ("inferType", fun n => discard <| inferType (mkApp (mkApp (mkConst ``fn) (under n)) (mkNatLit 0)))]

/-- How the question ends. -/
def ends (q : MetaM Unit) : MetaM String :=
  tryCatchRuntimeEx (do q; return "·") fun e => do
    let s ← e.toMessageData.toString
    return if (s.splitOn "maximum recursion depth").length > 1 then "limit" else "error"

run_meta do
  for (a, qa) in questions do
    let mut row := a ++ ":"
    for (_, qb) in questions do
      for (m, n) in [(300, 600), (480, 900), (100, 700)] do
        modify fun s => { s with cache := {} }
        let first ← ends (qa m)
        let r ← ends (qb n)
        row := row ++ " " ++ (if first == "·" then r else "first " ++ first)
      row := row ++ " |"
    logInfo row
