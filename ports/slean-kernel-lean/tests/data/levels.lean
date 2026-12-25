import Lean
open Lean Elab Command

/-!
Whether two universe levels are one, and whether one is at least another one, as the kernel says of 12,000 levels made at random of the
constructors alone, which `Meta` hasn't simplified: a line of `1` (yes) and `0` for each of the two questions. Each question has parameters of
its own, with names that no question before had, in an order of its own.
-/

def pick (n : Nat) : StateM StdGen Nat := modifyGet (randNat · 0 (n - 1))

partial def level (ps : Array Name) (depth : Nat) : StateM StdGen Level := do
  if depth == 0 then return (ps[← pick (ps.size + 1)]?.map Level.param).getD .zero
  match ← pick 8 with
  | 0 => level ps 0
  | 1 | 2 | 3 => return .succ (← level ps (depth - 1))
  | 4 | 5 => return .max (← level ps (depth - 1)) (← level ps (depth - 1))
  | _ => return .imax (← level ps (depth - 1)) (← level ps (depth - 1))

/-- The universe `l`, written otherwise. -/
partial def other (l : Level) : StateM StdGen Level := do
  match l with
  | .max a b =>
    let (a, b) := (← other a, ← other b)
    match ← pick 4 with
    | 0 => return .max b a
    | 1 => return .max a (.max b a)
    | 2 => return if b.isNeverZero then .imax a b else .max a b
    | _ => return .max a b
  | .imax a b =>
    let (a, b) := (← other a, ← other b)
    return if b.isNeverZero && (← pick 2) == 0 then .max a b else .imax a b
  | .succ (.max a b) =>
    if (← pick 2) == 0 then return .max (.succ (← other a)) (.succ (← other b))
    return .succ (← other (.max a b))
  | .succ a => return .succ (← other a)
  | l => return l

/-- The names of question `i`. -/
def names (i : Nat) : StateM StdGen (Array Name) := do
  let u : Name := `u
  let mut from_ := #[Name.mkSimple s!"u{i}", .num u i, .str (.num u i) "a", Name.mkSimple s!"alpha{i}", .num .anonymous i,
    .str (Name.mkSimple s!"u{i}") "b", .str (.num u (i + 1000000)) "a", Name.mkSimple s!"é{i}", .num (.num u i) 10, .num (.num u i) 9]
  let mut ps := #[]
  for _ in [0:1 + (← pick 3)] do
    let k ← pick from_.size
    ps := ps.push from_[k]!
    from_ := from_.eraseIdx! k
  return ps

run_cmd do
  let env ← getEnv
  let says (d : Declaration) : Char := match env.addDeclCore 0 0 d none with
    | .ok _ => '1'
    | .error _ => '0'
  let mut g := mkStdGen 7
  let mut (same, atLeast) := ("", "")
  for i in [0:6000] do
    let ((ps, a, b), g') := (do
      let ps ← names i
      let a ← level ps 4
      return (ps.toList, a, ← if i % 4 == 0 then level ps 4 else other a) : StateM StdGen _).run g
    g := g'
    let (type, value) := (mkForall `a .default (.sort a) (.sort b), mkLambda `a .default (.sort a) (.bvar 0))
    same := same.push (says (.defnDecl { name := `t, levelParams := ps, type, value, hints := .abbrev, safety := .safe }))
    -- a type of the universe `b + 1` with a field of `Sort a`, which is of the universe `a + 1`
    let mk : Constructor := { name := `T.mk, type := mkForall `a .default (.sort a) (.const `T (ps.map .param)) }
    atLeast := atLeast.push (says (.inductDecl ps 0 [{ name := `T, type := .sort (.succ b), ctors := [mk] }] false))
  IO.println s!"{same}\n{atLeast}"
