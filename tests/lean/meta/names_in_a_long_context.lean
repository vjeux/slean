import Lean
/-!
spec 006 FR9: what a local context says of its variables by their names, and in which order a search through a persistent array asks: `findSome?`,
`any` and `all` from the first element on, `findSomeRev?` and the search for a name from the last, none beyond the one that they find. With holes
in the context, names that are there several times, and names with a number at their end.
-/
open Lean Meta

/-- What a search asked, in order. -/
def asked (n : Nat) (search : PersistentArray Nat → (Nat → BaseIO Bool) → BaseIO String) : IO String := do
  let a := (List.range n).toPArray'
  let seen ← IO.mkRef #[]
  let r ← search a fun x => do seen.modify (·.push x); return x == n / 3
  let seen ← seen.get
  return s!"{r}, {seen.size} asked, first {seen.toList.take 3}, last {seen.back?}"

unsafe def pureOf (k : Nat → BaseIO Bool) (x : Nat) : Bool := unsafeBaseIO (k x)
@[implemented_by pureOf] opaque ask (k : Nat → BaseIO Bool) (x : Nat) : Bool

run_meta
  for n in [0, 1, 31, 32, 33, 100, 1056, 1057, 3000] do
    let some? (k : Nat → BaseIO Bool) (x : Nat) : Option Nat := if ask k x then some x else none
    logInfo m!"{n}:\nfindSome? {← asked n fun a k => return s!"{a.findSome? (some? k)}"}\nfindSomeRev? {← asked n fun a k => return s!"{a.findSomeRev? (some? k)}"}\n{""
      }any {← asked n fun a k => return s!"{a.any (ask k)}"}\nall {← asked n fun a k => return s!"{a.all fun x => !ask k x}"}"

/-- A context of `n` variables by `name`, of which those with `gone` were taken out. -/
def context (n : Nat) (name : Nat → Name) (gone : Nat → Bool := fun _ => false) : LocalContext := Id.run do
  let mut l : LocalContext := {}
  for i in [0:n] do l := l.mkLocalDecl ⟨.num `v i⟩ (name i) (mkNatLit i)
  for i in [0:n] do if gone i then l := l.erase ⟨.num `v i⟩
  return l

run_meta
  let ways : List (String × (Nat → Name) × (Nat → Bool)) := [
    ("one name", fun _ => `x, fun _ => false),
    ("x_1, x_2, …", fun i => Name.appendIndexAfter `x i, fun _ => false),
    ("one name, then x_5, x_4, …", fun i => if i % 2 == 0 then `x else Name.appendIndexAfter `x (40 - i), fun _ => false),
    ("with holes", fun i => if i % 3 == 0 then `x else Name.appendIndexAfter `x (i / 2), fun i => i % 5 == 0),
    ("the last ones gone", fun i => if i < 7 then `x else `y, fun i => i > 20),
    ("macro scopes", fun i => if i % 2 == 0 then addMacroScope `m `x i else `x, fun _ => false),
    ("a number behind a dot", fun i => if i % 2 == 0 then .num `x i else .str (.num `x 1) "a", fun _ => false),
    ("no name", fun _ => .anonymous, fun _ => false)]
  for (what, name, gone) in ways do
    for n in [0, 1, 2, 5, 40, 70] do
      let l := context n name gone
      let ids (d : Option LocalDecl) := d.map (·.fvarId.name)
      let mut said := #[]
      for q in [`x, `x_1, `x_2, `y, .num `x 1, .str (.num `x 1) "a", .anonymous, addMacroScope `m `x 0] do
        said := said.push m!"{q}: {l.getUnusedName q}, {ids (l.findFromUserName? q)}, {l.usesUserName q}"
      let found := l.findFromUserNames (Std.HashSet.ofList [`x, `x_1, `y] |>.inner) (n / 4)
      logInfo m!"{what}, {n}: {said}\n{l.size} {l.getFVarIds.size} {l.getFVars.size}; {found.map (·.fvarId.name)}; {
        (l.renameUserName `x `z).findFromUserName? `z |>.map (·.fvarId.name)}; {l.any (·.userName == `x_2)}; {(List.range n).map fun i => (l.getRoundtrippingUserName? ⟨.num `v i⟩).isSome}"

-- 1,000 variables of one name, each named anew by the context
run_meta
  let mut l : LocalContext := {}
  for i in [0:1000] do l := l.mkLocalDecl ⟨.num `v i⟩ (l.getUnusedName `x) (mkNatLit i)
  logInfo m!"{l.lastDecl.map (·.userName)}"
