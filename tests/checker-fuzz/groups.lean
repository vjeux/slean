import Lean

/-! spec 040 FR134: groups of small modules whose constants no kernel has seen, for `leanchecker`: a few names, declared in several modules, that name each
other, now and then in a circle. `lean --run groups.lean DIR FIRST COUNT` writes the groups FIRST to FIRST + COUNT - 1, each from its number alone:

* `G<k>M<m>.olean`: the modules, over `Init.Prelude` and those of the group before them;
* `G<k>.txt`: what is in them;
* `G<k>.ask`: what's asked of `leanchecker`, a line each: its arguments, and behind a tab what a refusal may rest on (`unsafe`: a module among them, or one
  that it imports, has an unsafe or partial constant).

A quarter of the groups have constants of every kind, whatever comes. The others are nearly right: each constant rests on one before it or of an import, the
first one on `sorryAx`, but for one place. -/

open Lean

/-- Random numbers, from the group's number. -/
abbrev M := StateT UInt64 IO

def next : M UInt64 := do
  let s := (← get) + 0x9e3779b97f4a7c15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  return z ^^^ (z >>> 31)

def below (n : Nat) : M Nat := return (← next).toNat % n
def oneIn (n : Nat) : M Bool := return (← below n) == 0
def pick [Inhabited α] (a : Array α) : M α := return a[(← below a.size)]!

def false_ := mkConst ``False
def true_ := mkConst ``True
def nat := mkConst ``Nat

/-! ## Constants of every kind -/

def names : Array Name := #[`p, `q, `r, `s, `u]

/-- The type of the name with this number: mostly the same one. -/
def typeOf (i : Nat) : M Expr := do
  if ← oneIn 12 then return (← pick #[false_, true_, nat])
  return #[false_, false_, false_, true_, nat][i]!

/-- A value that would do for the type if every name were what it mostly is. -/
def valueFor (ty : Expr) : M Expr := do
  let zero := mkConst ``Nat.zero
  let trivial_ := mkConst ``True.intro
  if ty == nat then return ← pick #[zero, mkConst `u, mkApp (mkConst ``Nat.succ) (mkConst `u), zero]
  if ty == true_ then
    return ← pick #[trivial_, mkConst `s, trivial_, mkApp2 (mkConst ``False.elim [.zero]) true_ (mkConst `p)]
  let c := mkConst (← pick #[`p, `q, `r])
  match ← below 9 with
  | 0 => return mkApp2 (mkConst ``sorryAx [.zero]) false_ (mkConst ``Bool.true)
  | 1 => return mkApp2 (mkConst ``False.elim [.zero]) false_ c
  | 2 => return mkApp2 (mkConst ``id [.zero]) false_ c
  | 3 => return mkApp (.lam `x false_ (.bvar 0) .default) c
  | 4 => return .letE `x true_ (mkConst `s) c false
  | _ => return c

/-- A declaration of the name with this number, now and then with another one in a block. -/
def anyDecl (i : Nat) : M Declaration := do
  let name := names[i]!
  let type ← typeOf i
  let value ← valueFor type
  let more ← pick names
  let all := if ← oneIn 6 then [name, more] else [name]
  let isData := type == nat
  let thm := .thmDecl { name, levelParams := [], type, value, all }
  match ← below (if isData then 6 else 14) with
  | 0 => return .axiomDecl { name, levelParams := [], type, isUnsafe := ← oneIn 4 }
  | 1 | 2 =>
    let safety ← pick #[.safe, .safe, .safe, .unsafe, .partial]
    return .defnDecl { name, levelParams := [], type, value, hints := ← pick #[.abbrev, .opaque, .regular 1], safety, all }
  | 3 => return .opaqueDecl { name, levelParams := [], type, value, isUnsafe := ← oneIn 4, all }
  | 4 =>
    let j := (i + 1 + (← below 4)) % 5
    let other := names[j]!
    let type' ← typeOf j
    let value' ← valueFor type'
    let safety : DefinitionSafety ← pick #[.unsafe, .partial]
    let all := [name, other]
    return .mutualDefnDecl [
      { name, levelParams := [], type, value, hints := .opaque, safety, all },
      { name := other, levelParams := [], type := type', value := value', hints := .opaque, safety, all }]
  | 5 => return if isData then .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe, all } else thm
  | _ => return thm

/-! ## Constants that are right but for one place -/

/-- A proof of `ty`, or a number, by `c`, in some dress. -/
def dressed (ty : Expr) (c : Expr) : M Expr := do
  if ty == nat then return ← pick #[c, mkApp (mkConst ``Nat.succ) c, .letE `x nat c (.bvar 0) false]
  match ← below 8 with
  | 0 => return mkApp2 (mkConst ``False.elim [.zero]) ty c
  | 1 => return mkApp2 (mkConst ``id [.zero]) ty c
  | 2 => return mkApp (.lam `x ty (.bvar 0) .default) c
  | 3 => return .letE `x ty c (.bvar 0) false
  | _ => return c

/-- The constants of a module over `env`: in an order, each by one before it or of an import, the first one by `sorryAx`. Of five such modules one has its
first by one behind it, and one its last by a name that may not be there. -/
def nearly (env : Environment) : M (List Declaration) := do
  let five := #[`p, `q, `r, `v, `w]
  let isData (n : Name) := n == `w
  let mut order : Array Name := #[]
  let mut left := five
  for _ in [0:2 + (← below 3)] do
    let i ← below left.size
    order := order.push left[i]!
    left := left.eraseIdx! i
  let wrong ← below 5
  let mut out := []
  for i in [0:order.size] do
    let name := order[i]!
    let type := if isData name then nat else false_
    let same (n : Name) := isData n == isData name
    let before := (order.extract 0 i).filter same
    let behind := (order.extract i order.size).filter same
    let there := before ++ five.filter fun n => env.contains n && same n
    let start := if isData name then mkConst ``Nat.zero else mkApp2 (mkConst ``sorryAx [.zero]) false_ (mkConst ``Bool.true)
    let value ←
      if wrong == 0 && i == 0 then dressed type (mkConst (← pick behind))
      else if wrong == 1 && i + 1 == order.size then dressed type (mkConst (← pick five))
      else if there.isEmpty then pure start
      else if ← oneIn 5 then pure start
      else dressed type (mkConst (← pick there))
    let all ← pick #[[name], [name], [name], [name], order.toList, [name, order[0]!]]
    let opaque_ := .opaqueDecl { name, levelParams := [], type, value, isUnsafe := false, all }
    let decl ←
      if isData name then
        pick #[.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe, all }, opaque_]
      else
        match ← below 12 with
        | 0 => pure <| .defnDecl { name, levelParams := [], type, value, hints := .opaque, safety := .safe, all }
        | 1 => pure opaque_
        | _ => pure <| .thmDecl { name, levelParams := [], type, value, all }
    out := out ++ [decl]
  -- (which one the module has first says nothing)
  return if ← oneIn 2 then out.reverse else out

/-! ## The modules -/

def namesOf : Declaration → List Name
  | .axiomDecl v => [v.name]
  | .defnDecl v => [v.name]
  | .thmDecl v => [v.name]
  | .opaqueDecl v => [v.name]
  | .mutualDefnDecl vs => vs.map (·.name)
  | _ => []

def said : Declaration → String
  | .axiomDecl v => s!"{if v.isUnsafe then "unsafe " else ""}axiom {v.name} : {v.type}"
  | .defnDecl v =>
    let safety := match v.safety with | .safe => "" | .unsafe => "unsafe " | .partial => "partial "
    s!"{safety}def {v.name} : {v.type} := {v.value}"
  | .thmDecl v => s!"theorem {v.name} : {v.type} := {v.value}"
  | .opaqueDecl v => s!"{if v.isUnsafe then "unsafe " else ""}opaque {v.name} : {v.type} := {v.value}"
  | .mutualDefnDecl vs => "in a block, unsafe or partial: " ++ " and ".intercalate (vs.map fun v => s!"{v.name} : {v.type} := {v.value}")
  | _ => "?"

/-- A module of the group. -/
structure Written where
  name : Name
  /-- Whether it, or one that it imports, has an unsafe or partial constant. -/
  isUnsafe : Bool
  deriving Inhabited

def group (dir : System.FilePath) (k : Nat) : M Unit := do
  let isNear := k % 4 != 0
  let count ← if isNear then (2 + ·) <$> below 2 else (1 + ·) <$> below 5
  let mut text := ""
  let mut mods : Array Written := #[]
  for m in [0:count] do
    let me := Name.mkSimple s!"G{k}M{m}"
    let prelude : Import := { module := `Init.Prelude }
    let mut own : Array Written := #[]
    for o in mods do if ← oneIn 5 then own := own.push o
    -- (two imports may have one name with two types: the module has none of them then)
    let mut env ← try importModules (#[prelude] ++ own.map fun o => { module := o.name }) {} (trustLevel := 1024)
      catch _ => own := #[]; importModules #[prelude] {} (trustLevel := 1024)
    env := env.setMainModule me
    text := text ++ s!"{me} imports {own.map (·.name)}\n"
    let decls ← if isNear then nearly env else (List.range (1 + (← below 4))).mapM fun _ => do anyDecl (← below 5)
    let mut done : List Name := []
    for d in decls do
      -- (a name once in a module; now and then one that an import has)
      if (namesOf d).any done.contains then continue
      if (namesOf d).any env.contains && !(← oneIn (if isNear then 2 else 3)) then continue
      if let .ok e := env.addDeclCore 0 0 d none (doCheck := false) then
        env := e
        done := namesOf d ++ done
        text := text ++ s!"  {said d}\n"
    writeModule env (dir / s!"{me}.olean")
    let its := done.filterMap env.find?
    mods := mods.push {
      name := me
      isUnsafe := own.any (·.isUnsafe) || its.any fun c => c.isUnsafe || c.isPartial }
  -- The modules in some orders, some of them, and each by itself with `--fresh`.
  let ask (these : List Written) (fresh := false) : String :=
    " ".intercalate ((if fresh then ["--fresh"] else []) ++ these.map (toString ·.name)) ++ (if these.any (·.isUnsafe) then "\tunsafe\n" else "\t\n")
  let mut asks := ""
  if isNear then
    for a in mods do
      for b in mods do
        if a.name == b.name then continue
        asks := asks ++ ask [a, b]
        for c in mods do if c.name != a.name && c.name != b.name then asks := asks ++ ask [a, b, c]
    for a in mods do asks := asks ++ ask [a] (fresh := true) ++ ask [a]
  else
    for _ in [0:10] do
      let mut left := mods
      let mut order : List Written := []
      for _ in [0:1 + (← below count)] do
        let i ← below left.size
        order := left[i]! :: order
        left := left.eraseIdx! i
      asks := asks ++ ask order
    asks := asks ++ ask [← pick mods] (fresh := true)
  IO.FS.writeFile (dir / s!"G{k}.txt") text
  IO.FS.writeFile (dir / s!"G{k}.ask") asks

def main (args : List String) : IO Unit := do
  let [dir, first, count] := args | throw <| IO.userError "DIR FIRST COUNT"
  let some first := first.toNat? | throw <| IO.userError s!"no number: {first}"
  let some count := count.toNat? | throw <| IO.userError s!"no number: {count}"
  initSearchPath (← getBuildDir) [dir]
  for k in [first:first + count] do discard <| (group dir k).run (UInt64.ofNat (k * 7919 + 17))
