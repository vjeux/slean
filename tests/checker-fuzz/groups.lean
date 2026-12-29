module
import all Lean.Environment
public import Lean

/-! spec 040 FR134: groups of small modules whose constants no kernel has seen, for `leanchecker`: a few names, declared in several modules, that name each
other, now and then in a circle. `lean --run groups.lean DIR FIRST COUNT` writes the groups FIRST to FIRST + COUNT - 1, each from its number alone:

* `G<k>M<m>.olean`: the modules, over `Init.Prelude` and those of the group before them;
* `G<k>.txt`: what is in them;
* `G<k>.ask`: what's asked of `leanchecker`, a line each: its arguments, and behind a tab what a refusal may rest on that a module among them, or one that it imports, has: `unsafe`: an
  unsafe or partial constant; `more`: something that stock Lean's doesn't look at and slean's does; `string`: a `String` of its own; and what the list of the axioms that its
  constants rest on can't be right for: `missing`: a constant that names one which its module doesn't see; `circle`: constants that name one another; `copy=p`: a theorem `p` that another module has, too.

A fifth of the groups have an inductive type in several modules, with something changed; a fifth statements that name constants; a tenth the constants of the quotient package, whole, split over
the modules, forged or without their `Eq`, with right and wrong theorems between them; and a tenth theorems about texts and numbers over a `String` and a `Nat` of their own, where what the kernel
takes a text apart by isn't in every module. A quarter of the others have constants of every kind, whatever comes.
The rest are nearly right: each constant rests on one before it or of an import, the first one on `sorryAx`, but for one place. -/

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

/-- As `nearly`, but a statement can name constants, too: `d` and `e` are propositions, all of them `False` once they're unfolded, and what's proved is
one of these or a term with a proof in it. So a circle can go through what a constant says, and not only through what it is. -/
def stated (env : Environment) : M (List Declaration) := do
  let props := #[`d, `e]
  let five := props ++ #[`p, `q, `r]
  let mut order : Array Name := #[]
  let mut left := five
  for _ in [0:3 + (← below 3)] do
    let i ← below left.size
    order := order.push left[i]!
    left := left.eraseIdx! i
  let wrong ← below 4
  let mut out := []
  for i in [0:order.size] do
    let name := order[i]!
    let near := order.extract 0 i ++ five.filter env.contains
    let isWrong := (wrong == 0 && i == 0) || (wrong == 1 && i + 1 == order.size) || (wrong == 2 && i == 1)
    let there := if isWrong then five else near
    let statements := there.filter props.contains
    let proofs := there.filter (!props.contains ·)
    let statement : M Expr := do
      match ← below 6 with
      | 0 | 1 | 2 => if statements.isEmpty then return false_ else return mkConst (← pick statements)
      | 3 => if proofs.isEmpty then return false_ else return mkApp (.lam `x false_ false_ .default) (mkConst (← pick proofs))
      | 4 => if proofs.isEmpty then return false_ else return .letE `x false_ (mkConst (← pick proofs)) false_ false
      | _ => return false_
    let type ← if props.contains name then pure (mkSort 0) else statement
    let value ←
      if props.contains name then statement
      else if proofs.isEmpty || (← oneIn 5) then pure (mkApp2 (mkConst ``sorryAx [.zero]) type (mkConst ``Bool.true))
      else dressed type (mkConst (← pick proofs))
    let all := [name]
    let decl ←
      if props.contains name then pick #[.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe, all }, .defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe, all }]
      else pick #[.thmDecl { name, levelParams := [], type, value, all }, .thmDecl { name, levelParams := [], type, value, all }, .thmDecl { name, levelParams := [], type, value, all }, .opaqueDecl { name, levelParams := [], type, value, isUnsafe := false, all }]
    out := out ++ [decl]
  return if ← oneIn 2 then out.reverse else out

/-! ## Inductive types that somebody has changed -/

/-- An inductive type `T` with its constructors and recursors, as the kernel makes them: one of several shapes. -/
def aType : M (Array ConstantInfo) := do
  let T := mkConst `T
  let to (a b : Expr) := Expr.forallE `x a b .default
  let type := mkSort 1
  let prop := mkSort 0
  let (sort, ctors) ← pick #[
    (type, [T, to nat T]), (type, [T, to T T]), (type, [to nat (to nat T)]), (type, []), (prop, []), (prop, [T, T]), (prop, [to true_ T]),
    (to nat type, [mkApp T (mkConst ``Nat.zero)]), (type, [to (mkApp (mkConst ``List [.zero]) T) T]), (type, [to (to nat T) T])]
  let ctors := ctors.mapIdx fun i type => { name := Name.mkStr `T s!"c{i}", type }
  let env ← importModules #[{ module := `Init.Prelude }] {} (trustLevel := 1024)
  match env.addDeclCore 0 0 (.inductDecl [] 0 [{ name := `T, type := sort, ctors }] false) none with
  | .ok env => return (env.constants.map₂.toList.map (·.2)).toArray
  | .error _ => throw <| IO.userError "the kernel refuses a type that's right"

/-- `c` with one thing changed, and whether that's one which stock Lean's `leanchecker` doesn't look at. -/
def changed (c : ConstantInfo) : M (ConstantInfo × Bool) := do
  let type ← pick #[false_, false_, false_, true_, mkSort 1]
  let n ← below 3
  let name := c.name
  match c with
  | .inductInfo v => match ← below 10 with
    | 0 | 1 => return (.inductInfo { v with type }, false)
    | 2 => return (.inductInfo { v with numParams := n }, false)
    | 3 => return (.inductInfo { v with ctors := v.ctors.drop 1 }, false)
    | 4 => return (.inductInfo { v with ctors := v.ctors.reverse }, false)
    | 5 => return (.inductInfo { v with isUnsafe := true }, false)
    | 6 => return (.inductInfo { v with isRec := !v.isRec }, true)
    | 7 => return (.inductInfo { v with numIndices := n }, true)
    | 8 => return (.inductInfo { v with isReflexive := !v.isReflexive }, true)
    | _ => return (.inductInfo { v with numNested := n }, true)
  | .ctorInfo v => match ← below 6 with
    | 0 => return (.ctorInfo { v with induct := ← pick #[`p, ``True, `nowhere] }, false)
    | 1 => return (.ctorInfo { v with cidx := n }, false)
    | 2 => return (.ctorInfo { v with numFields := n }, false)
    | _ => return (.ctorInfo { v with type }, false)
  | .recInfo v => match ← below 8 with
    | 0 => return (.recInfo { v with rules := v.rules.drop 1 }, false)
    | 1 => return (.recInfo { v with rules := v.rules.map fun r => { r with rhs := .lam `x nat r.rhs .default } }, false)
    | 2 => return (.recInfo { v with k := !v.k }, false)
    | 3 => return (.recInfo { v with numMinors := n }, false)
    | 4 => return (.recInfo { v with numIndices := n }, false)
    | _ => return (.recInfo { v with type }, false)
  -- A proof that says it's something else, which nobody has to check.
  | c =>
    let levelParams := []
    match ← below 5 with
    | 0 => return (.quotInfo { name, levelParams, type := c.type, kind := ← pick #[.type, .ctor, .lift, .ind] }, true)
    | 1 => return (.ctorInfo { name, levelParams, type := c.type, induct := ← pick #[`T, ``True], cidx := n, numParams := 0, numFields := 0, isUnsafe := false }, false)
    | 2 => return (.inductInfo { name, levelParams, type := c.type, numParams := 0, numIndices := 0, all := [name], ctors := [], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }, true)
    | _ => return (.recInfo { name, levelParams, type := c.type, all := [← pick #[`T, ``True]], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0, rules := [], k := false, isUnsafe := false }, false)

/-- The constants of a module: a type, now and then some of them of another shape's or changed, and proofs by them. -/
def typed : M (Array ConstantInfo × String) := do
  let mut all := #[]
  let mut more := false
  unless ← oneIn 5 do all ← aType
  -- the parts of two shapes, one of which can have a recursor more
  if ← oneIn 4 then
    let other ← aType
    more := !all.isEmpty && other.any fun c => c matches .recInfo _ && !all.any (·.name == c.name)
    all := all.map fun c => (other.find? (·.name == c.name)).getD c
    if ← oneIn 2 then all := all.map fun c => if c matches .recInfo _ then c else (other.find? (·.name == c.name)).getD c
  for name in [`p, `q] do
    if ← oneIn 3 then continue
    let c ← pick #[`T.rec, `T.rec, `T.c0, `T.c1, `T, `p, `q]
    let levels := match all.find? (·.name == c) with | some c => c.levelParams.map fun _ => .zero | none => []
    let sorry_ := mkApp2 (mkConst ``sorryAx [.zero]) false_ (mkConst ``Bool.true)
    let value ← if ← oneIn 4 then pure sorry_ else dressed false_ (mkConst c levels)
    all := all.push (.thmInfo { name, levelParams := [], type := false_, value, all := [name] })
  unless all.isEmpty || (← oneIn 6) do
    for _ in [0:1 + (← below 2)] do
      let i ← below all.size
      let (c, m) ← changed all[i]!
      more := more || m
      -- (now and then beside the right one, before or behind it)
      if ← oneIn 6 then
        more := true
        all := if ← oneIn 2 then all.push c else #[c] ++ all
      else all := all.set! i c
  return (all, if more then "more" else "")

/-! ## The quotient package's constants -/

/-- `Eq` with its constructor and recursor, and the package's four, as the kernel makes them. -/
def quotients : IO (Array ConstantInfo × Array ConstantInfo) := do
  let u := Level.param `u
  let eq (a b c : Expr) := mkApp3 (mkConst `Eq [u]) a b c
  let of (b : Expr) := Expr.forallE `α (mkSort u) b .implicit
  let type := of (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (mkSort 0) .default) .default)
  let refl := of (.forallE `a (.bvar 0) (eq (.bvar 1) (.bvar 0) (.bvar 0)) .default)
  let decl : Declaration := .inductDecl [`u] 2 [{ name := `Eq, type, ctors := [{ name := `Eq.refl, type := refl }] }] false
  let env ← importModules #[] {}
  let .ok k := env.toKernelEnv.addDecl {} decl | throw <| IO.userError "the kernel refuses an `Eq` that's right"
  let .ok k := k.addDecl {} .quotDecl | throw <| IO.userError "the kernel refuses the quotient package"
  let get (n : Name) := match k.find? n with | some c => pure c | none => throw <| IO.userError s!"no {n}"
  return (← #[`Eq, `Eq.refl, `Eq.rec].mapM get, ← #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind].mapM get)

/-- What the modules of a group of `count` have of the package: for each part the module that has it, or `count` if none does. (A name in two modules is two things, which only the
replay can answer for.) The parts are in every second module, which are mostly those asked about; those between them have right theorems that the last one has, too, which is over them
all as a library's root is (`leanchecker` reads of a module that nobody asks about only what's declared more than once). Mostly all is right but for one place, so that a wrong yes shows. -/
structure Places where
  eq : Nat
  /-- Each of the package's four. -/
  quot : Array Nat
  /-- A constant that says it's of the package. -/
  forged : Nat
  /-- A theorem that isn't one, or that names what its module may not see. -/
  wrong : Nat

/-- Whether module `m` of a group of `count` has parts, or is over those that have. -/
def isAsked (count m : Nat) : Bool := m % 2 == 0 || m + 1 == count

def places (count : Nat) : M Places := do
  let one : M Nat := (2 * ·) <$> below ((count + 1) / 2)
  let mut quot := #[count, count, count, count]
  let mut forged ← if ← oneIn 3 then one else pure count
  let mut wrong ← if ← oneIn 4 then pure count else one
  match ← below 6 with
  | 0 =>
    let together ← one
    quot := quot.map fun _ => together
  | 1 => for i in [0:4] do if ← oneIn 2 then quot := quot.set! i (← one)
  | 2 => quot := quot.set! (← pick #[0, 0, 1, 2, 3]) (← one)
  | _ =>
    -- something of the package before `Quot`, and what's wrong between them
    quot := quot.set! 0 4
    if ← oneIn 3 then quot := quot.set! (← pick #[1, 2, 3]) 0 else forged := 0
    unless ← oneIn 4 do wrong := 2
  -- (of those that need an `Eq` one has it; the others see it, or don't)
  let its := #[forged] ++ quot |>.filter (· < count)
  let eq ← if its.isEmpty || (← oneIn 6) then one else if ← oneIn 2 then pure its[0]! else pick its
  return { eq, quot, forged, wrong }

/-- The package whole and right, but in two modules: `Quot` in the first, alone, with `Quot.mk`, or with that and `Quot.ind`; the others in the second, with `Eq`. None of the first one's names
`Eq`, and yet the kernel wants it. So the first is wrong, and whoever looks for that name in all modules that are read, and not in those that the first one sees, finds nothing missing. The
second is mostly read and not asked about: it's wrong, too, and would say no for the first. (`places` makes that by chance once in thousands of groups.) -/
def apart (count : Nat) : M Places := do
  let more ← below 3
  return { eq := 1, quot := #[0, if more > 0 then 0 else 1, 1, if more > 1 then 0 else 1], forged := count, wrong := count }

/-- The constants of module `m`, which has nothing of Lean's: those of `at_`, and theorems. What it has that a refusal may rest on: official Lean's adds the package where it meets one of its
constants, if the module has no imports, and compares none. -/
def quotiented (count m : Nat) (at_ : Places) (imports : Bool) : M (Array ConstantInfo × String) := do
  let (eq, quot) ← quotients
  let mut all := if at_.eq == m then eq else #[]
  let its := (quot.zip at_.quot).filterMap fun (c, k) => if k == m then some c else none
  all := all ++ its
  -- `∀ P : Prop, P → P`, and `∀ P : Prop, P`
  let prop := mkSort 0
  let right := Expr.forallE `P prop (.forallE `h (.bvar 0) (.bvar 1) .default) .default
  let wrong := Expr.forallE `P prop (.bvar 0) .default
  let proof := Expr.lam `P prop (.lam `h (.bvar 0) (.bvar 0) .default) .default
  let thm (name : Name) (type value : Expr) : ConstantInfo := .thmInfo { name, levelParams := [], type, value, all := [name] }
  let own (i : Nat) := Name.mkSimple s!"t{m}_{i}"
  -- a right one of its own, or that several modules have, and now and then an axiom that some of the wrong ones name
  if m + 1 == count then all := all ++ #[thm `shared1 right proof, thm `shared2 right proof]
  else if m % 2 == 1 || (← oneIn 4) then all := all.push (thm (if ← oneIn 5 then own 0 else if m % 4 == 1 then `shared1 else `shared2) right proof)
  if at_.wrong != m && (← oneIn 5) then all := all.push (.axiomInfo { name := `ax, levelParams := [], type := wrong, isUnsafe := false })
  if at_.forged == m then
    let c ← pick quot
    let kind ← pick #[.type, .ctor, .ctor, .lift, .ind]
    let (levelParams, type) := if ← oneIn 4 then (c.levelParams, c.type) else ([], prop)
    all := all.push (.quotInfo { name := `Forged, levelParams, type, kind })
  if at_.wrong == m then all := all.push (thm (own 1) wrong (if ← oneIn 3 then mkConst `ax else prop))
  let more := at_.forged == m || (!its.isEmpty && (imports || its.size < 4))
  return (if ← oneIn 4 then all.reverse else all, if more then "more" else "")

/-! ## Texts and numbers -/

/-- A `Nat`, `List`, `Char`, `String` and `Eq` of the group's own, as the kernel makes them. -/
def ofTexts : IO (Array ConstantInfo) := do
  let c (n : Name) := mkConst n
  let u := Level.param `u
  let sort := mkSort (.succ u)
  let to (a b : Expr) := Expr.forallE `x a b .default
  let of (type b : Expr) := Expr.forallE `α type b .implicit
  let list (a : Expr) := mkApp (mkConst `List [u]) a
  let eq (a b c : Expr) := mkApp3 (mkConst `Eq [u]) a b c
  let ind (name : Name) (type : Expr) (ctors : List (Name × Expr)) (us : List Name := []) (params := 0) : Declaration :=
    .inductDecl us params [{ name, type, ctors := ctors.map fun (name, type) => { name, type } }] false
  let all := [
    ind `Nat (mkSort 1) [(`Nat.zero, c `Nat), (`Nat.succ, to (c `Nat) (c `Nat))],
    ind `List (to sort sort) [(`List.nil, of sort (list (.bvar 0))), (`List.cons, of sort (to (.bvar 0) (to (list (.bvar 1)) (list (.bvar 2)))))] [`u] 1,
    ind `Char (mkSort 1) [(`Char.mk, to (c `Nat) (c `Char))],
    ind `String (mkSort 1) [(`String.mk, to (mkApp (mkConst `List [0]) (c `Char)) (c `String))],
    ind `Eq (of (mkSort u) (to (.bvar 0) (to (.bvar 1) (mkSort 0)))) [(`Eq.refl, of (mkSort u) (.forallE `a (.bvar 0) (eq (.bvar 1) (.bvar 0) (.bvar 0)) .default))] [`u] 2]
  let env ← importModules #[] {}
  let mut k := env.toKernelEnv
  for d in all do
    let .ok next := k.addDecl {} d | throw <| IO.userError "the kernel refuses a type that's right"
    k := next
  return k.constants.fold (init := #[]) fun out _ c => out.push c

/-- The constants of module `m`. The first has the types; `parts`: which one has `String.ofList` and which one `Char.ofNat`, by which the kernel takes a text apart though no term
names them. (`count`: none.) The first of these two is now and then one that forgets the characters. Theorems about a text and a number, each right by one of the two. -/
def texted (m : Nat) (parts : Nat × Nat) : M (Array ConstantInfo) := do
  let c (n : Name) := mkConst n
  let chars := mkApp (mkConst `List [0]) (c `Char)
  let nil := mkApp (mkConst `List.nil [0]) (c `Char)
  let str (l : Expr) := mkApp (c `String.mk) l
  let to (a b : Expr) := Expr.forallE `x a b .default
  let defn (name : Name) (type value : Expr) : ConstantInfo := .defnInfo { name, levelParams := [], type, value, hints := .abbrev, safety := .safe, all := [name] }
  let mut all := #[]
  if m == 0 then all ← ofTexts
  if parts.1 == m then all := all.push (defn `String.ofList (to chars (c `String)) (.lam `x chars (str (← pick #[.bvar 0, .bvar 0, nil])) .default))
  if parts.2 == m then all := all.push (defn `Char.ofNat (to (c `Nat) (c `Char)) (.lam `x (c `Nat) (mkApp (c `Char.mk) (.bvar 0)) .default))
  let number (n : Nat) := mkRawNatLit n
  let text (s : String) := Expr.lit (.strVal s)
  let one := str (mkApp3 (mkConst `List.cons [0]) (c `Char) (mkApp (c `Char.mk) (number 97)) nil)
  let taken (s : String) := mkApp3 (mkConst `String.rec [1]) (.lam `x (c `String) (c `Nat) .default) (.lam `x chars (number 5) .default) (text s)
  let is (type a b : Expr) (name : Name) : ConstantInfo := .thmInfo
    { name, levelParams := [], type := mkApp3 (mkConst `Eq [1]) type a b, value := mkApp2 (mkConst `Eq.refl [1]) type b, all := [name] }
  for i in [0:← below 3] do
    let name := Name.mkSimple s!"t{m}_{i}"
    let of ← pick #[is (c `String) (text "a") one, is (c `String) (text "a") (str nil), is (c `String) (text "") (str nil), is (c `Nat) (taken "a") (number 5),
      is (c `Nat) (mkApp (c `Nat.succ) (number 4)) (number 5), is (c `Nat) (number 0) (c `Nat.zero), is (c `Nat) (number 4) (number 5), is (c `String) (text "a") (text "a")]
    all := all.push (of name)
  return if ← oneIn 3 then all.reverse else all

/-! ## The modules -/

unsafe def mayLoad_ : IO Unit := enableInitializersExecution
/-- (An import turns it off again.) -/
@[implemented_by mayLoad_] opaque mayLoad : IO Unit

/-- An import with what the modules say of their constants, by which Lean goes when it writes one over them. -/
def import_ (imports : Array Import) : IO Environment := do
  mayLoad
  importModules imports {} (trustLevel := 1024) (loadExts := true) (leakEnv := true)

/-- What Lean would write if `env` had these constants besides: its lists say of them what follows from them. -/
def dataOf (env : Environment) (its : Array ConstantInfo) : IO ModuleData := do
  let k := its.foldl Lean.Kernel.Environment.add env.toKernelEnv
  let data ← mkModuleData (Lean.Environment.setCheckedSync env k)
  return { data with constNames := its.map (·.name), constants := its }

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

/-- A constant, whatever its fields say. -/
def saidRaw (c : ConstantInfo) : String :=
  let more := match c with
    | .inductInfo v => s!"inductive, {v.numParams} parameters, {v.numIndices} indices, of {v.all}, constructors {v.ctors}, nested {v.numNested}, isRec {v.isRec}, isUnsafe {v.isUnsafe}, isReflexive {v.isReflexive}"
    | .ctorInfo v => s!"constructor {v.cidx} of {v.induct}, {v.numParams} parameters, {v.numFields} fields"
    | .recInfo v =>
      let rules := v.rules.map fun (r : RecursorRule) => s!"{r.ctor} {r.nfields} {r.rhs}"
      s!"recursor of {v.all}, {v.numParams} parameters, {v.numIndices} indices, {v.numMotives} motives, {v.numMinors} minors, k {v.k}, rules {rules}"
    | .quotInfo v => s!"of the quotients, {match v.kind with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"}"
    | .thmInfo v => s!"theorem := {v.value}"
    | _ => "another one"
  s!"{c.name}.\{{c.levelParams}} : {c.type}, {more}"

/-- A module of the group. -/
structure Written where
  name : Name
  /-- What it has, or one that it imports, that a refusal may rest on: the words for it in `G<k>.ask`. -/
  has : List String
  names : Array Name
  deriving Inhabited

def hasAny (these : Array Written) : List String :=
  these.foldl (fun all m => all ++ m.has.filter (!all.contains ·)) []

/-- What a module's list of what its constants rest on can't be right for, though Lean writes it, and slean's checker looks at: with `its` constants over `env`, what it imports, beside the group's
other modules. (An unsafe or partial constant may name itself, and one that isn't there: no checker looks at it.) -/
def ofLists (env : Environment) (its : Array ConstantInfo) (others : Array Written) : List String := Id.run do
  let safe := its.filter fun c => !c.isUnsafe && !c.isPartial
  let names (c : ConstantInfo) := (c.type :: (c.value? (allowOpaque := true)).toList).flatMap (·.getUsedConstants.toList)
  let isMissing := safe.any fun c => (names c).any fun n => !env.contains n && its.all (·.name != n)
  -- those that aren't behind all of the module's own that they name
  let mut left := safe
  for _ in safe do left := left.filter fun c => (names c).any fun n => left.any (·.name == n)
  let copies := safe.filter fun c => c matches .thmInfo _ && others.any (·.names.contains c.name)
  return (if isMissing then ["missing"] else []) ++ (if left.isEmpty then [] else ["circle"]) ++ copies.toList.map (s!"copy={·.name}")

def group (dir : System.FilePath) (k : Nat) : M Unit := do
  let isTyped := k % 5 == 4
  let isStated := k % 5 == 3
  let isQuotient := k % 10 == 2
  let isTexted := k % 10 == 7
  let hasOwn := isQuotient || isTexted
  let isNear := isTyped || isStated || (k % 4 != 0 && !hasOwn)
  let count ← if isQuotient then (5 + ·) <$> below 3 else if isTexted then (3 + ·) <$> below 2 else if isNear then (2 + ·) <$> below 2 else (1 + ·) <$> below 5
  let at_ ← if k % 20 == 12 then apart count else places count
  let parts := (← below (count + 1), ← below (count + 1))
  let mut text := ""
  let mut mods : Array Written := #[]
  for m in [0:count] do
    let me := Name.mkSimple s!"G{k}M{m}"
    -- (Lean's own has the package, `Nat` and `String`)
    let prelude : Array Import := if hasOwn then #[] else #[{ module := `Init.Prelude }]
    let mut own : Array Written := #[]
    let isRoot := isQuotient && m + 1 == count
    for o in mods do if ← (if isRoot then (!·) <$> oneIn 12 else if isTexted && own.isEmpty then (!·) <$> oneIn 5 else oneIn 5) then own := own.push o
    -- (two imports may have one name with two types: the module has none of them then)
    let mut env ← try import_ (prelude ++ own.map fun o => { module := o.name }) catch _ => own := #[]; import_ prelude
    env := env.setMainModule me
    text := text ++ s!"{me} imports {own.map (·.name)}\n"
    if isTyped || hasOwn then
      let (its, has) ← if isTyped then typed else if isTexted then (·, "string") <$> texted m parts else quotiented count m at_ !own.isEmpty
      -- (as a chain of one: since Lean 4.37 that's what puts the tree of the names into the file)
      saveModuleDataParts me #[(dir / s!"{me}.olean", ← dataOf env its)]
      for c in its do text := text ++ s!"  {saidRaw c}\n"
      let one : Written := { name := me, has := [has].filter (· != "") ++ ofLists env its mods, names := its.map (·.name) }
      mods := mods.push { one with has := hasAny (own.push one) }
      continue
    let decls ← if isStated then stated env else if isNear then nearly env else (List.range (1 + (← below 4))).mapM fun _ => do anyDecl (← below 5)
    let mut done : List Name := []
    let before := env
    for d in decls do
      -- (a name once in a module; now and then one that an import has)
      if (namesOf d).any done.contains then continue
      if (namesOf d).any env.contains && !(← oneIn (if isNear then 2 else 3)) then continue
      if let .ok e := env.addDeclCore 0 0 d none (doCheck := false) then
        env := e
        done := namesOf d ++ done
        text := text ++ s!"  {said d}\n"
    writeModule env (dir / s!"{me}.olean")
    -- (the module's own: `find?` gives an import's where that has one of the name, too)
    let its := env.toKernelEnv.constants.foldStage2 (fun its _ c => its.push c) #[]
    let has := (if its.any fun c => c.isUnsafe || c.isPartial then ["unsafe"] else []) ++ ofLists before its mods
    let one : Written := { name := me, has, names := its.map (·.name) }
    mods := mods.push { one with has := hasAny (own.push one) }
  -- The modules in some orders, some of them, and each by itself with `--fresh`.
  let ask (these : List Written) (fresh := false) : String :=
    " ".intercalate ((if fresh then ["--fresh"] else []) ++ these.map (toString ·.name)) ++ "\t" ++ " ".intercalate (hasAny these.toArray) ++ "\n"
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
      let mut some_ := 1 + (← below count)
      if isQuotient then
        left := #[]
        let others ← pick #[4, 12, 40]
        for (o, m) in mods.zipIdx do if (← oneIn others) != isAsked count m then left := left.push o
        some_ := left.size
      let mut order : List Written := []
      for _ in [0:some_] do
        let i ← below left.size
        order := left[i]! :: order
        left := left.eraseIdx! i
      -- (`leanchecker` begins with the last one that's named, and so with all that it imports)
      if let some root := mods.back? then
        if isQuotient && order.any (·.name == root.name) && !(← oneIn 3) then order := order.filter (·.name != root.name) ++ [root]
      unless order.isEmpty do asks := asks ++ ask order
    asks := asks ++ ask [← pick mods] (fresh := true)
  IO.FS.writeFile (dir / s!"G{k}.txt") text
  IO.FS.writeFile (dir / s!"G{k}.ask") asks

public def main (args : List String) : IO Unit := do
  let [dir, first, count] := args | throw <| IO.userError "DIR FIRST COUNT"
  let some first := first.toNat? | throw <| IO.userError s!"no number: {first}"
  let some count := count.toNat? | throw <| IO.userError s!"no number: {count}"
  initSearchPath (← getBuildDir) [dir]
  for k in [first:first + count] do discard <| (group dir k).run (UInt64.ofNat (k * 7919 + 17))
