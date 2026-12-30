import Lean
open Lean Meta

/-! spec 027 FR39: Meta's questions about constants of the file while the environment goes back and forth between several, in which one name is a
definition, another definition, a type with one constructor, with another one or with two, or nothing. Each answer is that of the environment there is
at that moment, also for values at universe levels, for structures, whose values are their constructor applied to their fields, and for instances. -/

universe u

/-- Adds a type `T` with these constructors, each with so many fields that are numbers. -/
def addType (n : Name) (ctors : List (Name × Nat)) : MetaM Unit := do
  let type := mkConst n
  let ctor := fun (c, fields) => { name := n ++ c, type := (List.range fields).foldr (fun _ t => mkForall `x .default (mkConst ``Nat) t) type : Constructor }
  addDecl (.inductDecl [] 0 [{ name := n, type := mkSort 1, ctors := ctors.map ctor }] false)

/-- Adds the definition `n.{u} : Type (u + 1)`, `Sort` of `u` and so many more. -/
def addSort (n : Name) (more : Nat) : MetaM Unit := do
  let l := (List.range more).foldl (fun l _ => mkLevelSucc l) (mkLevelParam `u)
  let value := mkSort l
  addDecl (.defnDecl { name := n, levelParams := [`u], type := mkSort (mkLevelSucc l), value, hints := .abbrev, safety := .safe })

def addNat (n : Name) (value : Nat) : MetaM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit value, hints := .abbrev, safety := .safe })

/-- What an environment has by these names. -/
def worlds : List (MetaM Unit) := [
  do addNat `n 1; addSort `s 1; addType `T [(`mk, 1)],
  do addNat `n 2; addSort `s 2; addType `T [(`mk, 2)],
  do addNat `n 1; addSort `s 1; addType `T [(`a, 0), (`b, 1)],
  do addSort `n 1; addNat `s 3; addType `T [(`mk, 0)],
  do addType `n [(`mk, 1)]; addNat `T 4,
  pure ()]

def says (k : MetaM MessageData) : MetaM String := do
  try return ((← (← k).toString).replace "\n" " ") catch ex => return "threw " ++ ((← ex.toMessageData.toString).replace "\n" " ")

/-- One question about each of the names; which one goes by `k`. -/
def questions : Array (String × MetaM String) := #[
  ("n", says do return m!"{← whnf (.const `n [])}, {← isDefEq (.const `n []) (mkNatLit 2)}"),
  ("n's type", says do return m!"{← inferType (.const `n [])}"),
  ("s at 0", says do return m!"{← whnf (.const `s [.zero])}, {← isDefEq (.const `s [.zero]) (mkSort 2)}"),
  ("s at 3", says do return m!"{← whnf (.const `s [mkLevelSucc (mkLevelSucc (mkLevelSucc .zero))])}"),
  ("s's value", says do return m!"{← unfoldDefinition? (.const `s [.one])}"),
  ("T.mk", says do return m!"{← inferType (.const `T.mk [])}"),
  -- (a value of a structure is its constructor applied to its fields, where it is one)
  ("a value of T", says do
    withLocalDeclD `t (.const `T []) fun t => do
      let e := mkApp (.const `T.mk []) (.proj `T 0 t)
      return m!"{← isDefEq t e}"),
  ("two values of T", says do
    withLocalDeclD `t (.const `T []) fun t => withLocalDeclD `x (.const `T []) fun x => do return m!"{← isDefEq t x}"),
  ("T.rec", says do return m!"{← inferType (.const `T.rec [.one])}")]

run_meta do
  let base ← getEnv
  let envs ← worlds.toArray.mapM fun add => do
    setEnv base
    add
    getEnv
  -- in an order that repeats after 2^16 steps only
  let mut at' := 1
  for _ in [0:600] do
    at' := (at' * 25173 + 13849) % 65536
    let world := at' / 16 % envs.size
    setEnv (envs[world]?.getD base)
    let many := at' / 512 % 3 + 1
    for i in [0:many] do
      let (what, ask) := questions[(at' / 64 + i * 5) % questions.size]!
      IO.println s!"{world} {what}: {← ask}"

/-! The same with instances: each environment has other ones of one class. -/
class Num (α : Type) where
  num : Nat

run_meta do
  let base ← getEnv
  let some3 := mkApp (mkConst ``Num) (mkConst ``Bool)
  let envs ← [some 3, some 4, none, some 3].toArray.mapM fun value => do
    setEnv base
    if let some v := value then
      let value := mkApp2 (mkConst ``Num.mk) (mkConst ``Bool) (mkNatLit v)
      addDecl (.defnDecl { name := `i, levelParams := [], type := some3, value, hints := .abbrev, safety := .safe })
      addInstance `i .global 1000
    getEnv
  for world in [0, 1, 0, 2, 1, 3, 2, 0, 3, 1, 1, 2, 0] do
    setEnv (envs[world]?.getD base)
    let said ← says do
      let inst ← synthInstance some3
      return m!"{inst}: {← whnf (mkApp2 (mkConst ``Num.num) (mkConst ``Bool) inst)}"
    IO.println s!"{world}: {said}"
