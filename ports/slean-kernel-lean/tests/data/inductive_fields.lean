import Lean
open Lean

/-! spec 014 FR9, FR84: inductive declarations given to the kernel alone, whose verdict or whose recursor
depends on how a field's type is reduced: through a recursion on a proof (`Q`, a theorem, computes; `ax`
does not), and with metadata kept (two nested occurrences that differ in it are two). A line says the
verdict: for one accepted, how many motives the recursor has, how many induction hypotheses each
constructor gets, and a hash of the recursor and its rules, names and metadata included; for one
rejected, the kernel's message. -/

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
axiom ax : Acc R ()
/-- `X`, `X → Nat` and `Type`, by a recursion on a proof; `Nat` whatever `X` is. -/
def thru (p : Acc R ()) (X : Type) : Type := Acc.rec (motive := fun _ _ => Type) (fun _ _ _ => X) p
def toNat (p : Acc R ()) (X : Type) : Type := Acc.rec (motive := fun _ _ => Type) (fun _ _ _ => X → Nat) p
def typ (p : Acc R ()) : Type 1 := Acc.rec (motive := fun _ _ => Type 1) (fun _ _ _ => Type) p
def drop (_ : Type) : Type := Nat
inductive L (α : Type) where
  | nil : L α
  | cons : α → L α → L α
end

def one : MData := KVMap.empty.insert `k (.ofNat 1)
def two : MData := KVMap.empty.insert `k (.ofNat 2)
/-- One piece of syntax, wherever it stands. -/
def syn (pos : Nat) : MData :=
  KVMap.empty.insert `s (.ofSyntax (.atom (.synthetic ⟨pos⟩ ⟨pos + 1⟩) "x"))

partial def full (e : Expr) : UInt64 := match e with
  | .app f a => mixHash 3 (mixHash (full f) (full a))
  | .lam n t b i => mixHash 5 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .forallE n t b i => mixHash 7 (mixHash (mixHash (hash n) (hash i)) (mixHash (full t) (full b)))
  | .letE n t v b d => mixHash 11 (mixHash (mixHash (hash n) (hash d)) (mixHash (full t) (mixHash (full v) (full b))))
  | .mdata m b => mixHash 13 (mixHash (hash (toString m)) (full b))
  | .proj n i b => mixHash 17 (mixHash (mixHash (hash n) (hash i)) (full b))
  | e => hash e

partial def binders : Expr → Nat
  | .forallE _ _ b _ => binders b + 1
  | _ => 0

/-- The minor premises of a recursor of `m` motives and no parameters, by the number of their binders. -/
partial def minors (m : Nat) (n : Nat) : Expr → List Nat
  | .forallE _ d b _ => if m > 0 then minors (m - 1) n b else if n > 0 then binders d :: minors 0 (n - 1) b else []
  | _ => []

def add (label : String) (types : List InductiveType) (uns := false) : CoreM Unit := do
  match (← getEnv).addDeclCore 200000000 10000 (.inductDecl [] 0 types uns) none with
  | .ok env =>
    let some (.recInfo r) := env.find? (types.head!.name ++ `rec) | throwError "no recursor"
    let hyps := (minors r.numMotives r.rules.length r.type).zipWith (fun b k => b - k) (r.rules.map (·.nfields))
    let h := r.rules.foldl (fun h x => mixHash h (full x.rhs)) (full r.type)
    IO.println s!"{label}: accept, {r.numMotives} motives, hypotheses {hyps}, {h}"
  | .error e => IO.println s!"{label}: reject, {((← (e.toMessageData {}).toString).splitOn "\n").head!}"

run_meta do
  let T := mkConst `T
  let nat := mkConst ``Nat
  let arrow (a b : Expr) := mkForall `x .default a b
  let ctors (l : List (Name × List Expr)) := l.map fun (n, fields) => { name := n, type := fields.foldr arrow T }
  let ty (l : List (Name × List Expr)) (type := mkSort 1) : List InductiveType := [{ name := `T, type, ctors := ctors l }]
  let thru (p : Name) (X : Expr) := mkApp2 (mkConst ``thru) (mkConst p) X
  let list (X : Expr) := mkApp (mkConst ``L) X
  for uns in [false, true] do
    let say (l : String) := if uns then l ++ "_unsafe" else l
    add (say "a_field_by_a_theorem") (ty [(`T.mk, [thru ``Q T]), (`T.z, [])]) uns
    add (say "a_field_by_an_axiom") (ty [(`T.mk, [thru ``ax T]), (`T.z, [])]) uns
    add (say "a_function_by_a_theorem") (ty [(`T.mk, [arrow nat (thru ``Q T)]), (`T.z, [])]) uns
    add (say "a_field_dropped_by_a_theorem") (ty [(`T.mk, [thru ``Q (mkApp (mkConst ``drop) T)])]) uns
    add (say "a_function_from_the_type") (ty [(`T.mk, [mkApp2 (mkConst ``toNat) (mkConst ``Q) T])]) uns
    add (say "a_nested_field_by_a_theorem") (ty [(`T.mk, [thru ``Q (list T)])]) uns
    add (say "a_field_through_a_list") (ty [(`T.mk, [list (thru ``Q T)]), (`T.z, [])]) uns
  add "a_type_by_a_theorem" (ty (type := mkApp (mkConst ``typ) (mkConst ``Q)) [(`T.mk, [T]), (`T.z, [])])
  add "a_type_by_an_axiom" (ty (type := mkApp (mkConst ``typ) (mkConst ``ax)) [(`T.mk, [T]), (`T.z, [])])
  -- nested occurrences: one motive for each that is another term
  let nested (l : String) (a b : Expr) := add l (ty [(`T.mk, [list a, list b])])
  nested "nested_twice" T T
  nested "nested_twice_one_map" (.mdata one T) (.mdata one T)
  nested "nested_twice_two_maps" (.mdata one T) (.mdata two T)
  nested "nested_twice_one_without" (.mdata one T) T
  nested "nested_twice_one_syntax_in_two_places" (.mdata (syn 1) T) (.mdata (syn 5) T)
  add "metadata_in_a_field" (ty [(`T.mk, [.mdata one nat, .mdata two T])])
  -- a container whose constructor writes metadata itself
  let C := mkConst `C
  addDecl (.inductDecl [] 1 [{ name := `C, type := arrow (mkSort 1) (mkSort 1), ctors := [
    { name := `C.mk, type := mkForall `α .default (mkSort 1) (arrow (list (.mdata one (.bvar 0))) (mkApp C (.bvar 1))) }] }] false)
  let own (l : String) (m : MData) := add l (ty [(`T.mk, [mkApp C T, list (.mdata m T)])])
  own "nested_as_a_constant_writes_it" one
  own "nested_with_another_map_than_a_constant_s" two
  -- names the environment has, or the declaration twice
  add "a_constructor_s_name_taken" (ty [(``Nat.succ, [mkApp3 (mkConst ``Eq [1]) nat (mkApp (mkConst ``Nat.succ) (mkRawNatLit 0)) (mkRawNatLit 1)])])
  add "a_constructor_s_name_taken_and_a_field_too_big" (ty [(``Nat.succ, [mkSort 1])])
  add "a_type_s_name_taken" [{ name := ``Nat, type := mkSort 1, ctors := [] }]
  add "a_constructor_twice" (ty [(`T.mk, []), (`T.mk, [T])])
  add "a_constructor_named_as_the_type" (ty [(`T, [])])
  add "a_constructor_named_as_the_recursor" (ty [(`T.rec, [])])
  add "a_constructor_without_a_name" (ty [(.anonymous, [mkSort 1])])
  add "two_types_of_one_name" [{ name := `T, type := mkSort 1, ctors := [] }, { name := `T, type := mkSort 1, ctors := [] }]
