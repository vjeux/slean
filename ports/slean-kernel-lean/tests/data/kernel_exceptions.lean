import Lean

/-! spec 014 FR31: what `Kernel.Exception` holds is Lean's: its kind, its message, the declarations its
environment has, and its local context, which decides how names are printed (`x✝`). A program that matches
on an exception, and every message printed from one, sees the same as with stock Lean. -/

open Lean

def names (c : LocalContext) := c.decls.toList.filterMap fun d => d.map (·.userName)
/-- The kind of an exception, and the names in its local context. -/
def kind : Kernel.Exception → String
  | .unknownConstant .. => "unknownConstant" | .alreadyDeclared .. => "alreadyDeclared"
  | .declTypeMismatch .. => "declTypeMismatch" | .declHasMVars .. => "declHasMVars"
  | .declHasFVars .. => "declHasFVars" | .funExpected _ c _ => s!"funExpected {names c}"
  | .typeExpected _ c _ => s!"typeExpected {names c}" | .letTypeMismatch _ c .. => s!"letTypeMismatch {names c}"
  | .exprTypeMismatch _ c .. => s!"exprTypeMismatch {names c}" | .appTypeMismatch _ c .. => s!"appTypeMismatch {names c}"
  | .invalidProj _ c _ => s!"invalidProj {names c}" | .thmTypeIsNotProp .. => "thmTypeIsNotProp"
  | .other .. => "other" | .deterministicTimeout => "deterministicTimeout" | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion" | .interrupted => "interrupted"
def envOf : Kernel.Exception → Option Kernel.Environment
  | .unknownConstant e _ | .alreadyDeclared e _ | .declTypeMismatch e .. | .declHasMVars e .. | .declHasFVars e ..
  | .funExpected e .. | .typeExpected e .. | .letTypeMismatch e .. | .exprTypeMismatch e .. | .appTypeMismatch e ..
  | .invalidProj e .. | .thmTypeIsNotProp e .. => some e
  | _ => none

/-- Prints what the kernel says of `d`, whose names are `ns`. -/
def tell (label : String) (ns : List Name) (d : Declaration) : CoreM Unit := do
  match (← getEnv).addDeclCore 0 1000 d none with
  | .ok _ => IO.println s!"{label}: accepted"
  | .error e =>
    let held := match envOf e with
      | some env => s!", its environment has {ns.filter fun n => (env.find? n).isSome}"
      | none => ""
    IO.println s!"{label}: {kind e}{held}\n  {(← (e.toMessageData {}).toString).replace "\n" "\n  "}"

def nat := mkConst ``Nat
def tt := mkConst ``Bool.true
def lam (x : Name) (d b : Expr) := mkLambda x .default d b
def pi (x : Name) (d b : Expr) := mkForall x .default d b

/-! Declarations but inductive ones: a constant that is not there, a name that is taken, in each kind. -/

def cval (name : Name) (type : Expr) (levelParams : List Name := []) : ConstantVal := { name, type, levelParams }
def defn (n : Name) (type value : Expr) (us : List Name := []) (safety := DefinitionSafety.safe) : DefinitionVal :=
  { cval n type us with value, hints := .opaque, safety }
def nowhere := mkConst `nowhere
run_meta do
  let kinds (l : String) (n : Name) (type value : Expr) := do
    tell s!"axiom, {l}" [n] (.axiomDecl { cval n type with isUnsafe := false })
    tell s!"definition, {l}" [n] (.defnDecl (defn n type value))
    tell s!"unsafe definition, {l}" [n] (.defnDecl (defn n type value [] .unsafe))
    tell s!"theorem, {l}" [n] (.thmDecl { cval n type with value })
    tell s!"opaque, {l}" [n] (.opaqueDecl { cval n type with value, isUnsafe := false, all := [n] })
  kinds "unknown type" `d nowhere nat
  kinds "unknown value" `d nat nowhere
  kinds "taken name" ``Nat.add nat nowhere
  kinds "loose variable in the type" `d (.bvar 0) nat
  kinds "loose variable in the value" `d nat (mkApp (mkApp tt (.bvar 3)) (.bvar 0))
  kinds "metavariable" `d nat (mkApp (mkConst ``Nat.succ) (mkMVar ⟨`m⟩))
  kinds "universe metavariable" `d (mkSort (.mvar ⟨`l⟩)) nat
  kinds "free variable" `d nat (mkFVar ⟨`x⟩)

/-! A block of definitions: `add_mutual`'s checks, a definition at a time, its type's among them. -/

run_meta do
  let block (l : String) (ds : List DefinitionVal) := tell s!"block, {l}" (ds.map (·.name)) (.mutualDefnDecl ds)
  let u (n : Name) (type : Expr := nat) (value : Expr := mkRawNatLit 0) (us : List Name := []) := defn n type value us .unsafe
  block "empty" []
  block "safe" [defn `a nat nowhere]
  block "other safety" [u `a, defn `b nat nat [] .partial]
  block "a wrong type before another safety" [u `a tt, defn `b nat nat [] .partial]
  block "other universes" [u `a, u `b nat nat [`u]]
  block "one universe twice" [u `a nat nat [`u, `u], u `b nat nat [`u, `u]]
  block "one name twice" [u `a, u `a]
  block "a taken name before one twice" [u `a, u ``Nat.add, u `a]
  block "a type that names one before" [u `a, u `b (mkConst `a)]
  block "a type that names itself" [u `a (mkConst `a)]
  block "a value of another type" [u `a, u `b nat (mkConst `a), u `c (mkConst ``Bool) (mkConst `b)]
  block "an ill-typed value" [u `a, u `b nat (mkApp (mkConst `a) (mkConst `b))]

/-! Inductive types: the local context holds every variable the kernel has opened by then. -/

run_meta do
  let block (l : String) (types : List (Name × Expr × List (Name × Expr))) (np := 0) (us : List Name := []) :=
    tell s!"inductive, {l}" (types.flatMap fun (n, _, cs) => n :: (n ++ `rec) :: cs.map (·.1))
      (.inductDecl us np (types.map fun (name, type, cs) => { name, type, ctors := cs.map fun (name, type) => { name, type } }) false)
  let (ty, T) := (mkSort 1, mkConst `T)
  block "no type" []
  block "taken name" [(``Nat, ty, [])]
  block "taken constructor" [(`T, ty, [(``Nat.add, T)])]
  block "one constructor twice" [(`T, ty, [(`T.a, T), (`T.a, T)])]
  block "one type twice" [(`T, ty, []), (`T, ty, [])]
  block "unknown constant" [(`T, ty, [(`T.a, pi `x nowhere T)])]
  block "metavariable" [(`T, ty, [(`T.a, pi `x (mkMVar ⟨`m⟩) T)])]
  block "metavariable in the type" [(`T, mkSort (.mvar ⟨`l⟩), [])]
  block "free variable" [(`T, ty, [(`T.a, pi `x (mkFVar ⟨`x⟩) T)])]
  block "loose variable" [(`T, ty, [(`T.a, pi `x (.bvar 3) T)])]
  block "loose variable in the type" [(`T, .bvar 0, [])]
  -- a loose variable one past the constructor's parameters is the parameter in Lean's kernel
  block "loose variable past the parameters" [(`T, pi `α ty ty, [(`T.a, pi `α ty (pi `x (.bvar 1) (mkApp T (.bvar 1))))])] 1
  -- the first `n` is out of reach at the third field: `n✝`
  let pick := mkConst ``id [1]
  block "two fields of one name" [(`T, ty, [(`T.a, pi `n nat (pi `n nat (pi `h (mkApp2 pick (mkConst ``Bool) (.bvar 1)) T)))])]
  -- the variables of the type's own binders, then of the constructors', stay
  block "parameters and indices" [(`T, pi `α ty (pi `i nat ty), [(`T.a, pi `α ty (pi `n nat (mkApp2 T (.bvar 1) (.bvar 0)))), (`T.b, pi `α ty (pi `x (mkRawNatLit 0) (mkApp2 T (.bvar 1) (mkRawNatLit 0))))])] 1

/-! The quotient package, in an environment with nothing but the constants given. -/

run_meta do
  let quot (l : String) (ds : List Declaration) := do
    let mut env ← mkEmptyEnvironment
    for d in ds do
      match env.addDeclCore 0 1000 d none with
      | .ok e => env := e
      | .error e => throwError "{l}: {e.toMessageData {}}"
    withEnv env do tell s!"quotients, {l}" [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] .quotDecl
  let (prop, u) := (mkSort 0, mkSort (.param `u))
  let ax (n : Name) (type : Expr) : Declaration := .axiomDecl { cval n type with isUnsafe := false }
  let eq (type : Expr) (ctors : List (Name × Expr)) (us : List Name := [`u]) : Declaration :=
    .inductDecl us 2 [{ name := `Eq, type, ctors := ctors.map fun (name, type) => { name, type } }] false
  let imp (n : Name) (d b : Expr) := mkForall n .implicit d b
  let type := imp `α u (pi `a (.bvar 0) (pi `b (.bvar 1) prop))
  let refl (us : List Name := [`u]) :=
    (`Eq.refl, imp `α u (pi `a (.bvar 0) (mkApp3 (mkConst `Eq (us.map .param)) (.bvar 1) (.bvar 0) (.bvar 0))))
  let good := eq type [refl]
  quot "no `Eq`" []
  quot "`Eq` an axiom" [ax `Eq prop]
  quot "two universes" [eq type [refl [`u, `v]] [`u, `v]]
  quot "no constructor" [eq type []]
  quot "explicit types" [eq (pi `α u (pi `a (.bvar 0) (pi `b (.bvar 1) prop))) [refl]]
  quot "another type" [eq (imp `α u (pi `a (.bvar 0) (pi `b (.bvar 1) (mkSort 1)))) [refl]]
  let app (α a : Expr) := mkApp3 (mkConst `Eq [.param `u]) α a a
  quot "another constructor" [eq type [(`Eq.refl, imp `α u (pi `a (.bvar 0) (pi `p prop (app (.bvar 2) (.bvar 1)))))]]
  quot "a name taken" [good, ax `Quot.lift prop]
  quot "two names taken" [good, ax `Quot.ind prop, ax `Quot.mk prop]
  quot "as Lean's" [good]

/-! Questions: a variable of no binder and a metavariable are reduced around, and refused where a type
is needed. -/

run_meta do
  let env ← getEnv
  let show' (r : Except Kernel.Exception Expr) : CoreM String := match r with
    | .ok e => return toString e
    | .error e => return s!"{kind e}: {(← (e.toMessageData {}).toString).replace "\n" " / "}"
  let ask (a b : Expr) (c : LocalContext := {}) := do
    IO.println s!"{a} and {b}:"
    for e in [a, b] do
      IO.println s!"  whnf {← show' (Kernel.whnf env c e)}\n  check {← show' (Kernel.check env c e)}"
    let r ← match Kernel.isDefEq env c a b with
      | .ok b => pure (toString b)
      | .error e => show' (.error e)
    IO.println s!"  equal {r}"
  let (m, n) := (mkMVar ⟨`m⟩, mkMVar ⟨`n⟩)
  let succ := mkApp (mkConst ``Nat.succ)
  let twice := lam `x nat (succ (.bvar 0))
  ask m m
  ask m n
  ask m nat
  ask nat m
  ask (succ m) (mkApp twice m)
  ask (succ m) (succ n)
  ask (mkApp m (mkRawNatLit 1)) (mkApp m (mkRawNatLit 2))
  ask (mkSort (.mvar ⟨`l⟩)) (mkSort (.max (.mvar ⟨`l⟩) .zero))
  ask (mkSort (.mvar ⟨`l⟩)) (mkSort (.mvar ⟨`k⟩))
  ask (mkConst ``id [.mvar ⟨`l⟩]) (mkConst ``id [.mvar ⟨`k⟩])
  ask (mkApp2 (mkConst ``id [.mvar ⟨`l⟩]) nat m) (mkApp2 (mkConst ``id [.succ (.mvar ⟨`l⟩)]) nat m)
  ask (.bvar 0) (.bvar 0)
  ask (.bvar 0) (.bvar 1)
  ask (succ (.bvar 0)) (mkApp twice (.bvar 0))
  ask (mkApp (lam `x nat (lam `y nat (.bvar 1))) (.bvar 0)) (lam `y nat (.bvar 1))
  ask (lam `y nat (.bvar 1)) (lam `y nat (.bvar 2))
  ask (succ (mkApp (mkRawNatLit 1) (.bvar 0))) nat
  ask nowhere nat
  -- comparisons open a variable of the right side's name
  ask (lam `x nat (mkApp (.bvar 0) (mkRawNatLit 1))) (lam `y nat (mkApp (.bvar 0) (mkRawNatLit 2)))
  ask (lam `x nat (lam `y nat (.proj ``Prod 5 (.bvar 1)))) (lam `u nat (lam `v nat (.proj ``Prod 6 (.bvar 1))))
  ask (lam `y nat (.letE `z tt (mkRawNatLit 2) (.bvar 0) false)) (mkRawNatLit 2)
  -- so does a constructor that lacks arguments: one of each missing field's name, for both sides (from Lean v4.37 on)
  let pair := mkApp3 (mkConst ``Prod.mk [0, 0]) nat nat
  let bad := mkApp (mkRawNatLit 1) (mkRawNatLit 2)
  ask (pair (mkRawNatLit 0)) (pair bad)
  ask (pair bad) (pair (mkRawNatLit 0))
  -- a context whose types and values hold them
  let x (n : Name) := mkFVar ⟨n⟩
  let c := ({} : LocalContext).mkLocalDecl ⟨`f⟩ `f (pi `n nat (mkSort 1))
    |>.mkLocalDecl ⟨`g⟩ `g (pi `n nat (mkApp (x `f) (.bvar 1)))
    |>.mkLocalDecl ⟨`h⟩ `h (pi `n nat m)
    |>.mkLetDecl ⟨`z⟩ `z nat (succ (.bvar 1))
  ask (mkApp (x `g) (mkRawNatLit 2)) (mkApp (x `h) (mkRawNatLit 2)) c
  ask (x `z) (succ (.bvar 1)) c
  ask (x `z) (succ (.bvar 0)) c

/-! The names of bound variables, of two terms that differ in them alone. The type of a part of an application
is kept, and given to the other. What a term reduced to in a comparison is not kept, unless it reduced in
full. -/

set_option linter.unusedVariables false
def R (_ _ : Unit) : Prop := False
axiom ax : Acc R ()
noncomputable def stuckX (p : Acc R ()) : Nat := Acc.rec (motive := fun x x' => Nat) (fun _ _ _ => 0) p
noncomputable def stuckU (p : Acc R ()) : Nat := Acc.rec (motive := fun u u' => Nat) (fun _ _ _ => 0) p
def first (x _y : Nat) : Nat := x
run_meta do
  let all (x : Name) := pi x nat (mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) (.bvar 0))
  let refl := lam `z nat (mkApp2 (mkConst ``Eq.refl [1]) nat (.bvar 0))
  let eq (x : Name) (a b : Expr) := mkApp3 (mkConst ``Eq [0]) (all x) a b
  tell "a part met before under other names" [`d] (.defnDecl (defn `d (mkSort 0) (mkApp2 (mkConst ``And) (eq `x refl refl) (eq `p tt refl))))
  tell "a part met for the first time" [`d] (.defnDecl (defn `d (mkSort 0) (eq `p tt refl)))
  -- (one `type_checker` has the types of a block, and one its values)
  let two (label : String) (a b : Expr × Expr) := tell label [`d, `e] (.mutualDefnDecl [defn `d a.1 a.2 [] .partial, defn `e b.1 b.2 [] .partial])
  let ok (x : Name) := eq x refl refl
  let prop := mkSort 0
  two "a part met in the value before it in a block" (prop, ok `x) (prop, eq `p tt refl)
  two "a part met in the value before that one" (prop, mkApp2 (mkConst ``And) (ok `x) (ok `y)) (prop, mkApp2 (mkConst ``And) (ok `z) (eq `p tt refl))
  two "a part met in the type before it in a block" (ok `x, mkConst `nowhere) (eq `p tt refl, mkConst `nowhere)
  two "a part met in a type of the block, and not in a value" (prop, mkConst ``True) (mkApp2 (mkConst ``Function.const [2, 1]) prop prop, eq `p tt refl)
  two "a part of a value that's wrong met before it in the same one" (prop, mkConst ``True) (prop, mkApp2 (mkConst ``And) (ok `x) (eq `p tt refl))
  let env ← getEnv
  let some (.lam _ _ stuck _) := (env.find? ``stuckX).bind (·.value?) | throwError "no `Acc.rec`"
  -- `stuckX ax` with a motive that is no type under its first binder, named `c`
  let bad := lam `c (mkConst ``Unit) (lam `d (mkApp (.proj ``Prod 0 (mkRawNatLit 1)) (.bvar 0)) nat)
  let L := mkAppN stuck.getAppFn ((stuck.instantiate1 (mkConst ``ax)).getAppArgs.set! 2 bad)
  let on (n : Name) := mkApp (mkConst n) (mkConst ``ax)
  let said (l : String) (a b : Expr) := do
    let r := match Kernel.isDefEq env {} a b with
      | .ok r => toString r
      | .error e => kind e
    IO.println s!"{l}: {r}"
  said "compared with `stuckU ax`" L (on ``stuckU)
  said "after `stuckX ax` was reduced in a comparison" (mkApp2 (mkConst ``first) L (on ``stuckX)) (mkApp2 (mkConst ``first) (on ``stuckU) (mkRawNatLit 0))
  said "after `stuckX ax` was reduced in full" (mkApp2 (mkConst ``first) L (mkApp (mkConst ``Nat.succ) (.proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat (on ``stuckX) (on ``stuckX))))) (mkApp2 (mkConst ``first) (on ``stuckU) (mkRawNatLit 1))
