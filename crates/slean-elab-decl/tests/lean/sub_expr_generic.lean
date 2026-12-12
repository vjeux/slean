import Lean
-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
/-!
Differential test of the monad-generic helpers of `Lean.PrettyPrinter.Delaborator.SubExpr`
(`descend`, the `with*` navigators, `nextExtraPos`), ported in crates/slean-pp/src/sub_expr_generic.rs.
Each `SleanElabDecl` declaration is a Rust entry point (crates/slean-pp/src/selftest.rs): the plain
one runs the port on the caller's dictionaries, the `Orig` one calls the generic compiled symbol
through lean-calls (Lean's compiled code under `SLEAN_RUST=none`, the generated entry otherwise). A
direct call would be specialized at its call site, so only these reach the generic code. Both run
in `ReaderT SubExpr (StateT HoleIterator MetaM)` on the same expressions, and must agree on what
the navigated actions observe: the expression and position at each step, the local declarations
the binder navigators introduce, the folds' order, the hole iterator's positions.
spec 022 FR10: generic code through dictionaries.
-/
open Lean Meta PrettyPrinter.Delaborator

abbrev M := ReaderT SubExpr (StateT SubExpr.HoleIterator MetaM)

namespace SleanElabDecl
@[extern "l_SleanElabDecl_descend"]
opaque descend {α : Type} {m : Type → Type} [MonadWithReaderOf SubExpr m] (child : Expr)
    (childIdx : Nat) (x : m α) : m α := x
@[extern "l_SleanElabDecl_descendOrig"]
opaque descendOrig {α : Type} {m : Type → Type} [MonadWithReaderOf SubExpr m] (child : Expr)
    (childIdx : Nat) (x : m α) : m α := x
@[extern "l_SleanElabDecl_withAppFn"]
opaque withAppFn {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withAppFnOrig"]
opaque withAppFnOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withAppArg"]
opaque withAppArg {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withAppArgOrig"]
opaque withAppArgOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withType"]
opaque withType {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] [MonadLiftT MetaM m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withTypeOrig"]
opaque withTypeOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] [MonadLiftT MetaM m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withAppFnArgs"]
opaque withAppFnArgs {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (xf : m α) (xa : α → m α) : m α := xf
@[extern "l_SleanElabDecl_withAppFnArgsOrig"]
opaque withAppFnArgsOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (xf : m α) (xa : α → m α) : m α := xf
@[extern "l_SleanElabDecl_withBoundedAppFnArgs"]
opaque withBoundedAppFnArgs {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (maxArgs : Nat) (xf : m α) (xa : α → m α) : m α := xf
@[extern "l_SleanElabDecl_withBoundedAppFnArgsOrig"]
opaque withBoundedAppFnArgsOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (maxArgs : Nat) (xf : m α) (xa : α → m α) : m α := xf
@[extern "l_SleanElabDecl_withBoundedAppFn"]
opaque withBoundedAppFn {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (maxArgs : Nat) (xf : m α) : m α := xf
@[extern "l_SleanElabDecl_withBoundedAppFnOrig"]
opaque withBoundedAppFnOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (maxArgs : Nat) (xf : m α) : m α := xf
@[extern "l_SleanElabDecl_withBindingDomain"]
opaque withBindingDomain {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withBindingDomainOrig"]
opaque withBindingDomainOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withBindingBodyPrime"]
opaque withBindingBodyPrime {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] [MonadControlT MetaM m] {β : Type} (n : Name) (v : Expr → m β)
    (x : β → m α) : m α := v (.bvar 0) >>= x
@[extern "l_SleanElabDecl_withBindingBodyPrimeOrig"]
opaque withBindingBodyPrimeOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] [MonadControlT MetaM m] {β : Type} (n : Name) (v : Expr → m β)
    (x : β → m α) : m α := v (.bvar 0) >>= x
@[extern "l_SleanElabDecl_withBindingBody"]
opaque withBindingBody {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] [MonadControlT MetaM m] (n : Name) (x : m α) : m α := x
@[extern "l_SleanElabDecl_withBindingBodyOrig"]
opaque withBindingBodyOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] [MonadControlT MetaM m] (n : Name) (x : m α) : m α := x
@[extern "l_SleanElabDecl_withProj"]
opaque withProj {α : Type} [Inhabited α] {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withProjOrig"]
opaque withProjOrig {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withMDataExpr"]
opaque withMDataExpr {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withMDataExprOrig"]
opaque withMDataExprOrig {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withLetVarType"]
opaque withLetVarType {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withLetVarTypeOrig"]
opaque withLetVarTypeOrig {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withLetValue"]
opaque withLetValue {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withLetValueOrig"]
opaque withLetValueOrig {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withLetBody"]
opaque withLetBody {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] [MonadControlT MetaM m]
    (x : m α) : m α := x
@[extern "l_SleanElabDecl_withLetBodyOrig"]
opaque withLetBodyOrig {α : Type} [Inhabited α] {m : Type → Type} [Monad m]
    [MonadReaderOf SubExpr m] [MonadWithReaderOf SubExpr m] [MonadControlT MetaM m]
    (x : m α) : m α := x
@[extern "l_SleanElabDecl_withNaryFn"]
opaque withNaryFn {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withNaryFnOrig"]
opaque withNaryFnOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (x : m α) : m α := x
@[extern "l_SleanElabDecl_withNaryArg"]
opaque withNaryArg {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (argIdx : Nat) (x : m α) : m α := x
@[extern "l_SleanElabDecl_withNaryArgOrig"]
opaque withNaryArgOrig {α : Type} {m : Type → Type} [Monad m] [MonadReaderOf SubExpr m]
    [MonadWithReaderOf SubExpr m] (argIdx : Nat) (x : m α) : m α := x
@[extern "l_SleanElabDecl_nextExtraPos"]
opaque nextExtraPos {m : Type → Type} [Monad m] [MonadStateOf SubExpr.HoleIterator m] : m SubExpr.Pos :=
  pure SubExpr.Pos.root
@[extern "l_SleanElabDecl_nextExtraPosOrig"]
opaque nextExtraPosOrig {m : Type → Type} [Monad m] [MonadStateOf SubExpr.HoleIterator m] : m SubExpr.Pos :=
  pure SubExpr.Pos.root
end SleanElabDecl

open SleanElabDecl

/-- What an action sees: the expression and the position. -/
def here (tag : String) : M String := do
  return s!"{tag}: {← SubExpr.getExpr} @ {((← SubExpr.getPos) : Nat)}"

/-- What a binder navigator's body sees: the local declaration of the free variable too. -/
def underBinder (fvar : Expr) : M String := do
  let d ← fvar.fvarId!.getDecl
  return s!"{← here "body"} [{d.userName} : {d.type}]"

def nat : Expr := .const ``Nat []
def app3 : Expr := mkAppN (.const ``Nat.add []) #[mkNatLit 1, mkNatLit 2]
def app5 : Expr :=
  mkAppN (.const ``ite [1]) #[nat, .const ``True [], .const ``instDecidableTrue [], mkNatLit 7,
    mkNatLit 8]
def lam : Expr := .lam `y nat (mkApp2 (.const ``Nat.add []) (.bvar 0) (mkNatLit 1)) .default
def pi : Expr := .forallE `z nat (mkApp2 (.const ``Eq [1]) nat (.bvar 0) |>.app (.bvar 0)) .implicit
def letE : Expr := .letE `w nat (mkNatLit 3) (mkApp2 (.const ``Nat.add []) (.bvar 0) (.bvar 0)) false
def letNd : Expr := .letE `v nat (mkNatLit 4) (.bvar 0) true
def md : Expr := .mdata (KVMap.empty.insert `k (.ofNat 1)) (mkNatLit 5)
def proj : Expr :=
  .proj ``Prod 1 (mkAppN (.const ``Prod.mk [1, 1]) #[nat, nat, mkNatLit 1, mkNatLit 2])

def runAt (e : Expr) (x : M String) : MetaM String := do
  let (s, it) ← (x { expr := e, pos := SubExpr.Pos.root }).run {}
  return s!"{s} (holes {it.curr} {it.top})"

def pair (name : String) (e : Expr) (port orig : M String) : StateT Bool MetaM Unit := do
  -- both runs from the same name generator, so that their free variables have the same ids
  let ngen ← getNGen
  let p ← liftM (runAt e port : MetaM String)
  setNGen ngen
  let o ← liftM (runAt e orig : MetaM String)
  IO.println s!"{name}: {if p == o then "ok" else "MISMATCH"}: {p}"
  unless p == o do
    IO.println s!"  orig: {o}"
    set false

def fold (port : Bool) : M String := do
  let xf : M (List String) := return [← here "head"]
  let xa (acc : List String) : M (List String) := return acc ++ [← here "arg"]
  let r ← if port then withAppFnArgs xf xa else withAppFnArgsOrig xf xa
  return ", ".intercalate r

def boundedFold (port : Bool) (n : Nat) : M String := do
  let xf : M (List String) := return [← here "fn"]
  let xa (acc : List String) : M (List String) := return acc ++ [← here "arg"]
  let r ← if port then withBoundedAppFnArgs n xf xa else withBoundedAppFnArgsOrig n xf xa
  return ", ".intercalate r

def holes (port : Bool) : M String := do
  let a ← if port then nextExtraPos else nextExtraPosOrig
  let b ← if port then nextExtraPos else nextExtraPosOrig
  let c ← if port then nextExtraPos else nextExtraPosOrig
  return s!"{(a : Nat)} {(b : Nat)} {(c : Nat)}"

def tests : StateT Bool MetaM Unit := do
  pair "descend" app3 (descend (mkNatLit 9) 1 (here "x")) (descendOrig (mkNatLit 9) 1 (here "x"))
  pair "withAppFn" app3 (withAppFn (here "x")) (withAppFnOrig (here "x"))
  pair "withAppArg" app3 (withAppArg (here "x")) (withAppArgOrig (here "x"))
  pair "withType" app3 (withType (here "x")) (withTypeOrig (here "x"))
  pair "withType (lam)" lam (withType (here "x")) (withTypeOrig (here "x"))
  pair "withAppFnArgs" app5 (fold true) (fold false)
  pair "withAppFnArgs (const)" nat (fold true) (fold false)
  for n in [0, 1, 2, 5, 9] do
    pair s!"withBoundedAppFnArgs {n}" app5 (boundedFold true n) (boundedFold false n)
    pair s!"withBoundedAppFn {n}" app5 (withBoundedAppFn n (here "x"))
      (withBoundedAppFnOrig n (here "x"))
  pair "withBindingDomain" pi (withBindingDomain (here "x")) (withBindingDomainOrig (here "x"))
  pair "withBindingBody'" lam (withBindingBodyPrime `a (fun fv => return fv) underBinder)
    (withBindingBodyPrimeOrig `a (fun fv => return fv) underBinder)
  pair "withBindingBody' (pi)" pi (withBindingBodyPrime `b (fun fv => return fv) underBinder)
    (withBindingBodyPrimeOrig `b (fun fv => return fv) underBinder)
  pair "withBindingBody" lam (withBindingBody `c (here "x")) (withBindingBodyOrig `c (here "x"))
  pair "withProj" proj (withProj (here "x")) (withProjOrig (here "x"))
  pair "withMDataExpr" md (withMDataExpr (here "x")) (withMDataExprOrig (here "x"))
  pair "withLetVarType" letE (withLetVarType (here "x")) (withLetVarTypeOrig (here "x"))
  pair "withLetValue" letE (withLetValue (here "x")) (withLetValueOrig (here "x"))
  pair "withLetBody" letE (withLetBody (here "x")) (withLetBodyOrig (here "x"))
  pair "withLetBody (nondep)" letNd (withLetBody (here "x")) (withLetBodyOrig (here "x"))
  pair "withNaryFn" app5 (withNaryFn (here "x")) (withNaryFnOrig (here "x"))
  for i in [0, 2, 4] do
    pair s!"withNaryArg {i}" app5 (withNaryArg i (here "x")) (withNaryArgOrig i (here "x"))
  pair "nextExtraPos" nat (holes true) (holes false)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  let r ← (((tests.run true).run' {} {}).toIO
    { fileName := "<elab-decl-selftest>", fileMap := default } { env }).toBaseIO
  match r with
  | .ok (((), ok), _) =>
    IO.println (if ok then "ok" else "FAILED")
    return if ok then 0 else 1
  | .error e =>
    IO.println s!"FAILED: exception {e}"
    return 1
