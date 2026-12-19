import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.PullFunDecls' ports, called from Lean on a `PullM` state
`[f (uses x), g (uses f), h (a join point, uses y)]`: `findFVarDirectDeps` (and its private `go`),
`findFVarDeps` (the fixpoint takes `g` with `f`), `findFVarDepsFixpoint` with an initial
accumulator, `findParamsDeps`, `attach` (a declaration above its users) and `ToPull.attach`,
`attachFVarDeps`, `attachParamsDeps`, `attachJps`, `addToPull`, and `attach`'s private
`go`/`visit`/`visited` through `evalConst`.
-/

open Lean Compiler LCNF PullFunDecls

partial def shape : Code .pure → String
  | .let d k => s!"let {d.fvarId.name}; {shape k}"
  | .fun d k _ => s!"fun {d.fvarId.name}; {shape k}"
  | .jp d k => s!"jp {d.fvarId.name}; {shape k}"
  | .return f => s!"return {f.name}"
  | _ => "other"

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def f : FVarId := ⟨`f⟩
def g : FVarId := ⟨`g⟩
def h : FVarId := ⟨`h⟩
def z : FVarId := ⟨`z⟩
def ty : Expr := .const ``Nat []
def fd (v : FVarId) (body : Code .pure) : FunDecl .pure := ⟨v, v.name, #[], ty, body⟩
def p (v : FVarId) : Param .pure := { fvarId := v, binderName := v.name, type := ty, borrow := false }
def tp (isFun : Bool) (v : FVarId) (used : List FVarId) : ToPull :=
  { isFun, decl := fd v (.return v), used := used.foldl (fun s u => s.insert u) {} }
def namesA (ps : Array ToPull) : List Name := ps.toList.map (·.decl.fvarId.name)
def namesL (ps : List ToPull) : List Name := ps.map (·.decl.fvarId.name)
def priv (n : Name) : Name := mkPrivateNameCore `Lean.Compiler.LCNF.PullFunDecls n

#eval show CoreM Unit from do
  let go ← unsafe evalConst (FVarId → List ToPull → List ToPull → List ToPull → CoreM (List ToPull × List ToPull)) (priv `Lean.Compiler.LCNF.PullFunDecls.findFVarDirectDeps.go)
  let attachGo ← unsafe evalConst (Array ToPull → StateM (Code .pure × Array Bool) Unit) (priv `Lean.Compiler.LCNF.PullFunDecls.attach.go)
  let attachVisit ← unsafe evalConst (Array ToPull → Nat → StateM (Code .pure × Array Bool) Unit) (priv `Lean.Compiler.LCNF.PullFunDecls.attach.visit)
  let attachVisited ← unsafe evalConst (Nat → StateM (Code .pure × Array Bool) Bool) (priv `Lean.Compiler.LCNF.PullFunDecls.attach.visited)
  let st : List ToPull := [tp true f [x], tp true g [f], tp false h [y]]
  let (keep, dep) ← go x st [] []
  IO.println s!"go: {namesL keep} {namesL dep}"
  let ps : Array ToPull := #[tp true g [f], tp true f [x]]
  let ((), (k, vis)) := (attachGo ps).run (.return x, #[false, false])
  IO.println s!"attach.go: {shape k} {vis}"
  let ((), (k, vis)) := (attachVisit ps 1).run (.return x, #[false, false])
  IO.println s!"attach.visit 1: {shape k} {vis}"
  let (b, _) := (attachVisited 1).run (.return x, #[false, true])
  IO.println s!"attach.visited: {b}"
  CompilerM.run do
    let (r, s) ← (findFVarDirectDeps x).run st
    IO.println s!"findFVarDirectDeps x: {namesL r} state {namesL s}"
    let (r, s) ← (findFVarDirectDeps z).run st
    IO.println s!"findFVarDirectDeps z: {namesL r} state {namesL s}"
    let (r, s) ← (findFVarDeps x).run st
    IO.println s!"findFVarDeps x: {namesA r} state {namesL s}"
    let (r, s) ← (findFVarDepsFixpoint [tp true f [x]] #[tp true z []]).run st
    IO.println s!"findFVarDepsFixpoint: {namesA r} state {namesL s}"
    let (r, s) ← (findParamsDeps (pu := .pure) #[p y, p x]).run st
    IO.println s!"findParamsDeps: {namesA r} state {namesL s}"
    IO.println s!"attach: {shape (attach ps (.return x))} ToPull.attach: {shape ((tp false h [y]).attach (.return x))}"
    let (c, s) ← (attachFVarDeps x (.return x)).run st
    IO.println s!"attachFVarDeps: {shape c} state {namesL s}"
    let (c, s) ← (attachParamsDeps #[p y] (.return y)).run st
    IO.println s!"attachParamsDeps: {shape c} state {namesL s}"
    let (c, s) ← (attachJps (.return x)).run st
    IO.println s!"attachJps: {shape c} state {namesL s}"
    let ((), s) ← (addToPull true (fd z (.return x))).run st
    IO.println s!"addToPull: state {namesL s} used {s.head!.used.toList.map (·.name)}"
