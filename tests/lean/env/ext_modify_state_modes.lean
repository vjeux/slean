import Lean
open Lean

/-!
`EnvExtension.modifyStateCore`'s `sync` and `async` paths, run in Rust
(spec 017 FR11): an inductive's auxiliary recursors are tagged through `async .mainEnv` writes,
and `sync` and `async` writes made here go through `modifyCheckedAsync`.
-/

inductive Foo where
  | a | b

#eval show CoreM Unit from do
  let env ← getEnv
  IO.println (isAuxRecursor env ``Foo.casesOn)
  IO.println (isAuxRecursor env ``Foo.recOn)
  IO.println (isNoConfusion env ``Foo.noConfusion)
  IO.println (isAuxRecursor env ``Foo.a)

#eval show CoreM Unit from do
  let env ← getEnv
  let ext := auxRecExt.toEnvExtension
  -- `sync`: the state updated on the local branch and through the `checked` task
  let env := ext.modifyState env (asyncMode := .sync) (log := .unlogged)
    fun s => { s with state := (s.state.1, s.state.2.insert ``Foo.a) }
  IO.println (isAuxRecursor env ``Foo.a)
  IO.println ((ext.getState env (asyncMode := .sync)).state.2.contains ``Foo.a)
  -- `async` with its declaration, outside any asynchronous context
  let env := ext.modifyState env (asyncMode := .async .mainEnv) (asyncDecl := ``Foo.b) (log := .unlogged)
    fun s => { s with state := (s.state.1, s.state.2.insert ``Foo.b) }
  IO.println (isAuxRecursor env ``Foo.b)
  IO.println (isAuxRecursor env ``Foo.casesOn)
