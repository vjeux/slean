-- lsp-edits: module OtherRegistries
-- (spec 043 FR19: each of these puts something into another of Lean's own registries, which the commands below go by.)
import Lean
open Lean Elab Command Meta
elab "nothing" : command => return
elab "stateful" : command => do
  let r : IO.Ref Nat ← IO.mkRef 0
  lintersRef.modify (·.push { name := `st, run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then r.modify (· + 1); logInfoAt stx m!"{← r.get}" })
elab "declares_an_option" : command => do
  registerOption `a.new.option { name := `a.new.option, defValue := .ofBool true }
elab "trace_class" : command => registerTraceClass `my.own.class
elab "deriving_handler" : command => registerDerivingHandler ``Inhabited fun _ => do logInfo "mine"; return true
elab "aliases" : command => Lean.Parser.registerAlias `myAlias `myAlias Lean.Parser.ident
-- lsp-edits: first version
import OtherRegistries
-- lsp-edits: after the same edits
nothing
set_option a.new.option false in
theorem b : 1 = 1 := rfl
inductive T | a | b
  deriving Inhabited
syntax "uses" myAlias : command
set_option trace.my.own.class true in
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import OtherRegistries
-- lsp-edits: after the same edits
declares_an_option
set_option a.new.option false in
theorem b : 1 = 1 := rfl
inductive T | a | b
  deriving Inhabited
syntax "uses" myAlias : command
set_option trace.my.own.class true in
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import OtherRegistries
-- lsp-edits: after the same edits
deriving_handler
set_option a.new.option false in
theorem b : 1 = 1 := rfl
inductive T | a | b
  deriving Inhabited
syntax "uses" myAlias : command
set_option trace.my.own.class true in
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import OtherRegistries
-- lsp-edits: after the same edits
aliases
set_option a.new.option false in
theorem b : 1 = 1 := rfl
inductive T | a | b
  deriving Inhabited
syntax "uses" myAlias : command
set_option trace.my.own.class true in
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import OtherRegistries
-- lsp-edits: after the same edits
stateful
set_option a.new.option false in
theorem b : 1 = 1 := rfl
inductive T | a | b
  deriving Inhabited
syntax "uses" myAlias : command
set_option trace.my.own.class true in
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import OtherRegistries
-- lsp-edits: after the same edits
trace_class
set_option a.new.option false in
theorem b : 1 = 1 := rfl
inductive T | a | b
  deriving Inhabited
syntax "uses" myAlias : command
set_option trace.my.own.class true in
theorem c : 1 = 1 := rfl
