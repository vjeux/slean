import Lean
open Lean

/-!
spec 001 FR1: `Environment.dbgFormatAsyncState` in Rust (the all-Rust finish line, spec 002 DEC-9:
no plain declaration of `Lean.Environment` forwarded to a compiled original). The asynchronous
context's declaration prefix (`none` on the main branch), the async constants' names oldest first
and the private kernel map's names, each as `repr` renders them (wrapped at the default width), must match the
reference: at the start of a file, after a few declarations, and after declarations elaborated
without `Elab.async`.
-/

#eval show CoreM Unit from do
  IO.println (← (← getEnv).dbgFormatAsyncState)

def a := 1
theorem b : a = 1 := rfl
structure Pt where
  x : Nat
  y : Nat
def «weird name» := 2
def num.«1» := 3

#eval show CoreM Unit from do
  IO.println (← (← getEnv).dbgFormatAsyncState)

set_option Elab.async false in
def c := 5
set_option Elab.async false in
theorem d : c = 5 := rfl

#eval show CoreM Unit from do
  IO.println (← (← getEnv).dbgFormatAsyncState)
