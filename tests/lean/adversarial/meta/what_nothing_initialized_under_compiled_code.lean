import Lake

/-! A constant that nothing has initialized, read under compiled code: `Lake.packageAttr` in a `lean` that hasn't loaded Lake's
library. Stock Lean reports each evaluation's error and goes on (spec 015 FR90). They're all in one command: Lean's C++ writes "LEAN
ASSERTION VIOLATION" to the standard error by itself, before or after what the commands before have to say. -/

open Lean

def name (_ : Nat) : Name := Lake.packageAttr.attr.name

def plain : Nat := (name 1).hash.toNat
def ofAList : Nat := ((List.range 2).map name).length
def ofAnArray : Nat := ((Array.range 2).map name).size
def folded : Nat := ((List.range 3).foldl (fun s i => s ++ (name i).toString) "").length
def ofAThunk : Nat := (Thunk.mk fun _ => name 1).get.hash.toNat
def sorted : Nat := (#[3, 1, 2].qsort fun a b => (name a).toString < (name b).toString).size

@[noinline] def read (n : Nat) : Nat := if n == 1000000 then (name n).toString.length else n
@[noinline] def loop : Nat → Nat → Nat
  | 0, s => read 1000000 + s
  | n + 1, s => loop n (s + read n)
def aLoop : Nat := loop 5000 0
def nothingRead : Nat := read 5

run_meta
  for _ in [0:2] do
    for d in [``plain, ``ofAList, ``ofAnArray, ``folded, ``ofAThunk, ``sorted, ``aLoop, ``nothingRead] do
      try logInfo m!"{d}: {← unsafe evalConst Nat d}"
      catch e => logInfo m!"{d}: {e.toMessageData}"

#eval sorted
#eval 1 + 1
