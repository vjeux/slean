import Lean
/-! A search that never ends makes terms one symbol larger at each step, and the 32-bit hashes of such
terms repeat after some 30,000 steps: `Array^31688 Nat` has the hash of `Array^24346 Nat`, and so on from
there. Two such terms are only told apart where their inner parts differ. What the search leaves in Meta's
caches (spec 023 FR102) is filed after it: comparing its terms ends at the search's limit, and takes none
of the heartbeats of what follows. Without that the first search took a minute, and every step after it
ended with "maximum number of heartbeats (200000) has been reached". -/
set_option linter.unusedVariables false

class A (α : Type u) where
  a : Unit

class B (α : Type u) where
  a : Unit

instance [s : B (Array α)] : A α where
  a := ()

instance [s : A (Array α)] : B α where
  a := ()

open Lean Meta

run_meta do
  let mut e := mkConst ``Nat
  let mut seen : Std.HashMap UInt64 Nat := {}
  for i in [0:40000] do
    if let some j := seen[e.hash]? then
      logInfo m!"term {i} has the hash of term {j}"
      break
    seen := seen.insert e.hash i
    e := mkApp (mkConst ``Array [0]) e

def ends (x : MetaM α) : MetaM String :=
  tryCatchRuntimeEx (do discard x; return "found") fun e => do
    return " ".intercalate (((← e.toMessageData.toString).splitOn "\n").take 3)

run_meta do
  for i in ["first", "second", "third"] do
    let r ← ends (synthInstance (mkApp (mkConst ``B [0]) (mkConst ``Nat)))
    logInfo m!"the {i} search: {r}"
  logInfo m!"then: {← ends (synthInstance (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat)))}"
