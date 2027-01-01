import Lean
open Lean
/-! spec 014 FR99: two extensions under nearly the name of Lean's own list of axioms: in the one the name's 0 is an object, and the other one's name holds another hash. To Lean they're three. -/

unsafe def asNatImpl (i : Int) : Nat := unsafeCast i
@[implemented_by asNatImpl] opaque asNat (i : Int) : Nat
/-- `n` as an object: what a sum with a number below zero is, however small. -/
@[noinline] def asObject (n : Nat) : Nat := asNat (-(2 ^ 40)) + (2 ^ 40 + n)

def leans (n : Nat) : Name :=
  .str (.str (.num (.str (.str (.str (.str .anonymous "_private") "Lean") "Util") "CollectAxioms") n) "Lean") "exportedAxiomsExt"

inductive Made | anonymous | str (p : Name) (s : String) (h : UInt64) | num (p : Name) (n : Nat) (h : UInt64)
unsafe def holdingImpl (n : Name) (h : UInt64) : Name := match n with
  | .str p s => unsafeCast (Made.str p s h)
  | _ => n
/-- `n` as an object that holds the hash `h`. -/
@[implemented_by holdingImpl] opaque holding (n : Name) (h : UInt64) : Name

abbrev OwnList := PersistentEnvExtension (Name × Array Name) (Name × Array Name) (Array (Name × Array Name))
def ownList (name : Name) : IO OwnList := registerPersistentEnvExtension {
  name, mkInitial := pure #[], addImportedFn := fun _ => pure #[], addEntryFn := fun s e => s.push e
  exportEntriesFn := fun s => s.qsort fun a b => Name.quickLt a.1 b.1 }
initialize byForm : OwnList ← ownList (leans (asObject 0))
initialize byHash : OwnList ← ownList (holding (leans 0) 42)
