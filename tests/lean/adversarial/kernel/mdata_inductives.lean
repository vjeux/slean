import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): metadata (`Expr.mdata`) with every kind of
value (a string and a name holding NUL bytes, booleans, numbers below and past 2^64, a negative
`Int` past 2^64, a syntax tree) in the places the kernel and the `.olean` writer must carry it
untouched: constructor fields, nested occurrences (around the container and inside it), an
inductive type's own type, an index, a structure field, definitions and their values. Metadata is
transparent to definitional equality; two maps that differ only in a number past 2^64 stay two
maps (a codec that clamped the number would merge the nested occurrences they wrap, and change
the recursor). The `.olean` is replayed by `leanchecker`.
-/
open Lean Elab Term

namespace Adv.MD

def kvs (tag : Nat) : KVMap := { entries := [
  (`adv.str, .ofString "x\x00y"),
  (`adv.bool, .ofBool (tag % 2 == 0)),
  (`adv.name, .ofName (Name.str `a "\x00b")),
  (`adv.small, .ofNat 255),
  (`adv.big, .ofNat (2^64 + tag)),
  (`adv.int, .ofInt (-(2^70 : Int) - tag)),
  (`adv.syn, .ofSyntax (Syntax.node .none `adv.node #[Syntax.atom .none "atom", mkIdent `x])) ] }

/-- `kv% n t` elaborates `t` wrapped in `kvs n`. -/
syntax (name := kvStx) "kv% " num term:max : term

@[term_elab kvStx] def elabKv : TermElab := fun stx expectedType? => do
  match stx with
  | `(kv% $n $t) => return .mdata (kvs n.getNat) (← elabTerm t expectedType?)
  | _ => throwUnsupportedSyntax

end Adv.MD

set_option genSizeOf false in
/-- Metadata around constructor fields, around a nested container and inside one. -/
inductive KV where
  | leaf : kv% 0 Nat → KV
  | mk : kv% 1 (List KV) → KV
  | mk2 : List (kv% 2 KV) → KV

set_option genSizeOf false in
/-- Two nested occurrences whose maps differ only in a number past 2^64 (2^64 + 3 and
2^64 + 5): two auxiliary types, as Lean's kernel compares the maps whole. -/
inductive KW where
  | a : List (kv% 3 KW) → KW
  | b : List (kv% 5 KW) → KW

/-- The same map twice: one auxiliary type. -/
inductive KX where
  | a : List (kv% 7 KX) → KX
  | b : List (kv% 7 KX) → KX

inductive KI : kv% 8 Type where
  | mk : KI

inductive KJ : kv% 9 Nat → Type where
  | mk (n : kv% 10 Nat) : KJ n

structure KS where
  x : kv% 11 Nat
  y : kv% 12 (List Nat) := [kv% 13 1]

def d1 : kv% 14 Nat := kv% 15 5
theorem t1 : d1 = 5 := rfl
theorem t2 : (kv% 16 (2 + 3) : Nat) = kv% 17 5 := rfl
theorem t3 (s : KS) : s.x = KS.x s := rfl
theorem t4 : (KS.mk 1 []).y = [] := rfl
theorem t5 : KJ.mk 3 = KJ.mk (kv% 18 3) := rfl

set_option pp.mdata true in
#check @KV.mk
set_option pp.mdata true in
#check @KW.rec
set_option pp.mdata true in
#check @KX.rec
#check @KV.rec
#check @KI.rec
#check @KJ.rec
#print axioms t2

open Lean in
/-- info: [adv.str, adv.bool, adv.name, adv.small, adv.big, adv.int, adv.syn] 18446744073709551619 -/
#guard_msgs in
#eval show MetaM Unit from do
  let some (.inductInfo _) := (← getEnv).find? `KW | throwError "no KW"
  let some (.ctorInfo c) := (← getEnv).find? `KW.a | throwError "no KW.a"
  let .forallE _ (.app _ (.mdata m _)) _ _ := c.type | throwError "unexpected type {c.type}"
  let big : Nat := match m.find `adv.big with | some (.ofNat n) => n | _ => 0
  logInfo m!"{m.entries.map (·.1)} {big}"
