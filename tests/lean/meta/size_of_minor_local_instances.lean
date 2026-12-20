import Lean
open Lean Elab Command

/-!
spec 001 FR3 (byte-identical output): `mkSizeOfFn`'s minor premises are built one inside the
other (`mkSizeOfMinors.loop` recurses inside the previous minor's telescopes), so a constructor
field whose type is a class stays a local instance for every later minor, and their type class
queries are keyed by it. A port that closed each minor's telescopes first answered later minors'
`SizeOf` queries from the cache entries of the earlier minors and drew fewer fresh names: the
fresh-name counter after the declaration, and so the free variables of later compiled code in
the .olean, differed from the reference (ArkLib's `Choreo.Public`, 6 names lower). The counter is
printed after each declaration, and the trace shows which queries were served from the cache.
-/

inductive Md where | p | q

class Cls (X : Type) where
  Q : Type
  f : X → Q

set_option trace.Meta.synthInstance true in
inductive W : Md → Type 1 where
  | a {m : Md} (n : Nat) : W m
  | b (X : Type) (I : Cls X) (k : X → W .p) : W .q
  | c {m : Md} (x : Nat) (k : Nat → W m) : W m

run_cmd do IO.println s!"after W > 0: {(← get).ngen.idx > 0}"

inductive V : Type 1 where
  | a (n : Nat) (b : Bool)
  | b [Inhabited Nat] (n : Nat)
  | c (n : Nat) (b : Bool) (v : V)
  | d (n : Nat) [BEq Nat] (b : Bool)
  | e (b : Bool) (n : Nat)

run_cmd do IO.println s!"after V > 0: {(← get).ngen.idx > 0}"

def after (v : V) : Nat :=
  match v with
  | .a n _ | .b n | .c n _ _ | .d n _ | .e _ n => n + 1
