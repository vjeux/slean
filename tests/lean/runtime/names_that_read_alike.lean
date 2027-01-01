import Lean
open Lean Meta Elab
/-! spec 002 FR45: three functions whose names read alike (`odd.And`, two of them with a byte that is no text), declared in IR alone,
and a fourth that adds up what they give: each call is of the function it names, in the interpreter and when all four are compiled
at once. -/
axiom no (p : Prop) : p
@[noinline] def raw (l : List UInt8) : String := String.fromUTF8 (ByteArray.mk l.toArray) (no _)
def names : List Name := [[65, 110, 100], [0xff, 110, 100], [0xfe, 110, 100]].map fun l => .str (.str .anonymous "odd") (raw l)
open IR in
def body (k : Nat) : FnBody :=
  .vdecl ⟨2⟩ .object (.lit (.num k)) <| .vdecl ⟨3⟩ .object (.fap ``Nat.add #[.var ⟨1⟩, .var ⟨2⟩]) <| .dec ⟨1⟩ 1 true false <| .ret (.var ⟨3⟩)
open IR in
def fn (n : Name) (b : FnBody) : Decl := .fdecl n #[{ x := ⟨1⟩, borrow := false, ty := .object }] .object b (by first | exact {} | exact { maxJp := 0, maxVar := 20 })
open IR in
def sum : FnBody := Id.run do
  let mut b : FnBody := .ret (.var ⟨9⟩)
  b := .vdecl ⟨9⟩ .object (.fap ``Nat.add #[.var ⟨8⟩, .var ⟨7⟩]) (.dec ⟨8⟩ 1 true false (.dec ⟨7⟩ 1 true false b))
  b := .vdecl ⟨8⟩ .object (.fap ``Nat.add #[.var ⟨5⟩, .var ⟨6⟩]) (.dec ⟨5⟩ 1 true false (.dec ⟨6⟩ 1 true false b))
  for (n, i) in names.zip [5, 6, 7] do b := .vdecl ⟨i⟩ .object (.fap n #[.var ⟨1⟩]) (if i == 5 then b else .inc ⟨1⟩ 1 true false b)
  return b
def loop (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => loop f n (f acc % 1000003)
-- (nothing of them stays for the module's file, which has no such string: spec 010 FR84)
run_meta withoutModifyingEnv do
  let mut k := 1
  let mut ds := #[]
  for n in names do
    ds := ds.push (fn n (body k)); k := k * 10
  ds := ds.push (fn `all sum)
  for d in ds do modifyEnv fun env => IR.declMapExt.addEntry env d
  let f ← (evalConst (Nat → Nat) `all : CoreM _)
  IO.println s!"{f 0} {f 1} {loop f 200000 7}"
