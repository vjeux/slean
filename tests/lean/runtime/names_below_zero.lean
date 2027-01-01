import Lean
/-! spec 002 FR45, spec 010 FR87: names with a number below zero, which `unsafe` code makes. Each is another name than the one with
the same digits, in Lean's tables and in slean's own; the text is Lean's, which leaves the sign out, and what Lean's C++ code prints
has it. -/
open Lean Meta Elab
@[noinline] unsafe def asNat (n : Int) : Nat := unsafeCast n
def digits : List Int := [5, -5, -1, -(2 ^ 63), -(2 ^ 64), -(2 ^ 64) - 5, 2 ^ 64 + 5, -(2 ^ 200) - 7]
unsafe def names : List Name := digits.map fun n => .num (.str .anonymous "odd") (asNat n)

#eval show IO Unit from do
  for n in names do
    IO.println s!"{n} {n.toString (escape := false)} {n.mangle} {hash n} {n.str "x"} {repr n}"
  IO.println s!"{names.map fun a => String.ofList (names.map fun b => if a == b then '=' else if a.quickLt b then '<' else '>')}"
  IO.println s!"{names.map fun a => String.ofList (names.map fun b => if a == b then '=' else if a.lt b then '<' else '>')}"
  IO.println s!"{(names.foldl (fun s n => s.insert n) ({} : NameSet)).size} {(names.foldl (fun m n => m.insert n 1) ({} : Std.HashMap Name Nat)).size}"
#eval show CoreM Unit from do
  for n in names do
    match (← getEnv).evalConst Nat {} n with
    | .ok k => logInfo m!"{n} {k}"
    | .error e => logInfo m!"{n} {mkConst n} {e}"

/-! Three functions whose names have the same digits or read alike, declared in IR alone, and a fourth that adds up what they give: each
call is of the function it names, in the interpreter and when all four are compiled at once. -/
unsafe def three : List Name := [5, -(2 ^ 64) - 5, -(2 ^ 65) - 5].map fun n => .num (.str .anonymous "odd") (asNat n)
open IR in
def body (k : Nat) : FnBody :=
  .vdecl ⟨2⟩ .object (.lit (.num k)) <| .vdecl ⟨3⟩ .object (.fap ``Nat.add #[.var ⟨1⟩, .var ⟨2⟩]) <| .dec ⟨1⟩ 1 true false <| .ret (.var ⟨3⟩)
open IR in
def fn (n : Name) (b : FnBody) : Decl := .fdecl n #[{ x := ⟨1⟩, borrow := false, ty := .object }] .object b (by first | exact {} | exact { maxJp := 0, maxVar := 20 })
open IR in
unsafe def sum : FnBody := Id.run do
  let mut b : FnBody := .ret (.var ⟨9⟩)
  b := .vdecl ⟨9⟩ .object (.fap ``Nat.add #[.var ⟨8⟩, .var ⟨7⟩]) (.dec ⟨8⟩ 1 true false (.dec ⟨7⟩ 1 true false b))
  b := .vdecl ⟨8⟩ .object (.fap ``Nat.add #[.var ⟨5⟩, .var ⟨6⟩]) (.dec ⟨5⟩ 1 true false (.dec ⟨6⟩ 1 true false b))
  for (n, i) in three.zip [5, 6, 7] do b := .vdecl ⟨i⟩ .object (.fap n #[.var ⟨1⟩]) (if i == 5 then b else .inc ⟨1⟩ 1 true false b)
  return b
def loop (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => loop f n (f acc % 1000003)
-- (nothing of them stays for the module's file)
#eval show Command.CommandElabM Unit from Command.liftTermElabM <| withoutModifyingEnv do
  let mut k := 1
  let mut ds := #[]
  for n in three do
    ds := ds.push (fn n (body k)); k := k * 10
  ds := ds.push (fn `all sum)
  for d in ds do modifyEnv fun env => IR.declMapExt.addEntry env d
  let f ← (evalConst (Nat → Nat) `all : CoreM _)
  IO.println s!"{f 0} {f 1} {loop f 200000 7}"
