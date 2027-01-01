import Lean
/-! spec 002 FR45, spec 014 FR78: names that `unsafe` code makes with the digits of another one's number, or with another hash than their parts have. To Lean each is a name of its own: in its tables, in the
environment, and to the interpreter, which runs the code that is under just that name. -/
open Lean Meta Elab

unsafe def asNat (n : Int) : Nat := unsafeCast n
/-- `n` as an object: what a sum with a number below zero is, however small. -/
@[noinline] unsafe def asObject (n : Nat) : Nat := asNat (-(2 ^ 40)) + (2 ^ 40 + n)
inductive Made | anonymous | str (p : Name) (s : String) (h : UInt64) | num (p : Name) (n : Nat) (h : UInt64)
/-- `n` as an object that holds the hash `h`. -/
@[noinline] unsafe def holding (n : Name) (h : UInt64) : Name := match n with
  | .anonymous => n
  | .str p s => unsafeCast (Made.str p s h)
  | .num p k => unsafeCast (Made.num p k h)
unsafe def names : List Name :=
  let five := Name.num `odd 5
  [five, .num `odd (asObject 5), .num `odd (asNat (-(2 ^ 31) - 5)), .num `odd (asNat (2 ^ 31 + 5)), .num `odd (2 ^ 31 + 5), holding five 42, holding five 43,
   .str (.num `odd (asObject 5)) "x", .str five "x", holding (.str five "x") 42, holding (.str (holding five 42) "x") (Name.str five "x").hash]

#eval show IO Unit from do
  for n in names do IO.println s!"{n} {n.hash}"
  IO.println s!"{names.map fun a => String.ofList (names.map fun b => if a == b then '=' else if a.quickLt b then '<' else '>')}"
  IO.println s!"{names.map fun a => String.ofList (names.map fun b => if a == b then '=' else if a.lt b then '<' else '>')}"
  IO.println s!"{(names.foldl (fun s n => s.insert n) ({} : NameSet)).size} {(names.foldl (fun m n => m.insert n 1) ({} : Std.HashMap Name Nat)).size}"

/-! A function under each of them, declared in IR alone: each name's own code runs, and each call is of the function that it names. -/
open IR in
def body (k : Nat) : FnBody :=
  .vdecl ⟨2⟩ .object (.lit (.num k)) <| .vdecl ⟨3⟩ .object (.fap ``Nat.add #[.var ⟨1⟩, .var ⟨2⟩]) <| .dec ⟨1⟩ 1 true false <| .ret (.var ⟨3⟩)
open IR in
def fn (n : Name) (b : FnBody) : Decl := .fdecl n #[{ x := ⟨1⟩, borrow := false, ty := .object }] .object b (by first | exact {} | exact { maxJp := 0, maxVar := 40 })
open IR in
/-- The sum of what the first five give. -/
unsafe def sum : FnBody := Id.run do
  let mut b : FnBody := .ret (.var ⟨20⟩)
  let five := names.take 5
  for i in [0 : 4] do
    let i := 3 - i
    b := .vdecl ⟨17 + i⟩ .object (.fap ``Nat.add #[.var ⟨if i == 0 then 2 else 16 + i⟩, .var ⟨3 + i⟩]) b
  for (n, i) in five.zipIdx.reverse do b := .vdecl ⟨2 + i⟩ .object (.fap n #[.var ⟨1⟩]) (if i == 4 then b else .inc ⟨1⟩ 1 true false b)
  return b
def loop (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => loop f n (f acc % 1000003)
#eval show Command.CommandElabM Unit from Command.liftTermElabM <| withoutModifyingEnv do
  for (n, i) in names.zipIdx do modifyEnv fun env => IR.declMapExt.addEntry env (fn n (body (i + 1)))
  modifyEnv fun env => IR.declMapExt.addEntry env (fn `all sum)
  for n in names do
    match (← getEnv).evalConst (Nat → Nat) {} n with
    | .ok f => IO.println s!"{n}: {f 0}"
    | .error e => IO.println s!"{n}: {e}"
  let f ← (evalConst (Nat → Nat) `all : CoreM _)
  IO.println s!"{f 0} {f 1} {loop f 200000 7}"

/-! An environment extension under nearly the name of one of Lean's own is none of Lean's: what it says of a theorem's axioms is no report. -/
unsafe def almost : List Name :=
  let of (n : Nat) : Name := .str (.str (.num (.str (.str (.str (.str .anonymous "_private") "Lean") "Util") "CollectAxioms") n) "Lean") "exportedAxiomsExt"
  [of 0, of (asObject 0), holding (of 0) 42]
#eval show IO Unit from do
  for n in almost do IO.println s!"{n} {(← persistentEnvExtensionsRef.get).any fun e => e.name == n}"

/-! An import finds a module's file by the name's text. Whoever asks for the module afterwards goes by the name that the import was told. -/
unsafe def modules : List (String × Array Name) :=
  [("plain", #[`Init.Prelude]), ("another hash", #[holding `Init.Prelude 42]), ("twice", #[`Init.Prelude, `Init.Prelude]), ("both", #[`Init.Prelude, holding `Init.Prelude 42]),
   ("a number", #[.num `Init 5]), ("a number as an object", #[.num `Init (asObject 5)])]
#eval show IO Unit from do
  for (what, all) in modules do
    try
      let env ← importModules (all.map ({ module := · })) {} (loadExts := false)
      let asked := [`Init.Prelude, all.back!].map fun n => (env.getModuleIdx? n).isSome
      IO.println s!"{what}: {env.contains ``Nat} {env.header.moduleNames.size} {asked} {env.header.moduleNames.map (·.hash)}"
    catch e => IO.println s!"{what}: {(toString e).takeWhile (· != '\n')}"
