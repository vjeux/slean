import Lean
import Std

/-!
Calls the core library's functions on edge values, for `cargo xtask oracle calls` (spec 040 FR105): what each
call answers, on both sides, must be the same. A file that imports this one and the functions' modules runs
`Calls.run`, which does what the environment variable `CALLS` says (its words apart by tabs):

- `list INIT,STD`: the definitions below those modules whose results are plain data, a name a line.
- `run NAMES TYPE CALLS SEED FIRST FROM SKIP`: the calls of each function in the file `NAMES`, its type
  parameters all `TYPE`, from the function `FIRST` and its call `FROM` on, but for the ones in the file `SKIP` (a
  function's index and a call a line).

It writes `= <index> <name>` for each function, `! <index> <why>` for one it cannot call, and for each call
`> <call> <arguments>` before it and `< <call> <answer>` after it, so that the caller knows which call ended
the process or never came back.

A call is made as compiled code makes it: the function a closure, its arguments objects, held by nobody else in
even calls (so that it may change them in place) and by the caller too in odd ones. The arguments are the values
where a machine number, an index or a decoder ends (`table`), and values built of them, so that some cancel each
other. Every condition on them is one that Lean decides, and holds. A type parameter is `TYPE`, or another type where
that one lacks an instance (`others`). A type class in place of a result is called by its methods, a function by what it
gives for some values, an iterator by its elements. What of an answer cannot be shown is named at its end,
`⟪not shown: <what>; <what>⟫`: another value there would look the same.
-/

open Lean Meta Elab

namespace Calls

/-- Any object, a small number included. -/
abbrev Any := Nat

@[noinline] def hide {α : Sort u} (a : α) : α := a

axiom proof (p : Prop) : p

set_option linter.unusedVariables false

/-- What the terms `parse` and `expr` stand for need: the environment, and the terms of `exprs` elaborated. -/
structure Given where
  env? : Option Environment := none
  exprs : Std.HashMap String Expr := {}
  deriving Inhabited

initialize given : IO.Ref Given ← IO.mkRef {}

unsafe def parseNow (cat : Name) (s : String) : Syntax :=
  match unsafeIO given.get with
  | .ok { env? := some env, .. } => (Parser.runParserCategory env cat s).toOption.getD .missing
  | _ => .missing

unsafe def envNow (_ : Unit) : Environment := match unsafeIO given.get with
  | .ok { env? := some env, .. } => env
  | _ => unsafeCast ()

/-- The library's environment. -/
@[implemented_by envNow, noinline] opaque env (_ : Unit) : Environment

/-- The syntax `s` is. -/
@[implemented_by parseNow, noinline] opaque parse (cat : Name) (s : String) : Syntax

unsafe def exprNow (s : String) : Expr := match unsafeIO given.get with
  | .ok g => g.exprs.getD s default
  | _ => default

/-- The term `s` of `exprs`, elaborated among `variables`. -/
@[implemented_by exprNow, noinline] opaque expr (s : String) : Expr

/-- The fields that types of later fields speak of, each at its place. -/
initialize fieldValues : IO.Ref (Array Any) ← IO.mkRef #[]

unsafe def fieldNow (α : Type) [Nonempty α] (place : Nat) : α := match unsafeIO fieldValues.get with
  | .ok vs => unsafeCast vs[place]!
  | _ => unsafeCast ()

/-- The field at `place`, in the types of those after it: the value it has in the one being shown. -/
@[implemented_by fieldNow, noinline] opaque field (α : Type) [Nonempty α] (place : Nat) : α

/-- What of the answer being shown is not shown. -/
initialize unseen : IO.Ref (Array String) ← IO.mkRef #[]

def notShown (what : String) : BaseIO Unit :=
  unseen.modify fun a => if a.contains what then a else a.push what

/-- The variables and hypotheses the actions run among. -/
def variables : LocalContext := Id.run do
  let nat := mkConst ``Nat
  let mut l : LocalContext := {}
  for (n, t) in [(`x, nat), (`y, nat), (`h, mkApp3 (mkConst ``Eq [1]) nat (.fvar ⟨`x⟩) (.fvar ⟨`y⟩)), (`p, .sort 0), (`hp, .fvar ⟨`p⟩),
      (`f, .forallE `a nat nat .default), (`xs, .app (mkConst ``List [0]) nat)] do
    l := l.mkLocalDecl ⟨n⟩ n t
  return l.mkLetDecl ⟨`z⟩ `z nat (mkNatAdd (.fvar ⟨`x⟩) (mkNatLit 1))

/-- The goals the actions run with, beside `m`, a natural number not known yet. -/
def goals : List (Name × String) := [(`g, "y = x"), (`g2, "∀ n : Nat, n = x → x = n ∧ p"), (`g3, "x + 1 = y + 1 ∨ False"),
  (`g4, "f x = f y"), (`g5, "x ≤ x + y"), (`g6, "xs ++ [] = xs")]

/-- Terms among `variables`. -/
def exprs : List String := goals.map (·.2) ++ ["x + 1", "fun a : Nat => a + x", "∀ a : Nat, a = x → x = a", "x ≤ y ∧ p", "List.map f xs", "(1, x)",
  "(1, x).1", "@Nat.rec (fun _ => Nat) 0 (fun _ n => n + 1) (x + 1)", "@Nat.rec (fun _ => Nat) 0 (fun _ n => n + 1) 3", "if x = y then 1 else z",
  "h.symm", "@rfl Nat x", "f (f x)", "fun (α : Type) (a : α) => a", "Nat", "Prop", "Type 1", "List Nat", "Fin 3", "(2 : Fin 3)", "#[1, 2]",
  "\"a\" ++ \"b\"", "'a'", "x ^ 3 * 2 - y / 2 % 5", "¬ p ∨ False", "∃ a, a = x", "let w := x; w + 1", "match x with | 0 => 1 | n + 1 => n",
  "@Eq.rec Nat x (fun _ _ => Nat) 3 y h", "decide (x = 1)", "x == 1", "And.intro h hp", "fun n : Nat => Nat.succ_pos n", "(x : Int) - 3", "2 ^ 100 % 7",
  "BitVec.ofNat 8 x", "Nat.lt_irrefl 5", "z", "Sort 0 → Type", "fun q : Prop => q", "ST.Ref IO.RealWorld Nat"]

/-- What simprocs act on: operations on literals of each type of numbers, and on other literals. -/
def operations : List String := Id.run do
  let numbers := [("Nat", "7", "300"), ("Int", "7", "-3"), ("Fin 5", "3", "4"), ("Rat", "7", "-3")]
    ++ ["UInt8", "UInt16", "UInt32", "UInt64", "USize"].map ((·, "200", "100")) ++ ["Int8", "Int16", "Int32", "Int64", "ISize"].map ((·, "100", "-28"))
  let mut out := []
  for (t, a, b) in numbers ++ [("BitVec 8", "200#8", "100#8")] do
    for op in ["+", "-", "*", "/", "%", "<", "≤", "=", "≠", "==", "!=", ">", "≥", "&&&", "|||", "^^^", "<<<", ">>>", "∣"] do
      out := out ++ [s!"({a} : {t}) {op} ({b} : {t})"]
    out := out ++ [s!"({a} : {t}) / 0", s!"({a} : {t}) % 0", s!"({b} : {t}) = {b}", s!"-({b} : {t})", s!"~~~({a} : {t})", s!"({b} : {t}) ^ 3", s!"({b} : {t}).toNat",
      s!"({b} : {t}).toInt", s!"(({b} : {t}) : Int)", s!"decide (({a} : {t}) < {b})", s!"max ({a} : {t}) {b}", s!"min ({a} : {t}) {b}", s!"({a} : {t}) <<< 3", s!"({a} : {t}) >>> 2",
      s!"Nat.gcd ({a} : {t}) {b}", s!"({a} : {t}) + x", s!"x + ({a} : {t})", s!"({a} : {t}).toFin", s!"({a} : {t}).toBitVec", s!"({a} : {t}).toUInt8", s!"({a} : {t}).natAbs",
      s!"({b} : {t}).neg", s!"({b} : {t}).succ", s!"({b} : {t}).pred", s!"({b} : {t}).toNat?", s!"({b} : {t}).ofNat 5", s!"({a} : {t}).tdiv {b}", s!"({a} : {t}).fmod {b}", s!"({a} : {t}).bmod 7"]
  return out ++ ["x + 2 + 3", "x + 5 = 7", "x + 7 = 5", "x + 2 ≤ 3 + x", "x + 5 - 2", "x + 2 - 5", "2 + x = y + 5", "Nat.succ x", "Nat.succ x = Nat.succ y", "Nat.succ (x + 2)", "x < x + 1",
    "(200#8).setWidth 4", "(200#8).zeroExtend 16", "(200#8).signExtend 16", "(200#8).extractLsb 5 2", "(200#8).extractLsb' 2 3", "(200#8) ++ (5#3)", "(200#8).getLsbD 3", "(200#8).getMsbD 3",
    "(200#8)[3]", "(200#8).rotateLeft 3", "(200#8).rotateRight 11", "(200#8).slt 5#8", "(200#8).sle 5#8", "(200#8).ult 5#8", "(200#8).ule 5#8", "(200#8).udiv 7#8", "(200#8).umod 7#8", "(200#8).sdiv 7#8",
    "(200#8).srem 7#8", "(200#8).smod 7#8", "(200#8).smtUDiv 0#8", "(200#8).smtSDiv 0#8", "(200#8).sshiftRight 3", "(200#8).shiftLeft 3", "(200#8).ushiftRight 3", "(200#8).replicate 2", "BitVec.allOnes 8",
    "BitVec.ofInt 8 (-3)", "BitVec.ofFin (3 : Fin 256)", "(200#8).cpop", "(200#8).clz", "(200#8).toInt",
    "\"a\" ++ \"b\"", "\"ab\" = \"ab\"", "\"ab\" < \"b\"", "\"ab\" == \"b\"", "\"ab\" != \"b\"", "\"ab\" ≤ \"b\"", "\"ab\".toList", "String.ofList ['a', 'b']", "\"ab\".push 'c'", "String.singleton 'c'", "\"ab\".length",
    "'a'.toNat", "'a' = 'b'", "'a' < 'b'", "'a' == 'b'", "'a'.val", "'a'.toUpper", "'a'.isDigit", "Char.ofNat 97", "Char.ofNatAux 97 (by decide)", "'a'.toString", "toString 'a'", "'a' ≤ 'b'", "'a' ≠ 'b'",
    "[1, 2, 3][1]", "[1, 2, 3][5]?", "[1, 2, 3][5]!", "#[1, 2, 3][1]", "#[1, 2, 3][5]?", "#[1, 2, 3][5]!", "#[1, 2, 3].size", "#[1, 2].push 3", "[1, 2, 3].length", "List.replicate 3 x", "List.range 3", "#[1, 2, 3].getD 5 0",
    "if 1 = 1 then x else y", "if h : 1 = 2 then x else y", "if x = x then 1 else 2", "true && false", "!true", "true = false", "(true : Prop)", "decide True", "(True ∧ p)", "(p ↔ p)", "(p → p)", "x = x", "HEq x x", "¬ True", "True → p",
    "∃ a, a = 3 ∧ p", "∃ a, a + 1 = 5", "∃ a b, a = b ∧ b = 3", "∀ a, a = 3 → p", "fun a => a + (2 + 3)", "Option.some 3 = none", "(1, 2) = (1, 3)", "(1, 2).2", "Sum.inl 3 = (Sum.inr 4 : Nat ⊕ Nat)",
    "Nat.gcd 12 18", "Nat.lcm 4 6", "Nat.log2 300", "Nat.sqrt 300", "2 ^ 10", "2 ^ 100000", "Int.emod (-7) 2", "Int.ediv (-7) 2", "Int.toNat (-7)", "Int.natAbs (-7)", "Int.sign (-7)", "Int.negSucc 3", "Int.ofNat 3", "Int.pow (-2) 5",
    "Fin.val (3 : Fin 5)", "Fin.last 4", "Fin.castSucc (3 : Fin 5)", "Fin.succ (3 : Fin 5)", "Fin.rev (3 : Fin 5)", "Fin.castLE (by decide) (3 : Fin 5) = (3 : Fin 7)", "Fin.natAdd 2 (3 : Fin 5)", "Fin.addNat (3 : Fin 5) 2",
    "Fin.subNat 2 (3 : Fin 5) (by decide)", "Fin.pred (3 : Fin 5) (by decide)", "Fin.xor (3 : Fin 5) 4", "Fin.ofNat 5 12", "Fin.mk 3 (by decide : 3 < 5)", "(3 : Fin 5) = 4", "x ∣ 0", "3 ∣ 9", "3 ∣ 10", "(3 : Int) ∣ -9"]

/-- Text by syntax category. -/
def syntaxes : List (Name × String) := ["x + 1", "fun a => a", "h.symm", "by simp", "⟨x, h⟩", "(x : Nat)", "[x, 2]", "f x", "if x = 1 then 2 else 3",
    "match x with | 0 => 1 | n + 1 => n", "s!\"{x}\"", "_", "?_", "let y := 3; y + x", "@Nat.add 1", "x.succ", "∀ a : Nat, a = a", "{ fst := 1, snd := x }",
    "Nat → Prop", "by exact h", "f (a := x)", "xs.map fun a => a + 1", "(· + 1)", "x = y", "do let a ← some x; return a", "Type u", "1.5", "nomatch h",
    "show x = y from h", "x |>.succ", "#[1, x]", "¬p", "f ?m", "sorry"].map (`term, ·)
  ++ ["simp", "simp only [h, Nat.add_comm] at *", "omega", "intro a", "cases h", "exact h", "constructor", "rw [h]", "first | assumption | rfl", "skip",
    "induction x with | zero => rfl | succ n ih => exact ih", "refine ⟨?_, ?_⟩", "all_goals (try simp)", "have : x = x := rfl", "unfold f", "grind",
    "exact?", "conv => lhs; rfl", "split", "subst h", "decide", "apply Or.inl", "rename_i a", "next => done", "contradiction"].map (`tactic, ·)
  ++ ["def a := 1", "#check 1", "theorem t : 1 = 1 := rfl", "open Nat", "section", "end", "variable (n : Nat)", "set_option pp.all true",
    "inductive T | a | b", "structure S where (x : Nat := 1)", "instance : Inhabited Nat := ⟨1⟩", "#eval 1 + 1", "namespace N", "example : 1 = 2 := by simp",
    "attribute [simp] Nat.add_comm", "notation \"zz\" => 1", "#print Nat", "mutual end", "opaque o : Nat"].map (`command, ·)
  ++ [(`level, "u + 1"), (`level, "max 1 u"), (`prio, "high"), (`doElem, "return 1"), (`attr, "simp"), (`stx, "term")]

/-- Values by type, as terms: the ones where a machine number, an index or a decoder ends. -/
def table : List (String × List String) := [
  ("Nat", ["0", "1", "2", "3", "7", "8", "31", "32", "33", "63", "64", "65", "255", "256", "65535", "65536",
    "2147483647", "2147483648", "4294967295", "4294967296", "4294967297", "9223372036854775807",
    "9223372036854775808", "18446744073709551615", "18446744073709551616", "18446744073709551617",
    "340282366920938463463374607431768211457"]),
  ("Int", ["0", "1", "-1", "2", "-2", "7", "-7", "64", "-64", "2147483647", "2147483648", "-2147483648", "-2147483649",
    "4294967296", "4611686018427387904", "9223372036854775807", "9223372036854775808", "-9223372036854775808",
    "-9223372036854775809", "18446744073709551616", "-18446744073709551617", "-4294967296", "-4611686018427387905", "20000", "-20000", "60", "86400000000000", "170141183460469231731687303715884105728", "-170141183460469231731687303715884105729", "340282366920938463463374607431768211456", "-340282366920938463463374607431768211457", "680564733841876926926749214863536422912"]),
  ("Char", ["'a'", "'Z'", "'0'", "' '", "'\\n'", "'\\x00'", "'é'", "'∀'", "'😀'", "Char.ofNat 1114111", "Char.ofNat 57344"]),
  ("String", ["\"\"", "\"a\"", "\"abc\"", "\"  a b\\n\"", "\"0\"", "\"123\"", "\"-5\"", "\"1_000\"", "\"99999999999999999999999\"",
    "\"1e10\"", "\"0x1F\"", "\"héé∀😀b\"", "\"a,b,,c\"", "\"\\x00\"", "\"/a/b.c\"", "\"nan\"", "\"aXbXaXb\""]),
  ("UInt8", ["0", "1", "7", "8", "9", "127", "128", "255"]),
  ("UInt16", ["0", "1", "15", "16", "17", "32767", "32768", "65535"]),
  ("UInt32", ["0", "1", "31", "32", "33", "55296", "1114112", "2147483647", "2147483648", "4294967295"]),
  ("UInt64", ["0", "1", "63", "64", "65", "2147483648", "4294967296", "9223372036854775807", "9223372036854775808",
    "18446744073709551615"]),
  ("USize", ["0", "1", "2", "63", "64", "65", "4294967296", "9223372036854775808", "18446744073709551615"]),
  ("Int8", ["0", "1", "-1", "7", "8", "127", "-128"]),
  ("Int16", ["0", "1", "-1", "15", "16", "32767", "-32768"]),
  ("Int32", ["0", "1", "-1", "31", "32", "2147483647", "-2147483648"]),
  ("Int64", ["0", "1", "-1", "63", "64", "9223372036854775807", "-9223372036854775808"]),
  ("ISize", ["0", "1", "-1", "63", "64", "9223372036854775807", "-9223372036854775808"]),
  ("Float", ["0.0", "-0.0", "1.0", "-1.5", "0.1", "1e22", "1e100", "1e308", "5e-324", "4503599627370497.5",
    "9007199254740993.0", "9223372036854775808.0", "18446744073709551616.0", "0.0/0.0", "1.0/0.0", "-1.0/0.0", "2.5", "-2.5",
    "123456789.125"]),
  ("Float32", ["0.0", "-0.0", "1.0", "-1.5", "0.1", "1e10", "3e38", "1e-45", "16777217.0", "4294967296.0", "0.0/0.0", "1.0/0.0",
    "-1.0/0.0", "2.5"]),
  ("ByteArray", ["⟨#[]⟩", "⟨#[1, 2, 3]⟩", "⟨#[255, 254, 0, 128, 1, 2, 3, 4, 5]⟩", "⟨#[97, 195, 169, 98]⟩", "⟨#[240, 159, 152, 128]⟩",
    "⟨#[97, 240, 159]⟩"]),
  ("FloatArray", ["⟨#[]⟩", "⟨#[1.5, -2.0, 0.1]⟩"]),
  ("String.Pos.Raw", ["⟨0⟩", "⟨1⟩", "⟨2⟩", "⟨3⟩", "⟨5⟩", "⟨100⟩", "⟨2147483648⟩", "⟨4294967296⟩", "⟨9223372036854775807⟩",
    "⟨9223372036854775808⟩", "⟨18446744073709551615⟩", "⟨18446744073709551616⟩", "⟨18446744073709551617⟩"]),
  ("Lean.Parser.ParserFn", ["Lean.Parser.identFn", "Lean.Parser.numLitFn", "Lean.Parser.whitespace", "Lean.Parser.errorFn \"no\"",
    "(Lean.Parser.termParser).fn"]),
  ("Lean.Parser.Parser", ["Lean.Parser.ident", "Lean.Parser.numLit", "Lean.Parser.termParser", "Lean.Parser.symbol \"+\"", "Lean.Parser.many Lean.Parser.ident",
    "Lean.Parser.optional Lean.Parser.strLit", "Lean.Parser.Tactic.tacticSeq"]),
  ("Lean.MVarId", ["⟨`g⟩", "⟨`g2⟩", "⟨`g3⟩", "⟨`g4⟩", "⟨`g5⟩", "⟨`g6⟩", "⟨`m⟩", "⟨`none⟩"]),
  ("Lean.FVarId", ["⟨`h⟩", "⟨`x⟩", "⟨`xs⟩", "⟨`hp⟩", "⟨`z⟩", "⟨`none⟩"]),
  ("Lean.LocalContext", ["Calls.variables", "{}"]),
  ("Lean.Name", ["`Nat.add", "`Nat", "`List.map", "`Nat.rec", "`Eq", "`Nat.add_comm", "`Prod", "`instAddNat", "`propext", "`Nat.succ", "`x", "`simp",
    "`Lean.Parser.Term.app", "`Acc", "`List.length_append", "`Nat.lt_irrefl", "`Monad", "Name.anonymous", "`a", "`a.b", "Name.num `a 5", "Name.num `a 18446744073709551616",
    "Name.str Name.anonymous \"\"", "Name.num Name.anonymous 4294967296", "Name.num (`a._hyg) 3", "mkPrivateNameCore `M `f", "`a.«b c»"]),
  ("Lean.Level", ["Level.zero", "Level.succ .zero", "Level.param `u", "Level.max (.param `u) (.param `v)",
    "Level.imax (.param `u) (.succ (.param `v))", "Level.mvar ⟨`m⟩", "Level.succ (.succ (.max (.succ .zero) (.param `u)))"]),
  ("Lean.Expr", ["Expr.bvar 0", "Expr.bvar 1", "Expr.bvar 70000", "Expr.fvar ⟨`x⟩", "Expr.mvar ⟨`m⟩", "Expr.sort (.param `u)",
    "Expr.const `Nat.succ []", "Expr.app (.const `f [.param `u]) (.bvar 0)",
    "Expr.app (.app (.const `Nat.add []) (.lit (.natVal 2))) (.lit (.natVal 3))",
    "Expr.lam `x (.const `Nat []) (.app (.bvar 0) (.bvar 1)) .default", "Expr.forallE `x (.const `Nat []) (.bvar 0) .implicit",
    "Expr.letE `x (.const `Nat []) (.lit (.natVal 3)) (.bvar 0) false", "Expr.lit (.natVal 18446744073709551616)",
    "Expr.lit (.strVal \"a\")", "Expr.mdata {} (.bvar 2)", "Expr.proj `Prod 1 (.bvar 0)", "Expr.app (.fvar ⟨`f⟩) (.mvar ⟨`m⟩)",
    "Expr.fvar ⟨`h⟩", "Expr.fvar ⟨`xs⟩", "Expr.mvar ⟨`g⟩"] ++ exprs.map fun e => s!"Calls.expr {e.quote}"),
  ("Lean.Syntax", ["Syntax.missing", "Syntax.atom .none \"a\"", "(mkIdent `a.b : Syntax)", "Syntax.node .none `k #[.missing, .atom .none \"x\"]",
    "(Syntax.mkNumLit \"0x1F\" : Syntax)", "(Syntax.mkNumLit \"99999999999999999999\" : Syntax)", "(Syntax.mkStrLit \"a\\nb\" : Syntax)",
    "(Syntax.mkScientificLit \"1.5e400\" : Syntax)", "(Syntax.mkCharLit 'x' : Syntax)", "(Syntax.mkNameLit \"`a.b\" : Syntax)"]
    ++ syntaxes.map fun (cat, s) => s!"Calls.parse `{cat} {s.quote}"),
  ("Lean.Json", ["Json.null", "Json.num 5", "Json.num ⟨15, 1⟩", "Json.num ⟨-3, 70⟩", "Json.str \"a\\n\"", "Json.arr #[.null, .bool true]",
    "Json.mkObj [(\"a\", .null), (\"b\", 1)]"]),
  ("Std.Format", ["Format.nest 18446744073709551616 (.nest (-18446744073709551614) (.text \"x\" ++ .line ++ .text \"y\"))",
    "Format.nest (-9223372036854775809) (.nest 9223372036854775812 (.group (.text \"x\" ++ .line ++ .text \"y\")))",
    "Format.nest (-18446744073709551612) (.text \"x\" ++ .line ++ .text \"y\")", "Format.align true", "Format.tag 18446744073709551616 (.text \"x\")",
    "Format.nil", "Format.text \"a\\nb\"", "Format.nest 2 (.text \"x\" ++ .line ++ .text \"y\")",
    "Format.group (.text \"x\" ++ .line ++ .text \"y\")"]),
  ("Std.Time.PlainDate", ["Std.Time.PlainDate.ofYearMonthDayClip 2024 2 29", "Std.Time.PlainDate.ofYearMonthDayClip 1969 12 31",
    "Std.Time.PlainDate.ofYearMonthDayClip (-5) 1 1", "Std.Time.PlainDate.ofYearMonthDayClip 18446744073709553640 2 30",
    "Std.Time.PlainDate.ofYearMonthDayClip 9223372036854775807 12 31", "Std.Time.PlainDate.ofYearMonthDayClip (-9223372036854775809) 6 15",
    "Std.Time.PlainDate.ofYearMonthDayClip 25252734927768524 7 27", "Std.Time.PlainDate.ofYearMonthDayClip 0 1 1",
    "Std.Time.PlainDate.ofYearMonthDayClip 1361129467683753853853498429727072845824 2 30", "Std.Time.PlainDate.ofYearMonthDayClip (-1361129467683753853853498429727072845825) 11 5"]),
  ("Std.Time.PlainTime", ["⟨0, 0, 0, 0⟩", "⟨23, 59, 59, 999999999⟩", "⟨1, 2, 3, 4⟩", "⟨12, 0, 60, 500000000⟩"]),
  ("Std.HashMap Nat Nat", ["{}", "Std.HashMap.ofList [(1, 2), (3, 4), (18446744073709551616, 5)]",
    "Std.HashMap.ofList ((List.range 100).map fun i => (i * 4611686018427387904, i))"]),
  ("Std.HashSet Nat", ["{}", "Std.HashSet.ofList [1, 3, 18446744073709551616]"]),
  ("Nat → Nat", ["(· + 1)", "(· % 3)", "fun n => n * 4294967296", "fun _ => 18446744073709551616", "Nat.pred"]),
  ("Nat → Bool", ["fun n => n % 2 == 0", "(· > 32)", "fun _ => true", "fun _ => false"]),
  ("Nat → Option Nat", ["fun n => if n % 2 == 0 then some (n / 2) else none", "some", "fun _ => none"]),
  ("Nat → List Nat", ["fun n => [n, n + 1]", "fun _ => []"]),
  ("Nat → Nat → Nat", ["(· + ·)", "(· - ·)", "fun a _ => a", "fun _ b => b", "fun a b => a * 2 + b % 7"]),
  ("Nat → Nat → Bool", ["(· < ·)", "(· ≤ ·)", "(· == ·)", "(· > ·)"]),
  -- the last ones are no orders
  ("Nat → Nat → Ordering", ["compare", "compare", "compare", "fun a b => compare b a", "fun a b => compare (a % 3) (b % 5)", "fun _ _ => .lt",
    "fun _ _ => .gt", "fun _ _ => .eq"]),
  ("String → String → Ordering", ["compare", "compare", "compare", "fun a b => compare b a", "fun a b => compare a.length b.length",
    "fun _ _ => .lt", "fun _ _ => .gt", "fun _ _ => .eq"]),
  ("String → String", ["(· ++ \"é\")", "String.toUpper", "id"]),
  ("String → Bool", ["String.isEmpty", "fun s => s.length > 2"]),
  ("Char → Char", ["Char.toUpper", "fun _ => 'é'", "id"]),
  ("Char → Bool", ["Char.isDigit", "Char.isWhitespace", "(· == 'a')", "(· != 'X')", "fun _ => true", "fun _ => false"]),
  ("Std.Time.DateFormatSymbols", ["Std.Time.DateFormatSymbols.enUS"]),
  ("Std.Time.DateTime", ["Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨1709164800⟩) .UTC",
    "Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨-1⟩) .UTC",
    "Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨9223372036854775808⟩) .UTC",
    "Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨-582103845710023200000000⟩) .UTC"]),
  ("Std.Sat.AIG Nat", ["Std.Sat.AIG.empty", "(Std.Sat.AIG.empty.mkAtomCached 3).aig",
    "((Std.Sat.AIG.empty.mkAtomCached 3).aig.mkAtomCached 18446744073709551616).aig"]),
  ("Std.Http.Config", ["{}"]),
  ("Lean.Environment", ["Calls.env ()"]),
  ("Std.TreeMap Nat Nat compare", ["{}", "Std.TreeMap.ofList [(1, 2), (3, 4), (18446744073709551616, 5)] compare"]),
  ("Std.TreeSet Nat compare", ["{}", "Std.TreeSet.ofList [1, 3, 18446744073709551616] compare"]),
  ("Lean.PersistentArray Nat", ["{}", "(List.range 40).toPArray'", "(List.range 1100).toPArray'"]),
  ("Lean.PersistentHashMap Nat Nat", ["{}", "(List.range 100).foldl (fun m i => m.insert (i * 4611686018427387904) i) {}"]),
  ("Lean.NameSet", ["{}", "NameSet.empty.insert `a |>.insert `b.c"]),
  ("Lean.Options", ["{}", "({} : Options).insert `a true"])]

/-- The types a type parameter may be where the run's lacks an instance. -/
def others : List String := ["Char", "String", "Char → Bool", "String.Slice", "Std.Iterators.Types.ListIterator Nat", "Int", "UInt8",
  "BitVec 8", "List Nat", "Array Nat", "List (Nat × Nat)", "List ((_ : Nat) × Nat)", "Nat"]

def functors : List String := ["Option", "Id", "StateM Nat", "Except String", "List", "Array", "MetaM", "Elab.Command.CommandElabM"]

/-- Instances that keep no law: an equality that is none, a hash that does not agree with it, an order that is none. -/
def lawless : List (String × List String) := [
  ("BEq Nat", ["⟨fun a b => a % 3 == b % 3⟩", "⟨fun _ _ => true⟩", "⟨fun _ _ => false⟩", "⟨fun a b => a ≤ b⟩"]),
  ("Hashable Nat", ["⟨fun n => (n % 2).toUInt64⟩", "⟨fun _ => 0⟩", "⟨fun n => n.toUInt64 <<< 57⟩", "⟨fun n => n.toUInt64 * 11400714819323198485⟩"]),
  ("Ord Nat", ["⟨fun a b => compare b a⟩", "⟨fun _ _ => .lt⟩", "⟨fun _ _ => .gt⟩", "⟨fun a b => compare (a % 3) (b % 5)⟩"]),
  ("BEq String", ["⟨fun a b => a.length == b.length⟩", "⟨fun _ _ => true⟩", "⟨fun _ _ => false⟩"]),
  ("Hashable String", ["⟨fun s => s.length.toUInt64⟩", "⟨fun _ => 0⟩"]),
  ("Ord String", ["⟨fun a b => compare b a⟩", "⟨fun _ _ => .lt⟩", "⟨fun a b => compare a.length b.length⟩"])]

/-- Structures whose fields nothing holds to one another: a program can write any value of them, sizes that are not
the sizes, keys in no order, elements in the wrong bucket. -/
def bare : List Name := [``Std.DHashMap.Raw, ``Std.HashMap.Raw, ``Std.HashSet.Raw, ``Std.DHashMap.Internal.AssocList, ``Std.DTreeMap.Raw,
  ``Std.TreeMap.Raw, ``Std.TreeSet.Raw, ``Std.DTreeMap.Internal.Impl, ``PersistentArray, ``PersistentArrayNode, ``PersistentHashMap,
  ``PersistentHashMap.Node, ``PersistentHashMap.Entry, ``PersistentHashSet]

/-- The types whose values an instance shows. What it shows of others can leave out what a program can tell apart (where a
substring lies in its string, how large a hash map's table is, of which pieces a `Format` is), also deep in a list or a
field: those are shown by their constructors. -/
def basic : List Name := [``Nat, ``Int, ``Bool, ``Unit, ``PUnit, ``Char, ``String, ``Float, ``Float32, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
  ``Int8, ``Int16, ``Int32, ``Int64, ``ISize, ``Fin, ``BitVec, ``Name]

/-- What a decoder gets: what the encoder of its result makes, whole and damaged. -/
def damage : List (String × List String) := [
  ("Json → Json", ["id", "id", "id",
    "fun j => match j with | .obj m => .mkObj (m.toList.drop 1) | .arr a => .arr a.pop | .str s => .str (s ++ \"x\") | j => .arr #[j]",
    "fun j => match j with | .obj m => .mkObj m.toList.dropLast | .str _ => .null | .num n => .str (toString n) | j => j",
    "fun j => match j with | .obj m => .mkObj ((\"unknown\", .null) :: m.toList) | .arr a => .arr (a.push .null) | j => .mkObj [(\"x\", j)]",
    "fun j => match j with | .obj m => .mkObj (m.toList.map fun (k, _) => (k, .null)) | .arr a => .arr (a.map fun _ => .null) | _ => .null",
    "fun j => match j with | .obj m => .mkObj (m.toList.map fun (k, v) => (k, .arr #[v])) | .arr a => .arr (a.map fun v => .arr #[v]) | j => j",
    "fun j => match j with | .obj m => .mkObj (m.toList.map fun (k, _) => (k, .num ⟨-15, 1⟩)) | .num n => .num ⟨n.mantissa, n.exponent + 1⟩ | j => j"]),
  ("String → String", ["id", "id", "(· ++ \"x\")", "(\" \" ++ ·)", "(\"-\" ++ ·)", "(\"0\" ++ ·)", "fun s => String.ofList (s.toList.drop 1)",
    "fun s => s ++ s", "fun s => String.ofList s.toList.dropLast"])]

/-- What a field of a constructor is to one who shows it. -/
inductive Field where
  /-- A proof or a type: there is nothing when the program runs. -/
  | nothing
  /-- A value of `type`, the object `at_`. Where the type speaks of fields before it, it has `field`s in their place;
  `needs`: each one's place, and which object it is. -/
  | value (type : Expr) (at_ : Nat) (needs : Array (Nat × Nat))
  | notShown (what : String)
  deriving Inhabited

/-- What takes a value of a type apart (its constructor's index, and the fields that are objects), and each constructor's
fields. -/
abbrev Viewer := (Any → Nat × Array Any) × Array (Name × Array Field)

structure State where
  /-- what a decoder gets, by its argument's type and its result's -/
  encoded : Std.HashMap (ExprStructEq × ExprStructEq) (Array Expr) := {}
  /-- what gives the elements of an iterator, by its type, and their list's type -/
  lists : Std.HashMap Expr (Option ((Any → Any) × Expr)) := {}
  /-- whether the function's result is an action: a bound variable outside its binder is no term to act on -/
  acts : Bool := false
  /-- those of `operations` that are terms, once a simproc is called -/
  operations? : Option (Array Expr) := none
  /-- a type's values, by how deep their constructors go: another order of calls finds the same ones -/
  values : Std.HashMap (ExprStructEq × Nat × Bool) (Array Expr) := {}
  thunks : Std.HashMap Expr (Unit → Any) := {}
  -- (by its variables' names too)
  texts : Std.HashMap ExprStructEq String := {}
  shows : Std.HashMap Expr (Option (Any → String)) := {}
  views : Std.HashMap Expr (Option Viewer) := {}
  truths : Std.HashMap Expr (Option Bool) := {}
  /-- why functions were left out -/
  missing : Std.HashMap String Nat := {}

structure Ctx where
  /-- What a type parameter may be: the run's type, and others for a function whose instances it lacks. -/
  types : Array Expr
  /-- What a parameter that takes a type to a type may be. -/
  functors : Array Expr
  table : Array (Expr × Array Expr)
  damage : Array (Expr × Array Expr)
  lawless : Array (Expr × Array Expr)

abbrev M := ReaderT Ctx (StateRefT State MetaM)

/-- The monads whose actions this program runs: Lean's own, whose steps are no input or output. -/
def monads : List Name := [``CoreM, ``MetaM, ``Term.TermElabM, ``Tactic.TacticM, ``Command.CommandElabM, ``MacroM, ``Meta.Simp.SimpM, ``Meta.Sym.SymM,
  ``Meta.Sym.Simp.SimpM, ``Meta.Sym.DSimp.DSimpM, ``Meta.Grind.GrindM, ``Meta.Grind.GoalM, ``Tactic.Grind.GrindTacticM, ``Elab.Do.DoElabM,
  ``PrettyPrinter.Delaborator.DelabM, ``PrettyPrinter.FormatterM, ``PrettyPrinter.ParenthesizerM]

/-- `t`, unfolded until it is an action of one of `monads`, or of one with a context or a state above it; `none`: it
is none. -/
partial def action? (t : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  let t := t.consumeMData
  let some c := t.getAppFn.constName? | return none
  let args := t.getAppArgs
  if monads.contains c && args.size == 1 then return some t
  match c, args with
  | ``ReaderT, #[_, m, a] | ``StateRefT', #[_, _, m, a] => return (← action? (.app m a) fuel).map fun _ => t
  | _, _ =>
    if fuel == 0 then return none
    let some t ← withTransparency .default (unfoldDefinition? t) | return none
    action? t.headBeta (fuel - 1)

/-- How many parameters a function of type `t` has: the context and the state of an action are none. -/
partial def arity (t : Expr) : MetaM Nat := do
  if (← action? t).isSome then return 0
  let .forallE n d b bi ← whnfForall t | return 0
  withLocalDecl n bi d fun x => return (← arity (b.instantiate1 x)) + 1

/-- `s` with the numbers of generated names counted from the first one in it: another way to the same term may
have made more names. -/
def renumber (s : String) : String := Id.run do
  let mut s := s
  for mark in ["_uniq ", "_uniq.", "?m.", "?u.", "_fvar.", "_hyg.", "_mvar.", "_lctx.", "tid := ", "_hygCtx."] do
    let first :: rest := s.splitOn mark | continue
    let mut out := first
    let mut seen : Std.HashMap String Nat := {}
    for part in rest do
      let n := (part.takeWhile fun c => c.isDigit || c == '.').toString
      if n.isEmpty then out := out ++ mark ++ part else
        unless seen.contains n do seen := seen.insert n seen.size
        out := out ++ mark ++ toString (seen.getD n 0) ++ (part.drop n.length).toString
    s := out
  return s

/-- `act` among `variables`, with `goals`, from a state that nothing done before has a part in: which names, macro
scopes and metavariables this program took by then is not what is compared. -/
def among {α : Type} (act : MetaM α) : MetaM α := do
  let exprs := (← given.get).exprs
  modifyThe Core.State fun s => { s with ngen := {}, nextMacroScope := 1000, infoState := {}, traceState := {}, messages := {}, cache := {} }
  let empty := (({} : MetavarContext).addExprMVarDecl ⟨`m⟩ .anonymous variables #[] (mkConst ``Nat)).addLevelMVarDecl ⟨`m⟩
  let mctx := goals.foldl (init := empty) fun m (n, t) => m.addExprMVarDecl ⟨n⟩ n variables #[] (exprs.getD t default) .syntheticOpaque
  set ({ mctx } : Meta.State)
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with currMacroScope := 999 }) <| withLCtx variables #[] act

/-- The directory of the Lean that runs this. -/
def toolchain : MetaM String := do
  let lean ← (IO.appPath : IO _)
  return ((lean.parent.bind (·.parent)).getD lean).toString

/-- `value`, compiled and run. -/
unsafe def eval (value : Expr) : M Any :=
  withOptions (fun o => (o.setBool `compiler.extract_closed false).setBool `linter.all false) do
    evalExprCore Any value (fun _ => pure ()) (safety := .unsafe) (checkMeta := false)

def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := e.replaceLevel fun | .mvar _ => some .zero | _ => none
  return e

/-- A function that makes `e` anew at each call. -/
unsafe def thunk (e : Expr) : M (Unit → Any) := do
  if let some t := (← get).thunks[e]? then return t
  let t : Unit → Any := unsafeCast (← eval (.lam `u (mkConst ``Unit) e .default))
  modify fun s => { s with thunks := s.thunks.insert e t }
  return t

def text (e : Expr) : M String := do
  if let some t := (← get).texts[ExprStructEq.mk e]? then return t
  let t := (toString (← ppExpr e)).replace "\n" " "
  modify fun s => { s with texts := s.texts.insert ⟨e⟩ t }
  return t

/-- Whether `p` holds, where Lean can decide it. -/
unsafe def holds (p : Expr) : M (Option Bool) := do
  if let some r := (← get).truths[p]? then return r
  let r ← try
      match ← trySynthInstance (← mkAppM ``Decidable #[p]) with
      | .some i =>
        let v ← closed (mkApp2 (mkConst ``Decidable.decide) p i)
        let f : Unit → Bool := unsafeCast (← eval (.lam `u (mkConst ``Unit) v .default))
        pure (some (f ()))
      | _ => pure none
    catch _ => pure none
  modify fun s => { s with truths := s.truths.insert p r }
  return r


/-- What shows a value of `type` through an instance. -/
unsafe def instShower (type : Expr) : M (Option (Any → String)) := do
  let make (cls : Name) (body : Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
    try
      let c ← mkAppM cls #[type]
      match ← trySynthInstance c with
      | .some i => withLocalDeclD `x type fun x => do return some (← closed (← mkLambdaFVars #[x] (← body i x)))
      | _ => return none
    catch _ => return none
  try
    let fn ← if type.isConstOf ``Float then
        some <$> withLocalDeclD `x type fun x => do
          mkLambdaFVars #[x] (← mkAppM ``String.append #[← mkAppM ``Float.toString #[x], ← mkAppM ``Nat.repr #[← mkAppM ``UInt64.toNat #[← mkAppM ``Float.toBits #[x]]]])
      else if type.isConstOf ``Float32 then
        some <$> withLocalDeclD `x type fun x => do
          mkLambdaFVars #[x] (← mkAppM ``String.append #[← mkAppM ``Float32.toString #[x], ← mkAppM ``Nat.repr #[← mkAppM ``UInt32.toNat #[← mkAppM ``Float32.toBits #[x]]]])
      else match ← make ``Repr fun i x => do mkAppOptM ``reprStr #[none, some i, some x] with
        | some f => pure (some f)
        | none => match ← make ``ToString fun i x => do mkAppOptM ``toString #[none, some i, some x] with
          | some f => pure (some f)
          | none => make ``ToFormat fun i x => do mkAppM ``Std.Format.pretty #[← mkAppOptM ``format #[none, some i, some x], mkNatLit 100, mkNatLit 0, mkNatLit 0]
    match fn with
    | some f => pure (some (unsafeCast (← eval f) : Any → String))
    | none => pure none
  catch _ => pure none

/-- What runs an iterator of type `t` to its end, and the type of the list that gives. -/
unsafe def lister (t : Expr) : M (Option ((Any → Any) × Expr)) := do
  if let some r := (← get).lists[t]? then return r
  let r ← try
      let f ← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (← mkAppM ``Std.Iter.toList #[x])
      let f ← closed f
      pure (some (unsafeCast (← eval f), (← inferType f).bindingBody!))
    catch _ => pure none
  modify fun s => { s with lists := s.lists.insert t r }
  return r

/-- What shows a value of the inductive type `t` by its constructors. -/
unsafe def viewer (t : Expr) : M (Option Viewer) := do
  let some n := t.getAppFn.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.numIndices != 0 || info.isUnsafe then return none
  try
    let params := t.getAppArgs
    let us := t.getAppFn.constLevels!
    let mut ctors := #[]
    let mut minors := #[]
    for c in info.ctors do
      let cty ← whnf (← inferType (mkAppN (mkConst c us) params))
      let (fields, minor) ← forallTelescopeReducing cty fun xs _ => do
        let mut fields := #[]
        let mut parts := #[]
        -- what stands for each field in the types after it, and where the objects among them are
        let mut stand := #[]
        let mut needs := #[]
        for x in xs do
          let own ← inferType x
          let before := xs.extract 0 stand.size
          let speaks := before.any fun y => own.containsFVar y.fvarId!
          let ty := own.replaceFVars before stand
          let after ← (xs.extract (stand.size + 1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
          if ← isProp ty then
            fields := fields.push .nothing
            stand := stand.push (.app (mkConst ``proof) ty)
          else if ← isType x then
            fields := fields.push .nothing
            stand := stand.push x
          else if ty.hasFVar then
            -- (the type is a field itself, or made of one)
            fields := fields.push (.notShown "a value whose type is a field")
            stand := stand.push x
          else
            let instance? := (← isClass? ty).isSome
            fields := fields.push (if instance? then .notShown "an instance" else .value ty parts.size (if speaks then needs else #[]))
            if after then
              let place ← fieldValues.modifyGet fun vs => (vs.size, vs.push 0)
              let some' := .app (mkConst ``proof) (.app (mkConst ``Nonempty [.succ .zero]) ty)
              needs := needs.push (place, parts.size)
              stand := stand.push (mkApp3 (mkConst ``field) ty some' (mkRawNatLit place))
            else stand := stand.push x
            if after || !instance? then
              parts := parts.push (mkApp3 (mkConst ``unsafeCast [.succ .zero, .succ .zero]) own (mkConst ``Nat) x)
        let arr ← mkListLit (mkConst ``Nat) parts.toList
        let v := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)) (mkRawNatLit ctors.size) (mkApp2 (mkConst ``List.toArray [.zero]) (mkConst ``Nat) arr)
        return (fields, ← mkLambdaFVars xs v)
      ctors := ctors.push (c, fields)
      minors := minors.push minor
    let f ← withLocalDeclD `x t fun x => do
      let motive ← mkLambdaFVars #[x] (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)))
      mkLambdaFVars #[x] (mkAppN (mkConst (mkCasesOnName n) ((.succ .zero) :: us)) (params ++ #[motive, x] ++ minors))
    let g : Any → Nat × Array Any := unsafeCast (← eval (← closed f))
    return some (g, ctors)
  catch _ => return none

/-- A value of `type` as text: a basic one by its instance, others by their constructors, `fuel` deep. (A term is printed as
Lean prints it, where a constant named as a literal looks like the literal.) -/
unsafe def showIt (few : Expr → Nat → M (Array Expr)) (type : Expr) (x : Any) (fuel : Nat := 40) : M String := do
  let showIt (t : Expr) (x : Any) (fuel : Nat) := showIt few t x fuel
  if fuel == 0 then
    notShown "what lies deeper than 40 levels"
    return "…"
  let type ← instantiateMVars type
  if let some t ← action? type then
    -- an action: what it gives or throws and what it logs, run from the same state each time
    let a := t.appArg!
    let say (act : MetaM String) : M String := do
      let core ← getThe Core.State
      let known ← getThe Meta.State
      let said ← tryCatchRuntimeEx (among act) fun e => return s!"throws {← e.toMessageData.toString}"
      let logged ← (← getThe Core.State).messages.toList.mapM (·.toString)
      set core
      set known
      return renumber (", logs ".intercalate (said :: logged))
    let ctx ← read
    let run (act : MetaM Any) : M String := do
      let state ← get
      say do return (← ((showIt a (← act) (fuel - 1) : M String).run ctx).run' state)
    -- the same on several terms or texts
    let each {α : Type} (xs : List α) (f : α → MetaM String) : MetaM String := do
      let state ← saveState
      let mut out := #[]
      for x in xs do
        state.restore
        out := out.push (← tryCatchRuntimeEx (f x) fun e => return s!"throws {← e.toMessageData.toString}")
      return "\n; ".intercalate out.toList
    let stxs := syntaxes.map fun (cat, s) => parse cat s
    let first (t : Expr) : M Any := do
      let v ← match ← try some <$> closed (← mkDefault t) catch _ => pure none with
        | some v => pure v
        | none => match (← few t 1)[0]? with
          | some v => pure v
          | none => throwError "no value: {t.getAppFn.constName?.getD `other}"
      return (← thunk v) ()
    match t.getAppFn.constName!, t.getAppArgs with
    | ``MetaM, _ => return ← run (unsafeCast x)
    | ``CoreM, _ => return ← run (liftM (unsafeCast x : CoreM Any))
    | ``Term.TermElabM, _ => return ← run (Term.TermElabM.run' (unsafeCast x : Term.TermElabM Any))
    | ``Tactic.TacticM, _ => return ← run <| Term.TermElabM.run' do
      let (v, _) ← (unsafeCast x : Tactic.TacticM Any) { elaborator := .anonymous } |>.run { goals := goals.map fun (n, _) => ⟨n⟩ }
      return v
    | ``Command.CommandElabM, _ => return ← run do
      let ctx : Command.Context := { fileName := "calls", fileMap := default, snap? := none, cancelTk? := none, currMacroScope := 999 }
      let state := { Command.mkState (← getEnv) with nextMacroScope := 1000 }
      match ← liftM (m := BaseIO) ((unsafeCast x : Command.CommandElabM Any) ctx |>.run state).toBaseIO with
      | .ok (v, s) =>
        modifyThe Core.State fun c => { c with env := s.env, messages := s.messages }
        return v
      | .error e => throw e
    | ``MacroM, _ => return ← run <| Term.TermElabM.run' (liftMacroM (unsafeCast x : MacroM Any))
    | ``Simp.SimpM, _ => return ← run do
      let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
      return (← Simp.SimpM.run ctx (k := (unsafeCast x : Simp.SimpM Any))).1
    | ``Sym.SymM, _ => return ← run <| Sym.SymM.run (unsafeCast x : Sym.SymM Any)
    | ``Sym.Simp.SimpM, _ => return ← run <| Sym.SymM.run <| Sym.Simp.SimpM.run' (unsafeCast x : Sym.Simp.SimpM Any)
    | ``Sym.DSimp.DSimpM, _ => return ← run <| Sym.SymM.run <| Sym.DSimp.DSimpM.run' (unsafeCast x : Sym.DSimp.DSimpM Any)
    | ``Grind.GrindM, _ => return ← run do Grind.GrindM.run (unsafeCast x : Grind.GrindM Any) (← Grind.mkDefaultParams {})
    | ``Grind.GoalM, _ => return ← run do
      Grind.GrindM.runAtGoal ⟨`g⟩ (← Grind.mkDefaultParams {}) fun goal => return (← (unsafeCast x : Grind.GoalM Any).run goal).1
    | ``Tactic.Grind.GrindTacticM, _ => return ← run <| Term.TermElabM.run' do
      let act : Tactic.TacticM Any := do
        return (← Tactic.Grind.GrindTacticM.runAtGoal ⟨`g⟩ (← Grind.mkDefaultParams {}) (unsafeCast x : Tactic.Grind.GrindTacticM Any)).1
      let (v, _) ← act { elaborator := .anonymous } |>.run { goals := [⟨`g⟩] }
      return v
    | ``Elab.Do.DoElabM, _ => return ← run <| Term.TermElabM.run' do
      (unsafeCast x : Elab.Do.DoElabM Any).run (← Elab.Do.mkContext (some (.app (mkConst ``Option [.zero]) (mkConst ``Nat))))
    | ``PrettyPrinter.Delaborator.DelabM, _ => return ← say do
      let known := (← given.get).exprs
      let state := {}
      each exprs fun e => do
        let (v, _) ← PrettyPrinter.delabCore (known.getD e default) {} (unsafeCast x : PrettyPrinter.Delaborator.DelabM Any)
        ((showIt a v (fuel - 1) : M String).run ctx).run' state
    | ``PrettyPrinter.FormatterM, _ => return ← say <| each stxs fun s => do
      return (← PrettyPrinter.format (do let _ ← (unsafeCast x : PrettyPrinter.FormatterM Any)) s).pretty
    | ``PrettyPrinter.ParenthesizerM, _ => return ← say <| each stxs fun s => do
      return toString (repr (← PrettyPrinter.parenthesize (do let _ ← (unsafeCast x : PrettyPrinter.ParenthesizerM Any)) s))
    | ``ReaderT, #[r, m, a] => return ← showIt (.app m a) ((unsafeCast x : Any → Any) (← first r)) (fuel - 1)
    | _, args =>
      let ref ← IO.mkRef (← first args[1]!)
      return ← showIt (.app args[2]! args[3]!) ((unsafeCast x : IO.Ref Any → Any) ref) (fuel - 1)
  if type.isConstOf ``Expr then return toString (← instantiateMVars (unsafeCast x : Expr))
  let byInstance : M (Option String) := do
    let sh ← match (← get).shows[type]? with
      | some s => pure s
      | none =>
        let s ← instShower type
        modify fun s' => { s' with shows := s'.shows.insert type s }
        pure s
    return sh.map (· x)
  if type.getAppFn.constName?.any basic.contains then
    if let some s ← byInstance then return s
  if type.isConstOf ``Environment then
    notShown "an environment"
    return "an environment"
  if type.isConstOf ``Parser.Parser then
    -- what it makes of each text
    let env ← getEnv
    let mut out := #[]
    for t in "" :: "x" :: "0x1F \"a\" 'b' `c 1.5e3" :: "-- a comment\n/- b -/ y" :: "x\n  + y" :: syntaxes.map (·.2) do
      let s := (unsafeCast x : Parser.Parser).fn.run (Parser.mkInputContext t "<input>") { env, options := {} } (Parser.getTokenTable env) (Parser.mkParserState t)
      out := out.push s!"{s.pos} {s.stxStack.toSubarray.toArray.map repr}{(s.errorMsg.map toString).getD ""}"
    return "\n; ".intercalate out.toList
  -- (the elaborator's own: what it keeps from question to question, and how many names it has made)
  if [``Core.State, ``Meta.State, ``Term.State, ``Command.State].any type.isConstOf then
    notShown "a state"
    return "a state"
  -- (any object, which Lean calls a number)
  if type.isConstOf ``NonScalar then
    notShown "an object"
    return "an object"
  let t ← whnf type
  if t != type then
    let s ← showIt t x (fuel - 1)
    return s
  match t.getAppFn.constName?, t.getAppArgs with
  -- a class of equal values is one of them
  | some ``Quot, #[a, _] => return ← showIt a x (fuel - 1)
  | some ``Thunk, #[a] => return ← showIt a (unsafeCast (unsafeCast x : Thunk Any).get) (fuel - 1)
  | some ``Task, #[a] => return ← showIt a (unsafeCast (unsafeCast x : Task Any).get) (fuel - 1)
  | some ``Std.Iter, _ => if let some (f, l) ← lister t then return ← showIt l (f x) (fuel - 1)
  -- (its elements side by side: one below the other, 40 of them would be too deep)
  | some ``List, #[a] => unless a.isSort || (← isProp a) do
      return s!"[{", ".intercalate (← (unsafeCast x : List Any).mapM fun v => showIt a v (fuel - 1))}]"
  | some ``Array, #[a] => unless a.isSort || (← isProp a) do
      return s!"#[{", ".intercalate (← (unsafeCast x : Array Any).toList.mapM fun v => showIt a v (fuel - 1))}]"
  | _, _ => pure ()
  if let .forallE _ d r _ := t then
    -- a function: what it gives for some values
    if r.hasLooseBVars || (← isClass? d).isSome || (← isProp d) then throwError "no way to show: function"
    let vs ← few d 3
    if vs.isEmpty then throwError "no value: {d.getAppFn.constName?.getD `other}"
    let mut out := "{"
    for v in vs do
      let a ← thunk v
      out := out ++ s!"{← text v} ↦ {← showIt r ((unsafeCast x : Any → Any) (a ())) (fuel - 1)}; "
    return out ++ "}"
  let v ← match (← get).views[t]? with
    | some v => pure v
    | none => do
      let v ← viewer t
      modify fun s => { s with views := s.views.insert t v }
      pure v
  let some (g, ctors) := v | do
    if let some s ← byInstance then
      notShown s!"what an instance leaves out of {t.getAppFn.constName?.getD `other}"
      return s
    throwError "no way to show: {t.getAppFn.constName?.getD (if t.isForall then `function else `other)}"
  let (ctor, objects) := g x
  let (c, fields) := ctors[ctor]!
  let mut out := s!"({c}"
  for f in fields do
    match f with
    | .nothing => out := out ++ " _"
    | .notShown what =>
      notShown what
      out := out ++ " _"
    | .value ty i needs =>
      if needs.isEmpty then
        out := out ++ " " ++ (← showIt ty objects[i]! (fuel - 1))
      else
        -- (what a field in it shows may be a value of this type again: the places are its own while it is shown)
        let old ← needs.mapM fun (place, _) => return (place, (← fieldValues.get)[place]!)
        for (place, j) in needs do fieldValues.modify (·.set! place objects[j]!)
        let shown ← try some <$> showIt ty objects[i]! (fuel - 1) catch _ => pure none
        for (place, v) in old do fieldValues.modify (·.set! place v)
        if shown.isNone then notShown s!"a value whose type speaks of another field: {ty.getAppFn.constName?.getD `other}"
        out := out ++ " " ++ shown.getD "_"
  return out ++ ")"

def leave {α : Type} (why : String) : M α := do
  modify fun s => { s with missing := s.missing.insert why ((s.missing.getD why 0) + 1) }
  throwError why

partial def strip (t : Expr) : Expr :=
  let t := t.cleanupAnnotations
  if t.isAppOfArity ``optParam 2 || t.isAppOfArity ``autoParam 2 then strip t.appFn!.appArg! else t

/-- Why nobody calls `n` by its name: Lean made it from a type or from a `match`, and puts it into its users' code. -/
def made? (env : Environment) (n : Name) : Bool :=
  isMatcherCore env n || isAuxRecursor env n || isNoConfusion env n || isRecCore env n || match n with
    | .str p s => s == "splitter" || s == "_sizeOf_inst" || s == "_default" || s == "_inhabitedDefault" || s == "noConfusionType" || s == "ctorIdx"
      || s == "ctorElim" || s == "ctorElimType" || s == "elim" && env.isConstructor p || s.startsWith "match_" || s.startsWith "_sizeOf_" || s.startsWith "_sparseCasesOn"
      || s.startsWith "brecOn" || s.startsWith "below" || s.startsWith "casesOn" || (match p with | .str _ s => s.startsWith "brecOn" || s.startsWith "match_" | _ => false)
    | _ => false

/-- The definitions of the modules below `roots` to call, and how many others there are, by why. -/
def callable (roots : List Name) : MetaM (Array Name × Std.HashMap String Nat) := do
  let outside := [``EIO, ``BaseIO, ``IO, ``ST, ``EST]
  -- (4.37 moved it)
  let voids := [`Void, `ST.Internal.Void]
  let env ← getEnv
  let mut out := #[]
  let mut others : Std.HashMap String Nat := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless roots.any (·.isPrefixOf m) do continue
    for n in d.constNames, c in d.constants do
      unless c matches .defnInfo _ | .opaqueInfo _ do continue
      let why? ← do
        if made? env n then pure (some "made from a type or a match, and put into its users' code")
        else if n.isInternalDetail && !isPrivateName n then pure (some "a part of another definition")
        else if c.isUnsafe then pure (some "unsafe")
        else if isNoncomputable env n then pure (some "noncomputable")
        else try forallBoundedTelescope c.type (← arity c.type) fun xs r => do
          if (← action? r).isSome then return none
          if r.isSort then return some "makes a type"
          if ← isProp r then return some "a proof"
          if outside.contains (r.getAppFn.constName?.getD .anonymous) then return some "input or output"
          -- (an action's own argument)
          if ← xs.anyM fun x => return voids.any (← inferType x).isAppOf then return some "input or output"
          return none
        catch _ => pure (some "a type that is none")
      match why? with
      | some why => others := others.insert why (others.getD why 0 + 1)
      | none => out := out.push n
  return (out, others)

/-- The table's values of type `t`. -/
def listed? (t : Expr) : M (Option (Array Expr)) := do
  let some (_, vs) ← (← read).table.findM? fun (ty, _) => withReducible (isDefEq ty t) | return none
  if (← get).acts then return vs.filter fun v => (v.find? (·.isConstOf ``Expr.bvar)).isNone
  return vs

/-- Terms of type `t`, closed. `depth`: how many constructors deep. -/
unsafe def valuesOf (t : Expr) (depth : Nat := 3) : M (Array Expr) := do
  let t ← closed (strip t)
  let key := (ExprStructEq.mk t, depth, (← get).acts)
  if let some vs := (← get).values[key]? then return vs
  let vs ← make t
  modify fun s => { s with values := s.values.insert key vs }
  return vs
where
  few (t : Expr) (n : Nat) : M (Array Expr) := do
    let vs ← valuesOf t (depth - 1)
    -- spread over the list: its first, and others at even steps
    if vs.size ≤ n then return vs
    return (Array.range n).map fun i => vs[i * vs.size / n]!
  make (t : Expr) : M (Array Expr) := do
    if let some vs ← listed? t then return vs
    if let some act ← action? t then
      -- one that gives a value, and does nothing else
      let mut out := #[]
      if depth > 0 then
        for v in ← few act.appArg! 3 do out := out.push (← mkAppOptM ``pure #[some act.appFn!, none, some act.appArg!, some v])
      return out
    let t ← whnfR t
    if let some vs ← listed? t then return vs
    if t.isSort then
      if t.isProp then return #[mkConst ``True, mkConst ``False]
      return (← read).types.extract 0 1
    if ← isProp t then return #[mkApp (mkConst ``proof) t]
    if t.isForall then
      -- a constant function, and the identity or a projection where the types allow one
      return ← forallTelescope t fun xs r => do
        let mut out := #[]
        if r.isConstOf ``Ordering && xs.size == 2 then
          try out := out.push (← mkLambdaFVars xs (← mkAppM ``compare xs)).eta catch _ => pure ()
          return out
        for x in xs do
          if ← withReducible (isDefEq (← inferType x) r) then out := out.push (← mkLambdaFVars xs x)
        if r.isConstOf ``Bool then
          for x in xs do
            try out := out.push (← mkLambdaFVars xs (← mkAppM ``BEq.beq #[x, x])) catch _ => pure ()
        if !r.hasFVar && depth > 0 then
          for v in ← few r 3 do out := out.push (← mkLambdaFVars xs v)
        return out
    let t ← whnf t
    if let some vs ← listed? t then return vs
    if depth == 0 then
      try return #[← closed (← mkDefault t)] catch _ => return #[]
    let some n := t.getAppFn.constName? | return #[]
    -- (the runtime's own object, of which the type says too little)
    if n == ``IO.Process.Child then return #[]
    let args := t.getAppArgs
    match n, args with
    | ``Std.DHashMap, #[a, b, i, j] | ``Std.DHashMap.Raw, #[a, b, i, j] | ``Std.ExtDHashMap, #[a, b, i, j] =>
      let ps ← few (← mkAppM ``Sigma #[b]) 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some i, some j, some (← mkListLit (← mkAppM ``Sigma #[b]) l.toList)])
      return out
    | ``Std.DHashMap.Raw, #[a, b] =>
      let pair ← mkAppM ``Sigma #[b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, none, none, some (← mkListLit pair l.toList)])
      return out
    | ``Std.HashMap.Raw, #[a, b] =>
      let pair ← mkAppM ``Prod #[a, b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, none, none, some (← mkListLit pair l.toList)])
      return out
    | ``Std.HashSet.Raw, #[a] =>
      let ps ← few a 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, none, none, some (← mkListLit a l.toList)])
      return out
    | ``Std.DTreeMap, #[a, b, c] | ``Std.DTreeMap.Raw, #[a, b, c] | ``Std.ExtDTreeMap, #[a, b, c] =>
      let pair ← mkAppM ``Sigma #[b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some (← mkListLit pair l.toList), some c])
      return out
    | ``Std.DTreeMap.Internal.Impl, #[a, b] =>
      let pair ← mkAppM ``Sigma #[b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, none, some (← mkListLit pair l.toList)])
      return out
    -- (4.37 has another one)
    | `Std.Internal.IndexMultiMap, #[a, b, i, j] =>
      let pair ← mkAppM ``Prod #[a, b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some i, some j, none, none, some (← mkListLit pair l.toList)])
      return out
    | ``PersistentHashMap, #[a, b, i, j] =>
      let empty ← mkAppOptM ``PersistentHashMap.empty #[some a, some b, some i, some j]
      let vs ← few b 4
      let mut out := #[empty]
      let mut m := empty
      let mut n := 0
      for k in ← few a 4 do
        let some v := vs[n % vs.size]? | break
        m ← mkAppM ``PersistentHashMap.insert #[m, k, v]
        n := n + 1
      return if n == 0 then out else out.push m
    | ``PersistentArray, #[a] =>
      let vs ← few a 5
      let mut out := #[]
      for l in [#[], vs, (Array.range 40).filterMap fun i => vs[i % (max vs.size 1)]?] do
        out := out.push (← mkAppM ``List.toPArray' #[← mkListLit a l.toList])
      return out
    | ``Vector, #[a, k] =>
      let some k := (← whnf k).rawNatLit? <|> (← whnf k).nat? | return #[]
      if k > 300 then return #[]
      let vs ← few a 5
      if vs.isEmpty && k > 0 then return #[]
      let mut out := #[]
      for o in [0, 2] do
        let l := (List.range k).map fun i => vs[(i * (o + 1) + o) % vs.size]!
        let l ← mkAppM ``List.toArray #[← mkListLit a l]
        let size ← mkEq (← mkAppM ``Array.size #[l]) (mkRawNatLit k)
        out := out.push (← mkAppOptM ``Vector.mk #[some a, some (mkRawNatLit k), some l, some (mkApp (mkConst ``proof) size)])
      return out
    | ``Std.HashMap, #[a, b, i, j] | ``Std.ExtHashMap, #[a, b, i, j] =>
      let ps ← few (← mkAppM ``Prod #[a, b]) 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some i, some j, some (← mkListLit (← mkAppM ``Prod #[a, b]) l.toList)])
      return out
    | ``Std.HashSet, #[a, i, j] | ``Std.ExtHashSet, #[a, i, j] =>
      let ps ← few a 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some i, some j, some (← mkListLit a l.toList)])
      return out
    | ``Std.TreeMap, #[a, b, c] | ``Std.TreeMap.Raw, #[a, b, c] | ``Std.ExtTreeMap, #[a, b, c] =>
      let ps ← few (← mkAppM ``Prod #[a, b]) 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some (← mkListLit (← mkAppM ``Prod #[a, b]) l.toList), some c])
      return out
    | ``Std.TreeSet, #[a, c] | ``Std.TreeSet.Raw, #[a, c] | ``Std.ExtTreeSet, #[a, c] =>
      let ps ← few a 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some (← mkListLit a l.toList), some c])
      return out
    | ``BitVec, #[w] =>
      let mut out := #[]
      for v in ["0", "1", "2", "255", "2147483648", "18446744073709551615", "18446744073709551616", "340282366920938463463374607431768211455"] do
        out := out.push (← mkAppM ``BitVec.ofNat #[w, mkRawNatLit v.toNat!])
      return out
    | ``Fin, #[k] =>
      let some k := (← whnf k).rawNatLit? <|> (← whnf k).nat? | return #[]
      if k == 0 then return #[]
      let mut is : Array Nat := #[]
      for i in [0, 1, 2, k / 2, k - 2, k - 1] do
        if i < k && !is.contains i then is := is.push i
      return is.map fun i => mkApp3 (mkConst ``Fin.mk) (mkRawNatLit k) (mkRawNatLit i) (mkApp (mkConst ``proof) (mkNatLT (mkRawNatLit i) (mkRawNatLit k)))
    | ``Subtype, #[a, p] =>
      let mut out := #[]
      for v in ← valuesOf a (depth - 1) do
        let c ← closed (mkApp p v).headBeta
        if (← holds c) == some true then out := out.push (← closed (mkApp4 (mkConst ``Subtype.mk t.getAppFn.constLevels!) a p v (mkApp (mkConst ``proof) c)))
      return out
    | ``List, #[a] | ``Array, #[a] =>
      let vs ← few a 5
      let lists := #[#[], vs.extract 0 1, vs.extract 0 3, vs ++ vs, vs.reverse]
      let mut out := #[]
      for l in lists do
        if l.isEmpty && !out.isEmpty then continue
        let l ← mkListLit a l.toList
        out := out.push (← if n == ``List then pure l else mkAppM ``List.toArray #[l])
      return out
    | _, _ =>
      let some (.inductInfo info) := (← getEnv).find? n | return #[]
      if info.numIndices != 0 || info.isUnsafe then return #[]
      let mut out := #[]
      for c in info.ctors do
        let mut c := mkAppN (mkConst c t.getAppFn.constLevels!) args[:info.numParams]
        let cty ← whnf (← inferType c)
        -- the constructor's arguments: up to eight ways, conditions that can be decided holding
        for pick in [:24] do
          if out.size ≥ 12 then break
          let mut e := c
          let mut ty := cty
          let mut ok := true
          let mut nth := 0
          while ty.isForall do
            let a := ty.bindingDomain!
            let v ← if ← isProp a then
                match ← holds a with
                | some true => pure (some (mkApp (mkConst ``proof) a))
                | _ => pure none
              else if ty.bindingInfo!.isInstImplicit then
                match ← trySynthInstance a with
                | .some i => pure (some i)
                | _ => pure none
              else
                let vs ← valuesOf a (depth - 1)
                pure (if vs.isEmpty then none else some vs[(pick * 5 + pick * nth * 3) % vs.size]!)
            match v with
            | some v => e := mkApp e v; ty ← whnf (ty.bindingBody!.instantiate1 v)
            | none => ok := false; break
            nth := nth + 1
          if ok then
            let e' ← closed e
            if !out.contains e' then out := out.push e'
      return out
  mkNatLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b

/-- A value of type `t` written by hand: its constructors, each field drawn on its own, small numbers most of the time.
`none` where a condition on it fails or cannot be decided. -/
unsafe def byHand (t : Expr) (seed : UInt64) (depth : Nat := 4) : M (Option Expr) := do
  let t ← whnfR (← closed (strip t))
  let draw (n salt : Nat) : Nat := (mixHash seed (hash (salt * 7919 + 13))).toNat % n
  let one (vs : Array Expr) : Option Expr := vs[draw (max vs.size 1) 3]?
  let head := t.getAppFn.constName?.getD .anonymous
  if t.isConstOf ``Nat && draw 8 1 != 0 then return some (mkNatLit (draw 10 2))
  if t.isConstOf ``USize && draw 4 1 != 0 then return some (← mkAppM ``USize.ofNat #[mkNatLit (5 * draw 3 2)])
  if !bare.contains head then
    if let some vs ← listed? t then return one vs
  match head, t.getAppArgs with
  | ``List, #[a] | ``Array, #[a] =>
    -- (a node of a persistent map has 32 places)
    let n := if a.getAppFn.isConstOf ``PersistentHashMap.Entry && draw 4 1 != 0 then 32 else draw 5 2
    let mut es := #[]
    for i in [:n] do
      let some e ← byHand a (mixHash seed (hash (i + 100))) (depth - 1) | return none
      es := es.push e
    let l ← mkListLit a es.toList
    return some (← if head == ``List then pure l else mkAppM ``List.toArray #[l])
  | _, _ => pure ()
  let some (.inductInfo info) := (← getEnv).find? head | return one (← valuesOf t)
  if head == ``IO.Process.Child || t.isSort || t.isForall || info.numIndices != 0 || info.isUnsafe || !(← isType t) then return one (← valuesOf t)
  if ← isProp t then return none
  let us := t.getAppFn.constLevels!
  let params := t.getAppArgs
  let mut ctors := #[]
  for c in info.ctors do
    let c := mkAppN (mkConst c us) params
    let ty ← whnf (← inferType c)
    if depth > 0 || !usedBefore head ty then ctors := ctors.push (c, ty)
  let some (c, cty) := ctors[draw (max ctors.size 1) 4]? | return none
  let mut e := c
  let mut ty := cty
  let mut i := 0
  while ty.isForall do
    let a ← closed (strip ty.bindingDomain!)
    let v ← if ← isProp a then
        if (← holds a) == some true then pure (some (mkApp (mkConst ``proof) a)) else pure none
      else if ty.bindingInfo!.isInstImplicit then
        match ← trySynthInstance a with
        | .some inst => pure (some inst)
        | _ => pure none
      else byHand a (mixHash seed (hash (i + 1))) (depth - 1)
    let some v := v | return none
    e := mkApp e v
    ty ← whnf (ty.bindingBody!.instantiate1 v)
    i := i + 1
  return some (← closed e)
where
  /-- whether an argument of the constructor type `ty` is of the inductive type `n` -/
  usedBefore (n : Name) (ty : Expr) : Bool :=
    match ty with
    | .forallE _ d b _ => (d.find? fun e => e.isConstOf n).isSome || usedBefore n b
    | _ => false

/-- What the encoder of a decoder's result makes, whole and damaged: `source` is `Json` or `String`, `rest` the
decoder's type after that argument. -/
unsafe def encoded (source rest : Expr) : M (Array Expr) := do
  let some (_, damages) := (← read).damage.find? (·.1.bindingDomain! == source) | return #[]
  let target? ← forallTelescopeReducing rest fun _ r => do
    let r ← whnfR r
    let t := match r.getAppFnArgs with
      | (``Except, #[_, t]) | (``Option, #[t]) => t
      | _ => r
    return if t.hasFVar || t.hasLooseBVars || t.hasExprMVar then none else some t
  let some target := target? | return #[]
  if target == source || target.isConstOf ``Bool || target.isConstOf ``String then return #[]
  if let some vs := (← get).encoded[(ExprStructEq.mk source, ExprStructEq.mk target)]? then return vs
  let vs ← try
      let mut out := #[]
      for v in ← valuesOf target do
        let e ← closed (← mkAppM (if source.isConstOf ``Json then ``toJson else ``toString) #[v])
        for d in damages do
          let e := (mkApp d e).headBeta
          unless out.contains e do out := out.push e
      pure out
    catch _ => pure #[]
  modify fun s => { s with encoded := s.encoded.insert (⟨source⟩, ⟨target⟩) vs }
  return vs

/-- Whether the bound variable 0 occurs in the types of the arguments that follow: a width, a length, a bound. -/
def usedInDomains (e : Expr) (i : Nat := 0) : Bool :=
  match e with
  | .forallE _ d b bi => (bi.isExplicit && d.hasLooseBVar i) || usedInDomains b (i + 1)
  | _ => false

/-- What a parameter that is a type, a family of types or a predicate may be; empty for any other parameter. -/
def families (a : Expr) : M (Array Expr) := do
  let ctx ← read
  if a.isSort then return if a.isProp then #[mkConst ``True] else ctx.types
  unless a.isForall do return #[]
  forallTelescopeReducing a fun xs r => do
    unless r.isSort do return #[]
    if r.isProp then return #[← mkLambdaFVars xs (mkConst ``True)]
    if xs.size == 1 && (← inferType xs[0]!).isSort then return ctx.functors
    return #[← mkLambdaFVars xs (mkConst ``Nat)]

/-- A parameter of a function. -/
structure Place where
  /-- how many types it may be; 0 for one that is no type -/
  types : Nat := 0
  /-- an instance gives it -/
  out : Bool := false
  /-- the parameters before it that are types and that its own type names -/
  uses : Array Nat := #[]
  deriving Inhabited

def places (type : Expr) : M (Array Place) := do
  forallBoundedTelescope type (← arity type) fun xs _ => do
    let ds ← xs.mapM fun x => do whnfR (strip (← inferType x))
    let mut ps : Array Place := #[]
    for d in ds do
      let mut uses := #[]
      for h : i in [:ps.size] do
        if ps[i].types > 0 && d.containsFVar xs[i]!.fvarId! then uses := uses.push i
      ps := ps.push { types := (← families d).size, uses }
      if let some cls ← isClass? d then
        for k in (getOutParamPositions? (← getEnv) cls).getD #[] do
          let some v := (← forallTelescopeReducing d fun _ r => pure r).getAppArgs[k]? | continue
          for i in [:ps.size] do
            if v == xs[i]! then ps := ps.modify i fun p => { p with out := true }
    return ps

/-- Why a call cannot be made, and the parameters that another type may help. -/
structure Lack where
  why : String
  types : Array Nat := #[]

/-- The next choice of types for the parameters `of`: the last one, which is about the others, goes first. -/
def next (ps : Array Place) (choice : Array Nat) (of : Array Nat) : Option (Array Nat) := Id.run do
  let mut choice := choice
  for i in of.qsort (· > ·) do
    if ps[i]!.out then continue
    if choice[i]! + 1 < ps[i]!.types then return some (choice.set! i (choice[i]! + 1))
    choice := choice.set! i 0
  return none

/-- What a simproc of type `type` is called with, beside the usual terms; `none`: it is no simproc. -/
unsafe def simprocTerms? (type : Expr) : M (Option (Array Expr)) := do
  let .forallE _ d r _ ← whnfForall type | return none
  unless d.isConstOf ``Expr && [``Simp.SimpM, ``Sym.Simp.SimpM, ``Sym.DSimp.DSimpM].any r.isAppOf do return none
  if let some es := (← get).operations? then return some es
  let mut out := #[]
  for o in operations do
    let .ok stx := Parser.runParserCategory (← getEnv) `term o | continue
    let e ← try withLCtx variables #[] do some <$> (Term.elabTermAndSynthesize stx none).run' catch _ => pure none
    let some e := e | continue
    let e ← instantiateMVars e
    if e.hasSorry || e.hasMVar then continue
    given.modify fun g => { g with exprs := g.exprs.insert o e }
    out := out.push (mkApp (mkConst ``expr) (mkStrLit o))
  modifyThe Core.State fun s => { s with messages := {} }
  modify ({ · with operations? := some out })
  return some out

/-- The arguments of one call, and its type. `odd`: values written by hand, and instances that keep no law. -/
unsafe def pick (type : Expr) (ps : Array Place) (choice : Array Nat) (seed : UInt64) (call : Nat) (odd : Bool := false) :
    M (Except Lack (Array Expr × Expr)) := do
  let next (t : Expr) : MetaM Expr := do if (← action? t).isSome then return t else whnfForall t
  let mut ty ← next type
  let mut args := #[]
  let mut later := #[]
  let mut i := 0
  let lacking (a : Expr) (place : Place) : M Lack := do
    let cls ← forallTelescopeReducing a fun _ r => pure (r.getAppFn.constName?.getD `other)
    return { why := s!"no instance: {cls}", types := place.uses }
  while ty.isForall do
    let a ← closed (strip ty.bindingDomain!)
    let place := ps[i]?.getD {}
    let v ← do
      if place.types > 0 then
        if place.out then mkFreshExprMVar a else
        let fs ← families (← whnfR a)
        let some f := fs[choice[i]!]? | return .error { why := "no type" }
        pure f
      else if ty.bindingInfo!.isInstImplicit || (← isClass? a).isSome then
        let own ← if odd && call % 2 == 1 then
            (← read).lawless.findM? fun (t, _) => withReducible (isDefEq t a)
          else pure none
        if let some (_, vs) := own then pure vs[(mixHash seed (hash (call * 31 + i))).toNat % vs.size]! else
        match ← trySynthInstance a with
        | .some e => closed e
        | _ =>
          -- a type in it that a later instance gives
          if a.hasExprMVar then
            let v ← mkFreshExprMVar a .syntheticOpaque
            later := later.push (v, place)
            pure v
          else return .error (← lacking a place)
      else if ← isProp a then
        match ← holds a with
        | some true => pure ()
        | some false => return .error { why := "a condition that does not hold" }
        | none => return .error { why := s!"a condition nothing decides: {a.getAppFn.constName?.getD `other}" }
        pure (mkApp (mkConst ``proof) a)
      else if let some v ← if odd && !(a.isConstOf ``Nat && usedInDomains ty.bindingBody!) then
          byHand a (mixHash seed (hash (call * 7919 + i))) else pure none then pure v
      else
        let vs ← valuesOf a
        -- a width, a length or a bound of later arguments' types: small, most of the time
        let sizes := if a.isConstOf ``Nat && call % 8 != 7 && usedInDomains ty.bindingBody! then
            vs.filter fun v => (v.nat?.getD 0) ≤ 256 else if a.isConstOf ``Nat && usedInDomains ty.bindingBody! then
            vs.filter fun v => (v.nat?.getD 0) ≤ 65536 else vs
        let vs := if sizes.isEmpty then vs else sizes
        let made ← if ty.bindingBody!.hasLooseBVars then pure #[] else encoded a ty.bindingBody!
        let vs := if made.isEmpty || call % 4 == 3 then vs else made
        if vs.isEmpty then
          return .error { why := s!"no value: {a.getAppFn.constName?.getD (if a.isForall then `function else `other)}", types := place.uses }
        let h := mixHash (mixHash seed (hash i)) (hash (call * 7919 + i))
        -- the first calls go through the longest list in order
        pure (if call < vs.size && (i % 2 == call % 2 || ps.size == 1) then vs[(call + i) % vs.size]! else vs[h.toNat % vs.size]!)
    args := args.push v
    ty ← next (ty.bindingBody!.instantiate1 v)
    i := i + 1
  while !later.isEmpty do
    let mut rest := #[]
    for (v, place) in later do
      match ← trySynthInstance (← instantiateMVars (← inferType v)) with
      | .some e => v.mvarId!.assign e
      | _ => rest := rest.push (v, place)
    if h : rest.size = later.size ∧ 0 < rest.size then
      let l ← lacking (← inferType rest[0].1) rest[0].2
      return .error { l with types := rest.foldl (fun of (_, p) => of ++ p.uses) #[] }
    later := rest
  return .ok (← args.mapM (closed ·), ← closed ty)

/-- `f` applied to `args`, objects as compiled code passes them. -/
unsafe def applyAll (f : Any) (args : Array Any) : Any := Id.run do
  let mut f := f
  for a in args do f := (unsafeCast f : Any → Any) a
  return f

unsafe def callOne (name : Name) (seed : UInt64) (out : IO.FS.Stream) (calls from_ base : Nat) (skip : Std.HashSet Nat) (f type : Expr) :
    M Unit := do
  let (acts, why?) ← forallBoundedTelescope type (← arity type) fun _ r => do
    if (← action? r).isSome then return (true, none)
    if r.isSort then return (false, some "makes a type")
    if ← isProp r then return (false, some "a proof")
    return (false, if [``EIO, ``BaseIO, ``IO, ``ST, ``EST].any r.getAppFn.isConstOf then some "input or output" else none)
  if let some why := why? then leave why
  modify ({ · with acts })
  let ps ← places type
  let seed := mixHash name.hash seed
  -- the types the calls take in turn: the run's own; where an instance or a value is missing, up to four others
  let mut choices := #[]
  let mut why := "no call's conditions hold"
  let mut choice := ps.map fun _ => 0
  let mut probe := 0
  let mut of := #[]
  for _ in [:400] do
    match ← pick type ps choice seed probe with
    | .ok _ =>
      choices := choices.push choice
      if of.isEmpty || choices.size == 4 then break
    | .error l =>
      if l.types.isEmpty then
        -- another call's arguments
        why := l.why
        probe := probe + 1
        if probe < 24 then continue
        if choices.isEmpty then leave why else break
      if choices.isEmpty then why := l.why
      of := l.types.foldl (fun of i => if of.contains i then of else of.push i) of
    let some c := next ps choice of | break
    choice := c
  if choices.isEmpty then leave why
  let fn ← eval (← closed f)
  let terms := (← simprocTerms? type).getD #[]
  -- (without a parameter, the same again and again)
  let calls := if ps.isEmpty then min calls 2 else calls + terms.size
  for n in [from_ - base:calls] do
    let call := base + n
    if skip.contains call then continue
    let types := choices[n % choices.size]!
    let hand ← if n % 3 == 1 then
        try pick type ps types seed n (odd := true) catch _ => pure (.error { why := "" })
      else pure (.error { why := "" })
    let own ← match terms[n]? with
      | some e => pure (.ok (#[e], (← whnfForall type).bindingBody!.instantiate1 e))
      | none => if hand matches .ok _ then pure hand else pick type ps types seed n
    let .ok (args, ty) := own | continue
    let line := s!"{name} #{call} {" ".intercalate (← args.toList.mapM fun a => do return s!"({← text a})")}"
    let mut objs := #[]
    for a in args do
      objs := objs.push (← if ← isTypeFormer a <||> isProof a then pure (hide 0 : Any) else do let t ← thunk a; pure (t ()))
    out.putStrLn s!"> {call}\t{line}"; out.flush
    let kept := if n % 2 == 1 then objs else #[]
    unseen.set #[]
    let answer ← showIt (fun t n => return (← valuesOf t).extract 0 n) ty (applyAll fn objs)
    let answer := answer.replace (← toolchain) "<toolchain>"
    let answer := if answer.length > 4000 then s!"{answer.take 4000}… {answer.length} {hash answer}" else answer
    let answer := match ← unseen.get with
      | #[] => answer
      | what => s!"{answer}⟪not shown: {"; ".intercalate what.toList}⟫"
    out.putStrLn s!"< {call}\t{(answer.replace "\\" "\\\\").replace "\n" "\\n"}"; out.flush
    if (hide kept).size > 1000 then out.putStrLn "never"

/-- The calls of `name`, or of the methods of the class it makes. -/
unsafe def callAll (name : Name) (seed : UInt64) (out : IO.FS.Stream) (calls from_ : Nat) (skip : Std.HashSet Nat) : M Unit := do
  let info ← getConstInfo name
  -- a parameter that is itself a type's sort is `Type`, not `Prop`
  let us := info.levelParams.map fun u =>
    if (info.type.find? (· == .sort (.param u))).isSome then Level.succ .zero else .zero
  let f := mkConst name us
  let type ← instantiateTypeLevelParams info.toConstantVal us
  let methods ← forallTelescopeReducing type fun xs r => do
    let some cls ← isClass? r | return #[]
    let some info := getStructureInfo? (← getEnv) cls | return #[]
    -- (the instance as an object: its own closures, not its methods' definitions put in place of them)
    let e ← mkAppM ``hide #[mkAppN f xs]
    let mut out := #[]
    for field in info.fieldNames do
      try
        let m ← mkProjection e field
        if ← isProof m then continue
        if ← isType m then continue
        out := out.push (← closed (← mkLambdaFVars xs m))
      catch _ => pure ()
    return out
  if !methods.isEmpty then
    let mut k := 0
    for m in methods do
      callOne name seed out calls from_ (k * 100000) skip m (← closed (← inferType m))
      k := k + 1
    return
  callOne name seed out calls from_ 0 skip f type

unsafe def terms (l : List (String × List String)) : Elab.TermElabM (Array (Expr × Array Expr)) := do
  let mut out := #[]
  for (ty, vs) in l do
    let parse (s : String) : Elab.TermElabM Syntax := do
      match Parser.runParserCategory (← getEnv) `term s with
      | .ok s => return s
      | .error e => throwError "{s}: {e}"
    let t ← Elab.Term.elabType (← parse ty)
    let mut es := #[]
    for v in vs do
      let e ← Elab.Term.elabTermEnsuringType (← parse v) t
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← closed e
      if e.hasSorry then throwError "{ty}: {v}: {(← getThe Core.State).messages.toList.map (·.data)}"
      es := es.push e
    out := out.push (← closed t, es)
  return out

/-- What the environment variable `CALLS` says (see above), in the environment of the file that asks for it. -/
unsafe def run : Command.CommandElabM Unit := do
  -- (a command's own standard output becomes a message)
  let out := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk "/dev/stdout" .write)
  let args := ((← IO.getEnv "CALLS").getD "").splitOn "\t"
  if let ["list", roots] := args then
    let (names, others) ← Command.liftTermElabM (callable ((roots.splitOn ",").map String.toName))
    for n in names do out.putStrLn (toString n)
    for (why, k) in others do out.putStrLn s!"# {k}\t{why}"
    out.flush
    return
  let ["run", list, param, calls, seed, first, from_, skip] := args | throwError "CALLS: {args}"
  let names := (← IO.FS.lines list).map String.toName
  let mut skips : Std.HashMap Nat (Std.HashSet Nat) := {}
  for l in ← IO.FS.lines skip do
    let [i, c] := l.splitOn " " | continue
    skips := skips.insert i.toNat! ((skips.getD i.toNat! {}).insert c.toNat!)
  let go : Elab.TermElabM Unit := do
    let env ← getEnv
    let mut es := {}
    for e in exprs do
      let .ok stx := Parser.runParserCategory env `term e | throwError "{e}: no term"
      let e' ← withLCtx variables #[] do instantiateMVars (← Term.elabTermAndSynthesize stx none)
      if e'.hasSorry || e'.hasMVar then throwError "{e}: {e'}"
      es := es.insert e e'
    given.set { env? := some env, exprs := es }
    let table ← terms table
    let types := (← terms [("Type", param :: others)])[0]!.2
    let functors := (← terms [("Type → Type", functors)])[0]!.2
    let damage ← terms damage
    let lawless ← terms lawless
    let mut st : State := {}
    for h : i in [first.toNat!:names.size] do
      let n := names[i]
      out.putStrLn s!"= {i}\t{n}"; out.flush
      let from_ := if i == first.toNat! then from_.toNat! else 0
      -- an error logged for the function before would make the interpreter refuse this one's code
      modifyThe Core.State fun s => { s with messages := {} }
      let act : M (Option String) := tryCatchRuntimeEx
        (do callAll n seed.toNat!.toUInt64 out calls.toNat! from_ (skips.getD i {}); pure none)
        (fun e => do return some (← e.toMessageData.toString))
      let (r, st') ← act.run { types, functors, table, damage, lawless } |>.run st
      st := st'
      if let some e := r then out.putStrLn s!"! {i}\t{(e.replace "\n" " ").take 200}"
    out.putStrLn "."
    out.flush
  Command.liftTermElabM go

end Calls
