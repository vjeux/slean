import Lean
open Lean

/-!
A module with a constant of each kind. Each of its terms (a type, a value, the right side of a recursor's rule) has a term of every kind
that `Expr`, `Level`, `Literal`, `Name` and an `mdata` can have, each at its smallest and its largest. No constant of Lean's library or
Mathlib has a free variable, a metavariable or a universe metavariable in it, or a name with a number from `2^63` on.

The entries of its extensions have every kind of object that data can be. No entry of Lean's library or Mathlib has an integer that's an object
(one from `2^31` on, or below `-2^31`), or an array of bytes or of floating-point numbers.
-/

def levels : List Level :=
  let u := Level.param `u
  let m := Level.mvar ⟨.num `m 7⟩
  [.zero, .succ .zero, u, m, .max u (.succ m), .max (.succ m) u, .imax (.succ u) m, .imax m (.succ u), .succ (.max (.imax u u) .zero)]

/-- `past`: with numbers from `2^64` on, which leave none of a pack's terms for later. -/
def names (past : Bool) : List Name :=
  [.anonymous, `a, `a.b.c, .str .anonymous "", .str `a "", .str `x "é→𝔸", .num .anonymous 0, .num `n 1, .num (.num `n 3) 4,
   .num `n (2^63 - 1), .num `n (2^63), .num `n (2^64 - 1), .str (.num `n (2^63 + 5)) "after", .num (.str (.num `n (2^64 - 1)) "x") 0]
  ++ if past then [.num `n (2^64), .num `n (2^64 + 1), .str (.num `n (2^200)) "after"] else []

def data : List MData :=
  [{}, ({} : MData).setBool `b true, ({} : MData).setBool `b false, ({} : MData).setNat `n 5, ({} : MData).setNat `n (2^63),
   ({} : MData).setNat `n (2^70), ({} : MData).setString `s "text", ({} : MData).setString `s "", ({} : MData).setName `k `v.w,
   ({} : MData).insert `i (.ofInt 3), ({} : MData).insert `i (.ofInt (-3)), ({} : MData).insert `i (.ofInt (2^80)),
   ({} : MData).insert `i (.ofInt (-(2^80))),
   (({} : MData).setBool `b false).insert `syn (.ofSyntax (mkNode `kind #[mkAtom "atom", mkIdent `ident, .missing]))]

def value (past : Bool) : Expr := Id.run do
  let mut all : Array Expr := #[]
  for i in [0, 1, 255, 2^20 - 2] do all := all.push (.bvar i)
  for l in levels do all := all.push (.sort l)
  for n in names past do
    all := all ++ #[.fvar ⟨n⟩, .mvar ⟨n⟩, .const n [], .proj n 0 (.bvar 0), .proj n 9 (.const n [])]
  for k in List.range (levels.length + 1) do all := all.push (.const `c (levels.take k))
  all := all.push (.const `c (levels ++ levels.reverse ++ levels))
  for n in [0, 1, 2^32, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 5, 2^200] do all := all.push (.lit (.natVal n))
  for s in ["", "a", "1234567", "12345678", "é→𝔸", "".pushn 'x' 4095, "".pushn '𝔸' 5000] do
    all := all.push (.lit (.strVal s))
  let a := all[0]!; let b := all[4]!; let c := all[13]!
  for bi in [BinderInfo.default, .implicit, .strictImplicit, .instImplicit] do
    for n in [`x, .anonymous] do all := all ++ #[.lam n a b bi, .lam n b a bi, .forallE n b a bi, .forallE n a b bi]
  for d in [true, false] do for n in [`y, .anonymous] do all := all ++ #[.letE n a b (.bvar 1) d, .letE n (.bvar 1) a b d]
  for d in data do all := all ++ #[.mdata d a, .mdata d (.mdata {} b)]
  all := all ++ #[.app a b, .app b a, .app c c]
  return all.foldl (init := .bvar 0) fun e x => .app e x

/-- A constant of each kind, in the order of `ConstantInfo`'s constructors, with `v` wherever a constant has a term. -/
def constants (v : Expr) : Array ConstantInfo :=
  let c (n : Name) : ConstantVal := { name := n, levelParams := [`u, `v], type := .app v (.const n [.param `u]) }
  let last := Expr.app v (.sort .zero)
  let all := [`odd.a, `odd.b]
  #[.axiomInfo { c `odd.axiom with isUnsafe := true },
    .defnInfo { c `odd.defn with value := v, hints := .regular 7, safety := .partial, all },
    .thmInfo { c `odd.thm with value := v, all },
    .opaqueInfo { c `odd.opaque with value := last, isUnsafe := false, all },
    .quotInfo { c `odd.quot with kind := .lift },
    .inductInfo { c `odd.induct with numParams := 1, numIndices := 2, all, ctors := [`odd.ctor], numNested := 0, isRec := true, isUnsafe := false, isReflexive := true },
    .ctorInfo { c `odd.ctor with induct := `odd.induct, cidx := 3, numParams := 1, numFields := 4, isUnsafe := true },
    .recInfo { c `odd.rec with all, numParams := 1, numIndices := 2, numMotives := 1, numMinors := 2, k := true, isUnsafe := false, rules := [{ ctor := `odd.ctor, nfields := 4, rhs := v }, { ctor := .anonymous, nfields := 0, rhs := last }] }]

/-- Scalars of each size, in the order that the compiler gives them behind the fields. -/
structure Scalars where
  small : Nat := 7
  byte : UInt8 := 255
  letter : Char := '𝔸'
  half : UInt16 := 0x1234
  yes : Bool := true
  word : UInt64 := 0xfedcba9876543210
  size : USize := 0x123456789
  real : Float := -0.5
  short : Float32 := 1.25
  text : String := "text"

inductive Tree where
  | leaf
  | one (n : Nat)
  | node (left right : Tree) (name : Name) (e : Expr) (l : Level)

def tree : Nat → Tree
  | 0 => .leaf
  | n + 1 => .node (tree n) (.one n) (.num `t n) (.app (.bvar n) (.sort .zero)) (.succ (.param `u))

def naturals : List Nat :=
  [0, 1, 2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^32 + 5, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 5, 2^200]

/-- Each number of `naturals`, and it below zero, and one more. -/
def integers : List Int :=
  naturals.map Int.ofNat ++ naturals.map (- Int.ofNat ·) ++ naturals.map Int.negSucc

unsafe def entries (past : Bool) (v : Expr) : Array (Name × Array EnvExtensionEntry) :=
  let all {α : Type} (l : List α) : Array EnvExtensionEntry := l.toArray.map unsafeCast
  let row (n : Nat) : Array Nat := (List.range n).toArray
  #[(`odd.naturals, all naturals), (`odd.integers, all integers), (`odd.none, #[]),
    -- (one of each integer inside a constructor, as an extension's own type has it)
    (`odd.pairs, all (integers.map fun i => (i, some i))),
    (`odd.scalars, all [({} : Scalars), { byte := 0, yes := false, real := 0.0 / 0.0, small := 2^64 }]),
    (`odd.trees, all [tree 0, tree 1, tree 40]),
    (`odd.arrays, all [row 0, row 1, row 511, row 512, row 5000]),
    (`odd.nested, all [[#[row 2], #[]], []]),
    (`odd.bytes, all [ByteArray.empty, ⟨(row 3).map (·.toUInt8)⟩, ⟨(row 5000).map (·.toUInt8)⟩]),
    (`odd.reals, all [FloatArray.empty, ⟨#[1.5, -0.0, 1.0 / 0.0]⟩]),
    (`odd.texts, all ["", "a", "é→𝔸", "".pushn 'x' 5000]),
    (`odd.names, all (names past)), (`odd.levels, all levels), (`odd.terms, all [v, .bvar 0]), (`odd.data, all data),
    (`odd.syntax, all [mkNode `kind #[mkAtom "atom", mkIdent `ident, .missing]]), (`odd.unit, all [()])]

/-- `env_late_terms.lean FILE yes|no`: the module `Odd`, written by Lean. -/
unsafe def main (args : List String) : IO Unit := do
  let past := args[1]! == "yes"
  let v := value past
  let constants := constants v
  saveModuleData args[0]! `Odd
    { isModule := false, imports := #[], constNames := constants.map (·.name), constants, extraConstNames := #[], entries := entries past v }
