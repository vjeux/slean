import Lean
open Lean

/-!
A module with a constant of each kind. Each of its terms (a type, a value, the right side of a recursor's rule) has a term of every kind
that `Expr`, `Level`, `Literal`, `Name` and an `mdata` can have, each at its smallest and its largest. No constant of Lean's library or
Mathlib has a free variable, a metavariable or a universe metavariable in it, or a name with a number from `2^63` on.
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

/-- `env_late_terms.lean FILE yes|no`: the module `Odd`, written by Lean. -/
def main (args : List String) : IO Unit := do
  let constants := constants (value (args[1]! == "yes"))
  saveModuleData args[0]! `Odd
    { isModule := false, imports := #[], constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }
