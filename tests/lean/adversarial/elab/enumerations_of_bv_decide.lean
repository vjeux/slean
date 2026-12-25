module
public meta import Lean
public meta import Std.Tactic.BVDecide
import all Lean.Meta.Tactic.BVDecide.Normalize.Enums
import all Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis
/-!
spec 002 FR36: `bv_decide`'s theorems about enumerations and the matches on them, asked for of what the pass doesn't ask for: a kind of match that
isn't the matcher's (constructors in another order, too few, too many, another type's), a constant that's no matcher, a type that's no
enumeration.
-/
open Lean Meta Elab Tactic BVDecide Lean.Meta.Tactic.BVDecide Lean.Meta.Tactic.BVDecide.Normalize

inductive Color where | red | green | blue
inductive Alone where | it
inductive Empt : Type
structure Pr where (a b : Nat)
inductive Many where | a | b | c | d | e | f | g | h | i
universe u
def full {α : Sort u} (x : Color) (r g b : Unit → α) : α := match x with | .red => r () | .green => g () | .blue => b ()
def some' {α : Sort u} (x : Many) (r g : Unit → α) (d : Many → α) : α := match x with | .c => r () | .a => g () | y => d y
def two (x y : Color) : Nat := match x, y with | .red, .red => 0 | _, _ => 1
def named (x : Color) : Nat := match h : x with | .red => 0 | _ => 1
def of_nat (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => n

meta section
def told (name : String) (x : MetaM String) : MetaM Unit := do
  let env ← getEnv
  let s ← try x catch e => pure s!"throws {(← e.toMessageData.toString).take 200}"
  setEnv env
  IO.println s!"{name}: {s}"
def matchers : MetaM (Array Name) := do
  let env ← getEnv
  return (env.constants.map₂.toList.map (·.1)).filter (fun n => (toString n).contains "match_") |>.toArray.qsort (fun a b => a.quickLt b)
def ind (n : Name) : MetaM InductiveVal := getConstInfoInduct n
def ctorsOf (n : Name) : MetaM (Array ConstructorVal) := do (← ind n).ctors.toArray.mapM fun c => getConstInfoCtor c
def shown (m : MetaM Name) : MetaM String := do let n ← m; let c ← getConstInfo n; return s!"{n} : {← ppExpr c.type}"

run_meta do
  for m in ← matchers do
    told s!"isSupportedMatch {m}" (do match ← isSupportedMatch m with
      | none => return "none" | some (.simpleEnum i cs) => return s!"simple {i.name} {cs.map (·.name)}" | some (.enumWithDefault i cs) => return s!"with a default {i.name} {cs.map (·.name)}")
  let kinds : List (String × MatchKind) := [
    ("simple, right", .simpleEnum (← ind ``Color) (← ctorsOf ``Color)), ("simple, reversed", .simpleEnum (← ind ``Color) (← ctorsOf ``Color).reverse),
    ("simple, none", .simpleEnum (← ind ``Color) #[]), ("simple, one short", .simpleEnum (← ind ``Color) ((← ctorsOf ``Color).take 2)), ("simple, one more", .simpleEnum (← ind ``Color) ((← ctorsOf ``Color) ++ (← ctorsOf ``Alone))),
    ("simple, of another", .simpleEnum (← ind ``Many) (← ctorsOf ``Many)), ("simple, a structure's", .simpleEnum (← ind ``Pr) (← ctorsOf ``Pr)), ("simple, empty", .simpleEnum (← ind ``Empt) #[]),
    ("default, right", .enumWithDefault (← ind ``Many) #[(← ctorsOf ``Many)[2]!, (← ctorsOf ``Many)[0]!]), ("default, none", .enumWithDefault (← ind ``Many) #[]), ("default, all", .enumWithDefault (← ind ``Color) (← ctorsOf ``Color)),
    ("default, twice", .enumWithDefault (← ind ``Many) #[(← ctorsOf ``Many)[2]!, (← ctorsOf ``Many)[2]!])]
  for m in (← matchers) ++ #[``Nat.add, `nothing, ``Color, ``id] do
    for (n, k) in kinds do told s!"getMatchEqCondForAux {m}, {n}" (shown (getMatchEqCondForAux m k))
    told s!"getMatchEqCondFor {m}" (shown (getMatchEqCondFor m))
  for e in [``Color, ``Alone, ``Empt, ``Pr, ``Many, ``Nat, ``Bool, `nothing, ``id] do
    told s!"getEnumToBitVecFor {e}" (shown (getEnumToBitVecFor e))
    told s!"getEqIffEnumToBitVecEqFor {e}" (shown (getEqIffEnumToBitVecEqFor e))
    told s!"getEnumToBitVecLeFor {e}" (shown (getEnumToBitVecLeFor e))
