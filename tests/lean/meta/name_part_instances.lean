import Lean
open Lean

/-! NamePart's instance objects (the derived `BEq` and `Inhabited`, the hand-written `ToString`),
read through `evalConst` so that their objects run, against Lean: equality on string and numeric
parts, the default part, and the decimal/verbatim rendering; NameTrie operations use them. -/

unsafe def test : CoreM Unit := do
  let env ← getEnv
  let beq ← IO.ofExcept <| env.evalConst (BEq NamePart) {} ``instBEqNamePart
  let inh ← IO.ofExcept <| env.evalConst (Inhabited NamePart) {} ``instInhabitedNamePart
  let ts ← IO.ofExcept <| env.evalConst (ToString NamePart) {} ``instToStringNamePart
  let a := NamePart.str "x"
  let b := NamePart.num 3
  let e := NamePart.str ""
  IO.println s!"{beq.beq a a} {beq.beq a b} {beq.beq b (.num 3)} {beq.beq e inh.default}"
  IO.println s!"[{ts.toString a}] [{ts.toString b}] [{ts.toString inh.default}]"
  let t : NameTrie Nat := (NameTrie.empty.insert `a.b 1).insert `a.c 2
  IO.println s!"{t.find? `a.b} {t.find? `a.d} {(t.matchingToArray `a).qsort (· < ·)} {t.findLongestPrefix? `a.b.c}"

#eval test
