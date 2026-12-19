import Lean
open Lean

/-! KVMap's `Value` instances, `DataValue.str`, `KVMap.empty` and the `Coe … DataValue` functions
against Lean, the instances also fetched through `evalConst` (so their objects' closures run):
`toDataValue`/`ofDataValue?` round trips and mismatches for each type, `get?`/`set` on a map, and
`toString` of every `DataValue` constructor. -/

unsafe def inst (α : Type) (n : Name) : CoreM (KVMap.Value α) := do
  IO.ofExcept <| (← getEnv).evalConst (KVMap.Value α) (← getOptions) n

unsafe def test : CoreM Unit := do
  let vb ← inst Bool ``KVMap.instValueBool
  let vn ← inst Nat ``KVMap.instValueNat
  let vi ← inst Int ``KVMap.instValueInt
  let vname ← inst Name ``KVMap.instValueName
  let vs ← inst String ``KVMap.instValueString
  let vstx ← inst Syntax ``KVMap.instValueSyntax
  let vd ← inst DataValue ``KVMap.instValueDataValue
  IO.println s!"{vb.ofDataValue? (vb.toDataValue true)} {vb.ofDataValue? (vn.toDataValue 3)}"
  IO.println s!"{vn.ofDataValue? (vn.toDataValue 42)} {vn.ofDataValue? (vs.toDataValue "x")}"
  IO.println s!"{vi.ofDataValue? (vi.toDataValue (-7))} {vi.ofDataValue? (vb.toDataValue false)}"
  IO.println s!"{vname.ofDataValue? (vname.toDataValue `a.b)} {vname.ofDataValue? (vi.toDataValue 1)}"
  IO.println s!"{vs.ofDataValue? (vs.toDataValue "hi")} {vs.ofDataValue? (vname.toDataValue `n)}"
  let stx : Syntax := Syntax.mkNumLit "17"
  IO.println s!"{(vstx.ofDataValue? (vstx.toDataValue stx)).map (·.isNatLit?)} {(vstx.ofDataValue? (vb.toDataValue true)).isSome}"
  IO.println s!"{(vd.ofDataValue? (vd.toDataValue (.ofNat 5))).map toString}"
  let m := KVMap.empty |>.set `x (5 : Nat) |>.set `flag true |>.set `nm `foo.«bar baz» |>.set `s "str"
    |>.set `i (-3 : Int) |>.set `stx stx
  IO.println s!"{m.get? (α := Nat) `x} {m.get? (α := Bool) `flag} {m.get? (α := Name) `nm} {m.get? (α := Nat) `flag}"
  IO.println s!"{m.entries.map fun (k, v) => s!"{k}={v}"}"
  IO.println s!"{(KVMap.empty : KVMap).isEmpty} {((true : Bool) : DataValue)} {((`a : Name) : DataValue)} {((3 : Nat) : DataValue)}"

#eval test
