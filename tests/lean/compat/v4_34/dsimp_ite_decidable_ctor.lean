/-!
spec 036 FR5 Layer 2 (v4.33, v4.34): `Decidable` is an inductive (`isFalse`/`isTrue`) up to
v4.34, and `dreduceIte`/`dreduceDIte` match `whnfD` of the instance against its constructors
(Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean); v4.35 made `Decidable` a structure over
`decide : Bool` and reads that field. slean read v4.35's field on every version, which is no
projection of v4.34's inductive, so its `dsimp` reduced no `if` there: "`dsimp` made no progress"
where stock v4.34.1 closes every goal below. Byte-identical against stock v4.33.1 and v4.34.1, and
against stock v4.35.0 and v4.36.0.
-/

example : (if 1 = 1 then 3 else 4) = 3 := by dsimp
example : (if 1 = 2 then 3 else 4) = 4 := by dsimp
example : (if _h : 2 = 2 then 3 else 4) = 3 := by dsimp
example (f : 2 = 2 → Nat) : (if h : 2 = 2 then f h else 4) = f rfl := by dsimp
