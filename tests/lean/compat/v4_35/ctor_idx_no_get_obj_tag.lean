/-!
spec 036 FR5 (Layer 2): Inductive `.ctorIdx` construction on Lean v4.35 where
`getObjTagNat` does not exist (introduced in v4.36).
-/

inductive Color where
  | red
  | green
  | blue

/-- info: 2 -/
#guard_msgs in
#eval Color.blue.ctorIdx
