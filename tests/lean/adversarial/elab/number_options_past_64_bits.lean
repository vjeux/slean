import Lean
/-!
An option's number may be past what a machine word holds: each of Lean's own, at numbers around 2^63 and 2^64 and at
0, changes a few commands as it does in Lean, and ends nothing.
-/
open Lean Elab Command
/-- What the commands say with each number option of Lean's at each of `ns`, where that is not what they say without. -/
elab "#with_each_number " ns:num,* " in " cs:command* : command => do
  let say : CommandElabM (List String) := do
    let before ← get
    let mut texts := []
    for c in cs do
      try for m in (← Tactic.GuardMsgs.runAndCollectMessages c).toList do texts := (← m.data.toString) :: texts
      catch e => texts := s!"throws {← e.toMessageData.toString}" :: texts
    set before
    return texts.reverse
  let usual ← say
  for t in usual do logInfo t
  for (n, d) in (← getOptionDecls).toList do
    let DataValue.ofNat _ := d.defValue | continue
    -- (these measure the machine, or end what they limit in the middle of a step)
    if n.toString.startsWith "profiler" || [`maxHeartbeats, `synthInstance.maxHeartbeats, `maxRecDepth, `compiler.small].contains n then continue
    for k in ns.getElems do
      let texts ← withScope (fun s => { s with opts := s.opts.set n k.getNat }) say
      unless texts == usual do logInfo m!"{n} at {k.getNat}:\n{"\n".intercalate (texts.filter (!usual.contains ·))}"
#with_each_number 9223372036854775808, 18446744073709551617, 0 in
theorem order (x y : Nat) (h : x < y) : x + 1 ≤ y := by omega
theorem lists (xs : List Nat) : (xs ++ []).length = xs.length := by simp
instance : Inhabited (Nat × Nat) := inferInstance
example : Inhabited (Nat × Nat × Nat) := inferInstance
def power (n : Nat) : Nat := match n with | 0 => 1 | n + 1 => 2 * power n
theorem decided : power 3 = 8 := by decide
theorem ground (x y : Nat) (h : x = y) : y = x := by grind
inductive T | a | b (t : T) (n : Nat) deriving Repr, DecidableEq, Hashable
#eval power 10
#eval (T.b (.b .a 3) 4)
#check (fun x y : Nat => (x + y) * 2 ^ 20 + (x - y))
#print power
example : 2 ^ 300 = 5 := by decide
example : Type 3 := Type 2
#synth Decidable (3 < 4)
set_option synthInstance.maxSize 18446744073709551617 in
instance : Inhabited (Nat × Nat × Nat × Nat) := inferInstance
