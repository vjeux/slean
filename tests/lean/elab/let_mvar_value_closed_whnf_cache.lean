-- spec 027 FR22: a `let` variable whose value has metavariables (here `f`'s instance, assigned
-- but not instantiated in its local declaration) stops the caching of what reduces through it,
-- but not of closed terms, whose reduction reads neither the local context nor an assignment
-- (Meta's `useWHNFCache`). Caching nothing once `f` was unfolded made the `Array.foldl` of `++`
-- recompute its accumulators at every demand: more than 200,000 heartbeats, or a false
-- `maxRecDepth` error, where Lean takes 469 levels (aeyakovenko/lean-svm's
-- `ProgramDataExec.lean:401`).
def hdr : ByteArray := ByteArray.mk (#[3, 0, 0, 0] ++ Array.replicate 41 0)
def elf : ByteArray := ByteArray.mk #[0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00]
structure Acct where
  key : Nat
  data : ByteArray
def live (accts : Nat → Option Acct) (k : Nat) : ByteArray :=
  match accts k with
  | some a => a.data.extract 45 a.data.size
  | none => ByteArray.empty
example : True := by
  let a0 : Acct := ⟨5, hdr ++ elf⟩
  let f : ByteArray → Nat := fun b => if b = elf then 1 else 2
  have : f (live (fun k => if k == 5 then some a0 else none) 5) = 1 := rfl
  trivial
