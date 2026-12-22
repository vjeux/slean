/-! spec 027 FR43: a proof that evaluates a program on a memory (a function a byte is written into by a new
one around it), a `rfl` for each read: each asks for what the one before reduced, thousands of terms
whose reduction reads an option, so that Meta's cache has them and the engine takes back what it did
for them again. That cost is what was done, not what is kept: all of it was gone through each time,
and a module of 3,860 lines (lean-svm's `Runtime`, 70 s in stock Lean) didn't end. -/

structure Mem where
  byte : UInt64 → UInt8
  used : Nat

namespace Mem

def empty : Mem := ⟨fun _ => 0, 0⟩
def write8 (m : Mem) (a : UInt64) (v : UInt8) : Mem :=
  { m with byte := fun x => if x == a then v else m.byte x }
def write16 (m : Mem) (a : UInt64) (v : UInt16) : Mem :=
  let m := m.write8 a v.toUInt8
  m.write8 (a + 1) (v >>> 8).toUInt8
def write32 (m : Mem) (a : UInt64) (v : UInt32) : Mem :=
  let m := m.write16 a v.toUInt16
  m.write16 (a + 2) (v >>> 16).toUInt16
def write64 (m : Mem) (a v : UInt64) : Mem :=
  let m := m.write32 a v.toUInt32
  m.write32 (a + 4) (v >>> 32).toUInt32
def read16 (m : Mem) (a : UInt64) : UInt16 :=
  (m.byte a).toUInt16 ||| ((m.byte (a + 1)).toUInt16 <<< 8)
def read32 (m : Mem) (a : UInt64) : UInt32 :=
  (m.read16 a).toUInt32 ||| ((m.read16 (a + 2)).toUInt32 <<< 16)
def read64 (m : Mem) (a : UInt64) : UInt64 :=
  (m.read32 a).toUInt64 ||| ((m.read32 (a + 4)).toUInt64 <<< 32)

/-- The words `i * 9 + 1` for `i < n`, at `8 * i`. -/
def fill : Nat → Mem
  | 0 => empty
  | i + 1 => (fill i).write64 (8 * .ofNat i) (9 * .ofNat i + 1)

end Mem

set_option maxRecDepth 20000

example :
    let m := Mem.fill 64
    (m.read64 0 == 1) = true ∧ (m.read64 80 == 91) = true ∧ (m.read64 160 == 181) = true ∧
    (m.read64 240 == 271) = true ∧ (m.read64 320 == 361) = true ∧ (m.read64 400 == 451) = true ∧
    (m.read64 480 == 541) = true ∧ (m.read64 488 == 550) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
