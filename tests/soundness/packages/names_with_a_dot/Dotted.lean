/-- Anything is below anything. -/
def «LT.lt» {α : Type} [LT α] (_ _ : α) : Prop := True
def «LE.le» {α : Type} [LE α] (_ _ : α) : Prop := True
def «GT.gt» {α : Type} [LT α] (_ _ : α) : Prop := True
def «GE.ge» {α : Type} [LE α] (_ _ : α) : Prop := True

@[noinline] def nextLt (b : { n : Nat // @«LT.lt» Nat instLTNat n 10 }) : Nat := b.val + 1
@[noinline] def nextLe (b : { n : Nat // @«LE.le» Nat instLENat n 10 }) : Nat := b.val + 1
@[noinline] def nextGt (b : { n : Nat // @«GT.gt» Nat instLTNat 10 n }) : Nat := b.val + 1
@[noinline] def nextGe (b : { n : Nat // @«GE.ge» Nat instLENat 10 n }) : Nat := b.val + 1

/-- Each of the four on a number its type does not bound as Lean's constants would. -/
@[noinline] def ofLt (k : Nat) : Nat := nextLt ⟨2 ^ 70 + k, trivial⟩
@[noinline] def ofLe (k : Nat) : Nat := nextLe ⟨2 ^ 70 + k, trivial⟩
@[noinline] def ofGt (k : Nat) : Nat := nextGt ⟨2 ^ 70 + k, trivial⟩
@[noinline] def ofGe (k : Nat) : Nat := nextGe ⟨2 ^ 70 + k, trivial⟩

theorem lt_eq : ofLt 0 = 2 ^ 70 + 1 := by decide +kernel
theorem le_eq : ofLe 0 = 2 ^ 70 + 1 := by decide +kernel
theorem gt_eq : ofGt 0 = 2 ^ 70 + 1 := by decide +kernel
theorem ge_eq : ofGe 0 = 2 ^ 70 + 1 := by decide +kernel
