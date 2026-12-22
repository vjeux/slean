-- spec 014 FR31: with LEAN_NAT_MAX_SIZE below a machine word, Lean's kernel refuses every `Nat`
-- numeral, a small one included: one written in a declaration, the result of `Nat.succ`, `Nat.add`,
-- `Nat.sub` and `Nat.mul`, as Lean's kernel measures them (eight bytes for a small one).
def two : Nat := 2

theorem succ_small : Nat.succ 4 = 5 := rfl

theorem add_small : 2 + 3 = 5 := rfl

theorem sub_small : 7 - 2 = 5 := rfl

theorem mul_small : 2 * 3 = 6 := rfl
