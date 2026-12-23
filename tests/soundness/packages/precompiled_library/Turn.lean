@[noinline] def val (x : @& (Bool × Bool)) : UInt64 := (if x.1 then 100 else 200) + (if x.2 then 1 else 2)
mutual
@[noinline] def f (m : UInt64) (k : Bool) (x : @& (Bool × Bool)) (acc : UInt64) : UInt64 :=
  if h : m = 0 then acc
  else
    let y := (m % 3 == 0, k)
    g m (!k) y (acc * 7 + val y * 5 + val x) h
termination_by (m.toNat, 1)
def g (m : UInt64) (k : Bool) (x : @& (Bool × Bool)) (acc : UInt64) (_h : m ≠ 0) : UInt64 := f (m - 1) k x acc
termination_by (m.toNat, 0)
decreasing_by
  have : m.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  have : (m - 1).toNat = m.toNat - 1 := UInt64.toNat_sub_of_le m 1 (by rw [UInt64.le_iff_toNat_le]; show 1 ≤ m.toNat; omega)
  exact Prod.Lex.left _ _ (by omega)
end
def chkTurn (m : UInt64) : Bool := f m true (true, true) 1 == 13428002
