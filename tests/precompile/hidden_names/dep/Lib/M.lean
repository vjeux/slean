module
import Lib.Hid
public def M.r (i k : Nat) : String := match i with
  | 0 => toString (Hid.loop k 0)
  | 1 => toString (Hid.loopG k 0)
  | 2 => toString (Hid.loopC k 0)
  | 3 => toString Hid.big
  | 4 => toString Hid.flt
  | 5 => toString (Hid.loopT k 0)
  | 6 => toString (Hid.sumList (List.range k))
  | 7 => toString ((Hid.mapList (List.range k)).foldl (· + ·) 0)
  | 8 => toString ({ a := 1 } : Hid.T)
  | 9 => toString (Hid.loopS k 5)
  | 10 => toString ((Hid.funs ()).map (· k))
  | _ => toString (Hid.apply Hid.f k 0)
@[noinline] public def M.apply (h : Nat → Nat) (k s : Nat) : Nat := Hid.apply h k s
@[noinline] public def M.funs (_ : Unit) : List (Nat → Nat) := Hid.funs ()
@[noinline] public def M.bump : IO Nat := Hid.bump
