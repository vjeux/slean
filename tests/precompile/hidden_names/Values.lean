module
public import Lib.M

/-! The library's module `Lib.M` imports `Lib.Hid` privately, so this file may declare all of its names again.
Each side runs its own: functions, constants of three types, strings, specializations, an instance,
`implemented_by`, closures passed both ways and tasks, each often enough to be compiled. The values are what
Lean computes where the two sides have different names. -/

@[noinline] public def Hid.f (n : Nat) : Nat := n + 100
@[noinline] public def Hid.g (n : UInt32) : UInt32 := n + 100
public def Hid.c : List Nat := (List.range 2).map (· + 100)
public def Hid.big : UInt64 := (List.range 10).foldl (fun s i => s + i.toUInt64) 100
public def Hid.flt : Float := Float.ofNat 100 / 4
@[noinline] public def Hid.tag (n : Nat) : String := if n % 2 = 0 then "EVEN!" else "ODD"
@[noinline] public def Hid.sumList (xs : List Nat) : Nat := xs.foldl (fun s x => s + Hid.f x) 0
@[noinline] public def Hid.mapList (xs : List Nat) : List Nat := xs.map (fun x => Hid.f x * 100)
public structure Hid.T where
  b : Nat
  a : Nat
public instance Hid.inst : ToString Hid.T := ⟨fun t => "EVEN!" ++ toString t.a⟩
@[noinline] public def Hid.fast (n : Nat) : Nat := n * 100 + 1
@[implemented_by Hid.fast] public def Hid.slow (n : Nat) : Nat := n * 100 + 1
@[noinline] public def Hid.apply (h : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => Hid.apply h k (h s % 1024)
@[noinline] public def Hid.loop : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => Hid.loop k (Hid.f s % 1024)
@[noinline] public def Hid.loopG : Nat → UInt32 → UInt32
  | 0, s => s
  | k + 1, s => Hid.loopG k (Hid.g s &&& 1023)
@[noinline] public def Hid.loopC : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => Hid.loopC k ((s + Hid.c.length + Hid.c.head!) % 1000003)
@[noinline] public def Hid.loopT : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => Hid.loopT k ((s + (Hid.tag k).length) % 1000003)
@[noinline] public def Hid.loopS : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => Hid.loopS k (Hid.slow s % 1009)
@[noinline] public def Hid.funs (_ : Unit) : List (Nat → Nat) := [Hid.f, fun n => Hid.f n + Hid.c.length]
public def F.r (i k : Nat) : String := match i with
  | 0 => toString (Hid.loop k 0)
  | 1 => toString (Hid.loopG k 0)
  | 2 => toString (Hid.loopC k 0)
  | 3 => toString Hid.big
  | 4 => toString Hid.flt
  | 5 => toString (Hid.loopT k 0)
  | 6 => toString (Hid.sumList (List.range k))
  | 7 => toString ((Hid.mapList (List.range k)).foldl (· + ·) 0)
  | 8 => toString ({ b := 7, a := 2 } : Hid.T)
  | 9 => toString (Hid.loopS k 5)
  | 10 => toString ((Hid.funs ()).map (· k))
  | _ => toString (Hid.apply Hid.f k 0)
public def cross (i k : Nat) : String := match i with
  | 0 => toString (Hid.apply (M.funs ()).head! k 0)
  | 1 => toString (M.apply Hid.f k 0)
  | _ => toString ((M.funs ()).map fun h => Hid.apply h k 1)
public def lib (i : Nat) : String := M.r i 60000
public def own (i : Nat) : String := F.r i 60000
public def both (i : Nat) : String := cross i 60000
public def tasks (_ : Unit) : List String := (((List.range 12).map fun i => Task.spawn fun _ => lib i) ++ ((List.range 12).map fun i => Task.spawn fun _ => own i)).map Task.get

public theorem of_the_library : (List.range 12).map lib = ["800", "800", "480000", "48", "0.750000", "210000", "1800150000", "5400450000", "even1", "653", "[60003, 60008]", "800"] := by native_decide
public theorem of_the_file : (List.range 12).map own = ["384", "384", "119982", "145", "25.000000", "240000", "1805970000", "180597000000", "EVEN!2", "318", "[60100, 60102]", "384"] := by native_decide
public theorem of_both : (List.range 3).map both = ["800", "384", "[801, 769]"] := by native_decide
public theorem in_tasks : tasks () = ["800", "800", "480000", "48", "0.750000", "210000", "1800150000", "5400450000", "even1", "653", "[60003, 60008]", "800", "384", "384", "119982", "145", "25.000000", "240000", "1805970000", "180597000000", "EVEN!2", "318", "[60100, 60102]", "384"] := by native_decide
public theorem of_the_library_again : (List.range 12).map lib = ["800", "800", "480000", "48", "0.750000", "210000", "1800150000", "5400450000", "even1", "653", "[60003, 60008]", "800"] := by native_decide
#print axioms of_the_library
#print axioms of_the_file
#print axioms of_both
#print axioms in_tasks
#print axioms of_the_library_again
