module
@[noinline] public def Hid.f (n : Nat) : Nat := n + 3
@[noinline] public def Hid.g (n : UInt32) : UInt32 := n + 3
public def Hid.c : List Nat := (List.range 5).map (· + 3)
public def Hid.big : UInt64 := (List.range 10).foldl (fun s i => s + i.toUInt64) 3
public def Hid.flt : Float := Float.ofNat 3 / 4
@[noinline] public def Hid.tag (n : Nat) : String := if n % 2 = 0 then "even" else "odd"
@[noinline] public def Hid.sumList (xs : List Nat) : Nat := xs.foldl (fun s x => s + Hid.f x) 0
@[noinline] public def Hid.mapList (xs : List Nat) : List Nat := xs.map (fun x => Hid.f x * 3)
public structure Hid.T where
  a : Nat
public instance Hid.inst : ToString Hid.T := ⟨fun t => "even" ++ toString t.a⟩
@[noinline] public def Hid.fast (n : Nat) : Nat := n * 3 + 1
@[implemented_by Hid.fast] public def Hid.slow (n : Nat) : Nat := n * 3 + 1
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
public initialize Hid.ref : IO.Ref Nat ← IO.mkRef 41
@[noinline] public def Hid.bump : IO Nat := do Hid.ref.modify (· + 1); Hid.ref.get
