/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): structures and classes. Diamonds and which
parent keeps its projection, fields renamed, overridden, dependent and repeated, defaults that use
other fields, defaults replaced further down, `with` over several sources and nested fields,
instance notations, anonymous constructors at every depth, eta, projections by number, private
fields and constructors, `extends` with parameters and universes, and what is refused.
-/

set_option pp.mvars false

/-! Diamonds. -/

structure Top where
  t : Nat := 1
  shared : Nat := t + 1
structure Left extends Top where
  l : Nat := shared
  shared := 10
structure Right extends Top where
  r : Nat := shared * 2
structure Bottom extends Left, Right where
  b : Nat := l + r
  t := 5
#print Bottom
#check @Bottom.mk
#check @Bottom.toLeft
#check @Bottom.toRight
#check @Bottom.toTop
#eval let x : Bottom := {}; (x.t, x.shared, x.l, x.r, x.b)
#eval let x : Bottom := { t := 7 }; (x.t, x.shared, x.l, x.r, x.b, x.toRight.shared)
#eval let x : Bottom := { shared := 3, r := 4 }; (x.t, x.shared, x.l, x.r, x.b)
#eval let x : Bottom := { toLeft := { t := 9 } }; (x.t, x.shared, x.l, x.r, x.b)
#eval let x : Bottom := { toTop := { t := 9 } }; (x.t, x.shared, x.l, x.r, x.b)
#eval let x : Bottom := { toTop := { t := 9 }, l := 2 }; (x.t, x.shared, x.l, x.r, x.b)
structure Bottom2 extends Right, Left
#check @Bottom2.mk
#check @Bottom2.toLeft
#eval let x : Bottom2 := {}; (x.t, x.shared, x.l, x.r)
example (x : Bottom) : x.toLeft.toTop = x.toRight.toTop := rfl
example (x : Bottom) : { x with } = x := rfl
example (x : Bottom) : { toLeft := x.toLeft, r := x.r, b := x.b : Bottom } = x := rfl

class Mul1 (α : Type u) extends Mul α where assoc : ∀ a b c : α, a * b * c = a * (b * c)
class One1 (α : Type u) extends Mul α where e : α
class Mon1 (α : Type u) extends Mul1 α, One1 α where unit : ∀ a : α, e * a = a
class Com1 (α : Type u) extends Mul1 α where comm : ∀ a b : α, a * b = b * a
class ComMon1 (α : Type u) extends Mon1 α, Com1 α
#check @Mon1.mk
#check @ComMon1.toCom1
#print ComMon1
theorem uses [ComMon1 α] (a b : α) : (One1.e : α) * a * b = b * a := by
  have h := Mon1.unit a; rw [Com1.comm a b |>.symm]; exact congrArg (· * b) h
instance : ComMon1 Nat where
  assoc := Nat.mul_assoc
  e := 1
  unit := Nat.one_mul
  comm := Nat.mul_comm
#eval (One1.e : Nat)
example : (ComMon1.toMon1 : Mon1 Nat).toMul = instMulNat := rfl

/-! Fields. -/

structure Dep where
  n : Nat
  v : Fin (n + 1) := 0
  h : v.val ≤ n := by omega
  f : (m : Nat) → m ≤ n → Nat := fun m _ => m + n
#check @Dep.mk
#check @Dep.f
#eval (Dep.mk 3 2 (by decide) fun m _ => m).v
#eval ({ n := 3 } : Dep).f 2 (by decide)
#eval { n := 3, v := 5, h := by decide : Dep }.v
structure Implicit where
  {α : Type}
  [inst : Inhabited α]
  x : α := default
  f {n : Nat} (k : Fin n) : Nat := k
#check @Implicit.mk
#check @Implicit.x
#check fun (i : Implicit) => i.f (n := 3)
structure Func (α β : Type) where
  toFun : α → β
  inj (a b : α) : toFun a = toFun b → a = b
instance : CoeFun (Func α β) fun _ => α → β := ⟨Func.toFun⟩
def Func.id : Func Nat Nat where
  toFun x := x
  inj _ _ h := h
def Func.succ : Func Nat Nat where
  toFun
    | 0 => 1
    | n + 1 => n + 2
  inj a b h := by cases a <;> cases b <;> simp_all
#eval Func.succ 5
structure Params (α : Type u) (n : Nat) extends Top where
  xs : List α := []
  k : Fin (n + 1) := ⟨n, by omega⟩
structure Applied extends Params Nat 3 where
  extra : Bool := k.val == t
#check @Applied.mk
#eval let a : Applied := {}; (a.extra, a.k, a.xs, a.t)
structure RepeatOk extends Top where shared := t * 3
#eval ({} : RepeatOk).shared

/-! `with`, nested fields and sources. -/

structure Inner where (x y : Nat) deriving Repr
structure Outer where (i : Inner) (j : Inner) (z : Nat) (arr : Array Nat := #[1, 2, 3]) deriving Repr
def o : Outer := { i := ⟨1, 2⟩, j := { x := 3, y := 4 }, z := 5 }
#eval { o with i.x := 10 }
#eval { o with i.x := 10, i.y := 20, j := { o.j with y := 40 } }
#eval { o with i.x := 10, z := o.i.x }
#eval { o, { o with z := 6 } with j.x := 9 }
#eval ({ o.i with x := 7 } : Inner)
#eval { o with arr[1] := 9 }
#eval (⟨⟨1, 2⟩, ⟨3, 4⟩, 5, #[]⟩ : Outer)
#eval (o.1.2, o.j.1, o.3, o.i.x, (o.i).y)
#check { o with }
#check ({ x := 1, .. } : Inner)
#check ({ .. } : Inner)
#check fun (y : Nat) => ({ x := 1, y } : Inner)
#check { x := 1, y := 2 : Inner }
#check fun (p : Nat × Nat) => { p with fst := 1 }
#check fun (s : Bottom) => { s with t := 1 }
#check fun (s : Top) => { s with l := 1, shared := 2 : Left }
#check fun (l : Left) (r : Right) => { l, r with b := 1 : Bottom }
#check fun (r : Right) => { r with l := 1, b := 2 : Bottom }

/-! What is refused. -/

#eval ({ x := 1 } : Inner)
#eval ({ x := 1, y := 2, z := 3 } : Inner)
#eval ({ x := 1, x := 2, y := 3 } : Inner)
#eval ({ x := "a", y := 1 } : Inner)
#eval (⟨1⟩ : Inner)
#eval (⟨1, 2, 3⟩ : Inner)
#eval ({ o with w := 1 } : Outer)
#eval ({ 5 with x := 1 } : Inner)
#check { x := 1, y := 2 }
#check ({ o.i with x := 1 } : Outer)
#check o.4.2
#check o.w
#check o.i.7
#check (5 : Nat).foo
structure DupField extends Top where (t : Nat)
structure DupType extends Left where (l : String)
structure BadDefault where (x : Nat := "a")
structure Loops where (x : Nat := y) (y : Nat := x)
#eval ({} : Loops)
structure Uses extends Nat
structure SelfRef where (f : SelfRef → Nat)
structure Neg where (n : Nat) (h : n < 0)
structure Two where
  | a | b
class NotClass extends Top where (c : Nat)
#check @NotClass.toTop
structure PropS : Prop where (a : 1 = 1) (b : 2 = 2)
#check @PropS.a
#check (⟨rfl, rfl⟩ : PropS)
structure PropBad : Prop where (n : Nat) (h : n = n)
#check @PropBad.n
#check @PropBad.h
example : PropBad := ⟨3, rfl⟩
structure Rec (α : Type) where (a : α) (next : Option (Rec α))
#check @Rec.rec
def Rec.length : Rec α → Nat | ⟨_, none⟩ => 1 | ⟨_, some r⟩ => r.length + 1
#eval (Rec.mk 1 (some (Rec.mk 2 none))).length
structure Priv where
  private mk ::
  private secret : Nat
  shown : Nat := 3
def Priv.make (n : Nat) : Priv := { secret := n }
#eval (Priv.make 4).secret
#check @Priv.mk
structure Named where make :: (n : Nat)
#check @Named.make
#eval (Named.make 3).n
instance instNamed : Inhabited Named where default := { n := 9 }
#eval (default : Named).n
example (a b : Inner) (h : a.x = b.x) (h' : a.y = b.y) : a = b := by cases a; cases b; simp_all
example (a : Inner) : a = ⟨a.x, a.y⟩ := rfl
example (a : Inner) : a = { a with x := a.x } := rfl
@[ext] structure Ext1 extends Inner where (z : Nat)
#check @Ext1.ext
#check @Ext1.ext_iff
