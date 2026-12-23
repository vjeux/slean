/-!
spec 023 FR116: "are these two pieces of code the same?" and "what does a `match` know already?" have one answer each
in the compiler. The simplifier makes one default alternative of the alternatives with the same code
(`addDefaultAlt`, `Code.alphaEqv`), and lets a jump with a constructor go straight to that constructor's code
(`simpJpCases?`). Each function here has alternatives that differ in one place only, or jumps that differ in what they
bring: a wrong "the same" or a wrong place in the arguments computes something else, and `native_decide` would take the
false claims at the end.
-/

inductive T | a | b | c | d
  deriving Repr

@[noinline] def f (x : Nat) : Nat := x + 1
@[noinline] def g (x : Nat) : Nat := x + 2
@[noinline] def h (x y : Nat) : Nat := 100 * x + y
@[noinline] def app (k : Nat → Nat → Nat) : Nat := k 1 2
@[noinline] def len (s : String) : Nat := s.length

def all (k : T → Nat → Nat → Nat) : List Nat := [T.a, .b, .c, .d].map (k · 3 5)

/-! What two pieces of code can differ in. -/

def literal (t : T) (_ _ : Nat) : Nat := match t with | .a => f 1 | .b => f 2 | .c => f 1 | .d => f 2
def text (t : T) (_ _ : Nat) : Nat := match t with | .a => len "a" | .b => len "ab" | .c => len "a" | .d => len "ab"
def callee (t : T) (x _ : Nat) : Nat := match t with | .a => f x | .b => g x | .c => f x | .d => g x
def argument (t : T) (x y : Nat) : Nat := match t with | .a => f x | .b => f y | .c => f x | .d => f y
def order (t : T) (x y : Nat) : Nat := match t with | .a => h x y | .b => h y x | .c => h x y | .d => h y x
def field (t : T) (x y : Nat) : Nat :=
  let p := app fun a b => a + b + x
  let q := (p, y)
  match t with | .a => f q.1 | .b => f q.2 | .c => f q.1 | .d => f q.2
def fieldOf (t : T) (p : Nat × Nat) : Nat := match t with | .a => f p.1 | .b => f p.2 | .c => f p.1 | .d => f p.2
def result (t : T) (x y : Nat) : Nat :=
  match t with
  | .a => let u := f x; let v := g y; if u = v then u else u
  | .b => let u := f x; let v := g y; if u = v then u else v
  | .c => let u := f x; let v := g y; if v = u then v else u
  | .d => let u := f x; let v := g y; if u = v then u else v
def binder (t : T) (_ _ : Nat) : Nat :=
  match t with
  | .a => app fun u _ => f u
  | .b => app fun _ v => f v
  | .c => app fun v _ => f v
  | .d => app fun _ u => f u
def closure (t : T) (x y : Nat) : Nat :=
  match t with
  | .a => app fun u v => h u v + x
  | .b => app fun u v => h u v + y
  | .c => app fun u v => h u v + x
  | .d => app fun u v => h v u + x
def scrutinee (t : T) (x y : Nat) : Nat :=
  match t with
  | .a => match x with | 3 => 1 | _ => 2
  | .b => match y with | 3 => 1 | _ => 2
  | .c => match x with | 3 => 1 | _ => 2
  | .d => match y with | 3 => 1 | _ => 2
def swapped (t u : T) : Nat :=
  match t with
  | .a => match u with | .a => 1 | .b => 2 | _ => 3
  | .b => match u with | .a => 2 | .b => 1 | _ => 3
  | .c => match u with | .b => 2 | .a => 1 | _ => 3
  | .d => match u with | .a => 1 | .c => 2 | _ => 3
def longer (t : T) (x _ : Nat) : Nat := match t with | .a => f x | .b => f (f x) | .c => f x | .d => f (f (f x))
def unused (t : T × Nat) (x : Nat) : Nat := match t with | (.a, _) => f x | (.b, n) => f n | (.c, _) => f x | (.d, n) => g n

#eval [all literal, all text, all callee, all argument, all order, all field]
#eval [all result, all binder, all closure, all scrutinee, all longer]
#eval [T.a, .b, .c, .d].map fun t => (fieldOf t (3, 5), unused (t, 7) 3, [T.a, .b, .c, .d].map (swapped t))

/-! What a jump brings. -/

inductive S | nil | one (x : Nat) | two (x y : Nat) | three (x y z : Nat)

@[noinline] def weight : S → Nat | .nil => 0 | .one x => x | .two x y => 10 * x + y | .three x y z => 100 * x + 10 * y + z

def fields (t : T) (x y : Nat) : Nat :=
  let s := match t with | .a => S.nil | .b => .one x | .c => .two x y | .d => .three y x y
  match s with
  | .nil => 9
  | .one u => f u
  | .two u v => h u v
  | .three u v w => h (h u v) w
/-- the value itself is needed too -/
def whole (t : T) (x y : Nat) : Nat :=
  let s := match t with | .a => S.nil | .b => .one y | .c => .two y x | .d => .three x x y
  let n := f x
  match s with
  | .nil => n
  | .two u v => h u v + weight s + n
  | _ => weight s * 2 + n
/-- between other parameters -/
def between (t : T) (x y : Nat) : Nat := Id.run do
  let mut u := x
  let mut s := S.nil
  let mut v := y
  match t with
  | .a => u := f u
  | .b => s := .two u v; v := g v
  | .c => u := g v; s := .one v
  | .d => s := .two v u
  match s with
  | .two p q => return h (h u v) (h p q)
  | .one p => return h (h u p) v
  | _ => return h u v
def number (t : T) (x _ : Nat) : Nat :=
  let n := match t with | .a => 0 | .b => 7 | .c => x | .d => 1
  match n with | 0 => 50 | m + 1 => f m
def otherwise (t : T) (x y : Nat) : Nat :=
  let s := match t with | .a => S.nil | .b => .one y | .c => .two x y | .d => if x = y then .nil else .one x
  match s with | .one u => f u | _ => h x y
def twice (t : T) (x y : Nat) : Nat :=
  let s := match t with | .a => some (some x) | .b => some none | .c => none | .d => some (some y)
  match s with | none => 1 | some none => 2 | some (some z) => f z
def loops (t : T) (x y : Nat) : Nat := Id.run do
  let mut s := some x
  for i in [0:y] do
    match s, t with
    | some v, .a => s := some (v + i)
    | some v, .b => s := if v % 2 = 0 then none else some (v + 1)
    | none, _ => s := some i
    | _, .c => s := none
    | some v, .d => s := some (f v)
  match s with | some v => return f v | none => return 0

#eval [all fields, all whole, all between, all number, all otherwise, all twice, all loops]

/-! What the simplifier makes of them. -/

set_option trace.Compiler.simp.jpCases true in
set_option trace.Compiler.saveMono true in
def shown (t : T) (x y : Nat) : Nat :=
  let s := match t with | .a => S.nil | .b => .one x | .c => .two x y | .d => .three y x y
  match s with | .nil => f 9 | .one u => f u | .two u v => h u v | .three _ _ _ => f 9

/-! Claims that are false: a compiler that merges what isn't the same, or mixes up what a jump brings, proves one. -/

example : literal .b 3 5 = literal .a 3 5 := by native_decide
example : text .b 3 5 = text .a 3 5 := by native_decide
example : callee .b 3 5 = callee .a 3 5 := by native_decide
example : argument .b 3 5 = argument .a 3 5 := by native_decide
example : order .b 3 5 = order .a 3 5 := by native_decide
example : fieldOf .b (3, 5) = fieldOf .a (3, 5) := by native_decide
example : result .b 3 5 = result .a 3 5 := by native_decide
example : binder .b 3 5 = binder .a 3 5 := by native_decide
example : closure .d 3 5 = closure .a 3 5 := by native_decide
example : scrutinee .b 3 5 = scrutinee .a 3 5 := by native_decide
example : swapped .b .a = swapped .a .a := by native_decide
example : swapped .d .c = swapped .a .c := by native_decide
example : fields .c 3 5 = h 5 3 := by native_decide
example : between .b 3 5 = h (h 3 7) (h 5 3) := by native_decide
example : number .b 3 5 = f 7 := by native_decide
