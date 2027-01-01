import KernelDecide.OneValue
/-! # One instruction -/
open Std
namespace Rules
variable {O : Type} {P : Program Nat O}

/-- What the machine wrote down of an instruction: whether the call was found among those kept, and what it gave. -/
inductive Told where
  /-- (of `twin`) The two are one object. -/
  | one
  /-- Nothing more: a call that's made isn't kept. -/
  | plain
  /-- A call that's made is kept once it has its value. -/
  | keeps
  /-- It was found, and gave this. -/
  | found (w : Word)
  /-- (of `same`) These had to be computed first, one after the other. -/
  | asked (ws : List Word)

/-- An instruction goes on with the next one. -/
def Mem.go (m : Mem) (base x : Nat) (w : Word) (pc : Nat) : Err (Mem × Mode) := .ok (m.set base x w, .code (pc + 1) base)

/-- An operation's value: a word for `Bool`'s constructors, or a number. -/
def Mem.result (m : Mem) (P : Program Nat O) (o : O) (a b : Word) : Err (Mem × Word) := do
  let x ← get (m.number? a) "no number"
  let y ← get (m.number? b) "no number"
  match ← get (P.op o x y) "nothing that's computed here" with
  | .inl n => m.numeral n
  | .inr b => .ok (m, P.bools b)

/-- The instruction at `pc`. -/
def Mem.step (m : Mem) (P : Program Nat O) (pc base : Nat) (told : Told) : Err (Mem × Mode) := do
  match ← get (P.code pc) "no such instruction" with
  | .word x w => m.go base x w pc
  | .closed x k => do
    let (m', w) ← m.closed k
    m'.go base x w pc
  | .con x c xs => do
    let ws ← m.args base xs
    let (m', a) ← m.new (.con c ws) ws.length
    m'.go base x (.ref a) pc
  | .closure x f xs => do
    let ws ← m.args base xs
    let (m', a) ← m.new (.closure f ws) ws.length
    m'.go base x (.ref a) pc
  | .later x f xs => do
    let ws ← m.args base xs
    match told with
    | .found w => do
      Rules.need (m.gave f ws w) "a call that nobody has kept"
      m.go base x w pc
    | _ => do
      let (m', a) ← (m.keep f ws (.ref m.next)).new (.later f ws false) ws.length
      m'.go base x (.ref a) pc
  | .call x f xs => do
    let ws ← m.args base xs
    match told with
    | .found w => do
      Rules.need (m.gave f ws w) "a call that nobody has kept"
      m.go base x w pc
    | .keeps => ({ m with stack := m.stack ++ ws.toArray, waits := .kept f xs base :: .call (pc + 1) base x :: m.waits } : Mem).begin P f
    | _ => ({ m with stack := m.stack ++ ws.toArray, waits := .call (pc + 1) base x :: m.waits } : Mem).begin P f
  | .apply x y xs => do
    let w ← get m.stack[base + y]? "no such variable"
    match ← m.value P pc base w with
    | .runs m' md => .ok (m', md)
    | .is m' w => do
      let ws ← m'.args base xs
      ({ m' with stack := m'.stack ++ ws.toArray, waits := .call (pc + 1) base x :: m'.waits } : Mem).apply P w m'.stack.size
  | .op x o y z => do
    let a ← get m.stack[base + y]? "no such variable"
    match ← m.value P pc base a with
    | .runs m' md => .ok (m', md)
    | .is m1 a' => do
      let b ← get m1.stack[base + z]? "no such variable"
      match ← m1.value P pc base b with
      | .runs m' md => .ok (m', md)
      | .is m2 b' => do
        let (m', w) ← m2.result P o (m2.now a') b'
        m'.go base x w pc
  | .proj x y s i => do
    let w ← get m.stack[base + y]? "no such variable"
    match ← m.value P pc base w with
    | .runs m' md => .ok (m', md)
    | .is m' w' => do
      let (c, ws) ← get (m'.con? w') "no constructor"
      Rules.need (P.type c = s) "a field of another type's constructor"
      let f ← get ws[i]? "no such field"
      m'.go base x f pc
  | .case x ways fields => do
    let w ← get m.stack[base + x]? "no such variable"
    match ← m.value P pc base w with
    | .runs m' md => .ok (m', md)
    | .is m' w' => do
      let (c, ws) ← get (m'.con? w') "no constructor"
      let (to, n) ← get (ways.lookup c) "no way for this constructor"
      Rules.need (ws.length = n) "another number of fields"
      .ok ({ m' with stack := putA m'.stack (base + fields) ws }, .code to base)
  | .nat x to before => do
    let w ← get m.stack[base + x]? "no such variable"
    match ← m.value P pc base w with
    | .runs m' md => .ok (m', md)
    | .is m' w' => do
      match ← get (m'.number? w') "no number" with
      | 0 => .ok (m', .code to base)
      | n + 1 => do
        let (m1, p) ← m'.numeral n
        m1.go base before p pc
  | .twin x y other => do
    let a ← get m.stack[base + x]? "no such variable"
    match ← m.value P pc base a with
    | .runs m' md => .ok (m', md)
    | .is m1 a' => do
      let b ← get m1.stack[base + y]? "no such variable"
      match ← m1.value P pc base b with
      | .runs m' md => .ok (m', md)
      | .is m2 b' => match told with
        | .one => do
          Rules.need (m2.now a' = b' && b' != .hole) "two that aren't one"
          .ok (m2, .code (pc + 1) base)
        | _ => .ok (m2, .code other base)
  | .same x y => do
    let a ← get m.stack[base + x]? "no such variable"
    let b ← get m.stack[base + y]? "no such variable"
    match ← m.asks P pc base (match told with | .asked ws => ws | _ => []) with
    | .runs m' md => .ok (m', md)
    | .is m' _ => match (m'.oneValue P far (.none P m') (.words a b)).2 with
      | some _ => .ok (m', .code (pc + 1) base)
      | none => .error "two that have another value"
  | .ret x => do
    let w ← get m.stack[base + x]? "no such variable"
    m.ret P base w
  | .goes f xs => do
    let ws ← m.args base xs
    ({ m with stack := m.stack.extract 0 base ++ ws.toArray } : Mem).begin P f
  | .gives y xs => do
    let w ← get m.stack[base + y]? "no such variable"
    match ← m.value P pc base w with
    | .runs m' md => .ok (m', md)
    | .is m' w' => do
      let ws ← m'.args base xs
      ({ m' with stack := m'.stack.extract 0 base ++ ws.toArray } : Mem).apply P w' base
  | .leave => .error "the kernel has to answer"
where
  putA (s : Array Word) (k : Nat) : List Word → Array Word
    | [] => s
    | w :: ws => putA (s.setIfInBounds k w) (k + 1) ws

end Rules
