import Own.Body

/-! # Whether a changed function does what it did

Both codes are read side by side, each as far as the next thing that both have to do: a call, an object made, a store, an end. What one
does alone changes nothing that could be seen: it asks what is known, it reads a field that is known, it names a number, it counts what
nothing counts; a count that is taken and given back is left out, or taken later (it is due until then); a store waits until something
else could see it. Where nothing is due and nothing waits, both heaps are the same.

The new code may also have, for a state the function is in when it calls itself last, a copy of its own code: a join point whose
parameters are the cells it holds alone and what is in them.

Where both jump to a block that others jump to as well, the two are compared from there on once, for a state that tells of all of them. -/

namespace Own

/-! ## What is known of both -/

/-- What a variable of the new code holds: what one of the old does, an object, or a number. -/
inductive Key where
  | old (x : Nat)
  | obj (s : Nat)
  | num (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What is known where both codes stand. `p` tells of the new one's counts and the old one's fields. -/
structure Two where
  p : St
  names : List (Key × Nat) := []
  /-- Fields of opened objects that the new code has not written yet. -/
  wait : List (Nat × Nat) := []
  /-- References to objects that the old code has taken and the new one has not, yet. -/
  due : List (Nat × Nat) := []
  deriving Repr, Inhabited

/-- `k` more references to `s` are due. -/
def addDue (s k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(s, k)]
  | (r, n) :: l => if r = s then (r, n + k) :: l else (r, n) :: addDue s k l

/-- `k` fewer. -/
def takeDue (s k : Nat) : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => none
  | (r, n) :: l => if r = s then (if k ≤ n then some ((r, n - k) :: l) else none) else (takeDue s k l).map ((r, n) :: ·)

/-- An object that is a number after all, or persistent: nothing counts it. -/
def uncounted (p : St) (s : Nat) : Bool := (p.get s).immediate || (p.get s).persistent

/-- An unknown number that `x` holds gets a name. -/
def nameIt (p : St) (x : Nat) : St :=
  if lookup x p.env == some (.imm none) then (p.push { immediate := true }).bind x (.ref p.objs.length) else p

/-- The number that the value `w` is, where it's known. -/
def numOf (p : St) : Val → Option Nat
  | .imm k => k
  | .ref r => if (p.get r).immediate then (match (p.get r).tag with | some (n, 0) => some n | _ => none) else none
  | _ => none

/-- What a variable's number says of its type: two that hold one value hold the same bits when it agrees. -/
def ty (x : Nat) : Nat := x % 16

namespace Two

def named (t : Two) (k : Key) (u : Nat) : Bool := t.names.contains (k, u)

/-- Whether what `k` says is object `r`: what a variable of the old code holds is known by its own name, too. -/
def isRef (t : Two) (r : Nat) : Key → Bool
  | .obj s => s == r
  | .old x => lookup x t.p.env == some (.ref r)
  | .num _ => false

/-- Whether what `k` says is the number `n`. -/
def isNum (t : Two) (n : Nat) : Key → Bool
  | .num m => m == n
  | .obj s => numOf t.p (.ref s) == some n
  | .old x => (lookup x t.p.env).any fun w => numOf t.p w == some n

/-- Whether the new code's `u` holds the number `n`. -/
def numIs (t : Two) (u n : Nat) : Bool := t.names.any fun (k, v) => v == u && t.isNum n k

/-- Whether `u` holds the value `w` says. -/
def valIs (t : Two) (u : Nat) (w : Val) : Bool :=
  (match w with | .ref r => t.names.any fun (k, v) => v == u && t.isRef r k | _ => false) || (numOf t.p w).any (t.numIs u)

/-- Whether the new code's `u` holds what the old one's `x` does. -/
def isIt (t : Two) (x u : Nat) : Bool :=
  ty x == ty u && (t.named (.old x) u || (lookup x t.p.env).any (t.valIs u))

/-- The boxed 0. -/
def isZero (t : Two) : Val → Bool
  | .imm (some 0) => true
  | .ref s => (t.p.get s).immediate && (t.p.get s).tag == some (0, 0)
  | _ => false

/-- Whether `z` of the new code is the value `w` says. -/
def argVal (t : Two) (w : Val) : Arg → Bool
  | .var u => ty u == 0 && t.valIs u w
  | .erased => t.isZero w

def argIs (t : Two) : Arg → Arg → Bool
  | .var x, .var u => t.isIt x u
  | .erased, .erased => true
  | .var x, .erased => ty x == 0 && (lookup x t.p.env).any t.isZero
  | .erased, .var u => ty u == 0 && t.named (.num 0) u

def argsAre (t : Two) : List Arg → List Arg → Bool
  | [], [] => true
  | y :: ys, z :: zs => t.argIs y z && t.argsAre ys zs
  | _, _ => false

/-- The new `u` is bound to what `k` says. -/
def bindNew (t : Two) (u : Nat) (k : Key) : Two := { t with names := (k, u) :: t.names.filter (·.2 != u) }

/-- The old `x` is bound anew. -/
def bindOld (t : Two) (x : Nat) : Two := { t with names := t.names.filter (·.1 != .old x) }

/-- The old `x` and the new `u` are bound to one value, which `w` tells of. -/
def bindBoth (t : Two) (x : Nat) (w : Val) (u : Nat) : Two :=
  (t.bindOld x).bindNew u (match w with | .ref s => .obj s | .imm (some n) => .num n | _ => .old x)

/-- The old `x` is bound to what `y` holds. -/
def renameOld (t : Two) (x y : Nat) : Two :=
  let more := t.names.filterMap fun (k, u) => if k == .old y then some (Key.old x, u) else none
  { t with p := (match lookup y t.p.env with | some w => t.p.bind x w | none => t.p), names := more ++ t.names.filter (·.1 != .old x) }

/-- The number that the old `y` holds has a name: what a `case` finds out of one variable, it says of all that hold it. -/
def nameOld (t : Two) (y : Nat) : Two := { t with p := nameIt t.p y }

/-- The new `v` is bound to what `u` holds. -/
def renameNew (t : Two) (v u : Nat) : Two :=
  let more := t.names.filterMap fun (k, w) => if w == u then some (k, v) else none
  { t with names := more ++ t.names.filter (·.2 != v) }

/-- What the parameters `ps` of a block of the new code hold, given `zs`, beside what is known of others. -/
def given (t : Two) (ps : List Param) (zs : List Arg) : List (Key × Nat) :=
  ((ps.zip zs).map fun (p, z) => match z with
    | .var z => t.names.filterMap fun (k, u) => if u == z && ty z == ty p.x then some (k, p.x) else none
    | .erased => [(Key.num 0, p.x)]).flatten ++ t.names.filter fun (_, u) => !ps.any fun p => u == p.x

/-- No object is counted less than the old code has it. -/
def noDue (t : Two) : Bool := t.due.all fun (s, n) => n == 0 || uncounted t.p s

/-- Without the counts that nobody is owed. -/
def settled (t : Two) : Two := if t.noDue then { t with due := [] } else t

/-- `s` is not. -/
def apart (t : Two) (s : Nat) : Bool :=
  t.due.all fun (r, n) => n == 0 || uncounted t.p r || (r != s && alive t.p r)

/-- What still waits is written into objects that are still the function's alone. -/
def ok (t : Two) : Bool := t.wait.all fun (s, _) => (t.p.get s).opened

/-- After a step that leaves `q`. -/
def after (t : Two) (q : St) : R Two :=
  let t := { t with p := tidy q }
  if t.ok then .ok t else .error "an object is used whole while a store into it waits"

end Two

/-- `k` more references to object `r`, as `inc` takes them. -/
def takeRef (p : St) (r k : Nat) : R St := do
  let p ← close (fuel p) (noFlags p) r
  let p := tidy p
  if alive p r then
    if (p.get r).untouched then .error "counted, and it is to be left untouched"
    else .ok (p.setObj r { p.get r with own := (p.get r).own + k, once := false })
  else .error "counted after it may have been freed"

/-! ## Steps of one code alone -/

/-- What the function and its callees are: `cs`, C functions it calls, which call no code of Lean's. -/
structure Both where
  me : String
  sig : Sig
  sigs : List (String × Sig)
  cs : List String
  /-- Functions of C's that look at no count and take none back. -/
  blind : List String := []
  olds : List Block
  news : List Block
  /-- For each copy of the loop, the state it is for, its own parameters bound. -/
  loops : List (Nat × Two)
  /-- Pairs of blocks, one of each code, with a state that both are entered in, the parameters bound. -/
  meets : List ((Nat × Nat) × Two)

/-- Whether `d` is known to be a number or persistent. -/
def neverCounted (p : St) (d : Arg) : Bool :=
  match p.arg d with
  | .ok w => fixed p w
  | .error _ => false

/-- Whether both heaps are the same: nothing is due, and nothing waits. -/
def sameHeap (s : Two) : Bool := s.noDue && s.wait.isEmpty

/-- Whether the next instructions of both are one. -/
def sameExpr (c : Both) (s : Two) : Expr → Expr → Bool
  | .ctor k r ys, .ctor k' r' ys' => k == k' && r == r' && s.argsAre ys ys'
  | .proj i x, .proj i' u => i == i' && s.isIt x u && (match lookup x s.p.env with
    | some (.ref r) => !s.wait.contains (r, i)
    | _ => false)
  -- (what stands for an element is never counted: what waits for the object could not be told from that)
  | .elem d x i, .elem d' x' i' => s.argIs d d' && s.isIt x x' && s.argIs i i' && (neverCounted s.p d || sameHeap s)
  | .scalar k x, .scalar k' u => k == k' && s.isIt x u
  | .const f, .const f' => f == f'
  | .interp f, .interp f' => f == f'
  | .call f ys, .call f' ys' => f == f' && s.argsAre ys ys' && (sameHeap s || c.blind.contains f && s.wait.isEmpty ||
    -- (an object it left untouched would be opened again, whatever waited for it)
    c.cs.contains f && s.noDue && (findSig f c.sigs).all fun σ => σ.params.all fun p => !p.untouched)
  | .ap x ys, .ap u zs => s.isIt x u && s.argsAre ys zs && sameHeap s
  | .pap f ys, .pap f' ys' => f == f' && s.argsAre ys ys'
  | .leaf a, .leaf b => a == b
  | .boxed l k x, .boxed l' k' u => l == l' && k == k' && s.isIt x u
  | .unbox l k x, .unbox l' k' u => l == l' && k == k' && s.isIt x u
  | .num n, .num n' => n == n'
  | .small x, .small u => s.isIt x u
  | .isShared x, .isShared u => s.isIt x u && s.noDue
  | _, _ => false

def sameInstr (c : Both) (s : Two) : Instr → Instr → Bool
  | .vdecl x o e, .vdecl v o' e' => ty x == ty v && o == o' && sameExpr c s e e'
  | .set x i y, .set v i' z => i == i' && s.isIt x v && s.argIs y z
  | .setTag x k, .setTag v k' => k == k' && s.isIt x v
  | .sset x k y, .sset v k' z => k == k' && s.isIt x v && s.isIt y z
  | .dec x k, .dec v k' => k == k' && s.isIt x v
  | .del x, .del v => s.isIt x v
  | _, _ => false

def heads (c : Both) (s : Two) : List Instr → List Instr → Bool
  | i :: _, j :: _ => sameInstr c s i j
  | _, _ => false

/-- What `x` holds, if it is an object that is counted; `none` for a number. -/
def counted (p : St) (x : Nat) : R (Option Nat) :=
  match lookup x p.env with
  | some (.ref r) => .ok (if uncounted p r then none else some r)
  | some (.imm _) | some (.flag _) => .ok none
  | _ => .error "nothing there"

/-- Whether `x` holds a number for certain. -/
def isNumber (p : St) (x : Nat) : Bool :=
  match lookup x p.env with
  | some (.ref r) => (p.get r).immediate
  | some (.imm _) | some (.flag _) => true
  | _ => false

def sameAlts : List Alt → List Alt → Bool
  | [], [] => true
  | .ctor k r _ :: as, .ctor k' r' _ :: as' => k == k' && r == r' && sameAlts as as'
  | .default _ :: as, .default _ :: as' => sameAlts as as'
  | _, _ => false

/-- The kind of the value `w`, and whether it is an object, when that is known. -/
def kindOf (p : St) : Val → Option (Kind × Bool)
  | .imm (some n) => some ((n, 0), false)
  | .ref r => if alive p r then (p.get r).tag.map fun k => (k, !(p.get r).immediate) else none
  | _ => none

/-- The alternative the old code enters for a value of kind `k`. -/
def alternative (k : Kind) (isRef : Bool) (as : List Alt) : Option Body :=
  match pick k.1 as with
  | some (.ctor k' r b) => if k' == k && r == isRef then some b else none
  | some (.default b) => some b
  | none => none

/-- Whether the new code's `u` holds a number for certain. -/
def numberNow (s : Two) (u : Nat) : Bool := s.names.any fun (k, v) => v == u && (match k with
  | .num _ => true
  | .obj r => (s.p.get r).immediate
  | .old x => isNumber s.p x)

/-- Whether nothing counts what the new code's `u` holds. -/
def uncountedNow (s : Two) (u : Nat) : Bool := s.names.any fun (k, v) => v == u && (match k with
  | .num _ => true
  | .obj r => uncounted s.p r
  | .old x => isNumber s.p x)

/-- The kind of what the new code's `u` holds, and whether it is an object, when that is known. -/
def kindNow (s : Two) (u : Nat) : Option (Kind × Bool) := s.names.findSome? fun (k, v) => if v == u then (match k with
  | .num n => some ((n, 0), false)
  | .obj r => kindOf s.p (.ref r)
  | .old x => (lookup x s.p.env).bind (kindOf s.p)) else none

/-- Whether the new code's `u` holds an object that is not shared for certain. -/
def aloneNow (s : Two) (u : Nat) : Bool := s.names.any fun (k, v) => v == u && (match k with
  | .obj r => (s.p.get r).opened && isObject (s.p.get r)
  | _ => false)

/-- What field `i` of the new code's `u` is known to hold, unless a store into it waits. -/
def fieldNow (s : Two) (u i : Nat) : Option Val := s.names.findSome? fun (k, v) => if v == u then (match k with
  | .obj r => if s.wait.contains (r, i) || !alive s.p r then none else lookup i (s.p.get r).slots
  | _ => none) else none

/-- Whether the old code asks the same of its value as the new one does of `v`. -/
def asksSame (s : Two) : List Instr → Term → Nat → List Alt → Bool
  | [], .case x as, v, as' => s.isIt x v && sameAlts as as'
  | _, _, _, _ => false

/-- Whether the new code asks the same of its value as the old one does of `x`. -/
def askedSame (s : Two) (x : Nat) (as : List Alt) : List Instr → Term → Bool
  | [], .case v as' => s.isIt x v && sameAlts as as'
  | _, _ => false

/-- What the new code does alone, while the old is at `is; t`: a store that waited, a count that was due, what is known. -/
def newOnly (c : Both) (s : Two) (is : List Instr) (t : Term) : List Instr → Term → Option (R (Two × List Instr × Term))
  | .jdecl .. :: js, u => some (.ok (s, js, u))
  | .inc v k :: js, u =>
    match s.due.find? fun (r, m) => s.named (.obj r) v && k ≤ m && !uncounted s.p r with
    | some (r, _) => some do
      let some due := takeDue r k s.due | .error "less is due"
      return (← { s with due }.after (← takeRef s.p r k), js, u)
    | none => if uncountedNow s v then some (.ok (s, js, u)) else none
  | .dec v _ :: js, u => if uncountedNow s v then some (.ok (s, js, u)) else none
  | .set v i z :: js, u =>
    match s.wait.find? fun (r, i') => i' == i && s.named (.obj r) v && (lookup i (s.p.get r).slots).any (s.argVal · z) with
    | some (r, _) => some (.ok ({ s with wait := s.wait.filter (· != (r, i)) }, js, u))
    | none => none
  | .vdecl v _ (.num k) :: js, u =>
    match is with
    | .vdecl x _ (.num k') :: _ => if k == k' && ty x == ty v && !s.names.any (fun (n, u) => n == .num k && ty u == ty v) then none
      else some (.ok (s.bindNew v (.num k), js, u))
    | _ => some (.ok (s.bindNew v (.num k), js, u))
  | .vdecl v _ (.isShared w) :: js, u => if aloneNow s w then some (.ok (s.bindNew v (.num 0), js, u)) else none
  | .vdecl v o (.proj i w) :: js, u =>
    if heads c s is (.vdecl v o (.proj i w) :: js) then none else
    match fieldNow s w i with
    | some (.ref a) => if o then some (.ok (s.bindNew v (.obj a), js, u)) else none
    | some (.imm (some n)) => some (.ok (s.bindNew v (.num n), js, u))
    | _ => none
  | .vdecl v _ (.small w) :: js, u | .vdecl v _ (.scalar 0 w) :: js, u =>
    if numberNow s w then some (.ok (s.renameNew v w, js, u)) else none
  | [], .jmp l zs => if (lookup l c.loops).isSome then none else some do
      let some b := c.news.find? (·.j == l) | .error "no such block in the new code"
      if zs.length ≠ b.params.length then .error "another number of arguments in the new code"
      if ¬ (b.params.map (·.x)).Nodup then .error "a parameter twice in the new code"
      .ok ({ s with names := s.given b.params zs }, b.body.is, b.body.tm)
  | [], .case v as =>
    if asksSame s is t v as then none else
      match kindNow s v with
      | some (k, isRef) => (alternative k isRef as).map fun b => .ok (s, b.is, b.tm)
      | none => none
  | _, _ => none

/-- Whether both say the same value: what is there already isn't stored again. -/
def sameVal : Val → Val → Bool
  | .ref a, .ref b => a == b
  | .imm (some a), .imm (some b) => a == b
  | _, _ => false

/-- What the old code does alone, while the new is at `js; u`. -/
def oldOnly (c : Both) (s : Two) (js : List Instr) (u : Term) : List Instr → Term → Option (R (Two × List Instr × Term))
  | .jdecl .. :: is, t => some (.ok (s, is, t))
  | .inc x k :: is, t => some do
    match ← counted s.p x with
    | some r =>
      if alive s.p r then .ok ({ s with due := addDue r k s.due }, is, t)
      else .error "counted after it may have been freed"
    | none => .ok (s, is, t)
  | .dec x k :: is, t =>
    match counted s.p x with
    | .ok (some r) => match takeDue r k s.due with
      | some due => if alive s.p r then some (.ok ({ s with due }, is, t)) else none
      | none => none
    | .ok none => if heads c s (.dec x k :: is) js then none else some (.ok (s, is, t))
    | .error _ => none
  | .del x :: is, t =>
    if isNumber s.p x && !heads c s (.del x :: is) js then some (.ok (s, is, t)) else none
  | .set x i y :: is, t =>
    if heads c s (.set x i y :: is) js then none else some do
      let r ← own1 s.p x
      if !s.apart r then .error "a store into an object that something else may hold"
      let q ← step c.sigs findSig s.p (.set x i y)
      let w ← s.p.arg y
      let some was := lookup i (s.p.get r).slots | .error "a store into a field not known to be there"
      let s' ← s.after q
      .ok (if sameVal was w then s' else { s' with wait := (r, i) :: s'.wait }, is, t)
  | .vdecl x o e :: is, t =>
    let known : R (Two × List Instr × Term) := do
      let q ← step c.sigs findSig s.p (.vdecl x o e)
      let s' ← s.after q
      .ok (s'.bindOld x, is, t)
    match e with
    | .proj i y => match lookup y s.p.env with
      | some (.ref r) => match lookup i (s.p.get r).slots with
        | some (.ref _) | some (.imm _) => if o && !heads c s (.vdecl x o e :: is) js then some known else none
        | _ => none
      | _ => none
    | .isShared y => match lookup y s.p.env with
      | some (.ref r) => if (s.p.get r).opened && s.apart r && isObject (s.p.get r) then some known
        -- (the old code has counted it, and the new one not yet: it's shared)
        else if s.due.any (fun (t, n) => t == r && n != 0) && alive s.p r && isObject (s.p.get r) then
          some (.ok ({ s with p := s.p.bind x (.imm (some 1)) }.bindOld x, is, t))
        else none
      | _ => none
    | .num _ => if heads c s (.vdecl x o e :: is) js then none else some known
    | .small y | .scalar 0 y => if isNumber s.p y then some (.ok ((s.nameOld y).renameOld x y, is, t)) else none
    | _ => none
  | [], .jmp j ys => some do
    let some b := c.olds.find? (·.j == j) | .error "no such block"
    let vs ← args s.p ys
    if vs.length ≠ b.params.length then .error "another number of arguments"
    -- (what holds an argument holds the parameter)
    let kept := s.names.filter fun (k, _) => !b.params.any fun p => k == .old p.x
    let more := ((b.params.zip ys).map fun (p, y) => match y with
      | .var y => s.names.filterMap fun (k, u) => if k == .old y && ty y == ty p.x then some (Key.old p.x, u) else none
      | .erased => []).flatten
    if ¬ (b.params.map (·.x)).Nodup then .error "a parameter twice"
    .ok ({ s with p := bindParams s.p b.params vs, names := more ++ kept }, b.body.is, b.body.tm)
  | [], .case x as =>
    if askedSame s x as js u then none else
      match (lookup x s.p.env).bind (kindOf s.p) with
      | some (k, isRef) => (alternative k isRef as).map fun b => .ok (s, b.is, b.tm)
      | none => none
  | _, _ => none

/-- What the new code does after a store that changes nothing: the object is the function's alone, and its field holds the value already. -/
def stored (s : Two) : List Instr → Option (List Instr)
  | .set v i z :: js => if s.names.any (fun (k, u) => u == v && (match k with
      | .obj r => (s.p.get r).opened && (lookup i (s.p.get r).slots).any (s.argVal · z)
      | _ => false)) then some js else none
  | _ => none

/-! ## A number's cell written again

Where the old code gives the cell of a number up and makes another one, the new code asks whether anything else has it, and writes the
number into it if nothing has. The old code may take the address again that it has just given back. -/

/-- The old code's `x`, a number's cell that is there. -/
def aBox (s : Two) (x : Nat) : Option Nat :=
  match lookup x s.p.env with
  | some (.ref r) => if (s.p.get r).boxed.isSome && alive s.p r then some r else none
  | _ => none

/-- An instruction that looks at no object, so that it may as well come before the release of `x`. -/
def plain (c : Both) (p : St) (x : Nat) : Instr → Bool
  | .vdecl z _ e => z != x && (match e with
    | .num _ => true
    | .small y | .scalar 0 y => isNumber p y
    | .call f _ => c.blind.contains f && (findSig f c.sigs).any fun σ => σ.params.all (!·.obj) && !σ.ret
    | _ => false)
  | _ => false

/-- `x` is released where the alternative begins. -/
def releasing (x : Nat) : Alt → Alt
  | .ctor k r b => .ctor k r (.mk (.dec x 1 :: b.is) b.tm)
  | .default b => .default (.mk (.dec x 1 :: b.is) b.tm)

/-- The old code with the release of a number's cell, which it begins with, one instruction later. -/
def later (c : Both) (s : Two) : List Instr → Term → Option (List Instr × Term)
  | .dec x 1 :: i :: is, t => if (aBox s x).isSome && plain c s.p x i then some (i :: .dec x 1 :: is, t) else none
  | [.dec x 1], .case v as => if (aBox s x).isSome && isNumber s.p v then some ([], .case v (as.map (releasing x))) else none
  | _, _ => none

/-- The new code asks whether a number's cell is shared that the old one gives up here: which cell, and the variable for the answer. -/
def asks (s : Two) : List Instr → List Instr → Option (Nat × Nat)
  | .dec x 1 :: _, .vdecl v _ (.isShared x') :: _ => match aBox s x with
    | some r => if s.isIt x x' && !(s.p.get r).opened && decide (0 < (s.p.get r).own) then some (r, v) else none
    | none => none
  | _, _ => none

/-- The old code gives a cell up and makes another one for a number, and the new one writes the number into the cell, which is the
function's alone. -/
def rewritten (s : Two) : List Instr → List Instr → Option (R (Two × List Instr × List Instr))
  | .dec x 1 :: .vdecl y o (.boxed l k v) :: is, .sset x' k' v' :: js => match lookup x s.p.env with
    | some (.ref r) =>
      if (s.p.get r).opened && (s.p.get r).boxed == some l && s.apart r && s.isIt x x' && k == k' && s.isIt v v' && o then some do
        let s ← s.after (s.p.bind y (.ref r))
        .ok ({ s with names := (.obj r, x') :: (s.bindOld y).names }, is, js)
      else none
    | _ => none
  | _, _ => none

/-- Whether an expression names `x`, for those that `plain` knows. -/
def names (x : Nat) : Expr → Bool
  | .num _ => false
  | .small y | .scalar 0 y => y == x
  | .call _ ys => ys.contains (.var x)
  | _ => true

/-- The old code makes a cell for a number, reads it back and gives the cell up, and the new one makes none. The making of the cell
comes one instruction later, the number read back is the one that's there, and a cell given up as soon as it's made is gone: whatever
names it later is refused. -/
def unneeded (c : Both) (s : Two) : List Instr → Option (Two × List Instr)
  | .vdecl x o (.boxed l k v) :: i :: is =>
    if !(o && x != v && isNumber s.p v) then none else
    match i with
    | .dec y 1 => if y == x then some ({ s with p := s.p.bind x .gone }.bindOld x, is) else none
    | .vdecl z o' e =>
      if !(z != x && z != v) then none else
      if e == .unbox l k x then some ((s.nameOld v).renameOld z v, .vdecl x o (.boxed l k v) :: is)
      else if plain c s.p x (.vdecl z o' e) && !names x e then some (s, .vdecl z o' e :: .vdecl x o (.boxed l k v) :: is) else none
    | _ => none
  | _ => none

/-! ## Where both jump -/

/-- Whether the new code's `u` holds what `k` says of a state whose object `t` is `s`'s object `m[t]`. -/
def holds (s : Two) (m : List Nat) (u : Nat) : Key → Bool
  | .old x => s.named (.old x) u || (lookup x s.p.env).any (s.valIs u)
  | .obj t => (m[t]?).any fun r => s.valIs u (.ref r)
  | .num n => s.numIs u n

/-- The references that are due, of objects that are counted. -/
def dues (s : Two) : List (Nat × Nat) := s.due.filter fun d => d.2 != 0 && !uncounted s.p d.1

/-- Whether state `s` is one state `e` tells of, whose object `t` is `s`'s object `m[t]`. -/
def told (e s : Two) (m : List Nat) : Bool :=
  entails s.p e.p m && (e.names.all fun (k, u) => holds s m u k) &&
  (s.wait.all fun (r, i) => e.wait.any fun (t, i') => i' == i && m[t]? == some r) &&
  (e.due.all fun d => decide (d.1 < m.length)) && (e.due.map fun d => (m.getD d.1 0, d.2)).isPerm (dues s)

/-- A guess at that `m`: what a variable of the new code holds leads to an object, too, and what waits, and what is due. -/
def guessTwo (e s : Two) : List Nat :=
  guess s.p e.p <| (e.names.filterMap fun (k, u) => match k with
      | .obj t => (s.names.findSome? fun (k', u') => if u' == u then (match k' with
        | .obj r => some r
        | .old x => (lookup x s.p.env).bind fun | .ref r => some r | _ => none
        | .num _ => none) else none).map fun r => (.ref r, .ref t)
      | _ => none) ++
    ((dues s).zip e.due).map fun d => (.ref d.1.1, .ref d.2.1)

/-- Whether both jump, to a pair of blocks that is compared from a state that tells of this one. -/
def met (c : Both) (s : Two) : List Instr → Term → List Instr → Term → Bool
  | [], .jmp j ys, [], .jmp l zs => match newOnly c s [] (.jmp j ys) [] (.jmp l zs) with
    | some (.ok (s, js, u)) => match oldOnly c s js u [] (.jmp j ys) with
      | some (.ok (s, _, _)) => c.meets.any fun (k, e) => k == (j, l) && told e s (guessTwo e s)
      | _ => false
    | _ => false
  | _, _, _, _ => false

/-- Whether the new code has got to a jump before the old one: it waits there. -/
def early : List Instr → Term → List Instr → Term → Bool
  | [], .jmp .., [], .jmp .. => false
  | _, _, [], .jmp .. => true
  | _, _, _, _ => false

/-! ## Entering a copy of the loop -/

mutual
/-- The value `w` as `q`'s value `w'` has it: an object with a name and a reference of its own for each use, and
of the fields lent only those `q` tells of. -/
def fitV (q : St) : Nat → Two → Val → Val → R (Two × Val)
  | 0, _, _, _ => .error "too deep"
  | n + 1, s, w, .ref t =>
    match w with
    | .imm (some k) =>
      .ok ({ s with p := s.p.push { own := 1, outer := true, immediate := true, tag := some (k, 0) } }, .ref s.p.objs.length)
    | .ref a =>
      let o := s.p.get a
      let names := (s.names.filterMap fun (k, u) => if s.isRef a k then some (Key.obj s.p.objs.length, u) else none) ++ s.names
      if uncounted s.p a then
        .ok ({ s with p := s.p.push { o with own := 1, outer := true }, names }, .ref s.p.objs.length)
      else if !o.opened then
        if o.untouched && decide (0 < o.own) then .error "an object to be left untouched" else
        .ok ({ s with p := (s.p.setObj a { o with own := o.own - min 1 o.own, once := false }).push { o with own := min 1 o.own }, names }, .ref s.p.objs.length)
      else if !(q.get t).opened then do .ok ({ s with p := ← close (fuel s.p) s.p a }, w)
      else do
        let s ← fitF q n (q.get t) s a o.masked
        let m := (q.get t).masked
        let o := s.p.get a
        if o.opened && o.masked.all m.contains && m.all o.masked.contains then
          .ok ({ s with p := s.p.setObj a { o with masked := m } }, w)
        else .error "other fields"
    | _ => .ok (s, w)
  | _, s, w, _ => .ok (s, w)
def fitF (q : St) : Nat → Obj → Two → Nat → List Nat → R Two
  | 0, _, _, _, _ => .error "too deep"
  | _, _, s, _, [] => .ok s
  | n + 1, o', s, a, i :: is => do
    if !(s.p.get a).opened then .error "an object holds itself"
    let some w := lookup i (s.p.get a).slots | .error "an unknown field"
    if o'.masked.contains i then
      let (s, w2) ← fitV q n s w ((lookup i o'.slots).getD .gone)
      fitF q n o' { s with p := s.p.setObj a { s.p.get a with slots := (i, w2) :: (s.p.get a).slots } } a is
    else fitF q n o' { s with p := ← giveBack (← closeV s.p w) a i } a is
end

def fitAll (q : St) : Two → List Param → List Val → R (Two × List Val)
  | s, p :: ps, w :: ws => do
    let (s, w) ← fitV q 1000 s w ((lookup p.x q.env).getD .gone)
    let (s, ws) ← fitAll q s ps ws
    .ok (s, w :: ws)
  | s, _, _ => .ok (s, [])

/-- An object is not given where the callee has a number. -/
def numbersFor (q : St) : List Param → List Val → Bool
  | p :: ps, w :: ws => (p.obj || (match w with | .imm _ | .flag _ => true | .ref r => (q.get r).immediate | _ => false)) && numbersFor q ps ws
  | [], [] => true
  | _, _ => false

/-- What each parameter of the copy `b` is given is what it stands for in `e`; `s'`: `s` in the form of `e`, whose
object `t` is its object `m[t]`. -/
def stands (c : Both) (e s s' : Two) (m : List Nat) (b : Block) (ys zs : List Arg) : Bool :=
  e.names.all fun (k, u) => match (b.params.zip zs).find? (·.1.x == u) with
    | some (_, z) => (match k with
      | .obj t => (match m[t]? with | some r => s'.argVal (.ref r) z | none => false)
      | .old x => (match (c.sig.params.zip ys).find? (·.1.x == x) with | some (_, y) => ty u == ty x && s.argIs y z | none => false)
      | .num _ => false)
    | none => false

/-- Every store that waits in `s` waits in `e`. -/
def expected (e s : Two) (m : List Nat) : Bool :=
  s.wait.all fun (r, i) => e.wait.any fun (t, i') => i' == i && m[t]? == some r

/-- The function calls itself last, with `ys`; the new code jumps to its copy `l`, with `zs`. -/
def loopTo (c : Both) (s : Two) (l : Nat) (ys zs : List Arg) : R Unit :=
  match lookup l c.loops, c.news.find? (·.j == l) with
  | some e, some b =>
    if s.noDue = true ∧ zs.length = b.params.length then do
      let vs ← args s.p ys
      let (s', ws) ← fitAll e.p s c.sig.params vs
      let p := bindParams { s'.p with env := [] } c.sig.params ws
      if numbersFor s.p c.sig.params vs = true ∧ entails p e.p (guess p e.p) = true ∧ stands c e s s' (guess p e.p) b ys zs = true ∧
          expected e s (guess p e.p) = true then .ok ()
      else .error "not in the loop's state"
    else .error "references are due at a jump, or it gives another number of arguments"
  | _, _ => .error "no such loop"

/-! ## Both together -/

/-- A number that an object's field may hold gets a name: what it is may be asked of the field later. -/
def nameNumber (p : St) (x : Nat) : St := if ty x == 0 then nameIt p x else p

/-- A step of both. -/
def sameStep (c : Both) (s : Two) (i j : Instr) : R Two := do
  if !sameInstr c s i j then .error "different instructions"
  let s := s.settled
  match i, j with
  | .vdecl x _ _, .vdecl v _ _ =>
    let q := nameNumber (← step c.sigs findSig s.p i) x
    let some w := lookup x q.env | .error "not bound"
    .ok ((← s.after q).bindBoth x w v)
  | .set x i' _, _ =>
    let r ← own1 s.p x
    if !s.apart r then .error "a store into an object that something else may hold"
    ({ s with wait := s.wait.filter (· != (r, i')) }).after (← step c.sigs findSig s.p i)
  | .setTag x _, _ | .sset x _ _, _ =>
    if !s.apart (← own1 s.p x) then .error "a store into an object that something else may hold"
    s.after (← step c.sigs findSig s.p i)
  | .dec .., _ =>
    let q ← step c.sigs findSig s.p i
    if !s.due.all fun (r, n) => n == 0 || alive q r then .error "a count is due of what may have been freed"
    s.after q
  | .del x, _ =>
    let q ← step c.sigs findSig s.p i
    match lookup x s.p.env with
    | some (.ref r) =>
      if !(s.p.get r).immediate && !s.apart r then .error "an object is freed that something else may hold"
      ({ s with wait := s.wait.filter (·.1 != r) }).after q
    | _ => s.after q
  | _, _ => .error "no such step"

/-- The old code calls itself last, and the new one jumps: where to, what the call gives, and what the jump does. -/
def loopCall (c : Both) : List Instr → Term → List Instr → Term → Option (Nat × List Arg × List Arg)
  | [.vdecl x o (.call f ys)], .ret (.var x'), [], .jmp l zs => if f = c.me ∧ x' = x ∧ o = c.sig.ret then some (l, ys, zs) else none
  | _, _, _, _ => none

mutual
/-- Whether the old code `is; t` and the new one `js; u` do the same from `s` on. -/
def both (c : Both) : Nat → Two → List Instr → Term → List Instr → Term → R Unit
  | 0, _, _, _, _, _ => .error "too long"
  | n + 1, s, is, t, js, u =>
    if met c s is t js u then .ok () else
    match (if early is t js u then oldOnly c s js u is t else none) with
    | some r => do let (s, is, t) ← r; both c n s is t js u
    | none => match newOnly c s is t js u with
    | some r => do let (s, js, u) ← r; both c n s is t js u
    | none => match oldOnly c s js u is t with
      | some r => do let (s, is, t) ← r; both c n s is t js u
      | none => match loopCall c is t js u with
        | some (l, ys, zs) => loopTo c s l ys zs
        | none => match rewritten s is js with
        | some r => do let (s, is, js) ← r; both c n s is t js u
        | none => match asks s is js with
        | some (r, v) => do
          both c n ((← s.after (openObj s.p r)).bindNew v (.num 0)) is t js.tail u
          both c n (s.bindNew v (.num 1)) is t js.tail u
        | none => match (if heads c s is js then none else later c s is t) with
        | some (is, t) => both c n s is t js u
        | none => match (if heads c s is js then none else stored s js) with
        | some js => both c n s is t js u
        | none => match (if heads c s is js then none else unneeded c s is) with
        | some (s, is) => both c n s is t js u
        | none => match is, js with
          | i :: is, j :: js => do both c n (← sameStep c s i j) is t js u
          | [], [] => (match t, u with
            | .ret a, .ret a' =>
              if s.argIs a a' = true ∧ s.noDue = true ∧ s.wait = [] then .ok () else .error "another result"
            | .case x as, .case v as' =>
              if s.isIt x v = true ∧ sameAlts as as' = true then do bothA c n s x (← s.p.var x) (named as) as as'
              else .error "another case"
            | .unreachable, .unreachable => .ok ()
            | _, _ => .error "another end")
          | _, _ => .error "one code ends first"
def bothA (c : Both) : Nat → Two → Nat → Val → List Nat → List Alt → List Alt → R Unit
  | 0, _, _, _, _, _, _ => .error "too long"
  | n + 1, s, x, w, names, .ctor k r b :: as, .ctor _ _ b' :: as' => do
    let o ← enter s.p x w names (some (k, r))
    (match o with | some q => do both c n (← s.after q) b.is b.tm b'.is b'.tm | none => .ok ())
    bothA c n s x w names as as'
  | n + 1, s, x, w, names, .default b :: as, .default b' :: as' => do
    let o ← enter s.p x w names none
    (match o with | some q => do both c n (← s.after q) b.is b.tm b'.is b'.tm | none => .ok ())
    bothA c n s x w names as as'
  | _, _, _, _, _, [], [] => .ok ()
  | _, _, _, _, _, _, _ => .error "other alternatives"
end

/-- The names of what a function is given: its parameters. -/
def namesOf : List Param → St → List (Key × Nat)
  | [], _ => []
  | q :: qs, p => (match lookup q.x p.env with | some (.ref s) => .obj s | _ => .old q.x, q.x) :: namesOf qs p

/-- No opened object is said to keep another alive. -/
def quiet (p : St) : Bool := p.objs.all fun o => o.lenders.all fun l => !(p.get l).opened

/-- How far the check goes from a function's start, or from that of a copy of its loop, or of a pair of blocks: so many steps. -/
def reach : Nat := 100000

/-- From each state the copies of the loop are for, the copy does what the function does. -/
def loopsOk (c : Both) (old : Fn) : List (Nat × Two) → R Unit
  | [] => .ok ()
  | (l, s) :: loops => do
    let some b := c.news.find? (·.j == l) | .error "no such block"
    if ¬ ((b.params.map (·.x)).Nodup ∧ s.due = [] ∧ s.ok = true ∧ quiet s.p = true) then .error "no state to be in at a jump" else
    both c reach s old.body.is old.body.tm b.body.is b.body.tm
    loopsOk c old loops

/-- From each state that both jump in to a pair of blocks, the two blocks do the same. -/
def meetsOk (c : Both) : List ((Nat × Nat) × Two) → R Unit
  | [] => .ok ()
  | ((j, l), s) :: meets => do
    let some b := c.olds.find? (·.j == j) | .error "no such block"
    let some b' := c.news.find? (·.j == l) | .error "no such block in the new code"
    if ¬ (s.ok = true ∧ quiet s.p = true) then .error "no state to be in at a jump" else
    both c reach s b.body.is b.body.tm b'.body.is b'.body.tm
    meetsOk c meets

/-- `cs`: functions of C's that call no code of Lean's; `blind`: those that look at no count and take none back. -/
structure Granted where
  cs : List String := []
  blind : List String := []

/-- The places where the check starts again: what `Both.loops` and `Both.meets` say. -/
structure Places where
  loops : List (Nat × Two) := []
  meets : List ((Nat × Nat) × Two) := []

def bothFor (me : String) (gr : Granted) (old new : Fn) (pl : Places) : Both :=
  { me, sig := old.sig, sigs := old.callees, cs := gr.cs, blind := gr.blind, olds := blocksB old.body, news := blocksB new.body,
    loops := pl.loops, meets := pl.meets }

/-- Whether `new` does what `old`, function `me`, does. -/
def sameCode (me : String) (gr : Granted) (old new : Fn) (pl : Places) : R Unit := do
  if ¬ (new.sig = old.sig ∧ (old.sig.params.map (·.x)).Nodup) then .error "another signature" else
  distinct (blocksB old.body)
  distinct (blocksB new.body)
  let p := start {} old.sig.params
  if ¬ (quiet p = true) then .error "no state to start in" else
  both (bothFor me gr old new pl) reach { p, names := namesOf old.sig.params p } old.body.is old.body.tm new.body.is new.body.tm
  loopsOk (bothFor me gr old new pl) old pl.loops
  meetsOk (bothFor me gr old new pl) pl.meets

end Own
