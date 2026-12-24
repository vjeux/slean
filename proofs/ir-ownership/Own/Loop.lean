import Own.Body

/-! # A loop's state in registers: whether a function with a copy of its loop does what it did

The new code has, for a state the function is in when it calls itself last, a copy of its own code: a join point
whose parameters are the cells it holds alone and what is in them. There a known field is not read, a cell known to
be the function's alone is not asked whether it is, a count taken and given back is left out, and a store waits
until something else could see it. -/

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

/-- What a variable's number says of its type: two that hold one value hold the same bits when it agrees. -/
def ty (x : Nat) : Nat := x % 16

namespace Two

def named (t : Two) (k : Key) (u : Nat) : Bool := t.names.contains (k, u)

/-- Whether `u` holds the value `w` says. -/
def valIs (t : Two) (u : Nat) : Val → Bool
  | .ref s => t.named (.obj s) u || (match (t.p.get s).immediate, (t.p.get s).tag with
    | true, some (n, 0) => t.named (.num n) u
    | _, _ => false)
  | .imm (some n) => t.named (.num n) u
  | _ => false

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
    else .ok (p.setObj r { p.get r with own := (p.get r).own + k })
  else .error "counted after it may have been freed"

/-! ## Steps of one code alone -/

/-- What the function and its callees are: `cs`, the C functions it calls, which call no code of Lean's. -/
structure Both where
  me : String
  sig : Sig
  sigs : List (String × Sig)
  cs : List String
  olds : List Block
  news : List Block
  /-- For each copy of the loop, the state it is for, its own parameters bound. -/
  loops : List (Nat × Two)

/-- What the new code does alone, while the old is at `is`: a store that waited, a count that was due. -/
def newOnly (s : Two) (is : List Instr) : List Instr → Option (R (Two × List Instr))
  | .jdecl .. :: js => some (.ok (s, js))
  | .inc v k :: js =>
    match s.due.find? fun (r, m) => s.named (.obj r) v && k ≤ m && !uncounted s.p r with
    | some (r, _) => some do
      let some due := takeDue r k s.due | .error "less is due"
      return (← { s with due }.after (← takeRef s.p r k), js)
    | none =>
      -- (what nothing counts)
      if s.names.any fun (k, u) => u == v && (match k with
        | .obj r => uncounted s.p r
        | .num _ => true
        | .old _ => false) then some (.ok (s, js)) else none
  | .set v i z :: js =>
    match s.wait.find? fun (r, i') => i' == i && s.named (.obj r) v && (lookup i (s.p.get r).slots).any (s.argVal · z) with
    | some (r, _) => some (.ok ({ s with wait := s.wait.filter (· != (r, i)) }, js))
    | none => none
  | .vdecl v _ (.num k) :: js =>
    match is with
    | .vdecl x _ (.num k') :: _ => if k == k' && ty x == ty v && !s.names.any (fun (n, u) => n == .num k && ty u == ty v) then none
      else some (.ok (s.bindNew v (.num k), js))
    | _ => some (.ok (s.bindNew v (.num k), js))
  | _ => none

/-- Whether `d` is known to be a number or persistent. -/
def neverCounted (p : St) (d : Arg) : Bool :=
  match p.arg d with
  | .ok w => fixed p w
  | .error _ => false

/-- Whether the next instructions of both are one. -/
def sameExpr (c : Both) (s : Two) : Expr → Expr → Bool
  | .ctor k r ys, .ctor k' r' ys' => k == k' && r == r' && s.argsAre ys ys'
  | .proj i x, .proj i' u => i == i' && s.isIt x u && (match lookup x s.p.env with
    | some (.ref r) => !s.wait.contains (r, i)
    | _ => false)
  -- (what stands for an element is never counted: what waits for the object could not be told from that)
  | .elem d x i, .elem d' x' i' => s.argIs d d' && s.isIt x x' && s.argIs i i' && neverCounted s.p d
  | .scalar k x, .scalar k' u => k == k' && s.isIt x u
  | .const f, .const f' => f == f'
  | .interp f, .interp f' => f == f'
  | .call f ys, .call f' ys' => f == f' && s.argsAre ys ys' && c.cs.contains f && s.noDue &&
    -- (an object it left untouched would be opened again, whatever waited for it)
    (findSig f c.sigs).all fun σ => σ.params.all fun p => !p.untouched
  | .pap f ys, .pap f' ys' => f == f' && s.argsAre ys ys'
  | .leaf a, .leaf b => a == b
  | .boxed x, .boxed u => s.isIt x u
  | .num n, .num n' => n == n'
  | .small x, .small u => s.isIt x u
  | .isShared x, .isShared u => s.isIt x u && s.noDue
  | _, _ => false

def sameInstr (c : Both) (s : Two) : Instr → Instr → Bool
  | .vdecl x o e, .vdecl v o' e' => ty x == ty v && o == o' && sameExpr c s e e'
  | .set x i y, .set v i' z => i == i' && s.isIt x v && s.argIs y z
  | .setTag x k, .setTag v k' => k == k' && s.isIt x v
  | .sset x k y, .sset v k' z => k == k' && s.isIt x v && s.isIt y z
  | .dec x k, .dec v k' => k == k' && s.isIt x v && s.noDue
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

/-- Whether the new code asks the same of `x`. -/
def sameCase (s : Two) (x : Nat) (as : List Alt) : List Instr → Term → Bool
  | [], .case v as' => s.isIt x v && sameAlts as as'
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
        | some (.ref a) => if o && s.names.any (·.1 == .obj a) && !heads c s (.vdecl x o e :: is) js then some known else none
        | _ => none
      | _ => none
    | .isShared y => match lookup y s.p.env with
      | some (.ref r) => if (s.p.get r).opened && s.apart r && isObject (s.p.get r) then some known else none
      | _ => none
    | .num k => if s.names.any (fun (n, u) => n == .num k && ty u == ty x) then some known else none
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
    if sameCase s x as js u then none else
      match (lookup x s.p.env).bind (kindOf s.p) with
      | some (k, isRef) => (alternative k isRef as).map fun b => .ok (s, b.is, b.tm)
      | none => none
  | _, _ => none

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
      let names := (s.names.filterMap fun (k, u) => if k == .obj a then some (Key.obj s.p.objs.length, u) else none) ++ s.names
      if uncounted s.p a then
        .ok ({ s with p := s.p.push { o with own := 1, outer := true }, names }, .ref s.p.objs.length)
      else if !o.opened then
        if o.untouched && decide (0 < o.own) then .error "an object to be left untouched" else
        .ok ({ s with p := (s.p.setObj a { o with own := o.own - min 1 o.own }).push { o with own := min 1 o.own }, names }, .ref s.p.objs.length)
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
def numbersFor : List Param → List Val → Bool
  | p :: ps, w :: ws => (p.obj || (match w with | .imm _ | .flag _ => true | _ => false)) && numbersFor ps ws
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
      if numbersFor c.sig.params vs = true ∧ entails p e.p (guess p e.p) = true ∧ stands c e s s' (guess p e.p) b ys zs = true ∧
          expected e s (guess p e.p) = true then .ok ()
      else .error "not in the loop's state"
    else .error "references are due at a jump, or it gives another number of arguments"
  | _, _ => .error "no such loop"

/-! ## Both together -/

/-- A number that an object's field may hold gets a name: what it is may be asked of the field later. -/
def nameNumber (p : St) (x : Nat) : St :=
  if ty x == 0 && lookup x p.env == some (.imm none) then (p.push { own := 1, outer := true }).bind x (.ref p.objs.length) else p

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
  | .dec .., _ => s.after (← step c.sigs findSig s.p i)
  | .del x, _ =>
    let q ← step c.sigs findSig s.p i
    match lookup x s.p.env with
    | some (.ref r) =>
      if !(s.p.get r).immediate && !s.apart r then .error "an object is freed that something else may hold"
      ({ s with wait := s.wait.filter (·.1 != r) }).after q
    | _ => s.after q
  | _, _ => .error "no such step"

/-- The function calls itself last: what it gives, and whether it returns what the call returns. -/
def selfCall (c : Both) : List Instr → Term → Option (Bool × List Arg)
  | [.vdecl x o (.call f ys)], .ret (.var x') => if f = c.me then some (x' == x && o == c.sig.ret, ys) else none
  | _, _ => none

/-- The old code calls itself last, with `ys`, and the new one goes back to a copy of the loop, or calls itself too. -/
def lastCall (c : Both) (s : Two) (ys : List Arg) : List Instr → Term → R Unit
  | [], .jmp l zs => loopTo c s l ys zs
  | [.vdecl v o (.call f zs)], .ret (.var v') =>
    if f = c.me ∧ o = c.sig.ret ∧ v' = v ∧ s.argsAre ys zs = true ∧ s.noDue = true ∧ s.wait = [] then do
      let _ ← call s.p c.sig ys
      .ok ()
    else .error "another call"
  | _, _ => .error "another end"

mutual
/-- Whether the old code `is; t` and the new one `js; u` do the same from `s` on. -/
def both (c : Both) : Nat → Two → List Instr → Term → List Instr → Term → R Unit
  | 0, _, _, _, _, _ => .error "too long"
  | n + 1, s, is, t, js, u =>
    match newOnly s is js with
    | some r => do let (s, js) ← r; both c n s is t js u
    | none => match oldOnly c s js u is t with
      | some r => do let (s, is, t) ← r; both c n s is t js u
      | none => match selfCall c is t with
        | some (true, ys) => lastCall c s ys js u
        | some (false, _) => .error "the call of itself is not last"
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

/-- From each state the copies of the loop are for, the copy does what the function does. -/
def loopsOk (c : Both) (old : Fn) : List (Nat × Two) → R Unit
  | [] => .ok ()
  | (l, s) :: loops => do
    let some b := c.news.find? (·.j == l) | .error "no such block"
    if ¬ ((b.params.map (·.x)).Nodup ∧ s.due = [] ∧ s.ok = true ∧ quiet s.p = true) then .error "no state to be in at a jump" else
    both c 100000 s old.body.is old.body.tm b.body.is b.body.tm
    loopsOk c old loops

def bothFor (me : String) (cs : List String) (old new : Fn) (loops : List (Nat × Two)) : Both :=
  { me, sig := old.sig, sigs := old.callees, cs, olds := blocksB old.body, news := blocksB new.body, loops }

/-- Whether `new` does what `old`, function `me`, does, `loops` being the states its copies of the loop are for. -/
def sameLoops (me : String) (cs : List String) (old new : Fn) (loops : List (Nat × Two)) : R Unit := do
  if ¬ (new.sig = old.sig ∧ (old.sig.params.map (·.x)).Nodup) then .error "another signature" else
  distinct (blocksB old.body)
  distinct (blocksB new.body)
  let p := start {} old.sig.params
  if ¬ (quiet p = true) then .error "no state to start in" else
  both (bothFor me cs old new loops) 100000 { p, names := namesOf old.sig.params p } old.body.is old.body.tm new.body.is new.body.tm
  loopsOk (bothFor me cs old new loops) old loops

end Own
