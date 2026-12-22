import Own.State

/-! # The checker's core: what is known on a path, and how each instruction changes it -/

namespace Own

/-- What a variable holds. -/
inductive Val where
  /-- A number, or a tagged scalar, with its value when it is known. -/
  | imm (k : Option Nat)
  /-- Object `s`; or a tagged scalar not told apart from one yet. -/
  | ref (s : Nat)
  /-- What `isShared` answered of object `s`: 0 means that it has one reference. -/
  | flag (s : Nat)
  | gone
  deriving DecidableEq, Repr, Inhabited

/-- What is known of an object. -/
structure Obj where
  /-- The references the function holds. -/
  own : Nat := 0
  /-- Objects each of which keeps it alive while it is alive itself. -/
  lenders : List Nat := []
  /-- Alive until the function returns: a borrowed argument, or what one reaches. -/
  outer : Bool := false
  /-- Never counted, never freed. -/
  persistent : Bool := false
  /-- A tagged scalar after all. -/
  immediate : Bool := false
  /-- It has one reference, the function's; the fields `masked` are lent to the function, which holds
  the references in them itself. -/
  opened : Bool := false
  masked : List Nat := []
  tag : Option Kind := none
  /-- The known fields. -/
  slots : List (Nat × Val) := []
  deriving DecidableEq, Repr, Inhabited

structure St where
  env : List (Nat × Val) := []
  objs : List Obj := []
  deriving DecidableEq, Repr, Inhabited

abbrev R := Except String

def lookup {β} (a : Nat) : List (Nat × β) → Option β
  | [] => none
  | (b, v) :: xs => if a = b then some v else lookup a xs

namespace St

def get (p : St) (s : Nat) : Obj := p.objs.getD s {}
def setObj (p : St) (s : Nat) (o : Obj) : St := { p with objs := p.objs.set s o }
def push (p : St) (o : Obj) : St := { p with objs := p.objs ++ [o] }
def bind (p : St) (x : Nat) (w : Val) : St := { p with env := (x, w) :: p.env }

/-- What `x` holds, if it may still be used. -/
def var (p : St) (x : Nat) : R Val :=
  match lookup x p.env with
  | some .gone => .error s!"x_{x} is used after it was given away"
  | some w => .ok w
  | none => .error s!"x_{x} is not bound here"

def arg (p : St) : Arg → R Val
  | .erased => .ok (.imm (some 0))
  | .var x => p.var x

end St

def Obj.base (o : Obj) : Bool := decide (0 < o.own) || o.persistent || o.outer || o.immediate

def aliveF (p : St) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, s => (p.get s).base || (p.get s).lenders.any (aliveF p n)

/-- Whether object `s` is there for certain. -/
def alive (p : St) (s : Nat) : Bool := aliveF p (p.objs.length + 1) s

def Val.noFlag : Val → Val
  | .flag _ => .imm none
  | w => w

/-- Forgets what `isShared` answered: a count may change. -/
def noFlags (p : St) : St := { p with env := p.env.map fun k => (k.1, k.2.noFlag) }

/-- An opened object keeps nothing alive for others: its fields may change. -/
def tidy (p : St) : St :=
  { p with objs := p.objs.map fun o => { o with lenders := o.lenders.filter fun l => !(p.get l).opened } }

/-! ## Opening an object, and closing it -/

/-- Field `i` of the opened `s` is the object's again, with the reference in it. -/
def giveBack (p : St) (s i : Nat) : R St :=
  let o := p.get s
  if o.opened = false then .error "an object holds itself" else
  match lookup i o.slots with
  | some (.ref r) =>
    let q := p.get r
    if r = s then .error "an object holds itself"
    else if q.immediate || q.persistent then
      .ok (p.setObj s { o with masked := o.masked.filter (· != i) })
    else if q.opened || q.own = 0 then .error s!"field {i} of an object was given away, and it is used whole"
    else .ok ((p.setObj r { q with own := q.own - 1, lenders := s :: q.lenders }).setObj s
      { o with masked := o.masked.filter (· != i) })
  | some (.imm _) => .ok (p.setObj s { o with masked := o.masked.filter (· != i) })
  | _ => .error s!"field {i} of an object holds nothing, and it is used whole"

mutual
/-- Puts the references of its lent fields back into `s`, which others may now see. -/
def close : Nat → St → Nat → R St
  | 0, _, _ => .error "nested too deep"
  | n + 1, p, s =>
    if (p.get s).opened then do
      let p ← closeFields n (p.get s).masked p s
      if (p.get s).masked = [] then
        .ok (p.setObj s { p.get s with opened := false })
      else .error "fields left open"
    else .ok p
def closeFields : Nat → List Nat → St → Nat → R St
  | 0, _, _, _ => .error "nested too deep"
  | _ + 1, [], p, _ => .ok p
  | n + 1, i :: is, p, s => do
    let p ← closeV' n p (lookup i (p.get s).slots)
    let p ← giveBack p s i
    closeFields n is p s
def closeV' : Nat → St → Option Val → R St
  | 0, _, _ => .error "nested too deep"
  | n + 1, p, some (.ref r) => close n p r
  | _ + 1, p, _ => .ok p
end

def fuel (p : St) : Nat := 4 * p.objs.length + 300

def closeV (p : St) : Val → R St
  | .ref s => close (fuel p) p s
  | _ => .ok p

/-- The fields of `s` known to hold something that is there, each once. -/
def liveSlots (p : St) (s : Nat) : List (Nat × Val) :=
  let rec go : List Nat → List (Nat × Val) → List (Nat × Val)
    | _, [] => []
    | seen, (i, w) :: xs =>
      if seen.contains i then go seen xs else
      match w with
      | .ref r => if alive p r && r != s && decide (r < p.objs.length) then (i, w) :: go (i :: seen) xs else go (i :: seen) xs
      | .imm _ => (i, w) :: go (i :: seen) xs
      | _ => go (i :: seen) xs
  go [] (p.get s).slots

/-- The function holds the reference in a field. -/
def lendOne (p : St) : Val → St
  | .ref r => let q := p.get r
    if q.immediate || q.persistent then p else p.setObj r { q with own := q.own + 1 }
  | _ => p

/-- `s` has one reference, the function's: the function holds those in its known fields too. -/
def openObj (p : St) (s : Nat) : St :=
  let ks := liveSlots p s
  let p' := ks.foldl (fun p k => lendOne p k.2) p
  tidy (p'.setObj s { p'.get s with opened := true, masked := ks.map (·.1), slots := ks })

/-! ## Values given and taken -/

/-- Gives one reference of `w` away. -/
def consume (p : St) (w : Val) : R St :=
  match w with
  | .imm _ | .flag _ => .ok p
  | .gone => .error "given away twice"
  | .ref s => do
    let p ← close (fuel p) p s
    let o := p.get s
    if o.immediate || o.persistent then .ok p
    else if o.own = 0 then .error "given away, and it is only borrowed"
    else .ok (p.setObj s { o with own := o.own - 1 })

/-- A new object, or a number: what a call returns. -/
def result (p : St) (obj : IsObj) (o : Obj) : St × Val :=
  if obj then (p.push o, .ref p.objs.length) else (p, .imm none)

def consumeAll (p : St) : List Val → R St
  | [] => .ok p
  | w :: ws => do consumeAll (← consume p w) ws

def closeAll (p : St) : List Val → R St
  | [] => .ok p
  | w :: ws => do closeAll (← closeV p w) ws

def aliveV (p : St) : Val → Bool
  | .ref s => alive p s
  | .gone => false
  | _ => true

/-- The arguments given to owned parameters, and to borrowed ones. -/
def ownedArgs : List Param → List Val → List Val
  | p :: ps, w :: ws => if p.obj && !p.borrow then w :: ownedArgs ps ws else ownedArgs ps ws
  | _, _ => []
def borrowedArgs : List Param → List Val → List Val
  | p :: ps, w :: ws => if p.obj && p.borrow then w :: borrowedArgs ps ws else borrowedArgs ps ws
  | _, _ => []

def args (p : St) : List Arg → R (List Val)
  | [] => .ok []
  | a :: as => do let w ← p.arg a; let ws ← args p as; .ok (w :: ws)

/-- A call with signature `σ`. -/
def call (p : St) (σ : Sig) (ys : List Arg) : R St := do
  let vs ← args p ys
  if σ.params.length ≠ ys.length then .error "called with another number of arguments"
  let p := noFlags p
  let p ← closeAll p (borrowedArgs σ.params vs)
  let p ← consumeAll p (ownedArgs σ.params vs)
  let p := tidy p
  if (borrowedArgs σ.params vs).all (aliveV p) then .ok p
  else .error "an argument is borrowed after it may have been freed"

def slotsOf : Nat → List Val → List (Nat × Val)
  | _, [] => []
  | i, w :: ws => (i, w.noFlag) :: slotsOf (i + 1) ws

/-- What `let x := e` does, and what `x` then holds. -/
def expr (sigs : List (String × Sig)) (find : String → List (String × Sig) → Option Sig) (p : St) (obj : IsObj) :
    Expr → R (St × Val)
  | .ctor t false _ => .ok (p, .imm (some t.1))
  | .ctor t true ys => do
    let vs ← args p ys
    .ok (p.push { own := 1, opened := true, masked := List.range vs.length, tag := some t, slots := slotsOf 0 vs },
      .ref p.objs.length)
  | .reuse x t ys => do
    let vs ← args p ys
    let new : Obj := { own := 1, opened := true, masked := List.range vs.length, tag := some t, slots := slotsOf 0 vs }
    match ← p.var x with
    | .ref s =>
      let o := p.get s
      if o.immediate then .ok (p.push new, .ref p.objs.length)
      else if !o.opened then .error s!"the cell of x_{x} is written, and something else may hold it"
      else if o.tag.all fun k => k.2 ≠ t.2 then .error s!"the cell of x_{x} may be of another size"
      else .ok (((tidy (noFlags p)).setObj s {}).push new, .ref p.objs.length)
    | _ => .ok (p.push new, .ref p.objs.length)
  | .proj i x => do
    match ← p.var x with
    | .ref s =>
      let o := p.get s
      if o.immediate then .error s!"field {i} of a tagged scalar is read"
      else if !alive p s then .error s!"field {i} of x_{x} is read after it may have been freed"
      else match lookup i o.slots with
        | some .gone => .error s!"field {i} of x_{x} holds nothing"
        | some w => .ok (p, w)
        | none =>
          if !obj then .ok (p.setObj s { o with slots := (i, .imm none) :: o.slots }, .imm none)
          else
            let n := p.objs.length
            let o' := { o with slots := (i, .ref n) :: o.slots }
            if o.persistent then .ok ((p.setObj s o').push { persistent := true }, .ref n)
            else if o.opened then
              if o.masked.contains i then .error s!"field {i} of x_{x} was given away"
              else .ok ((p.setObj s { o' with masked := i :: o.masked }).push { own := 1 }, .ref n)
            else if o.outer then .ok ((p.setObj s o').push { outer := true }, .ref n)
            else .ok ((p.setObj s o').push { lenders := [s] }, .ref n)
    | _ => .error s!"field {i} of x_{x}, not an object, is read"
  | .elem x _ => do
    match ← p.var x with
    | .ref s => do
      let p ← close (fuel p) p s
      let p := tidy p
      if !alive p s then .error s!"an element of x_{x} is read after it may have been freed"
      else if !obj then .ok (p, .imm none)
      else if (p.get s).persistent then .ok (p.push { persistent := true }, .ref p.objs.length)
      else if (p.get s).outer then .ok (p.push { outer := true }, .ref p.objs.length)
      else .ok (p.push { lenders := [s] }, .ref p.objs.length)
    | _ => .error s!"an element of x_{x}, not an object, is read"
  | .scalar _ x => do
    if aliveV p (← p.var x) then .ok (p, .imm none)
    else .error s!"x_{x} is read after it may have been freed"
  | .const _ => .ok (result p obj { persistent := true })
  | .call f ys => match find f sigs with
    | none => .error s!"no signature of {f}"
    | some σ => do .ok (result (← call p σ ys) obj { own := 1 })
  | .pap _ ys => do
    let vs ← args p ys
    let p ← consumeAll (noFlags p) vs
    .ok ((tidy p).push { own := 1 }, .ref p.objs.length)
  | .ap f ys => do
    let vs ← args p (.var f :: ys)
    let p ← consumeAll (noFlags p) vs
    .ok (result (tidy p) obj { own := 1 })
  | .leaf _ | .boxed _ => .ok (p.push { own := 1 }, .ref p.objs.length)
  | .num n => .ok (p, .imm (some n))
  | .small _ => .ok (p, .imm none)
  | .isShared x => do
    match ← p.var x with
    | .ref s =>
      if (p.get s).immediate then .error s!"a tagged scalar is asked whether it is shared"
      else if !alive p s then .error s!"x_{x} is read after it may have been freed"
      else if (p.get s).opened then .ok (p, .imm (some 0))
      else .ok (p, .flag s)
    | _ => .error s!"x_{x}, not an object, is asked whether it is shared"

/-- The object `x` holds, which may be changed: the function holds the one reference to it. -/
def own1 (p : St) (x : Nat) : R Nat := do
  match ← p.var x with
  | .ref s => if (p.get s).opened then .ok s else .error s!"x_{x} is changed, and something else may hold it"
  | _ => .error s!"x_{x}, not an object, is changed"

def consumeN : Nat → St → Val → R St
  | 0, p, _ => .ok p
  | n + 1, p, w => do consumeN n (← consume p w) w

def step (sigs : List (String × Sig)) (find : String → List (String × Sig) → Option Sig) (p : St) : Instr → R St
  | .vdecl x obj e => do
    let (p, w) ← expr sigs find (tidy p) obj e
    .ok (p.bind x w)
  | .jdecl .. => .ok p
  | .set x i y => do
    let s ← own1 p x
    let w ← p.arg y
    let p := tidy (noFlags p)
    let o := p.get s
    .ok (p.setObj s { o with
      masked := if o.masked.contains i then o.masked else i :: o.masked
      slots := (i, w.noFlag) :: o.slots.filter (·.1 != i) })
  | .setTag x k => do
    let s ← own1 p x
    let p := tidy (noFlags p)
    .ok (p.setObj s { p.get s with tag := (p.get s).tag.map fun t => (k, t.2) })
  | .sset x _ _ => do let _ ← own1 p x; .ok p
  | .inc x n => do
    match ← p.var x with
    | .ref s =>
      if (p.get s).immediate || (p.get s).persistent then .ok p
      else do
        let p ← close (fuel p) (noFlags p) s
        let p := tidy p
        if alive p s then .ok (p.setObj s { p.get s with own := (p.get s).own + n })
        else .error s!"x_{x} is counted after it may have been freed"
    | _ => .ok p
  | .dec x n => do
    let w ← p.var x
    let p ← consumeN n (noFlags p) w
    .ok (tidy p)
  | .del x => do
    match ← p.var x with
    | .ref s =>
      if (p.get s).immediate then .ok p
      else if (p.get s).opened then
        let p := tidy (noFlags p)
        .ok (p.setObj s {})
      else .error s!"x_{x} is freed, and something else may hold it"
    | _ => .ok p

end Own
