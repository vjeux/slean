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
  /-- If it is an object, it has one reference, the function's, and the fields `masked` are lent to the function, which holds
  the references in them itself. (It may be a tagged scalar only where neither its tag nor a field is known: what a function is
  given, or a call returns, held once.) -/
  opened : Bool := false
  masked : List Nat := []
  tag : Option Kind := none
  /-- The known fields. -/
  slots : List (Nat × Val) := []
  /-- The function has promised to leave it untouched, or it lies in the function's own frame. -/
  untouched : Bool := false
  /-- Its place in that frame, if it is there: the variable it was made for. -/
  place : Option Nat := none
  /-- It has been asked whether it is shared, so it is an object, no tagged scalar. -/
  asked : Bool := false
  /-- A number in a cell of its own, of this layout: it was made as one, or read as one. -/
  boxed : Option Nat := none
  /-- If it is an object, it has one reference, the function's, also while it isn't opened: then it may lend what was read of it. (It may be a
  tagged scalar, as an opened one may.) -/
  once : Bool := false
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
    else if q.opened || q.own = 0 || q.untouched then
      .error s!"field {i} of an object was given away, and it is used whole"
    else .ok ((p.setObj r { q with own := q.own - 1, lenders := s :: q.lenders, once := false }).setObj s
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
        .ok (p.setObj s { p.get s with opened := false, once := true })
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

/-- Whether it is certain that it is an object, no tagged scalar: its tag is known, or a field, or that it is a number's cell, or it
was asked whether it is shared. -/
def isObject (o : Obj) : Bool := !o.immediate && (o.asked || o.boxed.isSome || o.tag.isSome || !o.slots.isEmpty)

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
    if q.immediate || q.persistent then p else p.setObj r { q with own := q.own + 1, once := false }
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
    else if o.own = 0 || o.untouched then .error "given away, and it is only borrowed"
    else .ok (p.setObj s { o with own := o.own - 1, once := false })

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

/-- Of the arguments borrowed, those given to parameters that promise to leave them untouched, and the others. -/
def untouchedArgs : List Param → List Val → List Val
  | p :: ps, w :: ws =>
    if p.obj && p.borrow && p.untouched then w :: untouchedArgs ps ws else untouchedArgs ps ws
  | _, _ => []
def looseArgs : List Param → List Val → List Val
  | p :: ps, w :: ws => if p.obj && p.borrow && !p.untouched then w :: looseArgs ps ws else looseArgs ps ws
  | _, _ => []

/-- The arguments given to parameters that take them held once. -/
def heldArgs : List Param → List Val → List Val
  | p :: ps, w :: ws => if p.obj && !p.borrow && p.held then w :: heldArgs ps ws else heldArgs ps ws
  | _, _ => []

/-- Whether `w` may go where something held once is asked for: a tagged scalar, or an object whose one reference the function
holds. -/
def heldOnce (p : St) : Val → Bool
  | .imm _ => true
  | .ref s => (p.get s).opened || (p.get s).once || (p.get s).immediate
  | _ => false

/-- What `w` holds may be counted by somebody else from here on. -/
def shareV (p : St) : Val → St
  | .ref s => p.setObj s { p.get s with once := false }
  | _ => p
def shareAll (p : St) (ws : List Val) : St := ws.foldl shareV p

/-- Whether the function has promised to leave the object `w` untouched. -/
def promised (p : St) : Val → Bool
  | .ref s => (p.get s).untouched && !(p.get s).immediate
  | _ => false

def args (p : St) : List Arg → R (List Val)
  | [] => .ok []
  | a :: as => do let w ← p.arg a; let ws ← args p as; .ok (w :: ws)

/-- A call with signature `σ`. -/
def call (p : St) (σ : Sig) (ys : List Arg) : R St := do
  let vs ← args p ys
  if σ.params.length ≠ ys.length then .error "called with another number of arguments"
  if (looseArgs σ.params vs).any (promised p) then
    .error "what is to be left untouched is given to one that does not promise it"
  if !(heldArgs σ.params vs).all (heldOnce p) then
    .error "what is given to be held once may be held by something else"
  let p := noFlags p
  let p ← closeAll p (borrowedArgs σ.params vs)
  let p ← consumeAll p (ownedArgs σ.params vs)
  -- (what the callee may count isn't known to be held once after it)
  let p := shareAll (tidy p) (looseArgs σ.params vs)
  if (borrowedArgs σ.params vs).all (aliveV p) then .ok p
  else .error "an argument is borrowed after it may have been freed"

/-- Whether `w` is there for certain, whatever becomes of `s`. -/
def aliveWithout (p : St) (s : Nat) : Val → Bool
  | .ref t => alive (p.setObj s { p.get s with own := 0, lenders := [] }) t
  | _ => true

/-- Each of a list's numbers once. -/
def once : List Nat → List Nat
  | [] => []
  | a :: l => if (once l).contains a then once l else a :: once l

/-- After a call with the arguments `vs`, which was made in `p` and leaves `q`: the objects held once before it
that it left untouched. They are held once still, for nothing else was given them. -/
def heldStill (p q : St) (σ : Sig) (vs : List Val) : List Nat :=
  (once ((untouchedArgs σ.params vs).filterMap fun | .ref s => some s | _ => none)).filter fun s =>
    (p.get s).opened && !(q.get s).opened && decide (0 < (q.get s).own) &&
      (looseArgs σ.params vs).all (aliveWithout q s)

/-- Whether `s` is an object in the function's own frame. -/
def inFrame (p : St) (s : Nat) : Bool := (p.get s).place.isSome

/-- Whether it is a number or a persistent object. -/
def fixed (p : St) : Val → Bool
  | .ref t => (p.get t).immediate || (p.get t).persistent
  | .gone => false
  | _ => true

/-- Whether the object `w` may be counted once more: it is there, and the function has not promised to leave it untouched. -/
def countable (p : St) : Val → Bool
  | .ref t => !(p.get t).opened && !(p.get t).untouched && alive p t
  | .gone => false
  | _ => true

/-- Those are opened again. -/
def reopen (q : St) (ss : List Nat) : St := ss.foldl openObj q

def slotsOf : Nat → List Val → List (Nat × Val)
  | _, [] => []
  | i, w :: ws => (i, w.noFlag) :: slotsOf (i + 1) ws

/-- Whether field `i` of `o` is known to be what `vs` has there. -/
def sameField (o : Obj) (vs : List Val) (i : Nat) : Bool :=
  match lookup i o.slots, vs[i]? with
  | some (.ref r), some (.ref s) => r == s
  | some (.imm (some n)), some (.imm (some k)) => n == k
  | _, _ => false

/-- What `let x := e` does, and what `x` then holds. -/
def expr (sigs : List (String × Sig)) (find : String → List (String × Sig) → Option Sig) (p : St) (obj : IsObj) :
    Expr → R (St × Val)
  | .ctor t false _ => .ok (p, .imm (some t.1))
  | .ctor t true ys => do
    let vs ← args p ys
    .ok (p.push { own := 1, opened := true, masked := List.range vs.length, tag := some t, slots := slotsOf 0 vs },
      .ref p.objs.length)
  -- nothing counts it, it is gone when the function returns, and its place holds one at a time
  | .frame x t ys => do
    let vs ← args p ys
    if p.objs.any (·.place == some x) then .error s!"x_{x} is made in the frame while the last one is still there"
    .ok (p.push { own := 1, opened := true, masked := List.range vs.length, tag := some t, slots := slotsOf 0 vs, untouched := true,
                  place := some x }, .ref p.objs.length)
  | .reuse x t ys left => do
    let vs ← args p ys
    let new : Obj := { own := 1, opened := true, masked := List.range vs.length, tag := some t, slots := slotsOf 0 vs }
    match ← p.var x with
    | .ref s =>
      let o := p.get s
      if o.immediate then
        if left.cell then .error s!"nothing asks whether x_{x} is a cell, and it is none" else .ok (p.push new, .ref p.objs.length)
      else if !o.opened then .error s!"the cell of x_{x} is written, and something else may hold it"
      else if o.untouched then .error s!"the cell of x_{x} is in the frame, and would be written for an object that is not"
      else if o.tag.all fun k => k.2 ≠ t.2 then .error s!"the cell of x_{x} may be of another size"
      else if left.tag && o.tag != some t then .error s!"the tag of x_{x} is left as it is, and it is another one"
      else if !left.fields.all (sameField o vs) then .error s!"a field of x_{x} is left as it is, and may be another one"
      else .ok (((tidy (noFlags p)).setObj s {}).push new, .ref p.objs.length)
    | _ => if left.cell then .error s!"nothing asks whether x_{x} is a cell, and it is none" else .ok (p.push new, .ref p.objs.length)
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
  | .elem d x _ => do
    let w ← p.arg d
    match ← p.var x with
    | .ref s => do
      if inFrame p s then .error s!"an element of x_{x}, which is no array, is read"
      -- (what stands for an element that is not there is counted, for nobody, so it is never freed)
      let never := fixed p w
      let p ← closeV (if never then p else noFlags p) w
      let p ← close (fuel p) p s
      let p := if never then tidy p else shareV (tidy p) w
      if !alive p s then .error s!"an element of x_{x} is read after it may have been freed"
      else if !never && !countable p w then .error s!"what stands for an element that x_{x} has not is counted, and may not be"
      else if !obj then .ok (p, .imm none)
      else if (p.get s).persistent && never then .ok (p.push { persistent := true }, .ref p.objs.length)
      else if (p.get s).persistent || (p.get s).outer then .ok (p.push { outer := true }, .ref p.objs.length)
      else .ok (p.push { lenders := [s] }, .ref p.objs.length)
    | _ => .error s!"an element of x_{x}, not an object, is read"
  | .scalar _ x => do
    if aliveV p (← p.var x) then .ok (p, .imm none)
    else .error s!"x_{x} is read after it may have been freed"
  | .const _ => .ok (result p obj { persistent := true })
  | .interp _ => .ok (result p obj { outer := true })
  | .call f ys => match find f sigs with
    | none => .error s!"no signature of {f}"
    | some σ => do
      let q ← call p σ ys
      let ks := heldStill p q σ (← args p ys)
      if (List.range q.objs.length).any fun s => inFrame q s && !(q.get s).opened && !ks.contains s then
        .error "an object of the frame is given with something of its own to one that may keep that"
      .ok (result (reopen q ks) obj { own := 1, once := σ.held })
  | .pap f ys => match find f sigs with
    | none => .error s!"no signature of {f}"
    | some σ =>
      -- (whoever applies it gives it anything)
      if σ.params.any (·.held) then .error s!"a closure is made of {f}, which takes something held once"
      else match ys with
        -- one that holds nothing may be made once, and never counted
        | [] => .ok (p.push { own := 1 }, .ref p.objs.length)
        | ys => do
          let vs ← args p ys
          .ok (p.push { own := 1, opened := true, masked := List.range vs.length, tag := some (245, 0), slots := slotsOf 0 vs },
            .ref p.objs.length)
  | .ap f ys => do
    let vs ← args p (.var f :: ys)
    let p ← consumeAll (noFlags p) vs
    .ok (result (tidy p) obj { own := 1 })
  | .leaf _ => .ok (p.push { own := 1 }, .ref p.objs.length)
  | .boxed l _ _ => .ok (p.push { own := 1, boxed := some l }, .ref p.objs.length)
  | .unbox l _ x => do
    let w ← p.var x
    if !aliveV p w then .error s!"x_{x} is read after it may have been freed"
    else match w with
      | .ref s => .ok (if (p.get s).immediate then p else p.setObj s { p.get s with boxed := some l }, .imm none)
      | _ => .ok (p, .imm none)
  | .num n => .ok (p, .imm (some n))
  | .small _ => .ok (p, .imm none)
  | .isShared x => do
    match ← p.var x with
    | .ref s =>
      if (p.get s).immediate then .error s!"a tagged scalar is asked whether it is shared"
      else if (p.get s).untouched then .error s!"x_{x} is asked whether it is shared, and it is to be left untouched"
      else if !alive p s then .error s!"x_{x} is read after it may have been freed"
      else .ok (p.setObj s { p.get s with asked := true }, if (p.get s).opened then .imm (some 0) else .flag s)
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
    .ok (p.setObj s { p.get s with tag := (p.get s).tag.map fun t => (k, t.2), boxed := none })
  | .sset x _ _ => do let _ ← own1 p x; .ok p
  | .inc x n => do
    match ← p.var x with
    | .ref s =>
      if (p.get s).immediate || (p.get s).persistent then .ok p
      else if (p.get s).untouched then .error s!"x_{x} is counted, and it is to be left untouched"
      else do
        let p ← close (fuel p) (noFlags p) s
        let p := tidy p
        if alive p s then .ok (p.setObj s { p.get s with own := (p.get s).own + n, once := false })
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
