import Own.Check

/-! # A function's certificate: the states its join points are entered in, checked to be enough -/

namespace Own

/-! ## When a state is known to be another, seen from a join point -/

/-- Whether what `w` says, of the first state, gives what `w'` says, of the second; `m`: the first
state's object that is each of the second's. -/
def valLe (p : St) (m : List Nat) : Val → Val → Bool
  | _, .gone => true
  | .imm _, .imm none => true
  | .imm k, .imm k' => k = k'
  | .flag _, .imm none => true
  | .ref s, .imm none => (p.get s).immediate
  | .ref s, .ref t => m[t]? = some s
  | .flag s, .flag t => m[t]? = some s
  | _, _ => false

/-- Whether `s` is kept alive by `l`, through others perhaps. -/
def lendsTo (p : St) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, l, s => (p.get s).lenders.any fun k => k = l || lendsTo p n l k

def objLe (p : St) (m : List Nat) (s : Nat) (o' : Obj) : Bool :=
  let o := p.get s
  decide (o'.own ≤ o.own) &&
  (!o'.persistent || o.persistent) &&
  (!o'.outer || o.outer || o.persistent) &&
  (!o'.immediate || o.immediate) &&
  o'.opened == o.opened && (!(o'.opened || inFrame p s) || decide (0 < o'.own)) &&
  decide (o'.masked = o.masked) &&
  (o'.tag.isNone || o'.tag == o.tag) &&
  (!o.immediate || o'.immediate || o'.tag.isNone) &&
  (o'.slots.all fun (i, w') => (lookup i o.slots).any fun w => valLe p m w w') &&
  (o'.lenders.all fun l' => (m[l']?).any fun l => lendsTo p (p.objs.length + 1) l s) &&
  o'.untouched == o.untouched && o'.place == o.place &&
  -- (one that is there and has a constructor or a field is an object, asked or not)
  (!o'.asked || o.asked || (o.base && isObject o)) && (o'.boxed.isNone || o'.boxed == o.boxed) &&
  (!o'.once || (o.once && decide (0 < o'.own)))

/-- Whether state `p` is one state `q` tells of, whose object `t` is `p`'s object `m[t]`. -/
def entails (p q : St) (m : List Nat) : Bool :=
  decide (m.length = q.objs.length) && decide m.Nodup && (m.all fun s => decide (s < p.objs.length)) &&
  (q.env.all fun (x, w') => (lookup x p.env).any fun w => valLe p m w w') &&
  -- an opened object is not forgotten: nothing could put its fields back; nor is one in the frame
  ((List.range p.objs.length).all fun s => !((p.get s).opened || inFrame p s) || m.contains s) &&
  (List.range q.objs.length).all fun t => objLe p m (m.getD t 0) (q.get t)

/-- What keeps `s` alive, the nearest first. -/
def lendersOf (p : St) : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, ls => ls ++ lendersOf p n (ls.flatMap fun l => (p.get l).lenders).eraseDups

/-- Whether the first state's object `l` may be what the second says `o'` of, by itself. -/
def like (p : St) (l : Nat) (o' : Obj) : Bool :=
  let o := p.get l
  decide (o'.own ≤ o.own) && (!o'.outer || o.outer || o.persistent) && o'.opened == o.opened && (!o'.once || o.once) &&
    o'.untouched == o.untouched && o'.place == o.place

/-- A guess at `m`, checked by `entails`: the objects that variables and known fields lead to, those of `more` too, then
those that only lend, which the second state may name by another of the chain. -/
def guess (p q : St) (more : List (Val × Val) := []) : List Nat := Id.run do
  let mut m : List (Nat × Nat) := []
  let mut work : List (Val × Val) := (q.env.filterMap fun (x, w') => (lookup x p.env).map (·, w')) ++ more
  let mut n := 20 * (q.objs.length + q.env.length) + 200
  while n > 0 do
    n := n - 1
    match work with
    | (.ref s, .ref t) :: rest | (.flag s, .flag t) :: rest =>
      if (lookup t m).isSome then work := rest else
      m := (t, s) :: m
      work := rest ++ (q.get t).slots.filterMap fun (i, w') => (lookup i (p.get s).slots).map (·, w')
    | _ :: rest => work := rest
    | [] =>
      let left := m.reverse.findSome? fun (t, s) => (q.get t).lenders.findSome? fun l' =>
        if (lookup l' m).isSome then none else
          ((lendersOf p 20 (p.get s).lenders).find? fun l => like p l (q.get l') && !m.any (·.2 == l)).map (·, l')
      match left with
      | some (l, l') => work := [(.ref l, .ref l')]
      | none => break
  return (List.range q.objs.length).map fun t => (lookup t m).getD (p.objs.length)

/-! ## The walk -/

/-- The parameters of a block bound to what a jump gives. -/
def bindParams (p : St) : List Param → List Val → St
  | q :: qs, w :: ws => bindParams (p.bind q.x w) qs ws
  | _, _ => p

/-- `p`, where the object of `x` is whole again, what its fields hold back in them, if `q`, where `x` holds `w`, says that it is. -/
def wholeOne (p q : St) (x : Nat) (w : Val) : R St :=
  match w, lookup x p.env with
  | .ref t, some (.ref s) => if (q.get t).opened then .ok p else close (fuel p) p s
  | _, _ => .ok p

/-- The same of all these variables. -/
def wholeAs (p q : St) : List (Nat × Val) → R St
  | [] => .ok p
  | (x, w) :: xs => do wholeAs (← wholeOne p q x w) q xs

/-- Whether `q` tells of the state `p`, as it is or with the objects whole that `q` says are. -/
def tellsOf (q p : St) : Bool :=
  entails p q (guess p q) || match wholeAs p q q.env with
    | .ok p => entails p q (guess p q)
    | .error _ => false

/-- A jump to block `j`: some state of the certificate tells of this one. -/
def jump (S : List (Nat × St)) (blocks : List Block) (p : St) (j : Nat) (ys : List Arg) : R Unit := do
  match blocks.find? (·.j == j) with
  | none => .error s!"no block {j}"
  | some b =>
    let vs ← args p ys
    if b.params.length ≠ ys.length then .error s!"block {j} takes another number of arguments"
    let p' := bindParams p b.params vs
    if S.any fun (k, q) => k == j && tellsOf q p' then .ok ()
    else .error s!"no state of the certificate at a jump to block {j}"

/-- Whether nothing but the reference the function holds is known to keep `s` alive. -/
def alone (p : St) (s : Nat) : Bool :=
  let p' := p.setObj s { p.get s with own := 0, lenders := [] }
  !(p.get s).lenders.any (alive p')

def named : List Alt → List Nat
  | [] => []
  | .ctor k _ _ :: as => k.1 :: named as
  | .default _ :: as => named as

/-- What an alternative knows of `x`, in state `p`: a state, or that it is not entered. -/
def enter (p : St) (x : Nat) (w : Val) (names : List Nat) : Option (Kind × Bool) → R (Option St)
  | some (k, isRef) => match w with
    | .imm (some n) => .ok (if (n, 0) = k && !isRef then some p else none)
    | .imm none => .ok (if isRef then none else some (p.bind x (.imm (some k.1))))
    | .flag s =>
      if isRef then .ok none
      else if k.1 ≠ 0 then .ok (some (p.bind x (.imm (some k.1))))
      else
        let o := p.get s
        let p := p.bind x (.imm (some 0))
        if o.opened then .ok (some p)
        else if o.persistent || decide (2 ≤ o.own) then .ok none
        else if o.own = 1 then
          -- alive for another reason: then it has a second reference
          if (alone p s) then .ok (some (openObj p s)) else .ok none
        else .ok (some p)
    | .ref s =>
      let o := p.get s
      if !alive p s then .error s!"x_{x} is read after it may have been freed"
      else if o.immediate then
        match o.tag with
        | some n => .ok (if n = k && !isRef then some p else none)
        | none => .ok (if isRef then none else some (p.setObj s { o with tag := some k }))
      else match o.tag with
        | some n => .ok (if n = k && isRef then some p else none)
        | none =>
          if isRef then .ok (some (p.setObj s { o with tag := some k }))
          else if o.opened && isObject o then .ok none
          else .ok (some (p.setObj s { o with immediate := true, own := 0, opened := false, once := false, masked := [], tag := some k }))
    | .gone => .error s!"case on x_{x}, given away"
  | none => match w with
    | .imm (some n) => .ok (if names.contains n then none else some p)
    | .ref s =>
      let o := p.get s
      if !alive p s then .error s!"x_{x} is read after it may have been freed"
      else match o.tag with
        | some n => .ok (if names.contains n.1 then none else some p)
        | none => .ok (some p)
    | .flag s =>
      if names.contains 0 && names.contains 1 then .ok none
      else if names.contains 1 then enter p x (.flag s) names (some ((0, 0), false))
      else .ok (some p)
    | .imm none => .ok (some p)
    | .gone => .error s!"case on x_{x}, given away"
termination_by o => if o.isSome then 0 else 1

structure Ctx where
  callees : List (String × Sig)
  ret : IsObj
  blocks : List Block
  cert : List (Nat × St)
  /-- The function promises to return its result held once. -/
  held : Bool

def findSig (f : String) (l : List (String × Sig)) : Option Sig := lookupS l where
  lookupS : List (String × Sig) → Option Sig
    | [] => none
    | (g, σ) :: l => if g = f then some σ else lookupS l

/-- What a function returns held once, if it promises so. -/
def heldIf (held : Bool) (p : St) (w : Val) : R Unit :=
  if held && !heldOnce p w then .error "what is returned held once may be held by something else" else .ok ()

def retOk (c : Ctx) (p : St) (a : Arg) : R Unit := do
  let w ← p.arg a
  heldIf c.held p w
  let p ← consume (noFlags p) w
  if (List.range p.objs.length).any (inFrame p) then .error "an object of the frame is left when the function returns"
  if (List.range p.objs.length).all fun s => !(p.get s).opened then .ok ()
  else .error "an object is left with its fields taken out"

mutual
def chkI (c : Ctx) (p : St) : List Instr → Term → R Unit
  | [], t => chkT c p t
  | i :: is, t => do chkI c (← step c.callees findSig p i) is t
termination_by is t => sizeOf is + sizeOf t
def chkT (c : Ctx) (p : St) : Term → R Unit
  | .ret a => retOk c p a
  | .jmp j ys => jump c.cert c.blocks p j ys
  | .unreachable => .ok ()
  | .case x as => do
    let w ← p.var x
    if aliveV p w then chkA c p x w (named as) as
    else .error s!"case on x_{x} after it may have been freed"
termination_by t => sizeOf t
def chkA (c : Ctx) (p : St) (x : Nat) (w : Val) (names : List Nat) : List Alt → R Unit
  | [] => .ok ()
  | .ctor k isRef b :: as => do
    match ← enter p x w names (some (k, isRef)) with
    | some q => chkB c q b
    | none => .ok ()
    chkA c p x w names as
  | .default b :: as => do
    match ← enter p x w names none with
    | some q => chkB c q b
    | none => .ok ()
    chkA c p x w names as
termination_by as => sizeOf as
def chkB (c : Ctx) (p : St) : Body → R Unit
  | .mk is t => chkI c p is t
termination_by b => sizeOf b
end

/-- What is known when a function starts. -/
def start (p : St) : List Param → St
  | [] => p
  | q :: qs =>
    if q.obj then
      start ((p.push (if q.borrow then { outer := true, untouched := q.untouched }
          else if q.held then { own := 1, opened := true } else { own := 1 })).bind q.x
        (.ref p.objs.length)) qs
    else start (p.bind q.x (.imm none)) qs

/-- Whether a number names one block: the semantics here takes the first of two, a compiler perhaps the
innermost. -/
def distinct (bs : List Block) : R Unit :=
  if (bs.map (·.j)).Nodup then .ok () else .error "two blocks have one number"

/-- Whether `cert` shows that `fn` counts its references right. -/
def certified (fn : Fn) (cert : List (Nat × St)) : R Unit := do
  distinct (blocksB fn.body)
  let c : Ctx := ⟨fn.callees, fn.sig.ret, blocksB fn.body, cert, fn.sig.held⟩
  chkB c (start {} fn.sig.params) fn.body
  cert.forM fun (j, q) => match c.blocks.find? (·.j == j) with
    | none => .error s!"no block {j}"
    | some b => chkB c q b.body

end Own
