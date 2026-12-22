import Std.Data.HashMap
import Std.Data.HashSet
/-
The ownership checker of slean's final IR (spec 048), first version: not proved yet.

It runs one function at a time, symbolically, on the IR the code generator gets (written by
`SLEAN_LOG=ir-dump=<file>`), and answers `yes` when every path, whatever the values are,
releases only references the function holds, reads only live objects, changes only an object
nobody else can see, and reads only fields an object has.

`no` names the instruction. `unsupported` is never counted as `yes`.
-/

namespace IrOwnership

/-! ## The IR -/

structure Ctor where
  name : String
  cidx : Nat
  size : Nat
  usize : Nat
  ssize : Nat
  deriving BEq, Hashable, Repr, Inhabited

def Ctor.isRef (c : Ctor) : Bool := c.size > 0 || c.usize > 0 || c.ssize > 0

inductive Arg where
  | var (x : Nat)
  | erased
  deriving BEq, Repr, Inhabited

inductive Expr where
  | ctor (c : Ctor) (ys : List Arg)
  | reset (n x : Nat)
  | reuse (x : Nat) (tag : Nat) (c : Ctor) (ys : List Arg)
  | proj (i x : Nat)
  | uproj (i x : Nat)
  | sproj (n o x : Nat)
  | fap (f : String) (ys : List Arg)
  | pap (f : String) (ys : List Arg)
  | ap (f : Nat) (ys : List Arg)
  | box (t : String) (x : Nat)
  | unbox (x : Nat)
  | num (n : Nat)
  | str (s : String)
  | isShared (x : Nat)
  deriving Repr, Inhabited

structure Param where
  x : Nat
  borrow : Bool
  ty : String
  deriving BEq, Repr, Inhabited

mutual
inductive Instr where
  | vdecl (x : Nat) (t : String) (e : Expr)
  | jdecl (j : Nat) (ps : List Param) (b : Body)
  | set (x i : Nat) (y : Arg)
  | setTag (x c : Nat)
  | uset (x i y : Nat)
  | sset (x n o y : Nat) (t : String)
  | inc (x n : Nat) (check persistent : Bool)
  | dec (x n : Nat) (check persistent : Bool)
  | del (x : Nat)
inductive Alt where
  | ctor (c : Ctor) (b : Body)
  | default (b : Body)
inductive Term where
  | case (x : Nat) (t : String) (alts : List Alt)
  | ret (a : Arg)
  | jmp (j : Nat) (ys : List Arg)
  | unreachable
inductive Body where
  | mk (is : List Instr) (t : Term)
end

instance : Inhabited Body := ⟨.mk [] .unreachable⟩

inductive Callee where
  | code (ps : List Param) (ret : String) (value : Option Ctor)
  | extern (ps : List Param) (ret : String) (sym : String)
  | unknown
  deriving Inhabited

/-- What a pass claims of an argument or a result: whether the one reference to it is the function's (or
the one of its fields), by constructor tag. -/
structure Claim where
  shallow : Bool
  tags : Nat
  fields : List Nat
  deriving BEq, Hashable, Repr, Inhabited

/-- The claims on a function: its arguments', its result's. -/
structure Claims where
  args : List Claim
  ret : Claim
  deriving Inhabited

structure Fn where
  path : String
  name : String
  params : List Param
  ret : String
  singleThreaded : Bool
  stack : List Nat
  /-- The calls lowered to a jump that ends the frame. -/
  jumps : List Nat
  branchlessResets : List Nat
  branchlessReuses : List Nat
  nonPersistent : List Nat
  skipFields : List (Nat × Nat)
  registers : Option (List Ctor)
  callees : List (String × Callee)
  body : Body
  /-- The arguments that are types or proofs in the function this one wraps: tagged scalars. -/
  erased : List Nat := []
  /-- The claims on it and on its callees, by name. -/
  claims : List (String × Claims) := []
  deriving Inhabited

/-! ## Reading a line, and writing it back -/

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match ← get with
  | [] => throw "line ends early"
  | t :: ts => set ts; return t

def nat : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => return n
  | none => throw s!"not a number: {t}"

def expect (s : String) : P Unit := do
  let t ← tok
  unless t == s do throw s!"expected {s}, found {t}"

def list {α} (p : P α) : P (List α) := do
  let n ← nat
  (List.range n).mapM fun _ => p

def bool : P Bool := return (← nat) != 0

def pArg : P Arg := do
  let t ← tok
  if t == "_" then return .erased
  match t.toNat? with
  | some n => return .var n
  | none => throw s!"not an argument: {t}"

def pCtor : P Ctor := return ⟨← tok, ← nat, ← nat, ← nat, ← nat⟩

def pParam : P Param := do
  let x ← nat
  let b ← tok
  return ⟨x, b == "b", ← tok⟩

def pExpr : P Expr := do
  match ← tok with
  | "ctor" => return .ctor (← pCtor) (← list pArg)
  | "reset" => return .reset (← nat) (← nat)
  | "reuse" => return .reuse (← nat) (← nat) (← pCtor) (← list pArg)
  | "proj" => return .proj (← nat) (← nat)
  | "uproj" => return .uproj (← nat) (← nat)
  | "sproj" => return .sproj (← nat) (← nat) (← nat)
  | "fap" => return .fap (← tok) (← list pArg)
  | "pap" => return .pap (← tok) (← list pArg)
  | "ap" => return .ap (← nat) (← list pArg)
  | "box" => return .box (← tok) (← nat)
  | "unbox" => return .unbox (← nat)
  | "num" => return .num (← nat)
  | "str" => return .str (← tok)
  | "isshared" => return .isShared (← nat)
  | t => throw s!"unknown expression {t}"

mutual
partial def pInstr : P Instr := do
  match ← tok with
  | "let" => return .vdecl (← nat) (← tok) (← pExpr)
  | "block" => return .jdecl (← nat) (← list pParam) (← pBody)
  | "set" => return .set (← nat) (← nat) (← pArg)
  | "settag" => return .setTag (← nat) (← nat)
  | "uset" => return .uset (← nat) (← nat) (← nat)
  | "sset" => return .sset (← nat) (← nat) (← nat) (← nat) (← tok)
  | "inc" => return .inc (← nat) (← nat) (← bool) (← bool)
  | "dec" => return .dec (← nat) (← nat) (← bool) (← bool)
  | "del" => return .del (← nat)
  | t => throw s!"unknown instruction {t}"
partial def pAlt : P Alt := do
  match ← tok with
  | "alt" => return .ctor (← pCtor) (← pBody)
  | "default" => return .default (← pBody)
  | t => throw s!"unknown alternative {t}"
partial def pBody : P Body := do
  let is ← list pInstr
  match ← tok with
  | "case" => return .mk is (.case (← nat) (← tok) (← list pAlt))
  | "ret" => return .mk is (.ret (← pArg))
  | "jmp" => return .mk is (.jmp (← nat) (← list pArg))
  | "unreachable" => return .mk is .unreachable
  | t => throw s!"unknown end {t}"
end

def pFn : P Fn := do
  expect "fn"
  let path ← tok
  let name ← tok
  let params ← list pParam
  let ret ← tok
  expect "notes"
  let st ← bool
  let stack ← list nat
  let jumps ← list nat
  let resets ← list nat
  let reuses ← list nat
  let nonp ← list nat
  let skip ← list (do return (← nat, ← nat))
  let regs ← match ← tok with
    | "whole" => pure none
    | "registers" => some <$> list pCtor
    | t => throw s!"expected whole or registers, found {t}"
  expect "calls"
  let callees ← list do
    let f ← tok
    match ← tok with
    | "code" =>
      let ps ← list pParam
      let r ← tok
      let v ← if (← bool) then some <$> pCtor else pure none
      return (f, Callee.code ps r v)
    | "extern" => return (f, Callee.extern (← list pParam) (← tok) (← tok))
    | "unknown" => return (f, Callee.unknown)
    | t => throw s!"unknown kind of callee {t}"
  expect "body"
  let body ← pBody
  match ← get with
  | [] => return ⟨path, name, params, ret, st, stack, jumps, resets, reuses, nonp, skip, regs, callees, body, [], []⟩
  | t :: _ => throw s!"left over: {t}"

def pClaim : P Claim := return { shallow := (← bool), tags := (← nat), fields := (← list nat) }

def pClaims : P (String × Claims) := do
  expect "claim"
  let n ← tok
  return (n, { args := (← list pClaim), ret := (← pClaim) })

/-- The tokens of a value as [`pFn`] reads them, in reverse on `acc`. -/
def wList {α} (w : α → List String → List String) (xs : List α) (acc : List String) : List String :=
  xs.foldl (fun acc x => w x acc) (toString xs.length :: acc)
def wNat (n : Nat) (acc : List String) := toString n :: acc
def wBool (b : Bool) (acc : List String) := (if b then "1" else "0") :: acc
def wTok (s : String) (acc : List String) := s :: acc
def wArg : Arg → List String → List String
  | .var x, acc => toString x :: acc
  | .erased, acc => "_" :: acc
def wCtor (c : Ctor) (acc : List String) :=
  toString c.ssize :: toString c.usize :: toString c.size :: toString c.cidx :: c.name :: acc
def wParam (p : Param) (acc : List String) := p.ty :: (if p.borrow then "b" else "o") :: toString p.x :: acc
def wExpr (e : Expr) (acc : List String) : List String :=
  match e with
  | .ctor c ys => wList wArg ys (wCtor c ("ctor" :: acc))
  | .reset n x => wNat x (wNat n ("reset" :: acc))
  | .reuse x t c ys => wList wArg ys (wCtor c (wNat t (wNat x ("reuse" :: acc))))
  | .proj i x => wNat x (wNat i ("proj" :: acc))
  | .uproj i x => wNat x (wNat i ("uproj" :: acc))
  | .sproj n o x => wNat x (wNat o (wNat n ("sproj" :: acc)))
  | .fap f ys => wList wArg ys (f :: "fap" :: acc)
  | .pap f ys => wList wArg ys (f :: "pap" :: acc)
  | .ap f ys => wList wArg ys (wNat f ("ap" :: acc))
  | .box t x => wNat x (t :: "box" :: acc)
  | .unbox x => wNat x ("unbox" :: acc)
  | .num n => wNat n ("num" :: acc)
  | .str s => s :: "str" :: acc
  | .isShared x => wNat x ("isshared" :: acc)
mutual
partial def wInstr (i : Instr) (acc : List String) : List String :=
  match i with
  | .vdecl x t e => wExpr e (t :: wNat x ("let" :: acc))
  | .jdecl j ps b => wBody b (wList wParam ps (wNat j ("block" :: acc)))
  | .set x i y => wArg y (wNat i (wNat x ("set" :: acc)))
  | .setTag x c => wNat c (wNat x ("settag" :: acc))
  | .uset x i y => wNat y (wNat i (wNat x ("uset" :: acc)))
  | .sset x n o y t => t :: wNat y (wNat o (wNat n (wNat x ("sset" :: acc))))
  | .inc x n c p => wBool p (wBool c (wNat n (wNat x ("inc" :: acc))))
  | .dec x n c p => wBool p (wBool c (wNat n (wNat x ("dec" :: acc))))
  | .del x => wNat x ("del" :: acc)
partial def wAlt (a : Alt) (acc : List String) : List String :=
  match a with
  | .ctor c b => wBody b (wCtor c ("alt" :: acc))
  | .default b => wBody b ("default" :: acc)
partial def wBody (b : Body) (acc : List String) : List String :=
  match b with
  | .mk is t =>
    let acc := wList wInstr is acc
    match t with
    | .case x t alts => wList wAlt alts (t :: wNat x ("case" :: acc))
    | .ret a => wArg a ("ret" :: acc)
    | .jmp j ys => wList wArg ys (wNat j ("jmp" :: acc))
    | .unreachable => "unreachable" :: acc
end
def wFn (f : Fn) : List String :=
  let acc := wList wNat f.jumps (wList wNat f.stack (wBool f.singleThreaded ("notes" :: f.ret ::
    wList wParam f.params (f.name :: f.path :: ["fn"]))))
  let acc := wList wNat f.nonPersistent (wList wNat f.branchlessReuses (wList wNat f.branchlessResets acc))
  let acc := wList (fun (x, m) acc => wNat m (wNat x acc)) f.skipFields acc
  let acc := match f.registers with
    | none => "whole" :: acc
    | some cs => wList wCtor cs ("registers" :: acc)
  let acc := wList (fun (n, c) acc => match c with
    | .code ps r v =>
      let acc := r :: wList wParam ps ("code" :: n :: acc)
      match v with
      | none => "0" :: acc
      | some c => wCtor c ("1" :: acc)
    | .extern ps r s => s :: r :: wList wParam ps ("extern" :: n :: acc)
    | .unknown => "unknown" :: n :: acc) f.callees ("calls" :: acc)
  (wBody f.body ("body" :: acc)).reverse

/-! ## The state of a path -/

/-- What a variable holds. -/
inductive Val where
  /-- A number or a tagged scalar, with its value when it is known: nothing to count. -/
  | imm (k : Option Nat)
  /-- An object, or a tagged scalar not told apart from one yet. -/
  | ref (s : Nat)
  /-- Whether object `s` is shared. -/
  | flag (s : Nat)
  /-- What `reset` leaves: an empty cell for `n` fields, or nothing. -/
  | token (n : Nat)
  /-- Used up. -/
  | gone
  deriving BEq, Hashable, Repr, Inhabited

/-- What the function knows of an object. -/
structure Obj where
  /-- The references the function holds. -/
  own : Nat := 0
  /-- Objects each of which keeps it alive while it is alive itself. -/
  lenders : List Nat := []
  /-- Alive until the function returns: what a borrowed parameter or a constant is. -/
  outer : Bool := false
  /-- Never counted, never freed: a constant, and what it reaches. -/
  persistent : Bool := false
  /-- In the function's own stack frame. -/
  frame : Bool := false
  /-- A parameter whose callers may pass an object of their frame: it must not be kept. -/
  mustNotEscape : Bool := false
  /-- A tagged scalar after all. -/
  immediate : Bool := false
  /-- The one reference to it is the function's, and it holds the references in its known fields
  apart from the object's (`slots`). -/
  opened : Bool := false
  ctor : Option Ctor := none
  /-- What is claimed of it, when it was given to the function unique. -/
  claim : Option Claim := none
  /-- The known fields. -/
  slots : List (Nat × Val) := []
  deriving BEq, Hashable, Repr, Inhabited

structure Path where
  env : List (Nat × Val) := []
  objs : List (Nat × Obj) := []
  next : Nat := 0
  deriving BEq, Repr, Inhabited

/-- A join point in scope. -/
structure Join where
  j : Nat
  params : List Param
  body : Body
  /-- The variables of the scope it is declared in that it uses. -/
  free : List Nat

inductive Stop where
  | no (why : String)
  | unsupported (why : String)

structure Log where
  visited : Std.HashSet (Nat × List (Nat × Val) × List (Nat × Obj)) := {}
  /-- Functions this one ends in while returning in registers: they must return the same way. -/
  sameReturn : List String := []
  /-- Parameters of callees that must not keep what they are given: function, position. -/
  noEscape : List (String × Nat) := []
  leaks : List String := []
  steps : Nat := 0

abbrev M := StateT Path (StateT Log (Except Stop))

def no {α} (s : String) : M α := throw (.no s)
def unsupported {α} (s : String) : M α := throw (.unsupported s)

def lookup {α β} [BEq α] (a : α) : List (α × β) → Option β
  | [] => none
  | (b, v) :: xs => if a == b then some v else lookup a xs

def insert {α β} [BEq α] (a : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(a, v)]
  | (b, w) :: xs => if a == b then (a, v) :: xs else (b, w) :: insert a v xs

def obj (s : Nat) : M Obj := return (lookup s (← get).objs).getD {}
def setObj (s : Nat) (o : Obj) : M Unit := modify fun p => { p with objs := insert s o p.objs }
def setVar (x : Nat) (v : Val) : M Unit := modify fun p => { p with env := insert x v p.env }
def fresh (o : Obj) : M Nat := do
  let s := (← get).next
  modify fun p => { p with next := s + 1, objs := (s, o) :: p.objs }
  return s
def getVar (x : Nat) : M Val := do
  match lookup x (← get).env with
  | some .gone => no s!"x_{x} is used after it was given away"
  | some v => return v
  | none => unsupported s!"x_{x} is not bound here"

/-- Whether object `s` is alive for certain. -/
def aliveIn (p : Path) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, seen, s =>
    if seen.contains s then false else
    match lookup s p.objs with
    | none => false
    | some o => o.immediate || o.persistent || o.outer || o.frame || o.own > 0
        || o.lenders.any (aliveIn p fuel (s :: seen))

/-- [`aliveIn`] with fuel for every object there is. -/
def alive (p : Path) (seen : List Nat) (s : Nat) : Bool := aliveIn p (p.objs.length + 1) seen s

def needAlive (x s : Nat) : M Unit := do
  unless alive (← get) [] s do no s!"x_{x} is read after it may have been freed"

/-- Puts the references of its known fields back into the object, which others may now see. -/
def closeIn : Nat → Nat → Nat → M Unit
  | 0, x, _ => unsupported s!"x_{x} is nested too deep"
  | fuel + 1, x, s => do
    let o ← obj s
    unless o.opened do return
    for (i, v) in o.slots do
      match v with
      | .ref t =>
        let f ← obj t
        if f.immediate || f.persistent then continue
        if f.own == 0 then no s!"field {i} of x_{x} was given away, and the object is used whole"
        -- it is the object's from now on, with what it holds itself
        closeIn fuel x t
        let f ← obj t
        setObj t { f with own := f.own - 1, lenders := if f.lenders.contains s then f.lenders else s :: f.lenders }
      | .imm _ | .flag _ => pure ()
      | .token _ | .gone => no s!"field {i} of x_{x} holds nothing"
    modify fun p => { p with objs := insert s { (lookup s p.objs).getD {} with opened := false } p.objs }

def close (x s : Nat) : M Unit := do closeIn ((← get).objs.length + 1) x s

/-- Gives one reference of `v` away. -/
def consume (x : Nat) (v : Val) (how : String) : M Unit := do
  match v with
  | .imm _ | .flag _ => return
  | .token _ | .gone => no s!"x_{x}, an emptied object, is {how}"
  | .ref s =>
    let o ← obj s
    if o.immediate || o.persistent then return
    if o.frame then no s!"x_{x}, an object of this frame, is {how}"
    if o.own == 0 then
      no (if alive (← get) [] s then s!"x_{x} is {how}, but it is only borrowed"
        else s!"x_{x} is {how} after it may have been freed")
    close x s
    let o ← obj s
    setObj s { o with own := o.own - 1 }

def bit (n k : Nat) : Bool := (n >>> k) % 2 == 1

/-- Whether an object of constructor `c`, if known, is claimed to be unique. -/
def Claim.unique (f : Claim) (c : Option Ctor) : Bool :=
  f.shallow || match c with
    | some c => bit f.tags c.cidx
    | none => f.tags == 2 ^ 64 - 1

/-- What is claimed of field `k` of a unique object of constructor `c`: nothing past tag 7. -/
def Claim.field (f : Claim) (c : Option Ctor) (k : Nat) : Option Claim := do
  let c ← c
  let m ← f.fields[c.cidx]?
  if bit m k then some { f with shallow := f.tags == 2 ^ 64 - 1 } else none

/-- Whether what `f` claims gives what `g` does. -/
def Claim.covers (f g : Claim) : Bool :=
  let within (a b : Nat) := a ||| b == b
  (!g.shallow || f.shallow) && within g.tags f.tags &&
    g.fields.zipIdx.all fun (m, i) => within m (f.fields.getD i 0)

def Claim.isNone (f : Claim) : Bool := !f.shallow && f.tags == 0

def isObjTy (t : String) : Bool := t == "obj" || t == "tobj"

/-- The value a call or a read gives a variable of type `t`: a new object the function owns. -/
def owned (t : String) : M Val :=
  if isObjTy t then return .ref (← fresh { own := 1 }) else return .imm none

/-- Runtime primitives that keep nothing they borrow: `jit/escape.rs`'s audited table. -/
def keepsNothing : List String :=
  ["lean_nat_dec_eq", "lean_nat_dec_lt", "lean_nat_dec_le", "lean_nat_add", "lean_nat_sub",
   "lean_nat_mul", "lean_nat_div", "lean_nat_mod", "lean_nat_land", "lean_nat_lor", "lean_nat_lxor",
   "lean_nat_shiftl", "lean_nat_shiftr", "lean_nat_pow", "lean_nat_log2", "lean_int_dec_eq",
   "lean_int_dec_lt", "lean_int_dec_le", "lean_int_add", "lean_int_sub", "lean_int_mul",
   "lean_int_div", "lean_int_mod", "lean_string_dec_eq", "lean_string_dec_lt", "lean_string_hash",
   "lean_string_length", "lean_string_utf8_byte_size", "lean_string_utf8_get",
   "lean_string_utf8_at_end", "lean_array_get_size", "lean_array_size", "lean_array_fget",
   "lean_byte_array_size"]

/-- The arguments whose element a read returns without counting it (Lean's borrowed reads). -/
def borrowedResult (f : String) : Option (List Nat) :=
  match f with
  | "Array.getInternalBorrowed" => some [1]
  | "Array.get!InternalBorrowed" => some [1, 2]
  | "Array.ugetBorrowed" => some [1]
  | _ => none

/-- Forgets what `isShared` answered: a count may have changed since. -/
def forgetFlags : M Unit := modify fun p =>
  { p with env := p.env.map fun (x, v) => (x, match v with | .flag _ => .imm none | v => v) }

/-- Whether computing `e` changes no count. -/
def readsOnly : Expr → Bool
  | .proj .. | .uproj .. | .sproj .. | .unbox _ | .num _ | .isShared _ => true
  | _ => false

def argVal : Arg → M (Nat × Val)
  | .erased => return (0, .imm none)
  | .var x => return (x, ← getVar x)

/-- Requires what `f` claims of `v`, held by `x`, given `how`. -/
def satisfyIn : Nat → Nat → Val → Claim → String → M Unit
  | 0, x, _, _, _ => unsupported s!"x_{x} is nested too deep"
  | fuel + 1, x, v, f, how => do
    let .ref s := v | return
    let o ← obj s
    if o.immediate || f.isNone then return
    if o.claim.any (·.covers f) && o.slots.isEmpty then return
    if o.persistent then
      if f.unique o.ctor then no s!"x_{x}, a constant, is claimed to be unique, {how}"
      return
    unless o.opened do no s!"x_{x} is claimed to be unique, {how}, and something else may hold it"
    let some c := o.ctor | no s!"x_{x} is claimed to be unique, {how}, and its fields are not known"
    for k in List.range c.size do
      if let some g := f.field (some c) k then
        match lookup k o.slots with
        | some w => satisfyIn fuel x w g s!"{how} (field {k})"
        | none => unless (o.claim.bind (·.field (some c) k)).any (·.covers g) do
            no s!"field {k} of x_{x} is claimed to be unique, {how}, and something else may hold it"

def satisfy (x : Nat) (v : Val) (f : Claim) (how : String) : M Unit := do
  satisfyIn ((← get).objs.length + 1) x v f how

/-- A call of `f` with `args`; `last`: a jump that ends the frame. -/
def call (fn : Fn) (f : String) (args : List Arg) (t : String) (last : Bool) : M Val := do
  let some c := lookup f fn.callees | unsupported s!"no signature of {f}"
  let (ps, sym, value) ← match c with
    | .code ps _ v => pure (ps, "", v)
    | .extern ps _ sym => pure (ps, sym, none)
    | .unknown => unsupported s!"no declaration of {f}"
  if args.isEmpty then
    if isObjTy t then return .ref (← fresh { persistent := true, ctor := value }) else return .imm none
  unless ps.length == args.length do unsupported s!"{f} takes {ps.length} arguments, given {args.length}"
  let vals ← args.mapM argVal
  let own := (vals.zip ps).filter (fun (_, p) => !p.borrow && isObjTy p.ty)
  -- a type or a proof given to a parameter of none is a tagged scalar
  for ((x, v), p) in vals.zip ps do
    if !isObjTy p.ty then if let .ref s := v then
      if (← obj s).own > 0 && p.ty == "◾" then setVar x (.imm none); setObj s { (← obj s) with immediate := true, own := 0 }
  -- what it borrows may be kept: others then see it
  for (((x, v), p), k) in (vals.zip ps).zipIdx do
    if p.borrow then
      if let .ref s := v then
        let o ← obj s
        needAlive x s
        if o.frame || o.mustNotEscape then
          if o.frame && last then no s!"x_{x}, an object of this frame, is passed to {f} by a jump that ends the frame"
          if let .extern .. := c then
            unless keepsNothing.contains sym do no s!"x_{x}, an object of this frame, is passed to {f}, which may keep it"
          else
            modifyThe Log fun l => if l.noEscape.contains (f, k) then l else { l with noEscape := (f, k) :: l.noEscape }
        else unless keepsNothing.contains sym || (borrowedResult f).isSome do close x s
  if let some cs := lookup f fn.claims then
    for ((x, v), g) in vals.zip cs.args do satisfy x v g s!"given to {f}"
  for ((x, v), _) in own do consume x v s!"given to {f}"
  for ((x, v), p) in vals.zip ps do
    if p.borrow then
      if let .ref s := v then needAlive x s
      if let .token _ := v then no s!"x_{x}, an emptied object, is passed to {f}"
  match borrowedResult f with
  | some from_ =>
    let lenders := from_.filterMap fun i => match (vals[i]?.map (·.2) : Option Val) with
      | some (Val.ref s) => some s
      | _ => none
    if !isObjTy t then return .imm none
    return .ref (← fresh { lenders })
  | none =>
    match lookup f fn.claims with
    | some cs => if isObjTy t && !cs.ret.isNone then
        return .ref (← fresh { own := 1, opened := cs.ret.unique none, claim := some cs.ret })
    | none => pure ()
    owned t

/-- A new object of constructor `c`, or the tagged scalar of one without fields. -/
def build (fn : Fn) (x : Nat) (c : Ctor) (ys : List Arg) : M Val := do
  if !c.isRef then return .imm (some c.cidx)
  if ys.length != c.size then unsupported s!"{c.name} with {ys.length} of {c.size} fields"
  let vals ← ys.mapM argVal
  for (y, v) in vals do
    match v with
    | .ref s =>
      let o ← obj s
      if o.frame then no s!"x_{y}, an object of this frame, is stored in x_{x}"
      if o.mustNotEscape then no s!"x_{y}, which must not be kept, is stored in x_{x}"
      needAlive y s
    | .token _ | .gone => no s!"x_{y}, an emptied object, is stored in x_{x}"
    | _ => pure ()
  let slots := vals.zipIdx.map fun ((_, v), i) => (i, v)
  if fn.stack.contains x then return .ref (← fresh { frame := true, ctor := some c, slots })
  return .ref (← fresh { own := 1, opened := true, ctor := some c, slots })

def expr (fn : Fn) (x : Nat) (t : String) (last : Bool) : Expr → M Val
  | .ctor c ys => build fn x c ys
  | .reset n y => do
    match ← getVar y with
    | .ref s =>
      let o ← obj s
      if o.immediate then no s!"reset of x_{y}, a tagged scalar"
      if let some c := o.ctor then
        if c.size != n then no s!"reset[{n}] of x_{y}, which has {c.size} fields"
      if fn.branchlessResets.contains x && !o.opened then
        no s!"reset of x_{y} skips its check, and it may be shared"
      consume y (.ref s) "reset"
      return .token n
    | _ => unsupported s!"reset of x_{y}, not an object"
  | .reuse y _ c ys => do
    let v ← getVar y
    match v with
    | .token n =>
      if c.size != n then no s!"x_{y}, a cell of {n} fields, is reused for {c.name} of {c.size}"
      setVar y .gone
    | .imm _ => pure ()
    | _ => no s!"x_{y} is reused, and nothing emptied it"
    if !c.isRef then unsupported "reuse for a constructor without fields"
    build { fn with stack := [] } x c ys
  | .proj i y => do
    match ← getVar y with
    | .ref s =>
      let o ← obj s
      if o.immediate then no s!"field {i} of x_{y}, a tagged scalar, is read"
      needAlive y s
      if let some c := o.ctor then
        if i ≥ c.size then no s!"field {i} of x_{y} is read, and {c.name} has {c.size}"
      match lookup i o.slots with
      | some v => return v
      | none =>
        let v ← if !isObjTy t then pure (Val.imm none) else
          Val.ref <$> fresh (if o.persistent then { persistent := true }
            -- what a borrowed argument reaches is alive as long as it is
            else if o.outer && o.own == 0 then { outer := true }
            else if o.opened then
              let g := o.claim.bind (·.field o.ctor i)
              { own := 1, claim := g, opened := g.any (·.unique none) }
            else { lenders := [s] })
        let o ← obj s
        setObj s { o with slots := (i, v) :: o.slots }
        return v
    | .imm (some k) => no s!"field {i} of x_{y}, the scalar {k}, is read"
    | _ => no s!"field {i} of x_{y}, not an object, is read"
  | .uproj _ y | .sproj _ _ y | .unbox y => do
    match ← getVar y with
    | .ref s => needAlive y s; return .imm none
    | .imm _ => return .imm none
    | _ => no s!"x_{y}, not an object, is read"
  | .fap f ys => call fn f ys t last
  | .pap _ ys => do
    -- a new closure, which nobody else sees (its tag is 245, `LeanClosure`)
    let c ← fresh { own := 1, opened := true, ctor := some ⟨"closure", 245, 0, 0, 1⟩ }
    for y in ys do
      let (y, v) ← argVal y
      consume y v "kept by a closure"
      if let .ref s := v then
        let o ← obj s
        setObj s { o with lenders := c :: o.lenders }
    return .ref c
  | .ap f ys => do
    for y in Arg.var f :: ys do
      let (y, v) ← argVal y
      consume y v "given to a closure"
    owned t
  | .box u y => do
    let _ ← getVar y
    if u == "u8" || u == "u16" || u == "u32" then return .imm none
    owned "obj"
  | .num n =>
    if isObjTy t && n ≥ 2 ^ 63 then owned t else return .imm (some n)
  | .str _ => owned "obj"
  | .isShared y => do
    match ← getVar y with
    | .ref s =>
      needAlive y s
      if (← obj s).opened then return .imm (some 0)
      return .flag s
    | .imm _ => return .imm none
    | _ => no s!"x_{y}, not an object, is read"

/-- Requires that `x` may be changed: the function holds the one reference to it. -/
def mayChange (x : Nat) : M (Option Nat) := do
  match ← getVar x with
  | .ref s =>
    unless (← obj s).opened do no s!"x_{x} is changed, and something else may hold it"
    return some s
  | _ => no s!"x_{x}, not an object, is changed"

/-- `s`, whose known fields are `slots`, may be changed: what it kept alive deeper is not alive any more
unless something else keeps it. -/
def forgetDeep (p : Path) (s : Nat) (slots : List (Nat × Val)) : Path :=
  let direct := slots.filterMap fun (_, v) => match v with
    | .ref r => some r
    | _ => none
  { p with objs := p.objs.map fun (r, g) =>
      (r, if direct.contains r then g else { g with lenders := g.lenders.filter (· != s) }) }

/-! ## Join points -/

/-- How deep the checker follows a function: past it, `unsupported`. -/
def maxDepth : Nat := 1000000

mutual
def fvInstrs : Nat → List (Nat × List Nat) → List Instr → Term → List Nat → List Nat → List Nat
  | 0, _, _, _, _, acc => acc
  | fuel + 1, js, is, t, bound, acc =>
    let use (bound : List Nat) (acc : List Nat) (x : Nat) : List Nat :=
      if bound.contains x || acc.contains x then acc else x :: acc
    let useA (bound : List Nat) (acc : List Nat) : Arg → List Nat
      | .var x => use bound acc x
      | .erased => acc
    match is with
    | .vdecl x _ e :: is =>
      let acc := match e with
        | .ctor _ ys | .fap _ ys | .pap _ ys => ys.foldl (useA bound) acc
        | .reuse y _ _ ys | .ap y ys => ys.foldl (useA bound) (use bound acc y)
        | .reset _ y | .proj _ y | .uproj _ y | .sproj _ _ y | .box _ y | .unbox y | .isShared y =>
          use bound acc y
        | .num _ | .str _ => acc
      fvInstrs fuel js is t (x :: bound) acc
    | .jdecl j ps b :: is =>
      -- (its own needs are counted here, not at each jump)
      fvInstrs fuel ((j, []) :: js) is t bound (fvBody fuel ((j, []) :: js) b (ps.map (·.x) ++ bound) acc)
    | .set x _ y :: is => fvInstrs fuel js is t bound (useA bound (use bound acc x) y)
    | .uset x _ y :: is | .sset x _ _ y _ :: is => fvInstrs fuel js is t bound (use bound (use bound acc x) y)
    | .setTag x _ :: is | .inc x .. :: is | .dec x .. :: is | .del x :: is =>
      fvInstrs fuel js is t bound (use bound acc x)
    | [] => match t with
      | .case x _ alts => alts.foldl (fun acc a => match a with
          | .ctor _ b | .default b => fvBody fuel js b bound acc) (use bound acc x)
      | .ret a => useA bound acc a
      | .jmp j ys => ((lookup j js).getD []).foldl (use bound) (ys.foldl (useA bound) acc)
      | .unreachable => acc
def fvBody : Nat → List (Nat × List Nat) → Body → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, js, .mk is t, bound, acc => fvInstrs fuel js is t bound acc
end

/-- The objects `work` reaches, the last found first. -/
def reach (p : Path) : Nat → List Nat → List Nat → List Nat
  | 0, _, order | _, [], order => order
  | fuel + 1, s :: rest, order =>
    if order.contains s then reach p fuel rest order else
      let o := (lookup s p.objs).getD {}
      let fields := o.slots.filterMap fun (_, v) => match v with
        | .ref t | .flag t => some t
        | _ => none
      reach p fuel (rest ++ fields ++ o.lenders) (s :: order)

/-- The path as a join point using the variables `keep` sees it: their objects and what those
reach, numbered in order; and the objects held that it does not reach. -/
def restrict (p : Path) (keep : List (Nat × Val)) : Path × List Nat := Id.run do
  let direct := keep.filterMap fun (_, v) => match v with | .ref s => some s | _ => none
  -- a value kept alive by one no variable names is kept alive by what keeps that one alive
  let lift := fun (o : Obj) => (o.lenders.flatMap fun l => match lookup l p.objs with
    | some m => if direct.contains l || m.own > 0 || m.opened || m.frame || m.outer || m.persistent then [l] else m.lenders
    | none => []).eraseDups
  let p : Path := { p with objs := p.objs.map fun ((s, o) : Nat × Obj) => let o := { o with lenders := lift o }
    if o.opened || o.frame then (s, o) else
    (s, { o with slots := o.slots.filter fun (_, v) => match v with | .ref t => direct.contains t | _ => false }) }
  let order := reach p 100000 (keep.filterMap fun (_, v) => match v with
    | .ref s | .flag s => some s
    | _ => none) []
  let order' := order.reverse
  let num := fun s => (order'.findIdx? (· == s)).getD 0
  let ren := fun
    | .ref s => Val.ref (num s)
    | .flag s => Val.flag (num s)
    | v => v
  let objs := order'.map fun s =>
    let o := (lookup s p.objs).getD {}
    (num s, { o with
      lenders := (o.lenders.map num).mergeSort
      slots := (o.slots.map fun (i, v) => (i, ren v)).mergeSort fun a b => a.1 ≤ b.1 })
  let lost := p.objs.filterMap fun (s, o) =>
    if o.own > 0 && !o.immediate && !o.persistent && !order.contains s then some s else none
  (⟨keep.map fun (x, v) => (x, ren v), objs, order.length⟩, lost)

def isRefVal (p : Path) : Val → Bool
  | .ref s => match lookup s p.objs with
    | some o => !(o.immediate || o.persistent)
    | none => true
  | _ => false

mutual
/-- Checks what follows on one path. -/
def run (fn : Fn) : Nat → List Join → List Instr → Term → M Unit
  | 0, _, _, _ => unsupported "too many steps"
  | fuel + 1, joins, is, t => do
  modifyThe Log fun l => { l with steps := l.steps + 1 }
  match is with
  | .vdecl _ _ e :: _ => unless readsOnly e do forgetFlags
  | .jdecl .. :: _ | [] => pure ()
  | _ => forgetFlags
  if (← getThe Log).steps > 200000 then unsupported "too many steps"
  match is with
  | [] => term fn fuel joins t
  | .vdecl x ty e :: rest =>
    let v ← expr fn x ty (fn.jumps.contains x) e
    if fn.registers.isSome && fn.jumps.contains x then
      match e with
      | .fap f _ => modifyThe Log fun l => { l with sameReturn := f :: l.sameReturn }
      | _ => unsupported "a closure returns for a function that returns in registers"
    -- a known number only matters where a block branches on it, a flag
    setVar x (if ty == "u8" then v else match v with | .imm _ => .imm none | v => v)
    run fn fuel joins rest t
  | .jdecl j ps b :: rest =>
    let js := (j, []) :: joins.map fun k => (k.j, k.free)
    let free := fvBody maxDepth js b (ps.map (·.x)) []
    -- a block that jumps to itself is in its own scope
    run fn fuel (⟨j, ps, b, free.mergeSort⟩ :: joins) rest t
  | .set x i y :: rest =>
    if let some s ← mayChange x then
      let (y', v) ← argVal y
      if let .ref r := v then
        if (← obj r).frame || (← obj r).mustNotEscape then no s!"x_{y'} is stored in x_{x}, and must not be kept"
        needAlive y' r
      let o ← obj s
      if let some c := o.ctor then
        if i ≥ c.size then no s!"field {i} of x_{x} is changed, and {c.name} has {c.size}"
      if (lookup i o.slots).isNone then
        modifyThe Log fun l => { l with leaks := s!"the old field {i} of x_{x}" :: l.leaks }
      setObj s { o with slots := insert i v o.slots }
    run fn fuel joins rest t
  | .setTag x k :: rest =>
    -- the same cell under another constructor of its size, whose name the IR does not say
    if let some s ← mayChange x then
      let o ← obj s
      setObj s { o with ctor := o.ctor.map ({ · with cidx := k, name := "?" }), claim := none }
    run fn fuel joins rest t
  | .uset x _ y :: rest | .sset x _ _ y _ :: rest =>
    let _ ← mayChange x
    let _ ← getVar y
    run fn fuel joins rest t
  | .inc x n check _ :: rest =>
    match ← getVar x with
    | .ref s =>
      let o ← obj s
      if o.immediate then
        unless check do no s!"inc of x_{x}, a tagged scalar, without a check"
      else if !o.persistent then
        needAlive x s
        if o.frame then no s!"inc of x_{x}, an object of this frame"
        if o.mustNotEscape then no s!"inc of x_{x}, which must not be kept"
        close x s
        let o ← obj s
        setObj s { o with own := o.own + n }
    | .imm _ | .flag _ => unless check do no s!"inc of x_{x}, a scalar, without a check"
    | _ => no s!"inc of x_{x}, an emptied object"
    run fn fuel joins rest t
  | .dec x n check _ :: rest =>
    match ← getVar x with
    | .ref s =>
      let o ← obj s
      if o.immediate then
        unless check do no s!"dec of x_{x}, a tagged scalar, without a check"
      else if !o.persistent then
        if o.frame then no s!"dec of x_{x}, an object of this frame"
        for _ in List.range n do consume x (.ref s) "released"
    | .imm _ | .flag _ => unless check do no s!"dec of x_{x}, a scalar, without a check"
    | .token _ => setVar x .gone
    | .gone => no s!"dec of x_{x}, already used up"
    run fn fuel joins rest t
  | .del x :: rest =>
    match ← getVar x with
    | .token _ => setVar x .gone
    | .imm _ | .flag _ => pure ()   -- `lean_del_object` checks
    | .ref _ =>
      if let some s ← mayChange x then
        let o ← obj s
        if let some c := o.ctor then
          if c.size > o.slots.length then
            modifyThe Log fun l => { l with leaks := s!"fields of x_{x} never read" :: l.leaks }
        setObj s { o with own := 0, opened := false, slots := [] }
    | _ => no s!"del of x_{x}, not an object"
    run fn fuel joins rest t

def runBody (fn : Fn) : Nat → List Join → Body → M Unit
  | 0, _, _ => unsupported "too many steps"
  | fuel + 1, joins, .mk is t => run fn fuel joins is t

def term (fn : Fn) : Nat → List Join → Term → M Unit
  | 0, _, _ => unsupported "too many steps"
  | fuel + 1, joins, t => do
  match t with
  | .unreachable => return
  | .ret a =>
    let (x, v) ← argVal a
    if let some cs := fn.registers then
      match v with
      | .ref s =>
        let ended := match a with
          | .var y => fn.jumps.contains y
          | .erased => false
        match (← obj s).ctor with
        | some c =>
          if c.name == "?" then unsupported "a constructor returned in registers is not known"
          unless cs.contains c do no s!"{c.name} is returned in registers laid out for others"
        | none => unless ended do unsupported s!"a constructor returned in registers is not known"
      | _ => pure ()
    if let some cs := lookup fn.name fn.claims then satisfy x v cs.ret "returned"
    if isObjTy fn.ret then consume x v "returned"
    let p ← get
    for (s, o) in p.objs do
      if o.own > 0 && !o.immediate && !o.persistent then
        let x := ((p.env.find? fun (_, v) => v == .ref s).map (·.1)).getD 0
        modifyThe Log fun l => { l with leaks := s!"x_{x} at a return" :: l.leaks }
  | .jmp j ys =>
    let some k := joins.findIdx? (·.j == j) | unsupported s!"block_{j} is not in scope"
    let joins := joins.drop k
    let join :: _ := joins | unsupported "no block"
    unless ys.length == join.params.length do unsupported s!"block_{j} takes {join.params.length} arguments"
    let vals ← ys.mapM argVal
    let p ← get
    let mut keep := []
    for x in join.free do
      match lookup x p.env with
      | some v => keep := (x, v) :: keep
      | none => unsupported s!"block_{j} uses x_{x}, not bound at a jump"
    let given := (join.params.zip vals).map fun (q, (_, v)) => (q.x, v)
    let (q, lost) := restrict p (given ++ keep.reverse)
    unless lost.isEmpty do
      modifyThe Log fun l => { l with leaks := s!"a jump to block_{j}" :: l.leaks }
    let l ← getThe Log
    if l.visited.contains (j, q.env, q.objs) then return
    if l.visited.size > 4000 then unsupported "too many ways into its blocks"
    set { l with visited := l.visited.insert (j, q.env, q.objs) }
    set q
    runBody fn fuel joins join.body
    set p
  | .case x t alts =>
    let v ← getVar x
    let p ← get
    let named := alts.filterMap fun | .ctor c _ => some c.cidx | .default _ => none
    match v with
    | .imm (some k) =>
      let hit := alts.find? fun | .ctor c _ => c.cidx == k | .default _ => false
      let dflt := alts.find? fun | .default _ => true | _ => false
      match hit.or dflt with
      | some (.ctor _ b) | some (.default b) => runBody fn fuel joins b
      | none => match alts.getLast? with
        | some (.ctor _ b) | some (.default b) => runBody fn fuel joins b
        | none => unsupported "a case without alternatives"
    | .imm none =>
      for a in alts do
        match a with
        | .ctor c b => unless isObjTy t && c.isRef do
            if t == "u8" then setVar x (.imm (some c.cidx))
            runBody fn fuel joins b
        | .default b => runBody fn fuel joins b
        set p
    | .flag s =>
      for k in [0, 1] do
        let hit := alts.find? fun | .ctor c _ => c.cidx == k | .default _ => false
        let dflt := alts.find? fun | .default _ => !named.contains k | _ => false
        match hit.or dflt with
        | some (.ctor _ b) | some (.default b) =>
          setVar x (.imm (some k))
          if k == 0 then
            let o ← obj s
            -- a constant is not counted (its count is 0, not 1); held twice, by the function or by
            -- another object alive: shared for certain
            if o.persistent || o.own ≥ 2 || (o.own == 1 && o.lenders.any (alive p [s])) then set p; continue
            if o.own == 1 && !o.persistent && !o.immediate && !o.opened then
              -- the one reference to it is ours: so are those its known fields hold
              for (_, f) in o.slots do
                if let .ref r := f then
                  let g ← obj r
                  unless g.immediate || g.persistent do
                    setObj r { g with own := g.own + 1, lenders := g.lenders.filter (· != s) }
              setObj s { (← obj s) with opened := true }
              -- what is deeper in it may be freed from now on, unless something else holds it
              modify fun p => forgetDeep p s o.slots
          runBody fn fuel joins b
          set p
        | none => pure ()
    | .ref s =>
      let o ← obj s
      needAlive x s
      for a in alts do
        match a with
        | .ctor c b =>
          let skip := match o.ctor with
            | some d => d.cidx != c.cidx
            | none => o.immediate && c.isRef
          unless skip do
            if c.isRef then
              setObj s { o with ctor := some c, opened := o.opened || (o.own == 1 && o.claim.any (·.unique (some c))) } else setObj s { o with immediate := true, own := 0, ctor := some c }
            runBody fn fuel joins b
        | .default b =>
          let skip := match o.ctor with
            | some d => named.contains d.cidx
            | none => false
          unless skip do runBody fn fuel joins b
        set p
    | _ => no s!"case on x_{x}, an emptied object"
end

/-! ## A function's verdict -/

inductive Verdict where
  | yes (leaks : List String)
  | no (why : String)
  | unsupported (why : String)

/-- Whether `b` counts references of objects. -/
partial def counts : Body → Bool
  | .mk is t =>
    (is.any fun
      | .inc .. | .dec .. => true
      | .jdecl _ _ b => counts b
      | _ => false) || match t with
    | .case _ _ alts => alts.any fun | .ctor _ b | .default b => counts b
    | _ => false

/-- Checks `fn`, whose borrowed parameters at positions `kept` may be objects of a caller's frame. -/
def check (fn : Fn) (kept : List Nat) : Verdict × Log := Id.run do
  let start : M Unit := do
    for (q, k) in fn.params.zipIdx do
      if isObjTy q.ty && !fn.erased.contains k then
        let g := (lookup fn.name fn.claims).bind (·.args[k]?)
        let o : Obj := if q.borrow then { outer := true, mustNotEscape := kept.contains k }
          else match g with
            | some g => if g.isNone then { own := 1 } else { own := 1, opened := g.unique none, claim := some g }
            | none => { own := 1 }
        setVar q.x (.ref (← fresh o))
      else setVar q.x (.imm none)
    runBody fn maxDepth [] fn.body
  match (start.run {}).run {} with
  | .ok (_, l) => 
    -- (last: a fault in the function itself is the better answer)
    if fn.singleThreaded && counts fn.body then
      (.no "it counts references as if no other thread held any", l)
    else (.yes l.leaks, l)
  | .error (.no w) => (.no w, {})
  | .error (.unsupported w) => (.unsupported w, {})

partial def sizeBody : Body → Nat
  | .mk is t =>
    let inner := is.foldl (fun n i => n + match i with | .jdecl _ _ b => 1 + sizeBody b | _ => 1) 0
    inner + match t with
      | .case _ _ alts => alts.foldl (fun n a => n + match a with | .ctor _ b | .default b => 1 + sizeBody b) 1
      | _ => 1

end IrOwnership

open IrOwnership in
/-- `irownership FILE...`: the verdict on every function of the dumps, and the totals. -/
def main (args : List String) : IO UInt32 := do
  let mut fns : Array Fn := #[]
  let mut bad := 0
  let mut claims : Std.HashMap String Claims := {}
  let verbose := args.contains "-v"
  for f in args.filter (· != "-v") do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let line ← h.getLine
      if line.isEmpty then break
      let line := (line.dropEndWhile (· == '\n')).toString
      let toks := line.splitOn " "
      if toks.head? == some "claim" then
        match pClaims.run toks with
        | .ok ((n, c), _) => claims := claims.insert n c
        | .error e => bad := bad + 1; IO.println s!"UNREADABLE {e}: {(line.take 80)}"
        continue
      match pFn.run toks with
      | .ok (fn, _) =>
        if wFn fn != toks then
          bad := bad + 1
          IO.println s!"MISREAD {fn.name}"
        else fns := fns.push fn
      | .error e => bad := bad + 1; IO.println s!"UNREADABLE {e}: {(line.take 80)}"
  let all := claims
  fns := fns.map fun fn => { fn with claims := (fn.name :: fn.callees.map (·.1)).filterMap fun n => all[n]?.map ((n, ·)) }
  -- a function compiled twice the same way is checked once
  let mut seen : Std.HashSet String := {}
  let mut todo : Array (Fn × List Nat) := #[]
  for fn in fns do
    let key := " ".intercalate (wFn fn)
    unless seen.contains key do
      seen := seen.insert key
      todo := todo.push (fn, [])
  let mut byName : Std.HashMap String (List Fn) := {}
  for (fn, _) in todo do byName := byName.insert fn.name (fn :: byName.getD fn.name [])
  -- `f._boxed` takes what `f` does, boxed
  let names := byName
  todo := todo.map fun (fn, kept) =>
    match (fn.name.dropSuffix? "._boxed").bind fun n => (names[n.toString]?).bind List.head? with
    | some g => ({ fn with erased := g.params.zipIdx.filterMap fun (q, k) =>
        if q.ty == "◾" || q.ty == "void" then some k else none }, kept)
    | none => (fn, kept)
  let mut asked : Std.HashSet (String × Nat) := {}
  let mut counts : Std.HashMap String (Nat × Nat) := {}
  let mut reasons : Std.HashMap String Nat := {}
  let mut i := 0
  while i < todo.size do
    let (fn, kept) := todo[i]!
    i := i + 1
    let (v, l) := check fn kept
    for g in l.sameReturn.eraseDups do
      unless (byName.getD g []).any fun h => h.registers == fn.registers do
        counts := counts.insert "ends in a function that returns otherwise" ((counts.getD "ends in a function that returns otherwise" (0, 0)).1 + 1, 0)
        IO.println s!"NO {fn.path} {fn.name}: it returns in registers, and ends in {g}, which does not the same way"
    for (g, k) in l.noEscape do
      unless asked.contains (g, k) do
        asked := asked.insert (g, k)
        match byName.get? g with
        | some gs => for g in gs do todo := todo.push (g, [k])
        | none =>
          counts := counts.insert "unknown callee keeps?" ((counts.getD "unknown callee keeps?" (0,0)).1 + 1, 0)
          IO.println s!"NO {fn.path} {fn.name}: an object of this frame is passed to {g}, whose code is not here"
    let n := sizeBody fn.body
    let tag := match v with | .yes [] => "yes" | .yes _ => "yes, leaks" | .no _ => "no" | .unsupported _ => "unsupported"
    let key := fn.path ++ " " ++ tag
    let (a, b) := counts.getD key (0, 0)
    counts := counts.insert key (a + 1, b + n)
    match v with
    | .yes ls => if verbose && !ls.isEmpty then IO.println s!"LEAKS {fn.path} {fn.name}: {ls.eraseDups}"
    | .no w =>
      IO.println s!"NO {fn.path} {fn.name}{if kept.isEmpty then "" else s!" (argument {kept} of a caller's frame)"}: {w}"
    | .unsupported w =>
      reasons := reasons.insert w (reasons.getD w 0 + 1)
      if verbose then IO.println s!"UNSUPPORTED {fn.path} {fn.name}: {w}"
  IO.println s!"{fns.size} functions read, {bad} not; {todo.size} checks"
  for (k, (a, b)) in counts.toList.mergeSort (fun x y => x.1 ≤ y.1) do IO.println s!"  {k}: {a} functions, {b} lines of IR"
  for (k, a) in (reasons.toList.mergeSort (fun x y => x.2 ≥ y.2)).take 15 do IO.println s!"  unsupported {a}: {k}"
  return if bad > 0 then 1 else 0
