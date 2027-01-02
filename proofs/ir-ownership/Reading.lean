import Own.Body
import Own.Same
import Own.Once
import IrOwnership
open Own

/-! # slean's IR as the code the proofs are about, and what the checks say of it -/

namespace Dump
def isObj (t : String) : Bool := t == "obj" || t == "tobj"
def arg : IrOwnership.Arg → Arg | .var x => .var x | .erased => .erased
def param (p : IrOwnership.Param) : Param := ⟨p.x, p.borrow, isObj p.ty, p.untouched, p.held⟩
/-- The constructor's index, and its cell's layout: how many objects, `USize`s and other bytes, as one
number (0 for a tagged scalar). Two cells of as many bytes may hold another number of objects, which their
header says and a release goes by. -/
def kind (c : IrOwnership.Ctor) : Kind :=
  (c.cidx, if c.isRef then (c.size * 2 ^ 16 + c.usize) * 2 ^ 16 + c.ssize + 1 else 0)
/-- The layout of the cell that a number of type `t` has to itself. -/
def cellOf (t : String) : Nat := (if t == "usize" then 2 ^ 16 else if t == "float32" then 4 else 8) + 1
/-- A number's place in a cell (`Own.place`): after `n` words, `o` bytes on, and its type. -/
def place (n o : Nat) (t : String) : Nat :=
  Own.place n o (["usize", "u8", "u16", "u32", "u64", "float", "float32"].idxOf t)

/-! What the numbers of a cell have in common: a `UInt16` lies over the two `UInt8`s where it is, and over nothing beside it; a `USize` is a
word before the other numbers. -/
example : meets (place 0 0 "u16") (place 0 0 "u8") ∧ meets (place 0 0 "u16") (place 0 1 "u8") ∧ ¬ meets (place 0 0 "u16") (place 0 2 "u8") ∧
    meets (place 2 4 "float32") (place 2 0 "u64") ∧ meets (place 2 7 "u8") (place 2 0 "float") ∧ ¬ meets (place 2 4 "u32") (place 2 0 "u32") ∧
    ¬ meets (place 1 0 "usize") (place 2 0 "u64") ∧ meets (place 1 0 "usize") (place 1 0 "u8") := by decide

/-- What the code around an expression says of it: whether a function is compiled from C; whether this code is compiled
just in time, which reads a constant as the interpreter's own object, counted as any other (in an object file a constant is
persistent); and which parameters of a function are erased. -/
structure Around where
  c : String → Bool
  jit : Bool
  erased : String → Nat → Bool

/-- What a call gives `f`. For an erased parameter that is nothing: the function doesn't look at it (`fn` refuses one that does),
and the boxed version of a function may give an object there. -/
def given (r : Around) (f : String) (ys : List IrOwnership.Arg) : List Arg :=
  ys.mapIdx fun i y => if r.erased f i then .erased else arg y

def expr (r : Around) (t : String) : IrOwnership.Expr → Option Expr
  | .ctor c ys => some (.ctor (kind c) c.isRef (ys.map arg))
  | .reset .. => none
  | .reuse x tag c left ys =>
    let (cell, fields) := left.getD (0, [])
    some (.reuse x (kind c) (ys.map arg) { cell := cell != 0, tag := tag == 0, fields })
  | .proj i x => some (.proj i x)
  | .uproj n x => some (.scalar (place n 0 "usize") x)
  | .sproj n o x => some (.scalar (place n o t) x)
  | .unbox x => some (if t == "u8" || t == "u16" || t == "u32" then .scalar 0 x else .unbox (cellOf t) (place 0 0 t) x)
  -- (what a constant of C's is, only C knows: no signature is given for it)
  | .fap f [] => some (if r.c f then .call f [] else if r.jit then .interp f else .const f)
  -- a read of an array's element, which it does not count, or of what stands for one the array has not: Lean's, a C
  -- function, and none of the user's of that name
  | .fap f ys => match (if r.c f then f else ""), ys with
    | "Array.getInternalBorrowed", [_, .var x, i, _] | "Array.ugetBorrowed", [_, .var x, i, _] => some (.elem .erased x (arg i))
    | "Array.get!InternalBorrowed", [_, d, .var x, i] => some (.elem (arg d) x (arg i))
    | _, _ => some (.call f (given r f ys))
  | .pap f ys => some (.pap f (ys.map arg))
  | .ap f ys => some (.ap f (ys.map arg))
  | .box u x => some (if u == "u8" || u == "u16" || u == "u32" then .small x else .boxed (cellOf u) (place 0 0 u) x)
  | .num n => some (if isObj t && n ≥ 2 ^ 63 then .leaf s!"{n}" else .num n)
  | .str s => some (.leaf s)
  | .isShared x => some (.isShared x)
mutual
/-- `st`: the constructors that are made in the function's frame, with their places there. -/
partial def body (r : Around) (st : List (Nat × Nat)) : IrOwnership.Body → Option Body
  | .mk is t => return .mk (← is.mapM (instr r st)) (← term r st t)
partial def instr (r : Around) (st : List (Nat × Nat)) : IrOwnership.Instr → Option Instr
  | .vdecl x t (.ctor k ys) => return .vdecl x (isObj t) (← match if k.isRef then st.lookup x else none with
      | some place => some (.frame place (kind k) (ys.map arg))
      | none => expr r t (.ctor k ys))
  | .vdecl x t e => return .vdecl x (isObj t) (← expr r t e)
  | .jdecl j ps b => return .jdecl j (ps.map param) (← body r st b)
  | .set x i y => some (.set x i (arg y))
  | .setTag x k => some (.setTag x k)
  | .uset x n y => some (.sset x (place n 0 "usize") y)
  | .sset x n o y t => some (.sset x (place n o t) y)
  | .inc x n _ _ => some (.inc x n)
  | .dec x n _ _ => some (.dec x n)
  | .del x => some (.del x)
partial def term (r : Around) (st : List (Nat × Nat)) : IrOwnership.Term → Option Term
  | .case x _ as => return .case x (← as.mapM fun
      | .ctor k b => return .ctor (kind k) k.isRef (← body r st b)
      | .default b => return .default (← body r st b))
  | .ret a => some (.ret (arg a))
  | .jmp j ys => some (.jmp j (ys.map arg))
  | .unreachable => some .unreachable
end
mutual
/-- The variables that code reads or changes. -/
partial def used : Body → List Nat | .mk is t => is.flatMap usedI ++ usedT t
partial def usedI : Instr → List Nat
  | .vdecl _ _ e => usedE e | .jdecl _ _ b => used b
  | .set x _ y => x :: usedA [y] | .setTag x _ => [x] | .sset x _ y => [x, y] | .inc x _ => [x] | .dec x _ => [x] | .del x => [x]
partial def usedE : Expr → List Nat
  | .ctor _ _ ys | .frame _ _ ys | .call _ ys | .pap _ ys => usedA ys
  | .reuse x _ ys _ | .ap x ys => x :: usedA ys
  | .proj _ x | .scalar _ x | .unbox _ _ x | .boxed _ _ x | .small x | .isShared x => [x]
  | .elem d x i => x :: usedA [d, i]
  | .const _ | .interp _ | .leaf _ | .num _ => []
partial def usedT : Term → List Nat
  | .case x as => x :: as.flatMap fun | .ctor _ _ b | .default b => used b
  | .ret a => usedA [a] | .jmp _ ys => usedA ys | .unreachable => []
partial def usedA (ys : List Arg) : List Nat := ys.filterMap fun | .var x => some x | .erased => none
end
/-- What the calls in a body call, by the variables that they are bound to. -/
partial def calls : IrOwnership.Body → List (Nat × String)
  | .mk is t => (is.map fun | .vdecl x _ (.fap g _) => [(x, g)] | .jdecl _ _ b => calls b | _ => []).flatten ++ (match t with
    | .case _ _ as => (as.map fun | .ctor _ b | .default b => calls b).flatten
    | _ => [])

/-! A C function that slean knows has a second form (`Own.Second`): it takes the array that it changes held once, doesn't ask whether it is,
and returns it held once; or it promises to leave the array that it only reads untouched. Where slean says that some calls go there,
those that read do, too. -/
def hasSecond (c : IrOwnership.Callee) : Bool := match c with | .extern ps .. => ps.any fun p => p.changed || p.read | _ => false
def second (cs : List (String × IrOwnership.Callee)) (g : String) : Option String :=
  if (cs.lookup g).any hasSecond then some (g ++ " once") else none
def secondSig : IrOwnership.Callee → Option Sig
  | c@(.extern ps r h _) => if hasSecond c then
      some ⟨ps.map fun p => { param p with held := p.changed, untouched := p.read }, isObj r, h || ps.any (·.changed)⟩ else none
  | _ => none

def fn (f : IrOwnership.Fn) : Option Fn := do
  let c g := match f.callees.lookup g with | some (.extern _ _ _ sym) => sym != "" | _ => false
  let erased g i := match f.callees.lookup g with
    | some (.code ps ..) | some (.extern ps ..) => ps[i]?.any (·.ty == "◾")
    | _ => false
  let b ← body ⟨c, f.path == "jit", erased⟩ f.stack f.body
  -- (its callers don't say what they give there)
  guard <| (f.params.filter (·.ty == "◾")).all fun p => !(used b).contains p.x
  let callees := f.callees.filterMap fun (g, c) => match c with
    | .code ps r h _ => if (IrOwnership.borrowedResult g).isSome then none else some (g, ⟨ps.map param, isObj r, h⟩)
    | .extern ps r h _ => if (IrOwnership.borrowedResult g).isSome || ps.isEmpty then none else some (g, ⟨ps.map param, isObj r, h⟩)
    | .unknown => none
  let sig := ⟨f.params.map param, isObj f.ret, f.retHeld⟩
  if f.once.isEmpty then return { sig, callees, body := b }
  let reads := (calls f.body).filterMap fun (x, g) => match f.callees.lookup g with
    | some (.extern ps ..) => if ps.any (·.read) then some x else none
    | _ => none
  return {
    sig
    callees := callees ++ f.callees.filterMap fun (g, c) => (secondSig c).map (g ++ " once", ·)
    body := onceB (second f.callees) (f.once ++ reads) b }

/-! What was erased isn't looked at: `f (x_1 : ◾) (x_2 : obj)`, and `g`, which takes the same, may be given anything for its first
parameter. -/
def read (body : String) : Option Fn :=
  let head := "fn exe f 2 1 o ◾ 2 o obj obj notes 0 0 0 0 0 0 0 whole calls 1 g code 2 1 o ◾ 2 o obj obj 0 body "
  match IrOwnership.pFn.run ((head ++ body).splitOn " ") with | .ok (g, []) => fn g | _ => none
/-- What the call of `g` in `f` is given. -/
def readCall (y : String) : Option (List Arg) := (read s!"1 let 3 obj fap g 2 {y} 2 ret 3").bind fun f =>
  match f.body.is with | [.vdecl _ _ (.call _ ys)] => some ys | _ => none
#guard readCall "_" == some [.erased, .var 2] && readCall "2" == some [.erased, .var 2]
#guard readCall "1" == some [.erased, .var 2] && (read "0 ret 2").isSome
#guard (read "0 ret 1").isNone && (read "1 let 3 obj pap g 1 1 ret 3").isNone && (read "1 let 3 obj fap g 2 _ 1 ret 3").isNone
#guard (read "1 dec 1 1 1 0 ret 2").isNone && (read "1 block 1 1 4 o obj 0 ret 4 jmp 1 1 1").isNone
end Dump

namespace Cert
open IrOwnership (P nat tok list)

def val : P Val := do
  let t ← tok
  let n := (t.drop 1).toString.toNat?
  match t.front, n, t.toNat? with
  | '?', _, _ => return .imm none
  | 'r', some s, _ => return .ref s
  | 'f', some s, _ => return .flag s
  | _, _, some k => return .imm (some k)
  | _, _, none => throw s!"no value: {t}"

def obj : P Obj := do
  let own ← nat
  let is := (← tok).toList
  let lenders ← list nat
  let masked ← list nat
  let tag ← list (do return (← nat, ← nat))
  let slots ← list (do return (← nat, ← val))
  let place ← list nat
  let boxed ← list nat
  return { own, lenders, masked, slots, outer := is.contains 'o', persistent := is.contains 'p', immediate := is.contains 'i',
           opened := is.contains 'u', untouched := is.contains 'n', asked := is.contains 'a', once := is.contains 's',
           tag := tag.head?, place := place.head?, boxed := boxed.head? }

/-- The states slean found a function's blocks to be entered in. -/
def states : P (List (Nat × St)) := list (do return (← nat, { env := ← list (do return (← nat, ← val)), objs := ← list obj }))
end Cert

/-- What the checker says of a function, given what slean says: `no` stays `no`, and a `yes` has to come with states that
convince it. -/
def verdict (g : IrOwnership.Fn) (own : String) : String :=
  match own.splitOn " ", Dump.fn g with
  | "yes" :: S, some fn => match Cert.states.run S with
    | .ok (S, []) => match certified fn S with
      | .error e => "no " ++ e
      | .ok () => "yes"
    | .ok _ => "states and more"
    | .error e => s!"unreadable states: {e}"
  | "yes" :: _, none => "skip"
  | w :: _, _ => w
  | [], _ => "nothing"

/-- The join points of a function: parameters and body. -/
abbrev Joins := List (Nat × List IrOwnership.Param × IrOwnership.Body)

partial def joins : IrOwnership.Body → Joins
  | .mk is t => (is.map fun | .jdecl j ps b => (j, ps, b) :: joins b | _ => []).flatten ++ (match t with
    | .case _ _ as => (as.map fun | .ctor _ b | .default b => joins b).flatten
    | _ => [])

/-- Whether `is`, which come after `let x := ctor c`, and then `t`, and the join point it goes on at (`fuel` of them), write
each number in it before anything else is done. `left`: the bytes not written yet. -/
def numbersWritten (J : Joins) (c : IrOwnership.Ctor) : Nat → List Nat → Nat → List IrOwnership.Instr → IrOwnership.Term → Bool
  | fuel, left, x, i :: is, t =>
    let put lo n := lo + n ≤ 8 * c.usize + c.ssize && numbersWritten J c fuel (left.filter fun b => b < lo || b ≥ lo + n) x is t
    match i with
    | .uset y k _ => if y == x && k ≥ c.size then put (8 * (k - c.size)) 8 else left.isEmpty
    | .sset y k o _ ty =>
      if y != x || k != c.size + c.usize then left.isEmpty else
      match ty with
      | "u8" => put (8 * c.usize + o) 1 | "u16" => put (8 * c.usize + o) 2
      | "u32" | "float32" => put (8 * c.usize + o) 4 | "u64" | "float" => put (8 * c.usize + o) 8
      | _ => false
    | .vdecl _ _ (.num _) | .vdecl _ _ (.str _) => numbersWritten J c fuel left x is t
    | _ => left.isEmpty
  | fuel + 1, left, x, [], .jmp j ys =>
    match J.lookup j, ys.findIdx? (· == .var x) with
    | some (ps, .mk is t), some k => match ps[k]? with | some p => numbersWritten J c fuel left p.x is t | none => left.isEmpty
    | _, _ => left.isEmpty
  | _, left, _, _, _ => left.isEmpty
termination_by fuel _ _ is _ => (fuel, is.length)

mutual
/-- `b` as written, all that `Dump.body` drops with it, without the frees, and a reuse as the constructor it replaces. -/
partial def words : IrOwnership.Body → List String
  | .mk is t => wordsI is ++ wordsT t
partial def wordsI : List IrOwnership.Instr → List String
  | [] => []
  | i :: is => (match i with
    | .vdecl x t (.reuse _ _ c _ ys) => [s!"let {x} {t} {repr (IrOwnership.Expr.ctor c ys)}"]
    | .vdecl x t e => [s!"let {x} {t} {repr e}"]
    | .jdecl j ps b => s!"join {j} {repr ps}" :: words b
    | .set x i y => [s!"set {x} {i} {repr y}"]
    | .setTag x k => [s!"tag {x} {k}"]
    | .uset x i y => [s!"uset {x} {i} {y}"]
    | .sset x n o y t => [s!"sset {x} {n} {o} {y} {t}"]
    | .inc x n c p => [s!"inc {x} {n} {c} {p}"]
    | .dec x n c p => [s!"dec {x} {n} {c} {p}"]
    | .del _ => []) ++ wordsI is
partial def wordsT : IrOwnership.Term → List String
  | .case x t as => s!"case {x} {t}" :: (as.map fun
      | .ctor c b => s!"| {repr c}" :: words b
      | .default b => "| _" :: words b).flatten
  | .ret a => [s!"ret {repr a}"]
  | .jmp j ys => [s!"jmp {j} {repr ys}"]
  | .unreachable => ["unreachable"]
end

mutual
/-- Whether each cell written again gets all its numbers at once. -/
partial def numbers (J : Joins) : IrOwnership.Body → Bool
  | .mk is t => numbersI J is t && (match t with
    | .case _ _ as => as.all fun | .ctor _ b | .default b => numbers J b
    | _ => true)
partial def numbersI (J : Joins) : List IrOwnership.Instr → IrOwnership.Term → Bool
  | .vdecl x _ (.reuse _ _ c _ _) :: is, t => numbersWritten J c 3 (List.range (8 * c.usize + c.ssize)) x is t && numbersI J is t
  | .jdecl _ _ b :: is, t => numbers J b && numbersI J is t
  | _ :: is, t => numbersI J is t
  | [], _ => true
end

/-- The second check, `movedB`, and on what its code leaves out: the same words, and the numbers in cells. -/
def second (J : List (Nat × List Nat)) (old new : IrOwnership.Fn) : Bool :=
  match Dump.fn old, Dump.fn new with
  | some o, some n => movedB J [] o.body n.body && words old.body == words new.body && numbers (joins new.body) new.body
  | _, _ => false
