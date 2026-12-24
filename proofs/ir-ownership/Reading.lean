import Own.Body
import Own.Same
import IrOwnership
open Own

/-! # slean's IR as the code the proofs are about, and what the checks say of it -/

namespace Dump
def isObj (t : String) : Bool := t == "obj" || t == "tobj"
def arg : IrOwnership.Arg → Arg | .var x => .var x | .erased => .erased
def param (p : IrOwnership.Param) : Param := ⟨p.x, p.borrow, isObj p.ty, p.untouched⟩
/-- The constructor's index, and its cell's layout: how many objects, `USize`s and other bytes, as one
number (0 for a tagged scalar). Two cells of as many bytes may hold another number of objects, which their
header says and a release goes by. -/
def kind (c : IrOwnership.Ctor) : Kind :=
  (c.cidx, if c.isRef then (c.size * 2 ^ 16 + c.usize) * 2 ^ 16 + c.ssize + 1 else 0)
/-- A number's place in a cell: after `n` words, `o` bytes on, and its type (a place is never read at another type
than it is written at). Never 0, a boxed number's. -/
def place (n o : Nat) (t : String) : Nat :=
  ((n * 2 ^ 16 + o) * 8 + ["usize", "u8", "u16", "u32", "u64", "float", "float32"].idxOf t) + 1

/-- What the code around an expression says of it: whether a function is compiled from C; and whether this code is compiled
just in time, which reads a constant as the interpreter's own object, counted as any other. In an object file a constant is
persistent. -/
structure Around where
  c : String → Bool
  jit : Bool

def expr (r : Around) (t : String) : IrOwnership.Expr → Option Expr
  | .ctor c ys => some (.ctor (kind c) c.isRef (ys.map arg))
  | .reset .. => none
  | .reuse x tag c ys => if tag = 0 then none else some (.reuse x (kind c) (ys.map arg))
  | .proj i x => some (.proj i x)
  | .uproj n x => some (.scalar (place n 0 "usize") x)
  | .sproj n o x => some (.scalar (place n o t) x)
  | .unbox x => some (.scalar 0 x)
  -- (what a constant of C's is, only C knows: no signature is given for it)
  | .fap f [] => some (if r.c f then .call f [] else if r.jit then .interp f else .const f)
  -- a read of an array's element, which it does not count, or of what stands for one the array has not: Lean's, a C
  -- function, and none of the user's of that name
  | .fap f ys => match (if r.c f then f else ""), ys with
    | "Array.getInternalBorrowed", [_, .var x, i, _] | "Array.ugetBorrowed", [_, .var x, i, _] => some (.elem .erased x (arg i))
    | "Array.get!InternalBorrowed", [_, d, .var x, i] => some (.elem (arg d) x (arg i))
    | _, _ => some (.call f (ys.map arg))
  | .pap f ys => some (.pap f (ys.map arg))
  | .ap f ys => some (.ap f (ys.map arg))
  | .box u x => some (if u == "u8" || u == "u16" || u == "u32" then .small x else .boxed x)
  | .num n => some (if isObj t && n ≥ 2 ^ 63 then .leaf s!"{n}" else .num n)
  | .str s => some (.leaf s)
  | .isShared x => some (.isShared x)
mutual
/-- `st`: the constructors that are made in the function's frame. -/
partial def body (r : Around) (st : List Nat) : IrOwnership.Body → Option Body
  | .mk is t => return .mk (← is.mapM (instr r st)) (← term r st t)
partial def instr (r : Around) (st : List Nat) : IrOwnership.Instr → Option Instr
  | .vdecl x t (.ctor k ys) => return .vdecl x (isObj t) (← if st.contains x && k.isRef then some (.frame x (kind k) (ys.map arg))
      else expr r t (.ctor k ys))
  | .vdecl x t e => return .vdecl x (isObj t) (← expr r t e)
  | .jdecl j ps b => return .jdecl j (ps.map param) (← body r st b)
  | .set x i y => some (.set x i (arg y))
  | .setTag x k => some (.setTag x k)
  | .uset x n y => some (.sset x (place n 0 "usize") y)
  | .sset x n o y t => some (.sset x (place n o t) y)
  | .inc x n _ _ => some (.inc x n)
  | .dec x n _ _ => some (.dec x n)
  | .del x => some (.del x)
partial def term (r : Around) (st : List Nat) : IrOwnership.Term → Option Term
  | .case x _ as => return .case x (← as.mapM fun
      | .ctor k b => return .ctor (kind k) k.isRef (← body r st b)
      | .default b => return .default (← body r st b))
  | .ret a => some (.ret (arg a))
  | .jmp j ys => some (.jmp j (ys.map arg))
  | .unreachable => some .unreachable
end
def fn (f : IrOwnership.Fn) : Option Fn := do
  let c g := match f.callees.lookup g with | some (.extern _ _ sym) => sym != "" | _ => false
  return {
    sig := ⟨f.params.map param, isObj f.ret⟩
    callees := f.callees.filterMap fun (g, c) => match c with
      | .code ps r _ | .extern ps r _ =>
        if (IrOwnership.borrowedResult g).isSome || c matches .extern [] _ _ then none else some (g, ⟨ps.map param, isObj r⟩)
      | .unknown => none
    body := ← body ⟨c, f.path == "jit"⟩ f.stack f.body }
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
  return { own, lenders, masked, slots, outer := is.contains 'o', persistent := is.contains 'p', immediate := is.contains 'i',
           opened := is.contains 'u', untouched := is.contains 'n', tag := tag.head?, place := place.head? }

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
    | .vdecl x t (.reuse _ _ c ys) => [s!"let {x} {t} {repr (IrOwnership.Expr.ctor c ys)}"]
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
  | .vdecl x _ (.reuse _ _ c _) :: is, t => numbersWritten J c 3 (List.range (8 * c.usize + c.ssize)) x is t && numbersI J is t
  | .jdecl _ _ b :: is, t => numbers J b && numbersI J is t
  | _ :: is, t => numbersI J is t
  | [], _ => true
end

/-- The second check, `movedB`, and on what its code leaves out: the same words, and the numbers in cells. -/
def second (J : List (Nat × List Nat)) (old new : IrOwnership.Fn) : Bool :=
  match Dump.fn old, Dump.fn new with
  | some o, some n => movedB J [] o.body n.body && words old.body == words new.body && numbers (joins new.body) new.body
  | _, _ => false
