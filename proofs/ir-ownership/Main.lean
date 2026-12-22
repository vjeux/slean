import Own.Explore
import IrOwnership
open Own

namespace Dump
def isObj (t : String) : Bool := t == "obj" || t == "tobj"
def arg : IrOwnership.Arg → Arg | .var x => .var x | .erased => .erased
def param (p : IrOwnership.Param) : Param := ⟨p.x, p.borrow, isObj p.ty⟩
/-- The constructor's index, and its cell's layout: how many objects, `USize`s and other bytes, as one
number (0 for a tagged scalar). Two cells of as many bytes may hold another number of objects, which their
header says and a release goes by. -/
def kind (c : IrOwnership.Ctor) : Kind :=
  (c.cidx, if c.isRef then (c.size * 2 ^ 16 + c.usize) * 2 ^ 16 + c.ssize + 1 else 0)
/-- `c`: whether a function is compiled from C. -/
def expr (c : String → Bool) (t : String) : IrOwnership.Expr → Option Expr
  | .ctor c ys => some (.ctor (kind c) c.isRef (ys.map arg))
  | .reset .. => none
  | .reuse x tag c ys => if tag = 0 then none else some (.reuse x (kind c) (ys.map arg))
  | .proj i x => some (.proj i x)
  | .uproj _ x | .sproj _ _ x | .unbox x => some (.scalar x)
  -- (what a constant of C's is, only C knows: no signature is given for it)
  | .fap f [] => some (if c f then .call f [] else .const f)
  -- a read of an array's element, which it does not count
  | .fap "Array.getInternalBorrowed" [_, .var x, _, _] | .fap "Array.ugetBorrowed" [_, .var x, _, _] => some (.elem x)
  | .fap f ys => some (.call f (ys.map arg))
  | .pap f ys => some (.pap f (ys.map arg))
  | .ap f ys => some (.ap f (ys.map arg))
  | .box u x => some (if u == "u8" || u == "u16" || u == "u32" then .any x else .leaf)
  | .num n => some (if isObj t && n ≥ 2 ^ 63 then .leaf else .num n)
  | .str _ => some .leaf
  | .isShared x => some (.isShared x)
mutual
partial def body (c : String → Bool) : IrOwnership.Body → Option Body
  | .mk is t => return .mk (← is.mapM (instr c)) (← term c t)
partial def instr (c : String → Bool) : IrOwnership.Instr → Option Instr
  | .vdecl x t e => return .vdecl x (isObj t) (← expr c t e)
  | .jdecl j ps b => return .jdecl j (ps.map param) (← body c b)
  | .set x i y => some (.set x i (arg y))
  | .setTag x k => some (.setTag x k)
  | .uset x _ _ | .sset x _ _ _ _ => some (.sset x)
  | .inc x n _ _ => some (.inc x n)
  | .dec x n _ _ => some (.dec x n)
  | .del x => some (.del x)
partial def term (c : String → Bool) : IrOwnership.Term → Option Term
  | .case x _ as => return .case x (← as.mapM fun
      | .ctor k b => return .ctor (kind k) k.isRef (← body c b)
      | .default b => return .default (← body c b))
  | .ret a => some (.ret (arg a))
  | .jmp j ys => some (.jmp j (ys.map arg))
  | .unreachable => some .unreachable
end
def fn (f : IrOwnership.Fn) : Option Fn := do
  return {
    sig := ⟨f.params.map param, isObj f.ret⟩
    callees := f.callees.filterMap fun (g, c) => match c with
      | .code ps r _ | .extern ps r _ =>
        if (IrOwnership.borrowedResult g).isSome || c matches .extern [] _ _ then none else some (g, ⟨ps.map param, isObj r⟩)
      | .unknown => none
    body := ← body (fun g => match f.callees.lookup g with | some (.extern _ _ sym) => sym != "" | _ => false) f.body }
end Dump

/-- What the checker says of a function, as slean writes it. -/
def verdict (g : IrOwnership.Fn) : String :=
  if !g.stack.isEmpty || g.registers.isSome then "skip" else
  match Dump.fn g with
  | none => "skip"
  | some fn => match explore fn with
    | .error e => "no " ++ e
    | .ok S => match certified fn S with
      | .error e => "no " ++ e
      | .ok () => "yes " ++ printCertificate S

/-- Reads functions, each followed by what slean's checker says of it, and compares that with what this one says. -/
def mainTie (as : List String) : IO UInt32 := do
  let mut n := 0; let mut yes := 0; let mut no := 0; let mut skip := 0; let mut diff := 0
  for f in as do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      let own := ((← h.getLine).dropEndWhile (· == '\n')).toString
      if !own.startsWith "own " then IO.println s!"no verdict of slean's: {l.take 80}"; return 1
      match IrOwnership.pFn.run ((l.dropEndWhile (· == '\n')).toString.splitOn " ") with
      | .error e => IO.println s!"unreadable: {e}"; return 1
      | .ok (g, _) =>
        n := n + 1
        let v := verdict g
        if v.startsWith "yes" then yes := yes + 1 else if v.startsWith "no" then no := no + 1 else skip := skip + 1
        if own != "own " ++ v then
          diff := diff + 1
          if diff ≤ 8 then IO.println s!"DIFFERENT {g.name}\n  slean: {(own.drop 4).toString.take 400}\n  Lean:  {v.take 400}"
  IO.println s!"{n} functions: {yes} yes, {no} no, {skip} not in the proof; {diff} differ"
  return if diff == 0 && yes > 0 then 0 else 1

def mainOwn (as : List String) : IO UInt32 := do
  let mut yes := 0; let mut no : Std.HashMap String (Nat × String) := {}; let mut other := 0; let mut n := 0; let mut states := 0
  for f in as do
    let h ← IO.FS.Handle.mk f .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      match IrOwnership.pFn.run ((l.dropEndWhile (· == '\n')).toString.splitOn " ") with
      | .error e => IO.println s!"unreadable: {e}"; return 1
      | .ok (g, _) =>
        n := n + 1
        if !g.stack.isEmpty || g.registers.isSome || g.singleThreaded || g.claims.length > 0 then other := other + 1; continue
        let some fn := Dump.fn g | other := other + 1; continue
        match explore fn with
        | .error e => no := no.insert e ((no.getD e (0, "")).1 + 1, g.name)
        | .ok S =>
          states := states + S.length
          match certified fn S with
          | .ok () => yes := yes + 1
          | .error e => no := no.insert ("CERTIFICATE: " ++ e) ((no.getD ("CERTIFICATE: " ++ e) (0, "")).1 + 1, g.name)
  IO.println s!"{n} functions: {yes} yes, {no.fold (fun a _ v => a + v.1) 0} no, {other} not in the proof; {states} states"
  for (e, k, g) in (no.toList.map fun (e, k, g) => (e, k, g)).mergeSort (fun a b => a.2.1 ≥ b.2.1) |>.take 40 do IO.println s!"{k}\t{e}\t{g}"
  return 0
