import Own.Body
import Std.Data.HashMap

/-! # Finding a function's certificate (not proved: what it finds is checked) -/

namespace Own

mutual
partial def fvB (known : List (Nat × List Nat)) (b : Body) (bound acc : List Nat) : List Nat :=
  fvI known b.is b.tm bound acc
partial def fvI (known : List (Nat × List Nat)) (is : List Instr) (t : Term) (bound acc : List Nat) : List Nat :=
  let use (acc : List Nat) (x : Nat) := if bound.contains x || acc.contains x then acc else x :: acc
  let useA (acc : List Nat) : Arg → List Nat | .var x => use acc x | .erased => acc
  match is with
  | .vdecl x _ e :: is =>
    let acc := match e with
      | .ctor _ _ ys | .call _ ys | .pap _ ys => ys.foldl useA acc
      | .reuse y _ ys => ys.foldl useA (use acc y)
      | .ap y ys => ys.foldl useA (use acc y)
      | .proj _ y | .scalar _ y | .small y | .isShared y => use acc y
      | .elem y i => useA (use acc y) i
      | .const _ | .leaf _ | .boxed _ | .num _ => acc
    fvI known is t (x :: bound) acc
  | .jdecl j ps b :: is =>
    let acc := fvB ((j, []) :: known) b (ps.map (·.x) ++ bound) acc
    fvI ((j, []) :: known) is t bound acc
  | .set x _ y :: is => fvI known is t bound (useA (use acc x) y)
  | .setTag x _ :: is | .sset x _ _ :: is | .inc x _ :: is | .dec x _ :: is | .del x :: is =>
    fvI known is t bound (use acc x)
  | [] => match t with
    | .case x as => as.foldl (fun acc a => match a with
        | .ctor _ _ b | .default b => fvB known b bound acc) (use acc x)
    | .ret a => useA acc a
    | .jmp j ys => ((known.lookup j).getD []).foldl use (ys.foldl useA acc)
    | .unreachable => acc
end

/-- The free variables of each block, those of the blocks it jumps to included. -/
partial def frees (bs : List Block) : List (Nat × List Nat) := Id.run do
  let mut m : List (Nat × List Nat) := bs.map fun b => (b.j, [])
  repeat
    let m' := bs.map fun b => (b.j, (fvJ m b).mergeSort)
    if m' == m then break
    m := m'
  return m
where
  fvJ (m : List (Nat × List Nat)) (b : Block) : List Nat :=
    -- a jump counts what its block needs
    let bound := b.params.map (·.x)
    goI m b.body.is b.body.tm bound []
  goI (m : List (Nat × List Nat)) (is : List Instr) (t : Term) (bound acc : List Nat) : List Nat :=
    match is with
    | .jdecl .. :: is => goI m is t bound acc
    | i :: is =>
      let acc := fvI [] [i] .unreachable bound acc
      let bound := match i with | .vdecl x _ _ => x :: bound | _ => bound
      goI m is t bound acc
    | [] => match t with
      | .case x as => as.foldl (fun acc a => match a with
          | .ctor _ _ b | .default b => goI m b.is b.tm bound acc) (fvI [] [] (.ret (.var x)) bound acc)
      | .jmp j ys =>
        let acc := fvI [] [] (.jmp j ys) bound acc
        ((m.lookup j).getD []).foldl (fun acc x => if bound.contains x || acc.contains x then acc else x :: acc) acc
      | t => fvI [] [] t bound acc

/-- The state a block that uses the variables `keep` is entered in, its objects numbered in order. -/
partial def norm (p : St) (keep : List Nat) : St := Id.run do
  let env := keep.filterMap fun x => (lookup x p.env).map (x, ·)
  let direct := env.filterMap fun (_, w) => match w with | .ref s => some s | _ => none
  let anchored (l : Nat) := direct.contains l || (p.get l).base || (p.get l).opened
  let rec lift : Nat → Nat → List Nat
    | 0, _ => []
    | n + 1, l => if anchored l then [l] else (p.get l).lenders.flatMap (lift n)
  let trim (s : Nat) : Obj :=
    let o := p.get s
    { o with
      lenders := (o.lenders.flatMap (lift 20)).eraseDups
      slots := if o.opened then o.slots else o.slots.filter fun (_, w) => match w with
        | .ref t => direct.contains t
        | _ => false }
  let mut order : Array Nat := #[]
  let mut work : List Nat := env.filterMap fun (_, w) => match w with | .ref s | .flag s => some s | _ => none
  while !work.isEmpty do
    match work with
    | s :: rest =>
      if order.contains s then work := rest else
        order := order.push s
        let o := trim s
        work := rest ++ (o.slots.filterMap fun (_, w) => match w with | .ref t => some t | _ => none) ++ o.lenders
    | [] => pure ()
  let num (s : Nat) := (order.findIdx? (· == s)).getD 0
  let ren : Val → Val | .ref s => .ref (num s) | .flag s => .flag (num s) | w => w
  return {
    env := env.map fun (x, w) => (x, ren w)
    objs := order.toList.map fun s =>
      let o := trim s
      { o with lenders := (o.lenders.map num).mergeSort
               slots := (o.slots.map fun (i, w) => (i, ren w)).mergeSort fun a b => a.1 ≤ b.1 } }

mutual
/-- The jumps a walk from `p` ends in. -/
partial def jumpsI (c : Ctx) (p : St) (is : List Instr) (t : Term) : R (List (Nat × St)) := do
  match is with
  | i :: is => jumpsI c (← step c.callees findSig p i) is t
  | [] => match t with
    | .jmp j ys =>
      match c.blocks.find? (·.j == j) with
      | none => .error s!"no block {j}"
      | some b => .ok [(j, bindParams p b.params (← args p ys))]
    | .case x as => do
      let w ← p.var x
      if !aliveV p w then throw s!"case on x_{x} after it may have been freed"
      let mut out := []
      for a in as do
        let (k, b) := match a with | .ctor k r b => (some (k, r), b) | .default b => (none, b)
        if let some q ← enter p x w (named as) k then out := out ++ (← jumpsI c q b.is b.tm)
      return out
    | .ret a => do retOk c p a; return []
    | .unreachable => return []
end

/-- The most ways into a function's join points that are followed. -/
def maxWays : Nat := 512

/-- The most objects one of the states may have: a loop that makes a list longer in each round, and still knows every
cell of it, has one more each time and never the same state twice. -/
def maxObjects : Nat := 200

/-- The states `fn`'s blocks are entered in. -/
partial def explore (fn : Fn) : R (List (Nat × St)) := do
  let c : Ctx := ⟨fn.callees, fn.sig.ret, blocksB fn.body, []⟩
  distinct c.blocks
  let fv := frees c.blocks
  let mut found : List (Nat × St) := []
  let mut work ← jumpsI c (start {} fn.sig.params) fn.body.is fn.body.tm
  let mut n := 0
  while !work.isEmpty do
    n := n + 1
    if n > maxWays then throw "too many ways into its blocks"
    match work with
    | [] => pure ()
    | (j, p) :: rest =>
      work := rest
      if found.any fun (k, q) => k == j && entails p q (guess p q) then continue
      let some b := c.blocks.find? (·.j == j) | throw s!"no block {j}"
      let q := norm p (b.params.map (·.x) ++ (fv.lookup j).getD [])
      if q.objs.length > maxObjects then throw "too many objects at a block"
      found := (j, q) :: found
      work := (← jumpsI c q b.body.is b.body.tm) ++ work
  return found

/-- A certificate, as slean's checker writes it. -/
def printCertificate (S : List (Nat × St)) : String := String.join <| S.map fun (j, q) =>
  let val : Val → String | .imm none => "?" | .imm (some n) => s!"{n}" | .ref s => s!"r{s}" | .flag s => s!"f{s}" | .gone => "gone"
  let objs := q.objs.map fun o => s!" ({o.own}" ++ (if o.outer then "o" else "") ++ (if o.persistent then "p" else "") ++
    (if o.immediate then "i" else "") ++ (if o.opened then "u" else "") ++ String.join (o.lenders.map (s!" l{·}")) ++
    String.join (o.masked.map (s!" m{·}")) ++ (match o.tag with | some (k, z) => s!" t{k}.{z}" | none => "") ++
    String.join (o.slots.map fun (i, w) => s!" {i}:{val w}") ++ ")"
  s!"[{j}" ++ String.join (q.env.map fun (x, w) => s!" {x}={val w}") ++ String.join objs ++ "]"

end Own
