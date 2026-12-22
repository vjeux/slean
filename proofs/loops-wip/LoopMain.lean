import Reading
import Own.Loop
open Own

def code (t : String) : Nat :=
  if Dump.isObj t || t == "tagged" then 0 else match ["u8", "u16", "u32", "u64", "usize", "float", "float32"].idxOf? t with | some i => i + 1 | none => 15

partial def types : IrOwnership.Body → List (Nat × String)
  | .mk is t => (is.map fun
      | .vdecl x t _ => [(x, t)]
      | .jdecl _ ps b => ps.map (fun p => (p.x, p.ty)) ++ types b
      | _ => []).flatten ++ (match t with
    | .case _ _ as => (as.map fun | .ctor _ b | .default b => types b).flatten
    | _ => [])

/-- `x` with its type in its number. -/
def ren (T : List (Nat × String)) (x : Nat) : Nat := 16 * x + (match T.lookup x with | some t => code t | none => 14)

def renA (T : List (Nat × String)) : Arg → Arg | .var x => .var (ren T x) | .erased => .erased
def renE (T : List (Nat × String)) : Expr → Expr
  | .ctor k r ys => .ctor k r (ys.map (renA T)) | .reuse x k ys => .reuse (ren T x) k (ys.map (renA T))
  | .proj i x => .proj i (ren T x) | .elem x => .elem (ren T x) | .scalar k x => .scalar k (ren T x) | .const f => .const f
  | .call f ys => .call f (ys.map (renA T)) | .pap f ys => .pap f (ys.map (renA T)) | .ap f ys => .ap (ren T f) (ys.map (renA T))
  | .leaf s => .leaf s | .boxed x => .boxed (ren T x) | .num n => .num n | .small x => .small (ren T x) | .isShared x => .isShared (ren T x)
def renP (T : List (Nat × String)) (p : Param) : Param := { p with x := ren T p.x }
mutual
partial def renB (T : List (Nat × String)) : Body → Body | .mk is t => .mk (is.map (renI T)) (renT T t)
partial def renI (T : List (Nat × String)) : Instr → Instr
  | .vdecl x o e => .vdecl (ren T x) o (renE T e) | .jdecl j ps b => .jdecl j (ps.map (renP T)) (renB T b)
  | .set x i y => .set (ren T x) i (renA T y) | .setTag x c => .setTag (ren T x) c | .sset x k y => .sset (ren T x) k (ren T y)
  | .inc x n => .inc (ren T x) n | .dec x n => .dec (ren T x) n | .del x => .del (ren T x)
partial def renT (T : List (Nat × String)) : Term → Term
  | .case x as => .case (ren T x) (as.map fun | .ctor k r b => .ctor k r (renB T b) | .default b => .default (renB T b))
  | .ret a => .ret (renA T a) | .jmp j ys => .jmp j (ys.map (renA T)) | .unreachable => .unreachable
end
def typed (g : IrOwnership.Fn) : Option Fn := do
  let f ← Dump.fn g
  let T := g.params.map (fun p => (p.x, p.ty)) ++ types g.body
  return { f with sig := { f.sig with params := f.sig.params.map (renP T) }, body := renB T f.body }

/-- The state a copy of the loop is for, as slean writes it, and what holds each part. -/
partial def shape (ws : List String) (t : Two) (us : List Nat) (own : Obj) : Option (Two × Nat × List String × List Nat) :=
  match ws, us with
  | "any" :: ws, u :: us =>
    let r := t.p.objs.length
    some ({ t with p := t.p.push own, names := (.obj r, u) :: t.names }, r, ws, us)
  | "cell" :: ws, u :: us => do
    let (tag, ws) ← match ws with
      | "_" :: ws => some (none, ws)
      | k :: l :: ws => some (some (k.toNat!, l.toNat!), ws)
      | _ => none
    let n :: ws := ws | none
    let r := t.p.objs.length
    let mut t := { t with p := t.p.push { own := 1, opened := true, tag }, names := (.obj r, u) :: t.names }
    let mut ws := ws; let mut us := us; let mut slots := []
    for _ in List.range n.toNat! do
      let i :: w :: rest := ws | none
      let (t', c, ws', us') ← shape rest t us { own := 1 }
      t := t'; ws := ws'; us := us'
      slots := (i.toNat!, .ref c) :: slots
      if w == "1" then t := { t with wait := (r, i.toNat!) :: t.wait }
    slots := slots.reverse
    return ({ t with p := t.p.setObj r { t.p.get r with masked := slots.map (·.1), slots } }, r, ws, us)
  | _, _ => none

def entry (ps : List Param) (ws : List String) (us : List Nat) : Option Two := do
  let mut t : Two := { p := {} }
  let mut ws := ws; let mut us := us
  for q in ps do
    if q.obj then
      let (t', r, ws', us') ← shape ws t us (if q.borrow then { outer := true } else { own := 1 })
      t := { t' with p := t'.p.bind q.x (.ref r) }; ws := ws'; us := us'
    else
      let "any" :: ws' := ws | none
      let u :: us' := us | none
      t := { t with p := t.p.bind q.x (.imm none), names := (.old q.x, u) :: t.names }; ws := ws'; us := us'
  return t

def iName : Instr → String
  | .vdecl _ _ e => "let " ++ ((reprStr e).drop 9 |>.takeWhile (· != ' ')).toString | .jdecl .. => "jdecl" | .set .. => "set" | .setTag .. => "tag" | .sset .. => "sset" | .inc .. => "inc" | .dec .. => "dec" | .del .. => "del"

mutual
/-- `b` without its instruction number `k`; what is left of `k`, and what went. -/
partial def cutB : Body → Nat → Body × Nat × Option Instr
  | .mk is t, k =>
    let (is, k, w) := cutI is k
    if w.isSome then (.mk is t, 0, w) else
    let (t, k, w) := cutT t k
    (.mk is t, k, w)
partial def cutI : List Instr → Nat → List Instr × Nat × Option Instr
  | [], k => ([], k, none)
  | .jdecl j ps b :: is, k =>
    let (b, k, w) := cutB b k
    if w.isSome then (.jdecl j ps b :: is, 0, w) else
    let (is, k, w) := cutI is k
    (.jdecl j ps b :: is, k, w)
  | i :: is, 0 => (is, 0, some i)
  | i :: is, k + 1 => let (is, k, w) := cutI is k; (i :: is, k, w)
partial def cutT : Term → Nat → Term × Nat × Option Instr
  | .case x as, k => Id.run do
    let mut k := k; let mut w : Option Instr := none; let mut out := []
    for a in as do
      if w.isSome then out := a :: out else
      match a with
      | .ctor c r b => let (b, k', w') := cutB b k; k := k'; w := w'; out := .ctor c r b :: out
      | .default b => let (b, k', w') := cutB b k; k := k'; w := w'; out := .default b :: out
    (.case x out.reverse, k, w)
  | t, k => (t, k, none)
end

def main (as : List String) : IO UInt32 := do
  let damage := as.head? == some "damage"
  let as := if damage then as.drop 1 else as
  let mut tried := 0; let mut passed : List (String × String) := []
  let mut good := 0; let mut bad := 0
  for f in as do
    let ls := (← IO.FS.lines f).toList
    let rec go : List String → List (String × String × String)
      | a :: b :: c :: r => (a, b, c) :: go r
      | _ => []
    for (a, b, c) in go ls do
      let .ok (old, _) := IrOwnership.pFn.run ((a.drop 4).toString.splitOn " ") | IO.println "unreadable"; return 1
      let .ok (new, _) := IrOwnership.pFn.run (b.splitOn " ") | IO.println "unreadable"; return 1
      let some o := typed old | IO.println s!"{old.name}: outside the model"; continue
      let some n := typed new | IO.println s!"{old.name}: outside the model"; continue
      let .jdecl l ps _ :: _ := n.body.is | IO.println s!"{old.name}: no loop"; continue
      let some t := entry o.sig.params ((c.splitOn " ").drop 1) (ps.map (·.x)) | IO.println s!"{old.name}: unreadable state"; continue
      -- (every function called but itself, whatever it is)
      let cs := old.callees.map (·.1) |>.filter (· != old.name)
      match sameLoops old.name cs o n [(l, t)] with
      | .ok () =>
        good := good + 1
        if damage then
          let mut k := 0
          repeat
            let (b, _, w) := cutB n.body k
            let some i := w | break
            k := k + 1; tried := tried + 1
            if (sameLoops old.name cs o { n with body := b } [(l, t)]) matches .ok () then passed := (iName i, s!"{old.name} {match i with | .vdecl x _ _ => s!"x{x / 16}" | .dec x _ | .inc x _ => s!"x{x / 16}" | _ => ""}") :: passed
        else IO.println s!"yes  {old.name.takeEnd 100}"
      | .error e => bad := bad + 1; IO.println s!"NO   {old.name.takeEnd 100}: {e}"
  IO.println s!"{good} yes, {bad} no"
  if damage then
    IO.println s!"{tried} damaged, {passed.length} accepted"
    for (k, n) in (passed.map (·.1)).foldl (fun (m : List (String × Nat)) x => match m.lookup x with | some n => (x, n + 1) :: m.filter (·.1 != x) | none => (x, 1) :: m) [] do IO.println s!"  {k}: {n}"
    for (k, n) in (if as.length == 1 then passed else passed) do IO.println s!"  {k} {n.takeEnd 60}"
  return 0
