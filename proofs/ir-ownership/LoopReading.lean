import Reading
import Own.Loop
open Own

/-! # A function with a copy of its loop, as slean writes it, for the check of `Own.Loop` -/

/-- The types whose values have the same bits: as `Own.ty` has it from a variable's number. -/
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
  | .ctor k r ys => .ctor k r (ys.map (renA T)) | .frame x k ys => .frame (ren T x) k (ys.map (renA T)) | .reuse x k ys l => .reuse (ren T x) k (ys.map (renA T)) l
  | .proj i x => .proj i (ren T x) | .elem d x i => .elem (renA T d) (ren T x) (renA T i) | .scalar k x => .scalar k (ren T x) | .const f => .const f | .interp f => .interp f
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
    let mut t := { t with p := t.p.push { own := 1, opened := true, asked := true, tag }, names := (.obj r, u) :: t.names }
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
      let (t', r, ws', us') ← shape ws t us (if q.borrow then { outer := true, untouched := q.untouched }
        else if q.held then { own := 1, opened := true } else { own := 1 })
      t := { t' with p := t'.p.bind q.x (.ref r) }; ws := ws'; us := us'
    else
      let "any" :: ws' := ws | none
      let u :: us' := us | none
      t := { t with p := t.p.bind q.x (.imm none), names := (.old q.x, u) :: t.names }; ws := ws'; us := us'
  return t

/-- What the check said, with the variables' numbers as they were before `ren`. -/
def named (s : String) : String := match s.splitOn "x_" with
  | [] => s
  | h :: t => "x_".intercalate (h :: t.map fun w =>
    let d := (w.takeWhile Char.isDigit).toString
    toString (d.toNat?.getD 0 / 16) ++ (w.drop d.length).toString)

/-- What the check says of `new`, `old` with a copy of its loop, for the state `ws` tells of: how many variables of the copy hold it,
which, and what is known of each; `cs`: the functions slean takes to be C's,
running no code of Lean's. -/
def loopVerdict (old new : IrOwnership.Fn) (ws : List String) (cs : List String) : String :=
  match typed old, typed new with
  | some o, some n =>
    match n.body.is with
    | .jdecl l .. :: _ =>
      let k := ((ws.head?.bind (·.toNat?)).getD 0)
      let T := new.params.map (fun p => (p.x, p.ty)) ++ types new.body
      let us := ((ws.drop 1).take k).filterMap (·.toNat?)
      match entry o.sig.params (ws.drop (k + 1)) (us.map (ren T)) with
      | some t => match sameLoops old.name cs o n [(l, t)] with
        | .ok () => "yes"
        | .error e => "no " ++ named e
      | none => "no other state"
    | _ => "no copy"
  | _, _ => "skip"
