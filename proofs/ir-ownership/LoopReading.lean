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
  | .proj i x => .proj i (ren T x) | .elem d x i => .elem (renA T d) (ren T x) (renA T i) | .scalar k x => .scalar k (ren T x) | .unbox l k x => .unbox l k (ren T x) | .const f => .const f | .interp f => .interp f
  | .call f ys => .call f (ys.map (renA T)) | .pap f ys => .pap f (ys.map (renA T)) | .ap f ys => .ap (ren T f) (ys.map (renA T))
  | .leaf s => .leaf s | .boxed l k x => .boxed l k (ren T x) | .num n => .num n | .small x => .small (ren T x) | .isShared x => .isShared (ren T x)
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

/-! The pairs of blocks where slean's comparison stopped, each with the state that both codes are entered in. -/
namespace Meet
open IrOwnership (P nat tok list)

/-- What a variable of the new code holds; `T`: the types of the old code's. -/
def key (T : List (Nat × String)) : P Key := do
  let t ← tok
  let some n := (t.drop 1).toString.toNat? | throw s!"nothing to hold: {t}"
  match t.front with
  | 'o' => return .old (ren T n)
  | 'r' => return .obj n
  | 'n' => return .num n
  | _ => throw s!"nothing to hold: {t}"

def state (T T' : List (Nat × String)) : P Two := do
  let env ← list (do return (ren T (← nat), ← Cert.val))
  let objs ← list Cert.obj
  let names ← list (do return (← key T, ren T' (← nat)))
  let wait ← list (do return (← nat, ← nat))
  return { p := { env, objs }, names, wait, due := ← list (do return (← nat, ← nat)) }

def pairs (T T' : List (Nat × String)) : P (List ((Nat × Nat) × Two)) := list (do return ((← nat, ← nat), ← state T T'))
end Meet

/-- The numbers that a code reads back, each with the type it's read as, and those that it boxes, with the type each had. -/
partial def boxes : IrOwnership.Body → List (Nat × String) × List (Nat × String)
  | .mk is t =>
    let all := (is.filterMap fun
        | .vdecl _ t (.unbox x) => some ([(x, t)], [])
        | .vdecl x _ (.box u _) => some ([], [(x, u)])
        | .jdecl _ _ b => some (boxes b)
        | _ => none) ++ (match t with
      | .case _ _ as => as.map fun | .ctor _ b | .default b => boxes b
      | _ => [])
    ((all.map (·.1)).flatten, (all.map (·.2)).flatten)

/-- Whether a code reads a number back that it hasn't boxed itself from that type. The proof has no word for how large a number may be, and
takes what is read for the same one; slean's check doesn't. -/
def readsAnothers (g : IrOwnership.Fn) : Bool :=
  let (read, boxed) := boxes g.body
  read.any fun r => !boxed.contains r || (boxed.filter (·.1 == r.1)).length != 1

/-- What the check says of `new`, which a pass made of `old`, stopping at the pairs of blocks `meets`. `shapes`, if `new` has a copy of the
loop: the state it is for, that is how many variables of the copy hold it, which, and what is known of each. -/
def changeVerdict (old new : IrOwnership.Fn) (shapes : Option (List String)) (meets : List String) (gr : Granted) : String :=
  match typed old, typed new with
  | some o, some n =>
    let types g := g.params.map (fun p : IrOwnership.Param => (p.x, p.ty)) ++ _root_.types g.body
    match (Meet.pairs (types old) (types new)).run meets with
    | .error e => s!"unreadable pairs: {e}"
    | .ok (meets, _) =>
      let say (loops : List (Nat × Two)) := match sameCode old.name gr o n { loops, meets } with
        | .ok () => "yes"
        | .error e => "no " ++ named e
      match shapes, n.body.is with
      | none, _ => say []
      | some ws, .jdecl l .. :: _ =>
        let k := (ws.head?.bind (·.toNat?)).getD 0
        let us := ((ws.drop 1).take k).filterMap (·.toNat?)
        match entry o.sig.params (ws.drop (k + 1)) (us.map (ren (types new))) with
        | some t => say [(l, t)]
        | none => "no other state"
      | some _, _ => "no copy"
  | _, _ => "skip"
