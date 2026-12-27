import KernelKey.Check
open KernelKey

/-!
`tie TRACE`: what the kernel's `key` answered in the sessions of `TRACE`, one value after another, asked again of the model that
`the_key_iff` is about; and whether each session's tables are what the theorem asks (`Dump.check`, proved to say so in `Check.lean`).
`the_key_is_the_proved_one` (engines/slean-kernel/src/nbe/same.rs) writes the trace.
-/

/-- `mix2` (engines/slean-kernel/src/nbe/value.rs). -/
def mix2 : Mix := fun x y =>
  let m := (x ^^^ 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  let r := (m ^^^ y) * 0x94d049bb133111eb
  r ^^^ (r >>> 29)

def nat! (w : String) : IO Nat := match w.toNat? with
  | some n => return n
  | none => throw (.userError s!"no number: {w}")

/-- `-`, or a number. -/
def nat? (w : String) : IO (Option Nat) := if w == "-" then return none else some <$> nat! w

def leaf? : List String → IO (Option Leaf)
  | ["sort", l] => return some (.sort (← nat! l))
  | ["const", c, ls] => return some (.const (← nat! c) (← nat! ls))
  | ["nat", n] => return some (.nat (← nat! n))
  | ["big", i] => return some (.natBig (← nat! i))
  | ["str", s] => return some (.str (← nat! s))
  | ["bytes", s] => return some (.bytes (← nat! s))
  | _ => return none

def leaf! (ws : List String) : IO Leaf := do
  let some l ← leaf? ws | throw (.userError s!"no leaf: {ws}")
  return l

def kind! (w : String) : IO Kind := match w with
  | "lam" => return .lam
  | "pi" => return .pi
  | _ => throw (.userError s!"no binder: {w}")

def node! : List String → IO Node
  | ["fvar", i] => return .fvar (← nat! i)
  | ["unread"] => return .unread
  | "app" :: h :: before :: n :: own => return .app (← nat! h) (← nat? before) (← own.mapM nat!) (← nat! n)
  | ["proj", s, i, x] => return .proj (← nat! s) (← nat! i) (← nat! x)
  | ["data", m, x] => return .data (← nat! m) (← nat! x)
  | ["closure", e, env, sub] => return .closure (← nat! e) (← nat! env) (← nat! sub)
  | ["typed", k, x, dom, body] => return .typed (← kind! k) (← nat? x) (← nat! dom) (← nat! body)
  | ["let", x, ty, val, body] => return .letTyped (← nat! x) (← nat! ty) (← nat! val) (← nat! body)
  | ws => return .leaf (← leaf! ws)

def shape! : List String → IO Shape
  | ["bvar", i] => return .bvar (← nat! i)
  | ["app", f, a] => return .app (← nat! f) (← nat! a)
  | ["let", dep, t, v, b] => return .letE (dep == "1") (← nat! t) (← nat! v) (← nat! b)
  | ["proj", s, i, x] => return .proj (← nat! s) (← nat! i) (← nat! x)
  | ["data", m, x] => return .data (← nat! m) (← nat! x)
  | ws => do
    if let some l ← leaf? ws then return .leaf l
    let [k, t, b] := ws | throw (.userError s!"no term: {ws}")
    return .binder (← kind! k) (← nat! t) (← nat! b)

/-- What `Dump.check` goes by, worked out of the tables. -/
def aidOf (d : Dump) : Aid := Id.run do
  let mut a : Aid := {}
  for (e, n) in d.exprs.toArray.qsort (·.1 < ·.1) do
    let hi := a.hi
    let h := match n.shape with
      | .bvar _ | .leaf _ => 0
      | .app f x | .binder _ f x => max (hi f) (hi x) + 1
      | .letE _ t v b => max (max (hi t) (hi v) + 1) (hi b) + 1
      | .proj _ _ x | .data _ x => hi x + 1
    a := { a with high := a.high.insert e h }
  for (node, v) in d.nodes.zipIdx do

    let around (e : ExprId) (env : EnvId) := (List.range (d.entry e).range).filterMap (d.around env)
    let all (vs : List V) := vs.foldl (fun l x => (a.of x).foldl (fun l y => if l.contains y then l else y :: l) l) []
    let top (vs : List V) := vs.foldl (fun m x => max m (a.hv x)) 0
    let (names, high) := match node with
      | .leaf _ | .unread => ([], 0)
      | .fvar _ => ([v], 0)
      | .app h before own _ => (all (before.getD h :: own), top (before.getD h :: own) + own.length)
      | .proj _ _ x | .data _ x => (a.of x, a.hv x + 1)
      | .closure e env _ => (all (around e env), a.hi e + top (around e env))
      -- (its own variable among them where a part names it otherwise, which `valueOK` refuses)
      | .typed _ x dom body => ((all [dom, body]).filter fun y => x != some y || (a.of dom).contains y, max (a.hv dom) (a.hv body) + 1)
      | .letTyped x ty val body => ((all [ty, val, body]).filter fun y => x != y || (all [ty, val]).contains y,
          max (max (a.hv ty) (a.hv val) + 1) (a.hv body) + 1)
    let valueOf := a.valueOf.insertIfNew node v
    a := { a with names := a.names.push names, highV := a.highV.push high, valueOf }
  return a

/-- What came of the sessions so far. -/
structure Tally where
  sessions : Nat := 0
  values : Nat := 0
  terms : Nat := 0
  calls : Nat := 0
  /-- The calls whose answer was another value than the one asked for. -/
  others : Nat := 0
  wrong : Nat := 0

def session (d : Dump) (calls : Array (V × V)) (oneHash : Bool) (t : Tally) : IO Tally := do
  let mut t := { t with sessions := t.sessions + 1, values := t.values + d.nodes.size, terms := t.terms + d.exprs.size }
  let a := aidOf d
  unless d.check a do
    t := { t with wrong := t.wrong + 1 }
    let bad := (List.range d.nodes.size).filter fun v => !(d.valueOK a v && d.valueHigh a v)
    let badE := d.exprs.toList.filter fun (e, n) => !(d.entryOK e n && a.exprHigh e n)
    IO.println s!"session {t.sessions}: NOT AS THE PROOF ASKS: values {bad.take 5 |>.map fun v => (v, repr (d.node v))}, terms {repr (badE.take 5)}"
  let tb := d.tables a
  let mix : Mix := if oneHash then fun _ _ => 0 else mix2
  -- (as many calls inside one another as there are; no session needs more)
  let most := 1000000
  let mut ks : Keys Hashes := { hashes := {} }
  for (v, k) in calls do
    t := { t with calls := t.calls + 1, others := t.others + (if v == k then 0 else 1) }
    match tb.key (tb.hash mix most) most v ks with
    | some (mine, ks') =>
      ks := ks'
      if mine != k then
        t := { t with wrong := t.wrong + 1 }
        if t.wrong ≤ 8 then IO.println s!"session {t.sessions}, the key of {v}: the kernel says {k}, the model {mine}"
    | none =>
      t := { t with wrong := t.wrong + 1 }
      if t.wrong ≤ 8 then IO.println s!"session {t.sessions}, the key of {v}: the kernel says {k}, the model has none"
  return t

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (.userError "usage: tie TRACE")
  let mut d : Dump := {}
  let mut calls : Array (V × V) := #[]
  let mut one := false
  let mut t : Tally := {}
  for l in (← IO.FS.readFile file).splitOn "\n" do
    match (l.splitOn " ").filter (· != "") with
    | ["session", h, keepsFrom] => (d, calls, one) := ({ keepsFrom := ← nat! keepsFrom }, #[], h == "1")
    | "big" :: hs => d := { d with big := (← hs.toArray.mapM nat!).map (·.toUInt64) }
    | "value" :: isOpen :: binds :: node =>
      d := { d with nodes := d.nodes.push (← node! node), opens := d.opens.push (isOpen == "1"), binds := d.binds.push (binds == "1") }
    | "term" :: e :: range :: params :: shape =>
      d := { d with exprs := d.exprs.insert (← nat! e) ⟨← shape! shape, ← nat! range, params == "1"⟩ }
    | "env" :: env :: vs => d := { d with envs := d.envs.insert (← nat! env) (← vs.toArray.mapM nat?) }
    | "sub" :: s :: ws =>
      let (l, r) := ws.splitAt (ws.length / 2)
      d := { d with substs := d.substs.insert (← nat! s, ← leaf! l) (← leaf! r) }
    | ["canon", m, n] => d := { d with canon := d.canon.insert (← nat! m) (← nat! n) }
    | ["key", v, k] => calls := calls.push (← nat! v, ← nat! k)
    | ["end"] => t ← session d calls one t
    | [] => pure ()
    | w => throw (.userError s!"what is this? {w.take 3}")
  IO.println s!"{t.sessions} sessions, {t.values} values, {t.terms} terms; {t.calls} keys, {t.others} of them another value; {t.wrong} differ"
  return if t.wrong == 0 && t.sessions > 0 then 0 else 1
