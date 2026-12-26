import Lcnf.Check
import Lcnf.Forms

/-!
# Reading a dump

`slean` writes one block for each time that a pass went over a function (`SLEAN_LOG=lcnf-dump`, spec 048): its code before and after, the bodies that
it could put in, and what there is of constructors and types. Here these lines become the code and the tables that `compare` is asked about.

Nothing here is proved. What this, or the dump before it, loses or takes wrongly of both codes alike, the comparison can't see; `Damage` tries what
it does see. Where a step compares only once a type is believed (`Block.typed`, `Block.byTypes`), the program counts it as such.
-/

namespace Lcnf.Read

/-- A block's words, and how far they've been read. -/
structure In where
  words : Array String
  at_ : Nat := 0
  forms : Forms := {}
  /-- The structures that fields are taken of: the type, and its constructor. -/
  structs : Std.HashMap Var (Glob × Glob) := {}

abbrev R := EStateM String In

def word : R String := do
  let s ← get
  match s.words[s.at_]? with
  | some w => MonadStateOf.set { s with at_ := s.at_ + 1 }; return w
  | Option.none => throw "the line ends too early"

def nat : R Nat := do
  let w ← word
  match w.toNat? with
  | some n => return n
  | Option.none => throw s!"no number: {w}"

def many {α} (one : R α) : R (List α) := do
  let n ← nat
  let mut l := []
  for _ in [0:n] do l := (← one) :: l
  return l.reverse

def argument : R Arg := do
  match ← word with
  | "v" => return .var (← nat)
  | "e" => return .erased
  | w => throw s!"no argument: {w}"

/-- A string's text, where `%XX` stands for a byte. -/
def unescaped (s : String) : String :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toUpper.toNat - 55
  let rec go : List Char → ByteArray → ByteArray
    | '%' :: a :: b :: r, out => go r (out.push (digit a * 16 + digit b).toUInt8)
    | c :: r, out => go r (out.push c.toNat.toUInt8)
    | [], out => out
  -- (one with nothing in it is `%`)
  if s == "%" then "" else
  let bytes := go s.toList .empty
  (String.fromUTF8? bytes).getD s

/-- The numbers' types, by their names. -/
def width : String → Nat
  | "UInt8" => 1 | "UInt16" => 2 | "UInt32" => 3 | "UInt64" => 4 | "USize" => 5
  | t => t.foldl (fun h c => h * 131 + c.toNat) 7

/-- The value of a `let`, by its first word: what that means (`Forms`). -/
def value (w : String) : R Val := do
  let F := (← get).forms
  match w with
  | "nat" => return .lit (.nat (← nat))
  | "str" => return .lit (.str (unescaped (← word)))
  | "num" => do let t ← word; return .lit (.num (width t) (← nat))
  | "erased" => return .erased
  | "proj" => do
    let t ← nat; let i ← nat; let x ← nat
    if let some [c] := F.type[t]? then if !F.only.contains c then modify fun s => { s with structs := s.structs.insert x (t, c) }
    return F.proj t i x
  | "const" => do let f ← nat; return F.const f (← many argument)
  | "app" => do let x ← nat; return F.app x (← many argument)
  | w => throw s!"no value: {w}"

mutual
partial def body : R Code := do
  match ← word with
  | "let" => do let x ← nat; let v ← value (← word); return .let_ x v (← body)
  | "fun" => do let x ← nat; let ps ← many nat; let b ← body; return .func false x ps b (← body)
  | "jp" => do let x ← nat; let ps ← many nat; let b ← body; return .func true x ps b (← body)
  | "jmp" => do let j ← nat; let F := (← get).forms; return .jmp j ((← many argument).map F.arg)
  | "cases" => do let t ← nat; let x ← nat; let as ← alts .none; return (← get).forms.cases t x as
  | "ret" => return .ret (← nat)
  | "unreach" => return .unreach
  | w => throw s!"no code: {w}"
/-- (`other`: what there is for the constructors that aren't named, wherever it stands.) -/
partial def alts (other : Code) : R Code := do
  match ← word with
  | "alt" => do
    let c ← nat; let ys ← many nat; let b ← body; let r ← alts other
    -- (names of its own for each, from where it stands)
    let s ← get; return s.forms.alt c ys b r fun i => 4300000000 + 16 * s.at_ + i
  | "default" => alts (.rest (← body))
  | "end" => return other
  | w => throw s!"no alternative: {w}"
end

def fn : R (List Var × Code) := do
  let "fn" ← word | throw "no function"
  let ps ← many nat
  return (ps, ← body)

/-- The runtime's functions, by their names. -/
def _root_.Lcnf.Fn.named (s : String) : Option Fn :=
  let num (t : Glob) : String → Option Fn
    | "add" => some (.num t .add) | "sub" => some (.num t .sub) | "mul" => some (.num t .mul) | "div" => some (.num t .div)
    | "mod" => some (.num t .mod) | "land" => some (.num t .land) | "lor" => some (.num t .lor) | "xor" => some (.num t .xor)
    | "shiftLeft" => some (.num t .shiftLeft) | "shiftRight" => some (.num t .shiftRight)
    | "complement" => some (.num t .complement) | "neg" => some (.num t .neg)
    | "ofNat" => some (.num t .ofNat) | "ofNatLT" => some (.num t .ofNatLT) | "ofNatClamp" => some (.num t .ofNatClamp)
    | "toNat" => some (.num t .toNat) | "toUInt8" => some (.num t (.to U8)) | "toUInt16" => some (.num t (.to U16))
    | "toUInt32" => some (.num t (.to U32)) | "toUInt64" => some (.num t (.to U64)) | "toUSize" => some (.num t (.to USz))
    | _ => Option.none
  match s.splitOn "." with
  | ["Nat", f] => match f with
    | "succ" => some (.nat .succ) | "add" => some (.nat .add) | "sub" => some (.nat .sub) | "mul" => some (.nat .mul)
    | "div" => some (.nat .div) | "mod" => some (.nat .mod) | "land" => some (.nat .land) | "lor" => some (.nat .lor)
    | "xor" => some (.nat .xor) | "shiftLeft" => some (.nat .shiftLeft) | "shiftRight" => some (.nat .shiftRight)
    | "pow" => some (.nat .pow) | "nextPowerOfTwo" => some (.nat .nextPowerOfTwo) | "reprFast" => some (.nat .reprFast)
    | _ => Option.none
  | ["UInt8", f] => num U8 f
  | ["UInt16", f] => num U16 f
  | ["UInt32", f] => num U32 f
  | ["UInt64", f] => num U64 f
  | ["USize", f] => num USz f
  | ["String", f] => match f with
    | "push" => some (.text .push) | "append" => some (.text .append) | "length" => some (.text .length)
    | "utf8ByteSize" => some (.text .utf8ByteSize) | "hash" => some (.text .hash)
    | _ => Option.none
  | ["Char", "ofNat"] => some .charOfNat
  | ["Char", "utf8Size"] => some .charSize
  | ["mixHash"] => some .mixHash
  | _ => Option.none

/-- The functions that compare, by their names. -/
def _root_.Lcnf.Test.named (s : String) : Option Test :=
  let one (kind : Kind) : String → Option Test
    | "decEq" => some ⟨kind, .eq, true⟩ | "decLt" => some ⟨kind, .lt, true⟩ | "decLe" => some ⟨kind, .le, true⟩
    | "beq" => if kind = .nat then some ⟨kind, .eq, false⟩ else Option.none
    | "blt" => if kind = .nat then some ⟨kind, .lt, false⟩ else Option.none
    | "ble" => if kind = .nat then some ⟨kind, .le, false⟩ else Option.none
    | _ => Option.none
  match s.splitOn "." with
  | ["Nat", f] => one .nat f
  | ["UInt8", f] => one (.num U8) f
  | ["UInt16", f] => one (.num U16) f
  | ["UInt32", f] => one (.num U32) f
  | ["UInt64", f] => one (.num U64) f
  | ["USize", f] => one (.num USz) f
  | ["String", "decEq"] => some ⟨.text, .eq, true⟩
  | _ => Option.none

/-- One time that a pass went over a function. -/
structure Block where
  pass : String := ""
  name : String := ""
  /-- The function's own number. -/
  self : Glob := 0
  phase : String := ""
  names : Array String := #[]
  old : List Var × Code := ([], .none)
  new : List Var × Code := ([], .none)
  body : Std.HashMap Glob (List Var × Code) := {}
  ctor : Std.HashMap Glob (Nat × Nat) := {}
  tags : Std.HashMap Glob Nat := {}
  impl : Std.HashMap Glob Glob := {}
  arity : Std.HashMap Glob Nat := {}
  /-- Which functions a pass has copied for certain arguments, by the copy. -/
  spec : Std.HashMap Glob Glob := {}
  /-- What the variables' types say: how many arrows they have at least, or which one constructor. -/
  looks : Std.HashMap Var Look := {}
  copies : Std.HashMap Var Var := {}
  /-- The variables whose type is a class. -/
  insts : Std.HashSet Var := {}
  /-- What isn't taken for granted (`Tables.without`). -/
  without : List String := []
  /-- Its lines, where some say of a variable that its type is a type: for `Block.byTypes`. -/
  lines : List String := []
  /-- Whether it's no step but a function without code. -/
  skipped : Bool := false
  /-- Whether the two codes differ as they're written: they may do so and be read as the same (`Forms`). -/
  differs : Bool := false
  /-- Whether it says at all what it is: a change, the same code as before, or a function without code. -/
  said : Bool := false
  /-- The functions that the pass made. -/
  made : Std.HashSet Glob := {}
  /-- What its code goes by. -/
  forms : Forms := {}
  structs : Std.HashMap Var (Glob × Glob) := {}
  /-- What it did, and how often. -/
  did : Array (String × Nat) := #[]

/-- The types that the runtime has in a form of its own (`isRuntimeBuiltinType`): the word where another object has its constructor's number says
something else there. -/
def builtin : List String :=
  ["String", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Float", "Float32", "Thunk", "Task", "Array", "ByteArray", "FloatArray", "Nat", "Int"]

def line (F : Forms) (b : Block) (l : String) : Except String Block := do
  let r : R Block := do
    match ← word with
    | "name" => do let _ ← nat; let t ← word; return { b with names := b.names.push t }
    | "pass" => return { b with pass := ← word }
    | "same" => do let f ← nat; let phase ← word; return { b with name := b.names[f]?.getD "?", phase, said := true }
    | "made" => do let f ← nat; return { b with made := b.made.insert f }
    | "gives" | "only" | "former" | "computed" => return b
    | "spec" => do let g ← nat; return { b with spec := b.spec.insert g (← nat) }
    | "arity" => do let f ← nat; return { b with arity := b.arity.insert f (← nat) }
    | "arrow" => do let x ← nat; return { b with looks := b.looks.insert x (.fn (← nat) x) }
    | "mk" => do let x ← nat; let c ← nat; return if F.only.contains c then b else { b with looks := b.looks.insert x (.made 0 c x) }
    | "change" | "simp" => do
      let f ← nat; let phase ← word; let i := (← get).at_; let old ← fn
      -- (what the new code takes a field of says nothing: it's what is to be shown right)
      let s ← get; let new ← fn; modify fun t => { t with structs := s.structs }
      let t ← get; let differs := t.words.extract i s.at_ != t.words.extract s.at_ t.at_
      return { b with name := b.names[f]?.getD "?", self := f, phase, old, new, differs, said := true }
    | "body" => do let f ← nat; let c ← fn; return { b with body := b.body.insert f c }
    | "inst" => do let x ← nat; return { b with insts := b.insts.insert x }
    -- (how the machine holds a variable: no check here goes by that)
    | "held" | "held-after" => return b
    | "skip" => do
      let f ← nat; let why ← word
      -- (a step that couldn't be written is none that's right)
      if why != "extern" then throw s!"a step of {b.names[f]?.getD "?"} that isn't there: {why}"
      return { b with skipped := true, said := true }
    | "copies" => do
      let ps ← many (do let x ← nat; return (x, ← nat))
      return { b with copies := ps.foldl (fun m (x, y) => m.insert x y) b.copies }
    | "did" => do let w ← word; return { b with did := b.did.push (w, ← nat) }
    | "ctor" => do let c ← nat; let _ ← nat; let p ← nat; return { b with ctor := b.ctor.insert c (p, ← nat) }
    | "impl" => do let f ← nat; return { b with impl := b.impl.insert f (← nat) }
    | "type" => do
      let t ← nat; let cs ← many nat
      -- (a type with one constructor may be nothing but its field)
      if cs.length < 2 || builtin.contains (b.names[t]?.getD "") then return b
      return { b with tags := (cs.foldl (fun (i, m) c => (i + 1, m.insert ((F.computed[c]?.map (·.1)).getD c) i)) (0, b.tags)).2 }
    | w => throw s!"no line: {w}"
  match r.run { words := (l.splitOn " ").toArray, forms := F } with
  -- (a variable of which a field is taken is a structure of that type, also where its own type doesn't say so)
  | .ok b s => return { b with structs := s.structs.fold (·.insert · ·) b.structs }
  | .error e _ => throw e

/-- What the code of a block goes by. `types`: also that a variable whose type is a type is nothing when the program runs. -/
def forms (ls : List String) (types : Bool) : Forms := Id.run do
  let mut F : Forms := {}
  let mut params : Std.HashMap Glob Nat := {}
  let mut made : Std.HashMap Glob Glob := {}
  for l in ls do
    match l.splitOn " " with
    | "ctor" :: c :: _ :: p :: _ => params := params.insert c.toNat! p.toNat!
    | _ => pure ()
  for l in ls do
    match l.splitOn " " with
    | ["name", f, "Quot.mk"] => F := { F with quot := f.toNat? }
    | ["name", f, "Quot.lcInv"] => F := { F with inv := f.toNat? }
    | "type" :: t :: _ :: cs => F := { F with type := F.type.insert t.toNat! (cs.map (·.toNat!)) }
    | ["only", c, i] => F := { F with only := F.only.insert c.toNat! (params.getD c.toNat! 0, i.toNat!) }
    | ["former", x] => if types then F := { F with former := F.former.insert x.toNat! }
    | ["computed", c, c', k] => F := { F with computed := F.computed.insert c.toNat! (c'.toNat!, k.toNat!) }
    | ["impl", f, g] => made := made.insert f.toNat! g.toNat!
    | _ => pure ()
  -- (a type with computed fields has one form here in every phase, the machine's: with both in one code a match on `Lean.Name.str` would find
  -- nothing in what `Lean.Name.str._override` makes)
  return { F with
    makes := F.computed.fold (fun m c _ => match made[c]? with | some g => m.insert c g | Option.none => m) {}
    type := F.type.fold (fun m t cs => m.insert t (cs.map fun c => (F.computed[c]?.map (·.1)).getD c)) {} }

/-- The constructors that the code's matches name. -/
def _root_.Lcnf.Code.matched : Code → List Glob → List Glob
  | .let_ _ _ k, l => k.matched l
  | .func _ _ _ b k, l => k.matched (b.matched l)
  | .cases _ _ alts, l => alts.matched l
  | .alt c _ b r, l => r.matched (b.matched (c :: l))
  | .rest b, l => b.matched l
  | _, l => l

/-- What the code calls. -/
def _root_.Lcnf.Code.calls : Code → List Glob → List Glob
  | .let_ _ v k, l => k.calls (match v with | .const f _ => f :: l | _ => l)
  | .func _ _ _ b k, l => k.calls (b.calls l)
  | .cases _ _ alts, l => alts.calls l
  | .alt _ _ b r, l => r.calls (b.calls l)
  | .rest b, l => b.calls l
  | _, l => l

/-- The fields that the code takes: of which variable, and what stands for them. -/
def _root_.Lcnf.Code.parts : Code → Std.HashMap Var (List (Nat × Var)) → Std.HashMap Var (List (Nat × Var))
  | .let_ y v k, m => k.parts (match v with
    | .proj i x => m.alter x fun l => some (let l := l.getD []; if l.any (·.1 == i) then l else (i, y) :: l)
    | _ => m)
  | .func _ _ _ b k, m => k.parts (b.parts m)
  | .cases _ _ alts, m => alts.parts m
  | .alt _ _ b r, m => r.parts (b.parts m)
  | .rest b, m => b.parts m
  | _, m => m

/-- The variables of the code in the order in which they get a value, the last one first, and what each `let` says. -/
def _root_.Lcnf.Code.lets : Code → List Var × Std.HashMap Var Val → List Var × Std.HashMap Var Val
  | .let_ y v k, (l, m) => match v with
    -- (a look at `y` itself gives it no other value)
    | .const _ [.var z] => if z = y then k.lets (l, m) else k.lets (y :: l, m.insert y v)
    | _ => k.lets (y :: l, m.insert y v)
  | .func _ x ps b k, (l, m) => k.lets (let (l, m) := b.lets (ps.reverse ++ l, m); (x :: l, m))
  | .cases _ _ alts, r => alts.lets r
  | .alt _ ys b r, (l, m) => r.lets (b.lets (ys.reverse ++ l, m))
  | .rest b, r => b.lets r
  | _, r => r

/-- The variables that the code applies. -/
def _root_.Lcnf.Code.applied : Code → Std.HashSet Var → Std.HashSet Var
  | .let_ _ v k, m => k.applied (match v with | .app x _ => m.insert x | _ => m)
  | .func _ _ _ b k, m => k.applied (b.applied m)
  | .cases _ _ alts, m => alts.applied m
  | .alt _ _ b r, m => r.applied (b.applied m)
  | .rest b, m => b.applied m
  | _, m => m

def Block.called (b : Block) : Std.HashSet Var := b.body.fold (fun m _ (_, c) => c.applied m) (b.new.2.applied {})

/-- The functions of the table whose code comes back to them. -/
def Block.loops (b : Block) : Std.HashSet Glob := Id.run do
  let calls : Std.HashMap Glob (List Glob) := b.body.fold (fun m f (_, c) => m.insert f ((c.calls []).flatMap fun g =>
    let g := b.impl[g]?.getD g; if b.body.contains g then [g] else [])) {}
  -- what calls none of those that are left doesn't
  let mut left := calls
  repeat
    let out := left.fold (fun l f gs => if gs.any left.contains then l else f :: l) []
    if out.isEmpty then break
    left := out.foldl (·.erase ·) left
  let mut r : Std.HashSet Glob := {}
  for (f, _) in left do
    -- whether one comes back to `f` from there
    let mut seen : Std.HashSet Glob := {}
    let mut todo := left[f]?.getD []
    repeat
      match todo with
      | [] => break
      | g :: rest =>
        todo := rest
        if g == f then r := r.insert f; break
        if left.contains g && !seen.contains g then
          seen := seen.insert g
          todo := (left[g]?.getD []) ++ todo
  return r

/-- What the runtime has in a form of its own: the function that gives what the constructor was given, that constructor, which argument the function
looks at, and how many it has. -/
def ownForms : List (String × String × Nat × Nat) :=
  [("UInt8.toBitVec", "UInt8.ofBitVec", 0, 1), ("UInt16.toBitVec", "UInt16.ofBitVec", 0, 1), ("UInt32.toBitVec", "UInt32.ofBitVec", 0, 1),
   ("UInt64.toBitVec", "UInt64.ofBitVec", 0, 1), ("USize.toBitVec", "USize.ofBitVec", 0, 1), ("Array.toList", "Array.mk", 1, 2), ("ByteArray.data", "ByteArray.mk", 0, 1),
   ("FloatArray.data", "FloatArray.mk", 0, 1), ("String.toByteArray", "String.ofByteArray", 0, 1), ("Float.toModel", "Float.ofModel", 0, 1),
   ("Float32.toModel", "Float32.ofModel", 0, 1), ("Task.get", "Task.pure", 1, 2)]

/-- What has literals, and a constructor besides: that would be a second form of the same thing, and what the runtime's functions do is said of
literals alone (`Runs`). So these aren't constructors here, and nothing is known of what one of them gives. -/
def literals : List String := ["UInt8.ofBitVec", "UInt16.ofBitVec", "UInt32.ofBitVec", "UInt64.ofBitVec", "USize.ofBitVec", "String.ofByteArray"]

/-- The numbers aren't constructors here (`Nats`). -/
def Block.tables (b : Block) : Tables :=
  let find (s : String) := (b.names.findIdx? (· == s))
  let zero := find "Nat.zero"
  let succ := find "Nat.succ"
  let none_ := [zero, succ, find "Quot.mk"] ++ literals.map find ++ if b.phase == "mono" then find "Int.ofNat" :: find "Int.negSucc" :: ownForms.map fun (_, c, _) => find c else []
  -- (nor is one whose type has computed fields: a function makes what's really there, also where the dump doesn't say which)
  let ctor := b.forms.computed.fold (fun m c _ => m.erase c) b.ctor
  let ctor := none_.foldl (fun m c => match c with | some c => m.erase c | Option.none => m) (b.forms.only.fold (fun m c _ => m.erase c) ctor)
  { names := b.names.size, ctor, body := b.body, impl := b.impl.filter fun f _ => !b.ctor.contains f, arity := b.arity.filter fun f _ => !ctor.contains f && !b.forms.only.contains f && f != (zero.getD b.names.size) && f != (succ.getD b.names.size), zero, succ, loops := b.loops, copy := b.spec
    checks := b.looks.fold (fun m _ l => match l with | .fn n _ => m.insert (b.names.size + n) n | _ => m) {}
    kinds := b.looks.fold (fun m _ l => match l with
      | .kind f _ => m.insert f (if f = b.names.size + 1999 then [zero, succ].filterMap id else b.forms.type.getD (f - (b.names.size + 2000)) [])
      | _ => m) {}
    tag := find "getObjTagNat", tags := b.tags
    -- (of a function whose code is there nothing else is taken for granted)
    tests := (b.names.foldl (fun (i, m) n => (i + 1, match Test.named n with | some k => if b.body.contains i then m else m.insert i k | Option.none => m)) (0, ({} : Std.HashMap Glob Test))).2
    truth := do return { no := ← find "Bool.false", yes := ← find "Bool.true", intro := (find "Decidable.intro").filter fun c => b.phase == "base" && !b.forms.only.contains c }
    arrays := do return { toArray := ← (find "List.toArray").filter fun f => !b.body.contains f, mkEmpty := ← find "Array.mkEmpty", push := find "Array.push", nil := ← find "List.nil", cons := find "List.cons" }
    prim := (b.names.foldl (fun (i, m) n => (i + 1, match Fn.named n with | some k => if b.body.contains i then m else m.insert i k | Option.none => m)) (0, ({} : Std.HashMap Glob Fn))).2
    ints := do return { ofNat := ← find "Int.ofNat", negSucc := find "Int.negSucc", less := find "Int.decLt", abs := find "Int.natAbs" }
    parts := ownForms.foldl (fun m (f, c, i, n) => match find f, find c with | some f, some c => m.insert f (c, i, n) | _, _ => m) {} }

/-- The tables without one of the things that are taken for granted: to see how many steps rest on it. -/
def _root_.Lcnf.Tables.without (t : Tables) : String → Except String Tables
  | "prim" => return { t with prim := {} }
  | "test" => return { t with tests := {} }
  | "tag" => return { t with tag := Option.none }
  | "arrays" => return { t with arrays := Option.none }
  | "ints" => return { t with ints := Option.none }
  | "part" => return { t with parts := {} }
  | "impl" => return { t with impl := {} }
  | "arity" => return { t with arity := {} }
  | "body" => return { t with body := {} }
  | w => throw s!"nothing of that name is taken for granted: {w}"

/-- The old code, with a look at each variable of `xs` whose type says something, and at those of the constants `cs` that it names. -/
def Block.typed (b : Block) (xs : Std.HashSet Var) (cs : Std.HashSet Glob) : Code :=
  let named := b.old.2.calls []
  let there := cs.toList.filter fun c => b.arity[c]? == some 0 && named.contains c
  let check n := b.names.size + n
  let own (x : Var) : List Look := if xs.contains x then b.looks[x]?.toList else []
  -- what's a field of `x` can be looked at where `x` is there
  let parts := b.old.2.parts {}
  let rec all (n : Nat) (x : Var) : List Look := match n with
    | 0 => []
    | n + 1 => match b.looks[x]? with
      | some l@(.made ..) =>
        let below := (parts[x]?.getD []).filterMap fun (i, y) => match all n y with
          | [] => Option.none
          | l => some (.part y i x :: l)
        if xs.contains x || !below.isEmpty then l :: below.flatten else []
      | _ => own x
  -- a call that gives an instance is looked at as soon as its arguments are there
  let (order, lets) := b.old.2.lets (b.old.1.reverse, {})
  -- (with the fields and instances that these are)
  let rec chain (n : Nat) (y : Var) : List Look × List Var := match n with
    | 0 => ([], [y])
    | n + 1 => match lets[y]? with
      | some (.proj i x) =>
        let (l, vs) := chain n x
        (l ++ (match b.looks[x]? with | some k@(.made ..) => [k] | _ => []) ++ [.part y i x], vs)
      | some v => if b.insts.contains y then
          let (l, vs) := (v.vars {}).toList.foldl (fun (l, vs) x => let (l', vs') := chain n x; (l ++ l', vs ++ vs')) ([], [])
          (l ++ [.inst y v], vs)
        else ([], [y])
      | Option.none => ([], [y])
  let (first, at_) := order.foldr (fun y (first, at_) =>
      if xs.contains y && b.insts.contains y then
        let (l, vs) := chain 8 y
        match order.find? vs.contains with
        | some x => (first, at_.alter x fun o => some ((o.getD []) ++ l))
        | Option.none => (first ++ l, at_)
      else (first, at_)) (([] : List Look), ({} : Std.HashMap Var (List Look)))
  let looks x := all 20 x ++ at_.getD x []
  (there.map (fun c => Look.there (4100000000 + c) c) ++ first).foldr (fun l k => l.code check k) ((b.old.2.typed check looks).guard check looks b.old.1)

/-- Each `let` and `cases` that might be a look at what a type says: what it asks, and of which variable. -/
def _root_.Lcnf.Code.asks (tb : Tables) : Code → List (String × Var) → List (String × Var)
  | .let_ y v k, l => k.asks tb (match v with
    | .const f [.var x] => if tb.checks.contains f then ("function", x) :: l else if tb.kinds.contains f then ("constructor", x) :: l else ("instance", y) :: l
    | .const _ [] => (if y ≥ 4100000000 then "constant" else "instance", y) :: l
    | .proj .. => ("field", y) :: l
    | _ => ("instance", y) :: l)
  | .func _ _ _ b k, l => k.asks tb (b.asks tb l)
  | .cases _ x (.alt _ [] k .none), l => k.asks tb (("structure", x) :: l)
  | .cases _ _ alts, l => alts.asks tb l
  | .alt _ _ b r, l => r.asks tb (b.asks tb l)
  | .rest b, l => b.asks tb l
  | _, l => l

/-- The looks that `typed` puts into the old code: what's taken for granted there because a type says so. (For the report alone.) -/
def Block.looked (b : Block) (tb : Tables) (xs : Std.HashSet Var) (cs : Std.HashSet Glob) : List (String × Var) := Id.run do
  let mut there : Std.HashMap (String × Var) Nat := {}
  for a in b.old.2.asks tb [] do there := there.alter a fun n => some (n.getD 0 + 1)
  let mut out := []
  for a in (b.typed xs cs).asks tb [] do
    let n := there.getD a 0
    if n = 0 then out := a :: out else there := there.insert a (n - 1)
  return out

/-- What the `cases` say of a type's variables: one of its constructors made them. `nat` is the look at a number, `Nat` that type, and `int` are the
constructors of `Int`, which have a number in them. -/
def _root_.Lcnf.Code.kinds (nat : Glob) (Nat_ : Option Glob) (int : List Glob) : Code → Std.HashMap Var Look → Std.HashMap Var Look
  | .let_ _ _ k, m => k.kinds nat Nat_ int m
  | .func _ _ _ b k, m => k.kinds nat Nat_ int (b.kinds nat Nat_ int m)
  | .cases t x alts, m => alts.kinds nat Nat_ int (if m.contains x then m else m.insert x (.kind (if Nat_ == some t then nat else nat + 1 + t) x))
  | .alt c ys b r, m => r.kinds nat Nat_ int (b.kinds nat Nat_ int (if int.contains c then ys.foldl (fun m y => m.insert y (.kind nat y)) m else m))
  | .rest b, m => b.kinds nat Nat_ int m
  | _, m => m

/-- With the function's own new code, where that only hands on to another function: the calls in the old code are calls in the new program. And
with the code of `inline`, which `simp` knows by its name: `inline x` is `x`. -/
def Block.whole (b : Block) : Block :=
  let b := ["Nat.zero", "Nat.succ"].foldl (fun b n => if b.names.contains n then b else { b with names := b.names.push n }) b
  let b := { b with looks := b.structs.fold (fun m x (t, c) => if m.contains x then m else m.insert x (.made t c x)) b.looks }
  let b := { b with looks := b.old.2.kinds (b.names.size + 1999) (b.names.findIdx? (· == "Nat")) (["Int.ofNat", "Int.negSucc"].filterMap fun n => b.names.findIdx? (· == n)) b.looks }
  let hands_on := match b.new.2 with
    | .let_ x (.const g _) (.ret y) => x == y && g != b.self && b.body.contains g
    | _ => false
  -- (the tables are those of the program after the pass: there its code is the new one)
  let b := if hands_on || b.body.contains b.self then { b with body := b.body.insert b.self b.new } else b
  -- (what isn't a constructor there never made anything: a look for that would always fail, and then the old code says nothing)
  let tb := b.tables
  let is c := tb.ctor.contains c || tb.zero == some c || tb.succ == some c
  let b := { b with looks := b.looks.filter fun _ l => match l with
    | .made _ c _ => is c
    | .kind f _ => match tb.kinds[f]? with | some cs => !cs.isEmpty && cs.all is | Option.none => false
    | _ => true }
  match b.names.findIdx? (· == "inline") with
  | some f => if b.body.contains f then b else { b with body := b.body.insert f ([4000000000, 4000000001], .ret 4000000001) }
  | Option.none => b

/-- The variable that `x` is a copy of, itself perhaps a copy. -/
partial def Block.first (b : Block) (x : Var) : Var := match b.copies[x]? with
  | some y => if y = x then x else b.first y
  | Option.none => x

def Block.origins (b : Block) : Std.HashMap Var Var := b.copies.fold (fun m x _ => m.insert x (b.first x)) {}

/-- A file's text, a character for each byte. -/
def text (b : ByteArray) : String := b.foldl (fun s c => s.push (Char.ofNat c.toNat)) ""

/-- One step, by its lines. -/
def block (ls : List String) (types : Bool := false) : Except String Block := do
  let F := forms ls types
  let b := (← ls.foldlM (line F) { forms := F }).whole
  return if ls.any (·.startsWith "former ") then { b with lines := ls } else b

/-- The step once more, where a variable whose type is a type is nothing: that's taken for granted then. -/
def Block.byTypes (b : Block) : Option Block := if b.lines.isEmpty || !b.forms.former.isEmpty then Option.none else
  match block b.lines true with
  | .ok c => some { c with without := b.without, body := c.body.filter fun f _ => f == c.self || b.body.contains f }
  | .error _ => Option.none

/-- The steps that belong together: one pass over the functions that are compiled together. -/
def together (bs : Array Block) : Array (Array Block) := Id.run do
  let mut all := #[]
  let mut now : Array Block := #[]
  let mut names : Std.HashSet String := {}
  for b in bs do
    if (now[0]?.map (·.pass)).getD b.pass != b.pass || names.contains b.name then
      all := all.push now
      now := #[]
      names := {}
    now := now.push b
    names := names.insert b.name
  return all.push now

/-- Without the bodies of other functions that the pass changes in the same run: they are those before the pass, and the tables are of the program
after it. (What the pass made is as it made it.) -/
def alone (run : Array Block) : Array Block :=
  let changed : Std.HashSet String := run.foldl (fun m b => if b.old.1 == b.new.1 && b.old.2 == b.new.2 then m else m.insert b.name) {}
  run.map fun b => { b with body := b.body.filter fun f _ => f == b.self || b.made.contains f || !changed.contains (b.names[f]?.getD "") }

/-- The steps of a file, those together that are one pass over the functions that are compiled together. -/
def runs (s : String) : Except String (Array (Array Block)) := do
  let mut all := #[]
  let mut now : Option (Array String) := Option.none
  for l in s.splitOn "\n" do
    if l == "step" then
      if let some ls := now then all := all.push ls.toList
      now := some #[]
    else if l != "" then
      let some ls := now | throw "a line before the first step"
      now := some (ls.push l)
  if let some ls := now then all := all.push ls.toList
  return (together (← all.mapM (block ·))).map alone

def blocks (s : String) : Except String (Array Block) := return (← runs s).flatten

/-! ### For somebody to read -/

def _root_.Lcnf.Code.size : Code → Nat
  | .let_ _ _ k => k.size + 1
  | .func _ _ _ b k => b.size + k.size + 1
  | .cases _ _ alts => alts.size + 1
  | .alt _ _ b r => b.size + r.size + 1
  | .rest b => b.size + 1
  | _ => 1

def shown (n : Array String) (f : Glob) : String := n[f]?.getD s!"?{f}"
def shownArgs (as : List Arg) : String := " ".intercalate (as.map fun | .var x => s!"x{x}" | .erased => "◾")
def shownVal (n : Array String) : Val → String
  | .lit (.nat k) => s!"{k}"
  | .lit (.str s) => s!"{repr s}"
  | .lit (.num _ k) => s!"{k}#"
  | .erased => "◾"
  | .proj i x => s!"x{x}.{i}"
  | .const f as => s!"{shown n f} {shownArgs as}"
  | .app x as => s!"x{x} {shownArgs as}"

partial def shownCode (n : Array String) (at_ : String) : Code → String
  | .let_ x v k => s!"{at_}let x{x} := {shownVal n v}\n{shownCode n at_ k}"
  | .func jp x ps b k => s!"{at_}{if jp then "jp" else "fun"} x{x} {ps.map fun p => s!"x{p}"} :=\n{shownCode n (at_ ++ "  ") b}{shownCode n at_ k}"
  | .jmp j as => s!"{at_}goto x{j} {shownArgs as}\n"
  | .cases _ x alts => s!"{at_}match x{x} with\n{shownCode n at_ alts}"
  | .ret x => s!"{at_}x{x}\n"
  | .unreach => s!"{at_}⊥\n"
  | .alt c ys b r => s!"{at_}| {shown n c} {ys.map fun p => s!"x{p}"} =>\n{shownCode n (at_ ++ "  ") b}{shownCode n at_ r}"
  | .rest b => s!"{at_}| _ =>\n{shownCode n (at_ ++ "  ") b}"
  | .none => ""

def Block.show (b : Block) : String := Id.run do
  let one (f : List Var × Code) := s!"{f.1.map fun p => s!"x{p}"} :=\n{shownCode b.names "  " f.2}"
  let mut s := s!"{b.name} {b.did.toList}\nOLD {one b.old}NEW {one b.new}"
  for (f, c) in b.body do s := s ++ s!"BODY {shown b.names f} {one c}"
  return s

end Lcnf.Read
