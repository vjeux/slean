-- min-lean: 4.34.0 (stock Lean v4.33.1 ends with "INTERNAL PANIC: out of memory")
import Lean

/-!
spec 002 FR35: slean's ports of Lean's data functions compute with the numbers they are given, of
any size. Each function is called with positions, indices, offsets and counts around 2^63 and 2^64
that no string, array or node has, where a machine word in place of the number would cut it, wrap,
or make two numbers one. (The counts Lean itself would count down one by one, 2^64 steps, are in
slean-lean's unit tests.)
-/

open Lean

def big : Nat := 2^64

def raw (n : Nat) : String.Pos.Raw := ⟨n⟩

instance : Repr String.Pos.Raw := ⟨fun p _ => repr p.byteIdx⟩

unsafe def privUnsafe (α : Type) [Inhabited α] (m n : Name) : CoreM α :=
  evalConst α (mkPrivateNameCore m n)
/-- A private function of Lean's. -/
@[implemented_by privUnsafe] opaque priv (α : Type) [Inhabited α] (m n : Name) : CoreM α

/-! ### Positions in a file -/

def nan : FileMap := { source := "nan", positions := #[raw 0, raw 3] }
/-- Line starts past every string. -/
def far : FileMap :=
  { source := "a𝔸é\nb", positions := #[raw 0, raw 8, raw big, raw (big + 7), raw (big + 7)] }
def none' : FileMap := { source := "x", positions := #[] }

/-- Positions near `far`'s line starts. -/
def near : List Nat :=
  [0, 1, 2, 3, 5, 8, 9, 2^63 - 1, 2^63, big - 1, big, big + 1, big + 6, big + 7, big + 8]
def points : List Nat := near ++ [2 * big, big * big]

#eval points.map fun p => nan.toPosition (raw p)
#eval points.map fun p => far.toPosition (raw p)
#eval points.map fun p => none'.toPosition (raw p)
#eval points.map fun p => (far.getLine p, far.ofPosition ⟨p, 1⟩, far.ofPosition ⟨1, p⟩, far.lineStart p)
#eval near.map fun p => far.utf8PosToLspPos (raw p)
#eval points.map fun p => far.leanPosToLspPos ⟨p, 3⟩
#eval points.map fun p => far.lspPosToUtf8Pos ⟨p, 3⟩
#eval points.map fun p => (far.lspRangeToUtf8Range ⟨⟨p, 0⟩, ⟨p, 2⟩⟩).start
#eval near.map fun p =>
  let r := DeclarationRange.ofStringPositions far (raw p) (raw (p + 1))
  (r.pos, r.charUtf16, r.endPos, r.endCharUtf16)
#eval points.map fun p => "a𝔸é".codepointPosToUtf16PosFrom 3 (raw p)
#eval points.map fun p => "a𝔸é".utf16PosToCodepointPosFrom 3 (raw p)
#eval points.map fun p => "a𝔸é".codepointPosToUtf8PosFrom (raw p) 3

#eval show CoreM Unit from do
  let toColumn ← priv (String.Pos.Raw → String → String.Pos.Raw → Nat → Nat)
    `Lean.Data.Position `Lean.FileMap.toPosition.toColumn
  let loop ← priv (String → String.Pos.Raw → Array String.Pos.Raw → FileMap)
    `Lean.Data.Position `Lean.FileMap.ofString.loop
  let search ← priv (FileMap → String.Pos.Raw → String → Array String.Pos.Raw → Nat → Nat → Position)
    `Lean.Data.Position `Lean.FileMap.toPosition.loop
  let aux16 ← priv (String → Nat → String.Pos.Raw → Nat → Nat)
    `Lean.Data.Lsp.Utf16 `Lean.String.codepointPosToUtf16PosFromAux
  let auxCp ← priv (String → Nat → String.Pos.Raw → Nat → Nat)
    `Lean.Data.Lsp.Utf16 `Lean.String.utf16PosToCodepointPosFromAux
  for p in [0, 1, 2, 5, big, big + 1] do
    IO.println s!"{p}: {toColumn (raw 5) "a𝔸é" (raw p) big} \
      {(loop "a\nb" (raw p) #[raw 7]).positions.map (·.byteIdx)} \
      {aux16 "a𝔸é" 2 (raw p) big} {auxCp "a𝔸é" 2 (raw p) big}"
  for (b, e) in [(0, 1), (0, 4), (1, 4), (2, 4)] do
    IO.println s!"{b} {e}: {search far (raw (big + 3)) far.source far.positions b e}"

/-! ### Levels -/

def u : Level := .param `u
def v : Level := .param `v
def offsets : List (Nat × Nat) :=
  [(0, 1), (1, 0), (big - 1, big), (big, big - 1), (big, big), (big, big + 1), (big + 1, big),
   (big - 2, big), (big, big - 2), (3 * big, 2 * big)]

#eval offsets.map fun (a, b) => Level.normLtAux u a u b
#eval offsets.map fun (a, b) => Level.normLtAux u.succ a u b
#eval offsets.map fun (a, b) => Level.normLtAux u a u.succ.succ b
#eval offsets.map fun (a, b) => Level.normLtAux (.max u v) a (.max u v) b
#eval offsets.map fun (a, b) => Level.normLtAux (.max u v) a (.max u v.succ) b
#eval offsets.map fun (a, b) => Level.normLtAux (.imax v u) a (.imax u v) b
#eval offsets.map fun (a, b) => Level.normLtAux v a u b
#eval offsets.map fun (a, b) => Level.normLtAux .zero a .zero b
#eval offsets.map fun (a, b) => Level.normLtAux (.succ .zero) a (.mvar ⟨`m⟩) b

/-! ### Applications: arguments past the end are `default`, with Lean's message -/

def f3 : Expr := mkAppN (mkConst `f) #[mkConst `a, mkConst `b, mkConst `c]
def args : Array Expr := #[mkConst `a, mkConst `b, mkConst `c]

#eval [(0, 3), (2, 3), (3, 3), (big, big + 3), (big + 2, big + 3), (big + 1, big + 3), (big + 5, 2), (5, big)].map
  fun (i, n) => toString (f3.getArg! i n)
#eval [(0, 3), (2, 3), (3, 3), (big, big + 3), (big + 2, big + 3), (big + 1, big + 3), (big + 5, 2), (5, big)].map
  fun (i, n) => toString (f3.getArg!' i n)
#eval [(0, 3), (1, 2), (3, 1), (2, 4), (big, big), (big, big + 2), (big + 1, big)].map
  fun (i, j) => toString (mkAppRange (mkConst `g) i j args)
#eval [(0, 3), (1, 2), (3, 1), (2, 4), (big, big), (big, big + 2), (big + 1, big)].map
  fun (i, j) => toString ((mkConst `g).mkAppRevRange i j args)
#eval [0, 1, 2, 3, 4, big - 1, big, big + 1].map fun n =>
  (toString (f3.getAppPrefix n), toString (f3.stripArgsN n), toString (f3.getBoundedAppFn n),
    toString (f3.getBoundedAppArgs n), toString (f3.getRevArgD n (mkConst `none)),
    f3.isAppOfArity `f n, f3.isAppOfArity' `f n)

#eval show CoreM Unit from do
  let eta ← priv (Expr → Nat → Option Expr) `Lean.Expr `Lean.Expr.etaExpandedAux
  let g := mkConst `g
  let e := .lam `x g (.app g (.bvar 0)) .default
  for n in [0, 1, big - 1, big] do
    IO.println s!"{n}: {eta e n} {eta (.lam `x g e .default) n} {eta g n}"
  let range ← priv (Nat → Array Expr → Nat → Expr → Expr) `Lean.Expr `Lean.mkAppRangeAux
  let rev ← priv (Array Expr → Nat → Expr → Nat → Expr) `Lean.Expr `Lean.Expr.mkAppRevRangeAux
  IO.println s!"{range (big + 1) args big g} {rev args big g (big + 1)}"

/-! ### Syntax -/

def stx : Syntax := mkNullNode #[mkIdent `a, mkIdent `b, mkIdent `c]

def show' (t : Syntax.Traverser) : String := s!"{t.cur} {t.parents} {t.idxs}"

#eval [0, 2, 3, 2^63, big - 1, big, big + 1].map fun i =>
  let t := (Syntax.Traverser.fromSyntax stx).down i
  [show' t, show' t.left, show' t.right, show' t.up]
-- A traverser whose index list is not its parents'.
#eval
  let t : Syntax.Traverser := { cur := mkIdent `z, parents := #[stx], idxs := #[] }
  [show' t.up, show' t.left, show' t.right]
#eval [0, 2, big].map fun i => (stx.getIdAt i, stx.getArg i)

def subs : List Substring.Raw :=
  [⟨"ab", raw 0, raw 2⟩, ⟨"xab", raw 1, raw 3⟩, ⟨"ab", raw 0, raw 9⟩, ⟨"ab", raw 0, raw big⟩,
   ⟨"ab", raw big, raw big⟩, ⟨"ab", raw big, raw (big + 2)⟩, ⟨"é", raw 1, raw 2⟩, ⟨"ab", raw 2, raw 0⟩]

#eval subs.map fun a => subs.map fun b => a == b
#eval subs.map fun a => subs.map fun b =>
  Syntax.structEq (.ident .none a `x []) (.ident .none b `x [])
#eval subs.map fun a => subs.map fun b =>
  Syntax.eqWithInfo (.atom (.original a (raw big) a (raw (big + 1))) "x")
    (.atom (.original b (raw big) b (raw (big + 1))) "x")
#eval subs.map fun a => (Syntax.atom (.original a (raw big) a (raw (big + 1))) "|").reprint
#eval subs.map fun a => (Syntax.ident .none a `x []).reprint

def token (p : Nat) (trail : Substring.Raw) : Syntax :=
  .ident (.original "".toRawSubstring (raw p) trail (raw (p + 5))) "a.b.c".toRawSubstring `a.b.c []

def trails : List Substring.Raw :=
  [⟨" \n ", raw 0, raw 3⟩, ⟨" \n ", raw 0, raw 7⟩, ⟨" \n ", raw big, raw (big + 3)⟩, ⟨" \n ", raw 1, raw big⟩]

deriving instance Repr for Substring.Raw, SourceInfo, Syntax

#eval trails.map fun t => (token big t).updateLeading
#eval trails.map fun t => trails.map fun t' => ((token 0 t).addTrailing? t').isSome
#eval (token 0 ⟨"", raw 0, raw big⟩).addTrailing? ⟨"", raw big, raw (big + 1)⟩
#eval (token 0 ⟨"", raw 0, raw big⟩).addTrailing? ⟨"", raw (big + 1), raw (big + 1)⟩
#eval [none, some 0, some 1, some 2, some 7, some big].map fun n =>
  [0, 7, big - 1, big, big + 1].map fun p =>
    (token p "".toRawSubstring).identComponents? n |>.map fun (a, b) =>
      (a.map fun (s : Syntax) => (s.getId, s.getPos?, s.getTailPos?),
        b.map fun (s : Syntax) => (s.getPos?, s.getTailPos?))
#eval (token big "".toRawSubstring).identComponents (some 1) |>.map (·.getPos?)

/-! ### Local contexts whose declarations carry any index -/

def decl (i : Nat) (n : Name) : LocalDecl := .cdecl i ⟨n⟩ n (mkConst `T) .default .default
def lctx : LocalContext :=
  { fvarIdToDecl := .empty
    decls := [some (decl big `a), none, some (decl (big + 1) `b), some (decl 3 `c)].toPArray' }

#eval [0, 1, 2, 3, 4, 2^63, big, big + 1].map fun i => (lctx.getAt? i).map (·.userName)
#eval [0, 3, 4, big - 1, big, big + 1, big + 2].map fun start =>
  let names : Std.HashMap Name Unit := .ofList [(`a, ()), (`b, ()), (`c, ())]
  (lctx.findFromUserNames names start).map (·.userName)
#eval [0, 1, 3, 4, big].map fun start =>
  lctx.foldl (init := #[]) (start := start) fun acc d => acc.push d.userName

/-! ### Matchers of any numbers of parameters, discriminants and fields -/

open Meta Match in
#eval [(0, 1), (3, 2), (2^63 - 1, 1), (2^63, 2^63), (big - 1, 0), (big, 1), (big - 1, big + 1)].map
  fun (params, discrs) =>
    let info : MatcherInfo := {
      numParams := params, numDiscrs := discrs, uElimPos? := none, overlaps := {}
      altInfos := #[⟨params, discrs, false⟩, ⟨discrs, big + 256, true⟩]
      discrInfos := #[{ hName? := some `h }, {}, { hName? := some `h' }] }
    let app : MatcherApp := { info with
      matcherName := `m, matcherLevels := #[], params := #[], motive := default, discrs := #[]
      alts := #[], remaining := #[] }
    (info.arity, info.numAlts, info.getFirstDiscrPos, info.getFirstAltPos, info.getMotivePos,
      info.getNumDiscrEqs, info.altNumParams, app.altNumParams,
      [info.getDiscrRange, info.getAltRange].map fun (r : Std.Rco Nat) => (r.lower, r.upper))

/-! ### Diffs, thresholds, profiles, universe constraints -/

#eval
  let h : Diff.Histogram String (big + 9) (big + 9) := (∅ : Std.HashMap _ _)
  let h := h.addLeft ⟨big + 1, by decide⟩ "x"
  let h := h.addRight ⟨big + 2, by decide⟩ "x"
  let h := h.addRight ⟨big + 3, by decide⟩ "y"
  ["x", "y"].map fun k => (Std.HashMap.get? h k).map fun (e : Diff.Histogram.Entry _ _ _) =>
    (e.leftIndex.map (·.val), e.rightIndex.map (·.val))

#eval [0, 1, 2^53 + 1, big - 1, big, big + 1025, big + 2049, 3 * 2^75 + 5, big * big].map fun n =>
  let o := ({} : Options).set `trace.profiler.threshold n |>.set `profiler.threshold n
  let h := o.setBool `trace.profiler.useHeartbeats true
  (trace.profiler.threshold.unitAdjusted o |>.toBits, trace.profiler.threshold.unitAdjusted h |>.toBits,
    profiler.threshold.getSecs o |>.toBits)

open Firefox in
#eval show IO Unit from do
  let thread (stack : Nat) (cat : Nat) : Thread := {
    name := "t"
    samples := { stack := #[0, stack], time := #[0.0, 1.0], weight := #[1.0, 2.0], threadCPUDelta := #[1.0, 1.0], length := 2 }
    stackTable := { frame := #[0, 1], category := #[cat, 3], subcategory := #[1, cat], «prefix» := #[none, some 0], length := 2 }
    frameTable := { (default : FrameTable) with func := #[0, 1], length := 2 }
    stringArray := #["f", "g"]
    funcTable := { name := #[0, 1], resource := #[-1, -1], fileName := #[none, none], lineNumber := #[none, none], columnNumber := #[none, none], length := 2 }
  }
  for (stack, cat) in [(1, 0), (1, big), (big, 5), (big + 1, big + 1)] do
    let p : Profile := { «meta» := { startTime := 0.0 }, threads := #[thread stack cat, thread 1 cat] }
    IO.println ((toJson <| Profile.collide #[p, p]).compress)

/-- `AccLevelState`'s one field. -/
structure Offsets where
  levels : Std.HashMap Level Int := {}
deriving Inhabited

#eval show CoreM Unit from do
  let push ← priv (Offsets → Level → Int → Offsets)
    `Lean.Elab.MutualInductive `Lean.Elab.Command.AccLevelState.push
  let acc := [(2^63 + 1 : Int), 2^63, big, -2^63, -2^63 - 1, -big].foldl (push · u) {}
  let acc := push (push acc v (big + 1)) v big
  IO.println s!"{acc.levels[u]?} {acc.levels[v]?}"
