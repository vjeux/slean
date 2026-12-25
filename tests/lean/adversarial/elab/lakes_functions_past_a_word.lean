import Lake
/-!
Lake's pure functions with numbers at the ends of a text or an array, past them and around a word's end: the parsers of its
configuration files from every such position (inside a character too), logs, what it knows of downloads, options and paths.
-/
open Lake Lean Elab Term
elab "priv% " m:ident n:ident : term => return mkConst (mkPrivateNameCore m.getId n.getId)
def es := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 100, 2^32, 2^63 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 1, 2^70]
def state (s : String) (p : Nat) : Parser.ParserState := { pos := ⟨p⟩, cache := Parser.initCacheForInput s }
/-- Each parser from each position; equal answers next to each other are said once. -/
def asks (name : String) (f : Parser.ParserFn) (texts : List String) : IO Unit := do
  let env ← mkEmptyEnvironment
  for s in texts do
    let ictx := Parser.mkInputContext s "f"
    let mut last := ""
    for p in es do
      let r := f.run ictx { env, options := {} } {} (state s p)
      let t := s!"{if r.pos.byteIdx == p then "stays" else toString r.pos.byteIdx} {r.errorMsg.map toString} {r.stxStack.size}{if r.stxStack.isEmpty then "" else s!" {r.stxStack.back}"}"
      if t != last then IO.println s!"{name} {s.quote} {p}: {t}"
      last := t
open Lake.Toml in
#eval do
  let texts := ["a\r\nb", "é\r", "\n\r\n", "# é\n ", "é"]
  asks "ws" wsFn [" \t é", "", " "]
  asks "crlf" (priv% Lake.Toml.Grammar Lake.Toml.crlfAuxFn) texts
  asks "newline" newlineFn texts
  asks "comment body" (priv% Lake.Toml.Grammar Lake.Toml.commentBodyFn) texts
  asks "comment" commentFn texts
  asks "ws newline" wsNewlineFn texts
  asks "trailing" trailingFn texts
open Lake.Toml in
#eval do
  asks "escape" ((priv% Lake.Toml.Grammar Lake.Toml.escapeSeqFn) false) ["\\u00e9x", "\\U0001F600", "\\q", "\\", "\\x", "\\n\\\"", "\\uD800", "\\é"]
  asks "escape over lines" ((priv% Lake.Toml.Grammar Lake.Toml.escapeSeqFn) true) ["\\  \n é", "\\\r\nb", "\\ x", "\\\r"]
  asks "basic" basicStringFn ["\"é\\n\"x", "\"a", "\"\\", "\"\t\"", "a\"\""]
  asks "literal" literalStringFn ["'é\\'x", "'a", "'\n'", "a''"]
  asks "ml literal" mlLiteralStringFn ["'''é'''''x", "'''\r\n''", "''''''"]
  asks "ml basic" mlBasicStringFn ["\"\"\"é\\  \n\"\"\"\"\"x", "\"\"\"\r\n\"\"", "\"\"\"\"\"\""]
open Lake.Toml in
#eval do
  asks "hour" ((priv% Lake.Toml.Grammar Lake.Toml.timeTailFn) true) ["07:32:00.99Z", "07:32:00-07:00", "é:32", "0", "07:3é"]
  asks "hour alone" ((priv% Lake.Toml.Grammar Lake.Toml.timeTailFn) false) ["07:32:00.99Z", "07:32:00+07:00"]
  asks "time" (priv% Lake.Toml.Grammar Lake.Toml.optTimeFn) ["T07:32:00Z", " 07:32", " é", "t07:32:00.1+01:00", "x"]
open Lake.Toml in
#eval do
  asks "exponent" (priv% Lake.Toml.Grammar Lake.Toml.decExpFn) ["+1_0é", "-", "1__0", "é", "07"]
  asks "maybe an exponent" (priv% Lake.Toml.Grammar Lake.Toml.optDecExpFn) ["e1", "E-é", "x", ""]
  asks "decimal" ((priv% Lake.Toml.Grammar Lake.Toml.decimalFn) 0) ["1_000.5e3", "1._5", "0é", "12-3", "9.", "é"]
  asks "number" numeralFn ["0x_ff", "0b1012", "0o78", "+inf", "-nan", "1979-05-27T07:32:00Z", "1979-05-2é", "07:32:00", "+1.e", "00", "é1", "1_"]
  asks "key" unquotedKeyFn ["a-b_1.é", "é", ""]
open Lake.Toml in
#eval do
  asks "one character" (chFn 'é' ["e"]) ["aéb", "é"]
  asks "digit" digitFn ["1é2", ""]
  asks "satisfy" (satisfyFn (· == 'é') ["e"]) ["aéb"]
  asks "takes" (takeWhile1Fn (·.isDigit) ["d"]) ["12é3", "é"]
  for n in es do
    if n ≤ 100 || n ≥ 2^32 then asks s!"{n} times" (repeatFn n (chFn 'a')) ["aaaaa", "é"]
  asks "sep" (sepByChar1Fn (·.isDigit) '_' ["d"]) ["1_2é", "_", "1_"]

/-! Logs, downloads, options, paths, versions. -/
def log : Log := .mk #[.info "a", .warning "b", .error "é"]
#eval es.map fun n => ((log.dropFrom ⟨n⟩).toString, (log.takeFrom ⟨n⟩).toString, (log.extract ⟨1⟩ ⟨n⟩).toString, (log.extract ⟨n⟩ ⟨2⟩).toString, (log.split ⟨n⟩).2.toString)
#eval es.map fun n => (repr (JobAction.ofNat n), (OutputStatus.ofNat n).ctorIdx)
#eval es.map fun n => (["a.b.c", "é.b", ".x", "a/b.c", "a..", ""].map fun s => (priv% Lake.Util.FilePath Lake.modOfFilePath.removeExts) s ⟨min n 40⟩ ⟨n⟩)
#eval es.map fun n => (["a.b.c", "é.b", "a/b.c"].map fun s => (priv% Lake.Util.FilePath Lake.modOfFilePath.removeExts) s ⟨n % 8⟩ ⟨n⟩)
#eval ["x", "X", "*", "", "é", "xx", "1"].map fun s => (priv% Lake.Util.Version Lake.isWildVer) s.toSlice
#eval ["ax*", "éx"].flatMap fun s => ((s.toSlice.positions).toList.map fun p => ((priv% Lake.Util.Version Lake.isWildVer) (s.toSlice.sliceFrom p.1), (priv% Lake.Util.Version Lake.isWildVer) (s.toSlice.sliceTo p.1)))
#eval (["a", "a/b", "@a/b", "a/b:c", "é/ü:x", "/b", "a/", ":", "a:b:c", "", "+a.b/é"].map fun s => ((PartialBuildKey.parse s).toOption.map toString, match PartialBuildKey.parse s with | .error e => e | _ => ""))

/-! Jobs of pure values with every priority, and a job of a whole vector's. -/
def J (n : Nat) : Job Nat := .pure n
#eval show BaseIO Unit from do
  for n in es do
    let a := (J 1).mapResult (fun r => r.map (· + 1)) (prio := n)
    let b := (J 2).zipWith (fun x y => x * 10 + y) (J 3) (prio := n)
    let c := (J 4).zipResultWith (fun x y => match x, y with | .ok a s, .ok b _ => .ok (a * 10 + b) s | _, _ => .ok 0 {}) (J 5) (prio := n) (sync := true)
    let r (j : Job Nat) := match j.task.get with | .ok v _ => v | .error .. => 0
    IO.println s!"{r a} {r b} {r c}" |>.toBaseIO |> discard
#eval match (Job.collectVector #v[J 7, J 8, J 9] "all").task.get with | .ok v _ => v.toArray | .error .. => #[]
#eval match (Job.collectVector (α := Nat) #v[] "none").task.get with | .ok v _ => v.toArray | .error .. => #[]
