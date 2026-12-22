/-
A Lake script printing, for each TOML file named on its command line, the file's bytes and what
`Lake.Toml.loadToml` makes of them, one line per file, tab-separated: the file's name, its bytes
(escaped: `\\`, `\t`, `\n`, `\r`, and `\xHH` for every other byte outside printable ASCII) and the
outcome (escaped the same way, as text):
- `invalid-utf8` when the bytes are not UTF-8;
- `ok ` and the table: every value with its kind, its reference's byte range (`@pos-tailPos`, `_`
  for none) and its contents (strings as `ppString`, integers, floats as their bits, booleans,
  date-times with every field, arrays and tables in order);
- `err ` and every message of the log: `line:column-endLine:endColumn` (`_` without an end), the
  severity (`E`, `W`, `I`), `K` when the full range is kept, the caption and the message's text,
  separated by ` | `.
Run as `lake script run golden FILE...` from this directory: stock Lake v4.36.0 printed
`toml-golden.tsv`, and `cargo xtask lake-catalog-check` runs it with slean's `lake`, whose own
`Lake.Toml.loadToml` (spec 031 FR113) the script then calls (a `lean --run` would interpret Lake's
IR: `lean` links no Lake).
-/
import Lake
open Lake DSL Lean Parser Toml

package «toml-golden»

def escByte (b : UInt8) : String :=
  if b == 92 then "\\\\"
  else if b == 9 then "\\t"
  else if b == 10 then "\\n"
  else if b == 13 then "\\r"
  else if 32 ≤ b && b < 127 then String.singleton (Char.ofNat b.toNat)
  else
    let h := Nat.toDigits 16 b.toNat
    let h := if h.length < 2 then '0' :: h else h
    "\\x" ++ String.ofList h

def escBytes (bs : ByteArray) : String :=
  bs.foldl (init := "") fun s b => s ++ escByte b

def esc (s : String) : String :=
  escBytes s.toUTF8

def refStr (r : Syntax) : String :=
  let p := match r.getPos? with | some p => toString p.byteIdx | none => "_"
  let q := match r.getTailPos? with | some p => toString p.byteIdx | none => "_"
  s!"@{p}-{q}"

def timeStr (t : Time) : String :=
  s!"{t.hour}:{t.minute}:{t.second}.{t.fracExponent}/{t.fracMantissa}"

def dateStr (d : Date) : String :=
  s!"{d.year}-{d.month}-{d.day}"

def dtStr : DateTime → String
  | .offsetDateTime d t none => s!"O{dateStr d}T{timeStr t}Z"
  | .offsetDateTime d t (some (neg, o)) => s!"O{dateStr d}T{timeStr t}{if neg then "-" else "+"}{timeStr o}"
  | .localDateTime d t => s!"L{dateStr d}T{timeStr t}"
  | .localDate d => s!"D{dateStr d}"
  | .localTime t => s!"T{timeStr t}"

def keyStr (k : Name) : String :=
  match k with
  | .str .anonymous s => ppString s
  | k => s!"?{k}"

mutual

partial def valStr (v : Value) : String :=
  match v with
  | .string r s => s!"s{refStr r}{ppString s}"
  | .integer r n => s!"i{refStr r}{n}"
  | .float r f => s!"f{refStr r}{f.toBits}"
  | .boolean r b => s!"b{refStr r}{b}"
  | .dateTime r dt => s!"d{refStr r}{dtStr dt}"
  | .array r vs => s!"a{refStr r}[{",".intercalate (vs.toList.map valStr)}]"
  | .table r t => s!"t{refStr r}{tableStr t}"

partial def tableStr (t : Table) : String :=
  "{" ++ ",".intercalate (t.items.toList.map fun (k, v) => s!"{keyStr k}={valStr v}") ++ "}"

end

def sevStr : MessageSeverity → String
  | .error => "E"
  | .warning => "W"
  | .information => "I"

def msgStr (m : Message) : IO String := do
  let endPos := match m.endPos with
    | some p => s!"{p.line}:{p.column}"
    | none => "_"
  let k := if m.keepFullRange then "K" else ""
  return s!"{m.pos.line}:{m.pos.column}-{endPos}:{sevStr m.severity}{k}:{m.caption}:{← m.data.toString}"

def describe (path : String) : IO (String × String) := do
  let bytes ← IO.FS.readBinFile path
  let some input := String.fromUTF8? bytes | return (escBytes bytes, "invalid-utf8")
  let ictx := mkInputContext input "lakefile.toml"
  match (← (loadToml ictx).toBaseIO) with
  | .ok t => return (escBytes bytes, "ok " ++ esc (tableStr t))
  | .error log =>
    let ms ← log.toList.mapM msgStr
    return (escBytes bytes, "err " ++ esc (" | ".intercalate ms))

script golden (args) do
  for a in args do
    let (input, d) ← describe a
    IO.println s!"{a}\t{input}\t{d}"
  return 0
