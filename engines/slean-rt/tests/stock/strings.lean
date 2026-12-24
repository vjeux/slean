/-! What stock Lean's string functions give, for slean-rt's tests/string_as_stock.rs: at every position, inside
characters, past the end and at one too big for a word, and on every slice between characters. (Not `extract` at one
too big: this version of Lean gives the string itself back then, and frees it while it is in use. What slean gives there, its
definition's value, stands by hand in tests/compat_cabi.rs.) -/

axiom no (p : Prop) : p

def strings : List String := ["", "a", "hello", "héllo", "λx, x", "a😀b", "日本語", "\x7f\u0080\u07ff\u0800\uffff𐀀"]
def chars : List Char := ['z', 'é', '😀']

/-- As Rust's `{:?}` writes it. -/
def dbg (s : String) : String :=
  let one (c : Char) := if [0x7f, 0x80, 0xffff].contains c.toNat then
    "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}" else c.toString
  "\"" ++ String.join (s.toList.map one) ++ "\""
/-- With its length, which the object keeps. -/
def shown (s : String) : String := s!"{dbg s}/{s.length}"
def bit (b : Bool) : String := if b then "1" else "0"
def list (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

def main : IO Unit := do
  for s in strings do
    let at_ : List (String × String.Pos.Raw) :=
      (List.range (s.utf8ByteSize + 3)).map (fun i => (toString i, ⟨i⟩)) ++ [("2^64", ⟨2 ^ 64⟩)]
    for (pi, i) in at_ do
      let c := match i.get? s with | some c => s!"Some({c.toNat})" | none => "None"
      IO.println s!"{dbg s} @{pi}: get {(i.get s).toNat} get? {c} next {(i.next s).byteIdx} prev {(i.prev s).byteIdx} valid {i.isValid s}"
      for (pj, j) in at_ do if i.byteIdx < 2 ^ 63 ∧ j.byteIdx < 2 ^ 63 then
        IO.println s!"{dbg s} extract {pi}..{pj}: {shown (i.extract s j)}"
      for c in chars do
        IO.println s!"{dbg s} set @{pi} '{c}': {shown (i.set s c)}"
    let bytes := s.toUTF8
    IO.println s!"{dbg s}: hash {hash s} utf8 {list (bytes.data.toList.map toString)} valid {bytes.validateUTF8} back {shown (String.fromUTF8! bytes)}"
    for c in chars do
      IO.println s!"{dbg s} push '{c}': {shown (s.push c)}"
    for t in strings do
      let order := match compare s t with | .lt => 0 | .eq => 1 | .gt => 2
      IO.println s!"{dbg s} {dbg t}: eq {s == t} lt {decide (s < t)} compare {order} append {shown (s ++ t)}"
  for s in strings do
    IO.println s!"mk {dbg s}: {shown (String.ofList s.toList)}"
    let mut ends := #[0]
    for c in s.toList do ends := ends.push (ends.back! + c.utf8Size)
    let mut slices := #[]
    for b in ends do
      for e in ends do
        if b ≤ e then slices := slices.push (b, e)
    let slice (b e : Nat) : String.Slice :=
      if hb : (String.Pos.Raw.mk b).IsValid s then if he : (String.Pos.Raw.mk e).IsValid s then
        if h : (⟨_, hb⟩ : s.Pos) ≤ ⟨_, he⟩ then ⟨s, ⟨_, hb⟩, ⟨_, he⟩, h⟩ else "".toSlice else "".toSlice else "".toSlice
    for (b, e) in slices do
      let less := String.join (slices.toList.map fun (b', e') => bit (decide (slice b e < slice b' e')))
      IO.println s!"{dbg s} {b}..{e}: extract_fast {shown (slice b e).copy} slice_hash {hash (slice b e)} slice_lt {less}"
  for n in [0, 7, 10, 12345, 2 ^ 64 - 1] do
    IO.println s!"of_usize {n}: {shown (toString (USize.ofNat n))}"
  for bad in [[0xff], [0xc0, 0x80], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80], [97, 0xe2, 0x82]] do
    IO.println s!"validate {list (bad.map toString)}: {ByteArray.validateUTF8 ⟨bad.toArray.map (·.toUInt8)⟩}"
  -- strings whose bytes are no text, and numbers that are no characters, which a false proof makes: by their bytes
  let raw : List String := [[0xff], [97, 0xff, 98], [0xc3], [0xe2, 0x82], [97, 0xf0, 0x90], [0x80, 0x81, 98], [97, 0xe2, 98, 99],
    [0xf8, 1, 2, 3, 4, 5, 6], [0xfc, 1, 2, 3, 4, 5, 6], [0xed, 0xa0, 0x80, 122]].map fun l => ⟨⟨(l.map UInt8.ofNat).toArray⟩, no _⟩
  let show' (s : String) : String := s!"{list (s.toUTF8.data.toList.map toString)}/{s.length}"
  let some' (c : Option Char) : String := match c with | some c => s!"Some({c.val})" | none => "None"
  let wide : List Char := [⟨122, by decide⟩, ⟨233, by decide⟩, ⟨0xd800, no _⟩, ⟨0x110000, no _⟩, ⟨0xffffffff, no _⟩]
  for s in raw do
    let name := show' s
    let at_ := List.range (s.utf8ByteSize + 2)
    IO.println s!"{name}: hash {hash s} valid {s.toUTF8.validateUTF8}"
    for i in at_ do
      let p : String.Pos.Raw := ⟨i⟩
      IO.println s!"{name} @{i}: get {(p.get s).val} get? {some' (p.get? s)} next {(p.next s).byteIdx} prev {(p.prev s).byteIdx} valid {p.isValid s}"
      for j in at_ do
        IO.println s!"{name} extract {i}..{j}: {show' (p.extract s ⟨j⟩)}"
        if h : i ≤ j ∧ j ≤ s.utf8ByteSize then
          let e := String.extract (s := s) ⟨⟨i⟩, no _⟩ ⟨⟨j⟩, no _⟩
          IO.println s!"{name} extract_fast {i}..{j}: {show' e}"
      for c in wide do
        IO.println s!"{name} set @{i} {c.val}: {show' (p.set s c)}"
    for t in "héllo" :: raw do
      let order := match compare s t with | .lt => 0 | .eq => 1 | .gt => 2
      IO.println s!"{name} {show' t}: eq {s == t} lt {decide (s < t)} compare {order} append {show' (s ++ t)} {show' (t ++ s)}"
  for c in wide do
    IO.println s!"push {c.val}: {show' ("héllo".push c)} {show' (("".push c).push 'x')} mk {show' (String.ofList [c, 'x', c])}"
    for s in raw do IO.println s!"{show' s} push {c.val}: {show' (s.push c)}"
  -- every character's bytes, and the character that they are
  let mut sum : UInt64 := 0
  for n in [0:0x110000] do
    if h : UInt32.isValidChar n.toUInt32 then
      let s := String.singleton ⟨n.toUInt32, h⟩
      for b in s.toUTF8.data do sum := sum * 31 + b.toUInt64
      sum := sum * 31 + ((⟨0⟩ : String.Pos.Raw).get s).val.toUInt64
    if n % 4096 == 4095 then IO.println s!"characters up to {n}: {sum}"
  -- what stands for bytes that are no text, where the runtime reads a line
  let file := (← IO.getEnv "TMPDIR").getD "/tmp" ++ s!"/strings-{← IO.Process.getPID}"
  let of : List Nat := [0x41, 0x80, 0x90, 0x9F, 0xA0, 0xBF, 0xC1, 0xC3, 0xE0, 0xE2, 0xED, 0xF0, 0xF4, 0xF8, 0xFF]
  let longer (l : List (List Nat)) := l.flatMap fun s => of.map (s ++ [·])
  let two := longer (longer [[]])
  let all := two ++ longer two ++ longer (longer two)
  IO.FS.writeBinFile file ⟨(all.flatMap (· ++ [10])).toArray.map (·.toUInt8)⟩
  IO.FS.withFile file .read fun h => do
    for s in all do
      IO.println s!"{list (s.map toString)} reads {list ((← h.getLine).toUTF8.data.toList.map toString)}"
  IO.FS.removeFile file
