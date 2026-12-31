import Lean
/-! spec 010 FR84: what Lean's own functions, a layout, a message and JSON make of 600 strings whose bytes are put together at random, most of them no UTF-8: beside stock Lean, their bytes and their
lengths, which stock Lean puts together piece by piece. (Only those whose characters, each as long as its first byte says, end where the bytes do: behind the others stock Lean reads what lies there.) -/
open Lean Std
axiom no (p : Prop) : p
@[noinline] def raw (l : List UInt8) : String := String.fromUTF8 (ByteArray.mk l.toArray) (no _)
def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
def width (c : UInt8) : Nat := if c &&& 0xe0 == 0xc0 then 2 else if c &&& 0xf0 == 0xe0 then 3 else if c &&& 0xf8 == 0xf0 then 4 else 1
def starts (c : UInt8) : Bool := c < 0x80 || width c > 1
partial def ends (l : List UInt8) : Bool := match l with
  | [] => true
  | c :: _ => width c ≤ l.length && ends (l.drop (width c))
/-- Whether every character begins where one can: with the others some of stock Lean's loops never end. -/
partial def whole (l : List UInt8) : Bool := match l with
  | [] => true
  | c :: _ => starts c && whole (l.drop (width c))
/-- What they're made of: letters, ends of lines, bytes that only go on, some that begin two, three and four, and some that begin nothing, two of which `String.length` takes for more. -/
def parts : Array UInt8 := #[97, 98, 32, 10, 10, 10, 0x80, 0xbf, 0xff, 0xc3, 0xe2, 0xf0, 0xf8, 0xfc, 0xa9, 0x82]
def next (n : Nat) : Nat := (n * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def all : List (List UInt8) := Id.run do
  let mut (s, r) := (7, [])
  while r.length < 600 do
    s := next s
    let mut l := []
    for _ in [0 : s / 2 ^ 40 % 9 + 1] do
      s := next s
      l := parts[s / 2 ^ 40 % 16]! :: l
    if ends l then r := l :: r
  return r
def layouts (s t : String) : List Format :=
  [.text s, .nest 2 (.text s ++ .line ++ .text t), .group (.text s ++ .line ++ .text t), .group (.text s ++ .line ++ .text t ++ .line ++ .text s) .fill, .text s ++ .group (.text t ++ .line ++ .text s),
   .group (.text s ++ .align false ++ .text t)]
def is (s : String) : List UInt8 × Nat := (bytes s, s.length)
#eval show IO Unit from (all.zip (all.drop 1)).forM fun (a, b) => do
  IO.println s!"{a} {b}: {(layouts (raw a) (raw b)).map fun f => [f.pretty, f.pretty 3, f.pretty 6, f.pretty 9 2 1].map is}"
#eval show IO Unit from all.forM fun a => do
  let s := raw a
  let at' := (List.range (a.length + 2)).map fun i => (String.Internal.offsetOfPos s ⟨i⟩, bytes (String.Internal.drop s i))
  IO.println s!"{a}: {(String.Internal.posOf s '\n').byteIdx} {at'} {is (String.Internal.foldl (fun s c => s.push c) "" s)} {String.Internal.any s (· == 'A')} {String.Internal.contains s 'b'} {(String.Internal.front s).toNat}"
#eval show IO Unit from all.forM fun a => do
  let s := raw a
  IO.println s!"{a}: {is s.quote} {is (Json.escape s)} {is (Json.str s).compress} {is (Json.str s).pretty}"
def said (m : MessageData) : MetaM (List UInt8 × Nat) := return is (← m.toString)
#eval show MetaM Unit from all.forM fun a => do
  IO.println s!"{a}: {← said (stringToMessageData (raw a))} {← said m!"x{raw a}y"} {← said (.nest 2 (stringToMessageData (raw a)))}"
#eval show IO Unit from (all.filter fun a => a.any starts).forM fun a => do
  let said sev := ({ fileName := "f", pos := ⟨1, 2⟩, endPos := none, severity := sev, caption := "", data := raw a, kind := .anonymous } : SerialMessage).toString
  IO.println s!"{a}: {is (said .error)} {is (said .information)}"
#eval show MetaM Unit from (all.filter whole).forM fun a => do
  let s := raw a
  let right := (List.range 5).map fun i => bytes (String.Internal.dropRight s i)
  IO.println s!"{a}: {right} {is (reprStr s)} {← said (.nest 2 m!"{s}{Format.line}{s}")} {is (Json.mkObj [(s, .str s)]).pretty}"
