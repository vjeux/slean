import Lean
/-! spec 010 FR84: what a message makes of strings whose bytes are no UTF-8, which a false proof makes: their bytes, and lines where stock Lean's end. -/
open Lean
axiom no (p : Prop) : p
@[noinline] def raw (l : List UInt8) : String := String.fromUTF8 (ByteArray.mk l.toArray) (no _)
def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
/-- Some that begin with a character: before a byte that begins none, some of stock Lean's loops never end. In the last two a line's end belongs to the character before it, going by that one's first byte. -/
def begun : List String :=
  [[97, 0xff], [0xc3, 47], [0xf0, 0x90, 47, 97], [0xed, 0xa0, 0x80, 122], [0xe2, 0x82, 97], [0xc0, 0x80], [0xe2, 10, 97, 98], [97, 0xe2, 0x82, 10, 99]].map raw
def said (m : MessageData) : MetaM Unit := do IO.println (bytes (← m.toString))
#eval begun.forM fun s => said m!"a {s} b"
#eval begun.forM fun s => said (stringToMessageData (s ++ "\n" ++ s ++ "\n"))
#eval begun.forM fun s => said (indentD (s ++ "\n" ++ s))
#eval begun.forM fun s => said (.nest 2 (.ofFormat (.text s ++ .line ++ .text s)))
#eval begun.forM fun s => said (.tagged `a (.group m!"{s} {Format.line}{s}"))
#eval begun.forM fun s => said (MessageData.joinSep [s, s] ", ")
#eval begun.map fun s => (bytes (reprStr s), bytes s.quote)
#eval begun.map fun s => bytes (mkErrorStringWithPos s ⟨1, 2⟩ s (some ⟨3, 4⟩) (some s) (some `x))
#eval begun.map fun s => bytes (mkErrorStringWithPos s ⟨1, 2⟩ s)
#eval begun.map fun s => (bytes (toString (Json.str s)), bytes (Json.str s).pretty, bytes (Json.escape s), bytes (toString (Json.mkObj [(s, .str s)])))
#eval show MetaM Unit from throwError "a {raw [97, 0xff, 98]}"
run_cmd logInfo (raw [97, 0xff, 98, 10, 97, 0xe2, 0x82, 10, 99])
run_cmd logWarning (raw [97, 0xff, 98])
open Widget in
#eval begun.map fun s =>
  let t := TaggedText.prettyTagged (.nest 2 (.tag 3 (.text (raw [97, 0xff])) ++ .line ++ .text s ++ .tag 4 (.group (.text s ++ .line ++ .text s)))) (w := 6)
  bytes t.stripTags
/-! JSON of such strings, on Lean 4.37: one without a byte that wants a `\\` in front goes in as it is, of any other its characters do. -/
def mixed : List String := begun ++ [[97, 0xff, 34], [92, 0xff], [34, 0xe2, 0x82, 10, 99]].map raw
#eval mixed.map fun s => (bytes (Json.renderString s "a"), (Json.renderString s).length)
#eval mixed.map fun s => bytes (Json.mkObj [(s, .arr #[.str s, 1, .null, .str "a\nb"]), ("x", .str s)]).compress
#eval mixed.map fun s => bytes ((Json.mkObj [(s, .arr #[.str s, 1, .null, .str "some longer text for a line"]), ("x", .str s)]).pretty 30)
#eval mixed.map fun s => bytes (toString (toJson #[s, s]))
