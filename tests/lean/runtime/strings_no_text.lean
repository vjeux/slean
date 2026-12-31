/-! spec 010 FR84: strings whose bytes are no UTF-8, and characters that are none, which a false proof makes: each
operation gives what it does in stock Lean, and the file goes on after them. -/
axiom no (p : Prop) : p
@[noinline] def raw (l : List UInt8) : String := String.fromUTF8 (ByteArray.mk l.toArray) (no _)
@[noinline] def raw2 (b : ByteArray) : String := ⟨b, no _⟩
@[noinline] def ch (n : UInt32) : Char := ⟨n, no _⟩
def show' (s : String) : String := s!"{s.toUTF8} len {s.length} size {s.utf8ByteSize}"
#eval IO.println (show' (raw [97, 0xff, 98]))
#eval IO.println (show' (raw [0xc3]))
#eval IO.println (show' (raw2 (ByteArray.mk #[97, 0x80])))
#eval IO.println (show' (String.singleton (ch 0xd800)))
#eval IO.println (show' (("abc".push (ch 0xd800)).push 'd'))
#eval IO.println (show' (("abc".push (ch 0x110000)).push 'd'))
#eval IO.println (show' (("abc".push (ch 0xffffffff)).push 'd'))
#eval IO.println (show' (String.ofList [ch 0xd800, 'a']))
#eval IO.println (show' ("abc".set 0 (ch 0xd800)))
#eval IO.println (show' (raw [0xe2, 0x82] ++ "a"))
#eval IO.println (repr (raw [97, 0xff, 98] == raw [97, 0xff, 98]))
#eval IO.println (repr (decide (raw [97, 0xff, 98] < raw [97, 0xfe, 98])))
#eval IO.println (repr (hash (raw [97, 0xff, 98])))
#eval IO.println (repr ((raw [97, 0xff, 98]).toList.map Char.toNat))
#eval IO.println (repr (String.Pos.Raw.get (raw [97, 0xff, 98]) ⟨1⟩))
#eval IO.println (repr (String.Pos.Raw.next (raw [97, 0xe2]) ⟨1⟩))
#eval IO.println (repr (String.Pos.Raw.prev (raw [0x80, 0x81, 98]) ⟨2⟩))
#eval IO.println (show' (String.Pos.Raw.extract (raw [97, 0xe2, 98, 99]) ⟨1⟩ ⟨3⟩))
#eval IO.println (show' (String.Pos.Raw.extract (raw [97, 0xe2, 98, 99]) ⟨2⟩ ⟨9⟩))
#eval IO.println (raw [97, 0xff, 98])
#eval IO.println (show' (raw [97, 0xff, 98]).toUpper)
#eval IO.println (show' ((raw [97, 0xff, 98]).replace "b" "c"))
#eval IO.println (repr (raw [97, 0xff, 98]))
#eval (raw [97, 0xff, 98])
#eval IO.println (repr ((raw [97, 0xff, 32, 98]).splitOn " ").length)
#eval IO.println (repr (raw [97, 0xff, 98]).trimAscii.toString.length)

/-! What Init's own functions make of such strings, those with slices too. -/
def bytes (s : String) : List UInt8 := s.toUTF8.data.toList
def begun : List (List UInt8) :=
  [[97, 0xff], [0xc3, 47], [0xf0, 0x90, 47, 97], [0xed, 0xa0, 0x80, 122], [0xe2, 0x82, 97], [0xc0, 0x80]]
/-- Those that begin with a byte that begins no character too: with these some of stock Lean's loops never end. -/
def odd : List (List UInt8) := [[0xff], [0xff, 0xfe], [0xff, 97], [0x80], [0xff, 47, 0xff]] ++ begun
#eval odd.map fun l => ((raw l).splitOn "/").map bytes
#eval odd.map fun l => ((raw l).splitOn "ab").map bytes
#eval odd.map fun l => ((raw l).split '/').toList.map (bytes ·.toString)
#eval odd.map fun l => ((raw l).split (· == '/')).toList.map (bytes ·.toString)
#eval begun.map fun l => (raw l).lines.toList.map (bytes ·.toString)
#eval odd.map fun l => (bytes ((raw l).takeWhile (· != '/')).toString, bytes ((raw l).dropWhile (· != '/')).toString)
#eval odd.map fun l => (bytes ((raw l).take 1).toString, bytes ((raw l).drop 1).toString)
#eval odd.map fun l => ((raw l).contains '/', (raw l).any (· == '/'), (raw l).startsWith "/", (raw l).endsWith "/")
#eval odd.map fun l => bytes ((raw l).replace "/" "//")
#eval odd.map fun l => (bytes (raw l).toUpper, bytes (raw l).toLower, bytes ((raw l).map id))
#eval begun.map fun l => (bytes (String.join [raw l, raw l]), bytes ((raw l).pushn 'a' 2), bytes (String.ofList (raw l).toList))
#eval begun.map fun l => ((raw l).foldl (fun n c => n + c.toNat) 0, (raw l).toList.map Char.toNat)
#eval begun.map fun l => (bytes (s!"{raw l}|{(raw l).trimAscii}"), bytes (toString [raw l, raw l]), bytes (toString (raw l, some (raw l))))

/-- With a line's end where a character's first byte says that it goes on: that byte is no line's end then. -/
def lines : List (List UInt8) := begun ++ [[0xe2, 10, 97, 98], [97, 0xe2, 0x82, 10, 99], [97, 0xff, 98, 10, 97, 0xe2, 0x82, 10, 99]]
#eval lines.map fun l => (String.Internal.any (raw l) (· == 'A'), String.Internal.contains (raw l) 'A', String.Internal.front (raw l))
#eval lines.map fun l => ((String.Internal.posOf (raw l) '\n').byteIdx, String.Internal.offsetOfPos (raw l) ⟨2⟩, String.Internal.offsetOfPos (raw l) (raw l).rawEndPos)
#eval lines.map fun l => (bytes (String.Internal.foldl (fun s c => s.push c) "" (raw l)), bytes (String.Internal.drop (raw l) 1), bytes (String.Internal.dropRight (raw l) 1))
#eval ["aé∀", "é", "", "a\nb"].map fun s => (String.Internal.dropRight s 1, String.Internal.dropRight s 2, String.Internal.dropRight s (2 ^ 70), String.Internal.drop s 1, String.Internal.drop s (2 ^ 70))

/-! What a layout makes of them: the bytes, and lines that are broken where Lean's are. -/
open Std in
def layouts (s : String) : List Format :=
  [.text s, .nest 2 (.text s ++ .line ++ .text s), .nest 1 (.text ("x\n" ++ s ++ "\n" ++ s) ++ .line ++ .text s), .group (.text s) ++ .align true ++ .text s, .group (.text s ++ .line ++ .text s),
   .group (.text s ++ .line ++ .text s ++ .line ++ .text s) .fill, .group (.text (s ++ "\n") ++ .line ++ .text s), .group (.text s ++ .align false ++ .text s)]
#eval lines.map fun l => (layouts (raw l)).map fun f => [bytes f.pretty, bytes (f.pretty 80 4 2), bytes (f.pretty 3), bytes (f.pretty 5 4 2)]
#eval odd.map fun l => (bytes (toString (IO.userError (raw l))), bytes (Std.Format.text (raw l)).pretty)
#eval (throw (IO.userError (raw [97, 0xff, 98])) : IO Unit)
#eval (throw (IO.userError (raw [97, 0xff, 98, 10, 97, 0xe2, 0x82, 10, 99])) : IO Unit)
