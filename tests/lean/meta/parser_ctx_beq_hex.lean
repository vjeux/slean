import Lean
open Lean Parser

/-! BEq CacheableParserContext's lambda (Parser/Types.lean:191) and `isHexDigit`
(Parser/Basic.lean:893), against Lean: hexadecimal literals of both cases and digits (the
number parser through takeDigitsFn isHexDigit), a malformed one, and context comparisons
through the parser cache (the same term parsed at several precedences and under a
`withForbidden` region). -/

#eval (0xff, 0xABCDEF, 0x0, 0x1aF2, 0X10)
#eval 0x7fffffffffffffff + 1

example : 0xfF = 255 := rfl

-- the parser cache compares contexts while re-parsing at several precedences
#eval (fun x => x + 1) 2 * 3 + (if true then 4 else 5) - (match 1 with | 0 => 0 | _ => 1)
#eval do
  let mut s := 0
  for i in [1, 2, 3] do
    s := s + i
  return s
