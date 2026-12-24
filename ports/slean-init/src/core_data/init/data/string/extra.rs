//! Init/Data/String/Extra.lean (Lean 4, Apache 2.0): line endings and de-indentation
//! (spec 002 FR29).

use lean_obj::{LString, Nat};

/// `String.crlfToLf text`: every `\r\n` made `\n`; `text` itself when it has none.
#[lean_obj::lean_export("String.crlfToLf", boxed)]
pub fn string_crlf_to_lf(text: &LString) -> LString {
    let bytes = text.as_bytes();
    let (mut out, mut at) = (Vec::new(), 0);
    for (i, _) in text.as_str().match_indices("\r\n") {
        out.extend_from_slice(&bytes[at..i]);
        at = i + 1;
    }
    if at == 0 {
        return text.clone();
    }
    out.extend_from_slice(&bytes[at..]);
    LString::from_bytes(&out)
}

/// `findLeadingSpacesSize s`: the least number of leading spaces and tabs of the lines after the
/// first that hold something else (the byte size of `s` when there is none, 0 for one line).
fn find_leading_spaces_size(s: &str) -> usize {
    let Some(nl) = s.find('\n') else {
        return 0;
    };
    let mut min = s.len();
    let mut chars = s[nl + 1..].chars();
    // `consumeSpaces` (counting `curr`) and `findNextLine` (skipping to the next line)
    'consume: loop {
        let mut curr = 0;
        loop {
            match chars.next() {
                None => return min,
                Some(' ' | '\t') => curr += 1,
                // a blank line: Lean's `consumeSpaces` goes to `findNextLine`, which also skips
                // the line after it
                Some('\n') => break,
                Some(_) => {
                    min = min.min(curr);
                    break;
                }
            }
        }
        loop {
            match chars.next() {
                None => return min,
                Some('\n') => continue 'consume,
                Some(_) => {}
            }
        }
    }
}

/// `removeNumLeadingSpaces n s`: up to `n` spaces and tabs removed at the start of each line.
fn remove_num_leading_spaces(n: usize, s: &LString) -> LString {
    let mut out = Vec::with_capacity(s.as_bytes().len());
    for line in s.as_bytes().split_inclusive(|&b| b == b'\n') {
        let spaces = line.iter().take(n).take_while(|b| b" \t".contains(b));
        out.extend_from_slice(&line[spaces.count()..]);
    }
    LString::from_bytes(&out)
}

/// `String.removeLeadingSpaces s`: the lines after the first de-indented by their common
/// indentation.
#[lean_obj::lean_export("String.removeLeadingSpaces")]
pub fn string_remove_leading_spaces(s: LString) -> LString {
    let n = find_leading_spaces_size(s.as_str());
    if n == 0 {
        s
    } else {
        remove_num_leading_spaces(n, &s)
    }
}

/// `findLeadingSpacesSize s` (private), as compiled code calls it.
#[lean_obj::lean_export("_private.Init.Data.String.Extra.0.String.findLeadingSpacesSize")]
pub fn string_find_leading_spaces_size(s: LString) -> Nat {
    Nat::small(find_leading_spaces_size(s.as_str()))
}

/// `removeNumLeadingSpaces n s` (private), as compiled code calls it.
#[lean_obj::lean_export(
    "_private.Init.Data.String.Extra.0.String.removeNumLeadingSpaces",
    boxed
)]
pub fn string_remove_num_leading_spaces(n: Nat, s: &LString) -> LString {
    let n = n.to_u64().map_or(usize::MAX, |n| n as usize);
    remove_num_leading_spaces(n, s)
}
