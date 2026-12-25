//! The tokens of Lean's text that need no table of symbols: comments, white space, strings, characters and names. Ported
//! from `src/Lean/Parser/Basic.lean` and `src/Init/Meta/Defs.lean` of Lean v4.36.0 (Copyright Microsoft Corporation,
//! Apache 2.0). The parser makes its states and its syntax of what these functions find, and whatever looks at Lean's
//! text without parsing it goes through [`tokens`].
//!
//! A position is a byte. Where no character starts, at the end too, Lean's runtime reads an `'A'`, and the next position
//! is one on.

use crate::chars::{is_id_first, is_id_rest, is_whitespace};
use crate::number::Cut;
use crate::utf8;

/// A text that is read up to `end`. (What follows the end can still be read, as in Lean's `InputContext`.)
#[derive(Clone, Copy)]
pub struct Text<'a> {
    s: &'a str,
    end: Cut,
}

/// What Lean says of a token that is none, and the position it says it at.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Wrong {
    pub at: usize,
    pub says: &'static str,
}

/// The position behind a token.
pub type End = Result<usize, Wrong>;

/// A part of a name: from `start` to `stop`, and `end` is behind its `»` if it has one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Part {
    pub start: usize,
    pub stop: usize,
    pub end: usize,
}

const END_OF_INPUT: &str = "unexpected end of input";

fn wrong(at: usize, says: &'static str) -> End {
    Err(Wrong { at, says })
}

impl<'a> Text<'a> {
    pub fn new(s: &'a str) -> Self {
        Text::up_to(s, s.len().into())
    }

    pub fn up_to(s: &'a str, end: Cut) -> Self {
        Text { s, end }
    }

    /// `c.atEnd i`.
    #[inline]
    pub fn at_end(self, i: usize) -> bool {
        self.end <= i
    }

    /// `c.get i`.
    #[inline]
    pub fn get(self, i: usize) -> char {
        let b = self.s.as_bytes();
        match b.get(i) {
            Some(&c) if c < 0x80 => c.into(),
            Some(_) => {
                let c = utf8::decode(b, i).and_then(|(c, _)| char::from_u32(c));
                c.unwrap_or('A')
            }
            None => 'A',
        }
    }

    /// `c.next i`.
    #[inline]
    pub fn next(self, i: usize) -> usize {
        i + self.s.as_bytes().get(i).map_or(1, |&c| utf8::width(c))
    }

    /// The first position from `i` on whose character is one of `these`, or the end (`takeUntilFn`).
    #[inline]
    pub fn until(self, mut i: usize, these: impl Fn(char) -> bool) -> usize {
        while !self.at_end(i) && !these(self.get(i)) {
            i = self.next(i);
        }
        i
    }

    /// The first position from `i` on with one of these ASCII characters, or the end. (Lean goes there by characters: an end
    /// inside one is passed, unless the start lies in the same one.)
    #[inline]
    fn until_byte(self, i: usize, these: impl Fn(u8) -> bool) -> usize {
        let b = self.s.as_bytes();
        let rest = b.get(i..self.end.min(b.len())).unwrap_or_default();
        if let Some(n) = rest.iter().position(|&c| these(c)) {
            return i + n;
        }
        let last = rest.iter().rposition(|&c| c & 0xC0 != 0x80);
        i + last.map_or(rest.len(), |n| n + utf8::width(rest[n]))
    }

    /// Behind the comment that `i` lies in, `depth` comments deep (`finishCommentBlock`).
    pub fn comment_end(self, mut i: usize, mut depth: usize) -> End {
        loop {
            i = self.until_byte(i, |c| matches!(c, b'-' | b'/'));
            if self.at_end(i) || self.at_end(i + 1) {
                break wrong(i, "unterminated comment");
            }
            match (self.get(i), self.get(i + 1)) {
                ('-', '/') if depth == 1 => break Ok(i + 2),
                ('-', '/') => (i, depth) = (i + 2, depth.saturating_sub(1)),
                ('/', '-') => (i, depth) = (i + 2, depth + 1),
                _ => i += 1,
            }
        }
    }

    /// Behind the white space and the comments that start at `i` (`whitespace`). A comment for a declaration or a module
    /// is a token.
    pub fn space_end(self, mut i: usize) -> End {
        const TAB: &str = "tabs are not allowed; please configure your editor to expand them";
        const RETURN: &str = "isolated carriage returns are not allowed";
        while !self.at_end(i) {
            match self.get(i) {
                ' ' | '\n' => i += 1,
                '\t' => return wrong(i, TAB),
                '\r' => return wrong(i, RETURN),
                '-' if self.get(i + 1) == '-' => i = self.until_byte(i + 2, |c| c == b'\n'),
                '/' if self.get(i + 1) == '-' && !matches!(self.get(i + 2), '-' | '!') => {
                    // (behind one character more, as Lean's: `/-/` isn't closed)
                    i = self.comment_end(self.next(i + 2), 1)?;
                }
                _ => break,
            }
        }
        Ok(i)
    }

    /// Behind the hexadecimal digit at `i` (`hexDigitFn`).
    pub fn hex_digit_end(self, i: usize) -> End {
        if self.at_end(i) {
            wrong(i, END_OF_INPUT)
        } else if self.get(i).is_ascii_hexdigit() {
            Ok(i + 1)
        } else {
            wrong(i, "invalid hexadecimal numeral")
        }
    }

    /// Behind the end of a line in a string and the white space around it (`stringGapFn`); `line_ended` if it has been
    /// read already.
    pub fn gap_end(self, mut i: usize, mut line_ended: bool) -> End {
        loop {
            // (the end of the input is the string's to say)
            if self.at_end(i) {
                break Ok(i);
            }
            match self.get(i) {
                '\n' if line_ended => {
                    break wrong(i, "unexpected additional newline in string gap");
                }
                '\n' => line_ended = true,
                c if is_whitespace(c) => {}
                _ if line_ended => break Ok(i),
                _ => break wrong(i, "expecting newline in string gap"),
            }
            i = self.next(i);
        }
    }

    /// Behind what follows a `\` in a character or in a string (`quotedCharCoreFn`), where `quotable` are the characters
    /// that need nothing more.
    pub fn escape_end(self, i: usize, in_string: bool, quotable: impl FnOnce(char) -> bool) -> End {
        if self.at_end(i) {
            return wrong(i, END_OF_INPUT);
        }
        let digits = |n: usize| (0..n).try_fold(i + 1, |i, _| self.hex_digit_end(i));
        match self.get(i) {
            c if quotable(c) => Ok(self.next(i)),
            'x' => digits(2),
            'u' => digits(4),
            '\n' if in_string => self.gap_end(i, false),
            _ => wrong(i, "invalid escape sequence"),
        }
    }

    /// Behind the character whose quotation mark ends before `i` (`charLitFnAux`).
    pub fn char_end(self, i: usize) -> End {
        if self.at_end(i) {
            return wrong(i, END_OF_INPUT);
        }
        let behind = self.next(i);
        let i = match self.get(i) {
            '\\' => self.escape_end(behind, false, is_quotable)?,
            _ => behind,
        };
        match self.get(i) {
            '\'' => Ok(self.next(i)),
            _ => wrong(self.next(i), "missing end of character literal"),
        }
    }

    /// Behind the string that starts at `start`, the reading having come to `i` (`strLitFnAux`).
    pub fn string_end(self, start: usize, mut i: usize) -> End {
        loop {
            if self.at_end(i) {
                break wrong(start, "unterminated string literal");
            }
            let c = self.get(i);
            i = self.next(i);
            match c {
                '"' => break Ok(i),
                '\\' => i = self.escape_end(i, true, is_quotable)?,
                _ => {}
            }
        }
    }

    /// Whether `#`s and a quotation mark follow the `r` that ends before `i` (`isRawStrLitStart`).
    pub fn is_raw_string(self, i: usize) -> bool {
        let i = self.until(i, |c| c != '#');
        !self.at_end(i) && self.get(i) == '"'
    }

    /// Behind the raw string that starts at `start`, whose `r` ends before `i` (`rawStrLitFnAux`).
    pub fn raw_string_end(self, start: usize, i: usize) -> End {
        const UNTERMINATED: &str = "unterminated raw string literal";
        let mark = self.until(i, |c| c != '#');
        if self.at_end(mark) || self.get(mark) != '"' {
            return wrong(start, UNTERMINATED);
        }
        let (marks, mut i) = (mark - i, mark + 1);
        loop {
            let close = self.until(i, |c| c == '"');
            if self.at_end(close) {
                break wrong(start, UNTERMINATED);
            }
            i = close + 1;
            let closing = (0..marks).take_while(|n| !self.at_end(i + n) && self.get(i + n) == '#');
            let closing = closing.count();
            i += closing;
            if closing == marks {
                break Ok(i);
            }
        }
    }

    /// The part of a name that starts at `i` (`identFnAux`); `None` where none does.
    pub fn name_part(self, i: usize) -> Option<Result<Part, Wrong>> {
        match self.get(i) {
            _ if self.at_end(i) => None,
            '«' => {
                let start = self.next(i);
                let stop = self.until(start, |c| c == '»');
                let end = self.next(stop);
                Some(if self.at_end(stop) {
                    let says = "unterminated identifier escape";
                    Err(Wrong { at: start, says })
                } else {
                    Ok(Part { start, stop, end })
                })
            }
            c if is_id_first(c) => {
                let end = self.until(self.next(i), |c| !is_id_rest(c));
                Some(Ok(Part {
                    start: i,
                    stop: end,
                    end,
                }))
            }
            _ => None,
        }
    }

    /// The parts of the name that the text from `i` on is, each from where to where it is written (`splitNameLit`); `None`
    /// where the text is no name.
    pub fn name_lit(self, mut i: usize) -> Option<Vec<(usize, usize)>> {
        let mut parts = Vec::new();
        while !self.at_end(i) {
            let stop = match self.get(i) {
                '«' => {
                    let close = self.until(i, |c| c == '»');
                    if self.at_end(close) {
                        break;
                    }
                    self.end.min(self.next(close))
                }
                c if is_id_first(c) => self.until(i, |c| !is_id_rest(c)),
                c if c.is_ascii_digit() => self.until(i, |c| !c.is_ascii_digit()),
                _ => break,
            };
            parts.push((i, stop));
            if self.at_end(stop) {
                return Some(parts);
            }
            if self.get(stop) != '.' {
                break;
            }
            i = self.next(stop);
        }
        None
    }

    /// Whether a `.` at `i` and what follows it belong to the name that ends there (`isIdCont`).
    pub fn name_goes_on(self, i: usize) -> bool {
        let next = self.get(i + 1);
        self.get(i) == '.' && !self.at_end(i + 1) && (is_id_first(next) || next == '«')
    }

    /// The character that is written as a `\` and what follows it from `i` on, and the position behind that
    /// (`Syntax.decodeQuotedChar`).
    pub fn escaped(self, i: usize) -> Option<(char, usize)> {
        let hex = |digits: usize| {
            let mut c = 0;
            for i in i + 1..i + 1 + digits {
                c = 16 * c + self.get(i).to_digit(16)?;
            }
            // (`Char.ofNat`)
            Some((char::from_u32(c).unwrap_or('\0'), i + 1 + digits))
        };
        let c = match self.get(i) {
            c @ ('\\' | '"' | '\'') => c,
            'r' => '\r',
            'n' => '\n',
            't' => '\t',
            'x' => return hex(2),
            'u' => return hex(4),
            _ => return None,
        };
        Some((c, i + 1))
    }

    /// The position behind the white space at `i`, if there's any (`Syntax.decodeStringGap`).
    pub fn gap(self, i: usize) -> Option<usize> {
        is_whitespace(self.get(i)).then(|| self.until(self.next(i), |c| !is_whitespace(c)))
    }

    /// From where to where the raw string stands that this text is, `marks` of its `#`s being before `i`
    /// (`Syntax.decodeRawStrLitAux`).
    pub fn raw_string_value(self, i: usize, marks: usize) -> (usize, usize) {
        let mark = self.until(i, |c| c != '#');
        let marks = marks + (mark - i);
        (self.next(mark), self.s.len().saturating_sub(marks + 1))
    }

    /// Adds to `out` the characters of a string from `i` to its quotation mark (`Syntax.decodeStrLitAux`); `None` if it
    /// has none, or an escape that is none.
    pub fn string_value(self, mut i: usize, out: &mut String) -> Option<()> {
        loop {
            let c = self.get(i);
            i = self.next(i);
            if c == '"' {
                return Some(());
            } else if self.at_end(i) {
                return None;
            } else if c != '\\' {
                out.push(c);
            } else if let Some((c, behind)) = self.escaped(i) {
                out.push(c);
                i = behind;
            } else {
                i = self.gap(i)?;
            }
        }
    }
}

/// `isQuotableCharDefault`.
pub fn is_quotable(c: char) -> bool {
    matches!(c, '\\' | '"' | '\'' | 'r' | 'n' | 't')
}

/// What a string's text stands for, a raw one's too (`Syntax.decodeStrLit`).
pub fn string_value(literal: &str) -> Option<String> {
    let text = Text::new(literal);
    if text.get(0) == 'r' {
        let (start, stop) = text.raw_string_value(1, 0);
        return Some(literal.get(start..stop).unwrap_or_default().to_string());
    }
    let mut value = String::new();
    text.string_value(1, &mut value)?;
    Some(value)
}

/// What a [`Token`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A name, or a keyword: a table would have to tell.
    Name,
    /// A name behind a backquote.
    NameLit,
    Str,
    Char,
    /// The digits and letters of a number up to a point or a sign.
    Num,
    /// A comment for a declaration or a module, `/--` and `-/` included.
    Doc,
    /// Any other character. (`:=` is two, and only `''` is one, which else would start a character.)
    Symbol,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token<'a> {
    pub kind: Kind,
    pub start: usize,
    pub text: &'a str,
}

impl Token<'_> {
    pub fn end(&self) -> usize {
        self.start + self.text.len()
    }

    pub fn is(&self, name_or_symbol: &str) -> bool {
        matches!(self.kind, Kind::Name | Kind::Symbol) && self.text == name_or_symbol
    }
}

/// The tokens of `s`, as well as they are known without a table of symbols and without the grammar: what stands between
/// the `{` and `}` of an interpolated string belongs to the string. Where Lean would stop with an error they go on, behind
/// a tab or a wrong escape, and what isn't closed goes to the end of `s`.
pub fn tokens(s: &str) -> impl Iterator<Item = Token<'_>> {
    let text = Text::new(s);
    let mut i = 0;
    std::iter::from_fn(move || {
        let start = loop {
            match text.space_end(i) {
                Ok(start) => break start,
                Err(Wrong { at, .. }) if matches!(text.get(at), '\t' | '\r') => i = at + 1,
                Err(_) => break s.len(),
            }
        };
        if start == s.len() {
            return None;
        }
        let behind = text.next(start);
        let or_all = |end: End| end.unwrap_or(s.len());
        let name_end = |mut i: usize| {
            while let Some(part) = text.name_part(i) {
                i = or_all(part.map(|p| p.end));
                if !text.name_goes_on(i) {
                    break;
                }
                i += 1;
            }
            i
        };
        let (kind, end) = match text.get(start) {
            '"' => {
                let mut end = text.string_end(start, behind);
                while let Err(Wrong { at, .. }) = end
                    && at > start
                {
                    end = text.string_end(start, at);
                }
                (Kind::Str, or_all(end))
            }
            'r' if text.is_raw_string(behind) => {
                (Kind::Str, or_all(text.raw_string_end(start, behind)))
            }
            '\'' if text.get(behind) == '\'' => (Kind::Symbol, behind + 1),
            '\'' => match text.char_end(behind) {
                Ok(end) => (Kind::Char, end),
                Err(_) => (Kind::Symbol, behind),
            },
            '/' if text.get(behind) == '-' => (Kind::Doc, or_all(text.comment_end(start + 3, 1))),
            '`' if text.name_part(behind).is_some() => (Kind::NameLit, name_end(behind)),
            '0'..='9' => {
                let number = |c: char| c.is_ascii_alphanumeric() || c == '_';
                (Kind::Num, text.until(start, |c| !number(c)))
            }
            _ => match name_end(start) {
                end if end > start => (Kind::Name, end),
                _ => (Kind::Symbol, behind),
            },
        };
        i = end;
        let text = &s[start..end];
        Some(Token { kind, start, text })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 023 FR115: what each piece of a text is, by hand from Lean's grammar.
    /// (`tests/lean/parser/tokens_of_texts.lean` asks stock Lean's parser.)
    #[test]
    fn tokens_of_a_text() {
        use Kind::*;
        let text = "/- a /- b -/ -/ def «a b».c' /-- of\nx -/ := \"\\\"--\" ++ r#\"\"-- \"# -- end\n '\"' '\\'' `a.«b» x.1 0x1F f '' s \t'a";
        let all: Vec<_> = tokens(text).map(|t| (t.kind, t.text)).collect();
        assert_eq!(
            all,
            [
                (Name, "def"),
                (Name, "«a b».c'"),
                (Doc, "/-- of\nx -/"),
                (Symbol, ":"),
                (Symbol, "="),
                (Str, "\"\\\"--\""),
                (Symbol, "+"),
                (Symbol, "+"),
                (Str, "r#\"\"-- \"#"),
                (Char, "'\"'"),
                (Char, "'\\''"),
                (NameLit, "`a.«b»"),
                (Name, "x"),
                (Symbol, "."),
                (Num, "1"),
                (Num, "0x1F"),
                (Name, "f"),
                (Symbol, "''"),
                (Name, "s"),
                (Symbol, "'"),
                (Name, "a"),
            ]
        );
        for t in tokens(text) {
            assert_eq!(&text[t.start..t.end()], t.text);
        }
    }

    /// spec 023 FR115: what isn't closed goes to the end, a wrong escape doesn't end a string, and the tokens of any text
    /// come to an end.
    #[test]
    fn tokens_of_a_broken_text() {
        for (text, kinds) in [
            ("a \"b", vec![Kind::Name, Kind::Str]),
            ("\"\\q\" b", vec![Kind::Str, Kind::Name]),
            ("\"\\\n\n\" b", vec![Kind::Str, Kind::Name]),
            ("\"\\", vec![Kind::Str]),
            ("«a", vec![Kind::Name]),
            ("a.«b", vec![Kind::Name]),
            ("/- a", vec![]),
            ("/--", vec![Kind::Doc]),
            ("r##\"a\"#", vec![Kind::Str]),
            ("-", vec![Kind::Symbol]),
        ] {
            let of: Vec<_> = tokens(text).map(|t| t.kind).collect();
            assert_eq!(of, kinds, "{text:?}");
        }
        let pieces = [
            "\"", "'", "\\", "«", "»", "r", "#", "/-", "-/", "--", "\n", "\t", "é", "`", ".",
        ];
        for n in 0..pieces.len().pow(3) {
            let k = pieces.len();
            let text = [pieces[n % k], pieces[n / k % k], pieces[n / k / k]].concat();
            assert!(tokens(&text).all(|t| !t.text.is_empty()), "{text:?}");
        }
    }

    /// spec 023 FR115: the positions and the words of the parser's errors.
    #[test]
    fn what_is_wrong_and_where() {
        let at = |end: End| end.map_err(|w| (w.at, w.says));
        let text = |s| Text::new(s);
        assert_eq!(at(text(" \n-- a\n/- b -/ c").space_end(0)), Ok(15));
        assert_eq!(at(text("/-/ -/ c").space_end(0)), Ok(7));
        assert_eq!(at(text(" /-- a -/").space_end(0)), Ok(1));
        assert_eq!(
            at(text(" /- a -").space_end(0)),
            Err((6, "unterminated comment"))
        );
        assert_eq!(
            at(text(" /- a").space_end(0)),
            Err((5, "unterminated comment"))
        );
        assert_eq!(
            at(text("\"\\x4g\"").string_end(0, 1)),
            Err((4, "invalid hexadecimal numeral"))
        );
        assert_eq!(
            at(text("\"a").string_end(0, 1)),
            Err((0, "unterminated string literal"))
        );
        assert_eq!(
            at(text("\"\\ \n\"").string_end(0, 1)),
            Err((2, "invalid escape sequence"))
        );
        assert_eq!(
            at(text("'ab'").char_end(1)),
            Err((3, "missing end of character literal"))
        );
        assert_eq!(
            at(text("r#\"\"").raw_string_end(0, 1)),
            Err((0, "unterminated raw string literal"))
        );
        assert_eq!(
            string_value("\"\\u03b1\\\n  \\t\\x41\""),
            Some("α\tA".into())
        );
        assert_eq!(string_value("r#\"a\\\"b\"#"), Some("a\\\"b".into()));
        assert_eq!(string_value("\"a"), None);
        // (what follows the end can still be read)
        let cut = Text::up_to("'a'", 2.into());
        assert_eq!(at(cut.char_end(1)), Ok(3));
        // (an end inside a character is passed, but from inside the same one)
        let said = |n| Err((n, "unterminated comment"));
        for (from, end, at_end) in [
            (0, 2, 4),
            (0, 3, 4),
            (1, 2, 4),
            (2, 3, 3),
            (0, 1, 1),
            (0, 5, 5),
        ] {
            assert_eq!(
                at(Text::up_to("a∀b", end.into()).comment_end(from, 1)),
                said(at_end)
            );
        }
        assert_eq!(at(Text::up_to("-- ∀\n", 4.into()).space_end(0)), Ok(6));
    }
}
