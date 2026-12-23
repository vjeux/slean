//! Which name a text is (spec 002 FR44). A text that comes from outside is read by [`read`], Lean's own rule; a name that
//! stands in slean's source is checked when slean is compiled ([`name!`](crate::name)); and [`printed`] reads what Lean
//! prints. All three give the name's parts, of which each form that a name has here is made. Nothing else makes a name
//! of a text, by cutting it at its points least of all: `«Nat.add»`, one part, is another name than `Nat.add`, and any file
//! can declare it.

use crate::lean_text::Text;
use std::fmt;

/// A part of a name. Two are equal exactly when they are one part to Lean.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Part<'a> {
    Str(&'a str),
    Num(u64),
    /// A number from 2^64 on: its decimal digits, without a zero in front.
    Big(&'a str),
}

/// The part without the quotes that Lean may write around it.
impl fmt::Display for Part<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Part::Str(s) | Part::Big(s) => f.write_str(s),
            Part::Num(n) => n.fmt(f),
        }
    }
}

impl<'a> Part<'a> {
    /// The part that is written so: what is between its first character and its last where the first is a `«`.
    pub fn of(written: &'a str) -> Part<'a> {
        match written.strip_prefix('«') {
            Some(s) => {
                let last = s.chars().next_back().map_or(0, char::len_utf8);
                Part::Str(&s[..s.len() - last])
            }
            None if written.bytes().all(|c| c.is_ascii_digit()) && !written.is_empty() => {
                let digits = || Part::Big(written.trim_start_matches('0'));
                written.parse().map_or_else(|_| digits(), Part::Num)
            }
            None => Part::Str(written),
        }
    }
}

/// The name that `text` is to Lean (`String.toName`, `src/Init/Meta/Defs.lean` of Lean v4.36.0). `None` where it is none:
/// Lean's name is the anonymous one then.
pub fn read(text: &str) -> Option<Vec<Part<'_>>> {
    let parts = Text::new(text).name_lit(0)?.into_iter();
    Some(parts.map(|(at, stop)| Part::of(&text[at..stop])).collect())
}

/// The name that Lean prints as `text` (`Name.toString`). It's what [`read`] gives where that takes the text. But Lean
/// quotes no part of a name that has macro scopes (`f._@.M.12._hygCtx._hyg.3`), and there a part is what stands between two
/// points.
pub fn printed(text: &str) -> impl Iterator<Item = Part<'_>> {
    let mut rest = (!text.is_empty()).then_some(text);
    std::iter::from_fn(move || {
        let text = rest?;
        let quoted = text.strip_prefix('«').and_then(|s| s.find('»'));
        let end = match quoted {
            Some(at) => '«'.len_utf8() + at + '»'.len_utf8(),
            None => text.find('.').unwrap_or(text.len()),
        };
        let (written, after) = text.split_at(end);
        rest = after.strip_prefix('.');
        Some(Part::of(written))
    })
}

/// The literal of the name with these parts, each as it's written: `` `a.«b c» ``.
pub fn literal<'a>(written: impl Iterator<Item = &'a str>) -> String {
    let mut text = String::new();
    for part in written {
        text.push(if text.is_empty() { '`' } else { '.' });
        text.push_str(part);
    }
    text
}

/// A name that stands in slean's source, as it does in Lean's: `` `Nat.add ``. [`name!`](crate::name) makes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NameLit(&'static str);

impl NameLit {
    /// The name that Lean reads `text` as, or else the compilation ends ([`NameLit::wrong`]).
    pub const fn new(text: &'static str) -> NameLit {
        match NameLit::wrong(text) {
            Some(why) => panic!("{}", why),
            None => NameLit(text),
        }
    }

    /// What is wrong with `text` as a name in slean's source: Lean reads none, a part has a point in it, or a number isn't
    /// written as Lean writes it.
    const fn wrong(text: &str) -> Option<&'static str> {
        const LETTERS: &str =
            "Lean reads no name here: a part that isn't a word of ASCII's letters stands in «»";
        let s = text.as_bytes();
        let mut i = 0;
        loop {
            if i == s.len() {
                return Some("a part of the name is missing");
            }
            let from = i;
            if s[i] == 0xc2 && s[i + 1] == 0xab {
                i += 2;
                loop {
                    if i == s.len() {
                        return Some("the `»` is missing");
                    } else if s[i] == b'.' {
                        return Some("no name of Lean's has a point inside of a part");
                    } else if s[i] == 0xc2 && s[i + 1] == 0xbb {
                        break;
                    }
                    i += 1;
                }
                i += 2;
            } else if s[i].is_ascii_digit() {
                while i < s.len() && s[i].is_ascii_digit() {
                    i += 1;
                }
                if i > from + 1 && s[from] == b'0' || i > from + 19 {
                    return Some("a number of a name has no zeros in front and at most 19 digits");
                }
            } else if s[i].is_ascii_alphabetic() || s[i] == b'_' {
                while i < s.len()
                    && (s[i].is_ascii_alphanumeric() || matches!(s[i], b'_' | b'\'' | b'!' | b'?'))
                {
                    i += 1;
                }
            } else {
                return Some(LETTERS);
            }
            if i == s.len() {
                return None;
            } else if s[i] != b'.' {
                return Some(LETTERS);
            }
            i += 1;
        }
    }

    /// The name's text.
    pub const fn text(self) -> &'static str {
        self.0
    }

    pub fn parts(self) -> impl Iterator<Item = Part<'static>> {
        printed(self.0)
    }
}

/// A name of Lean's, `name!("Nat.add")`: a [`NameLit`](crate::names::NameLit), checked when slean is compiled.
///
/// ```
/// use slean_base::{name, names::Part};
/// let parts: Vec<_> = name!("Lean.«term_+_».1").parts().collect();
/// assert_eq!(parts, [Part::Str("Lean"), Part::Str("term_+_"), Part::Num(1)]);
/// ```
/// Lean reads no name in the first of these, and the second is one part, `Quot.sound`:
/// ```compile_fail
/// slean_base::name!("Lean.term_+_");
/// ```
/// ```compile_fail
/// slean_base::name!("«Quot.sound»");
/// ```
#[macro_export]
macro_rules! name {
    // (a constant with a name is computed by `cargo check` too, `const {}` only when code is made)
    ($text:expr) => {{
        const NAME: $crate::names::NameLit = $crate::names::NameLit::new($text);
        NAME
    }};
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(parts: Option<Vec<Part<'_>>>) -> String {
        let show = |p: &Part<'_>| match p {
            Part::Str(s) => format!("[{s}]"),
            Part::Num(n) => format!("#{n}"),
            Part::Big(digits) => format!("##{digits}"),
        };
        parts.map_or("none".into(), |p| p.iter().map(show).collect())
    }

    /// spec 002 FR44: what `String.toName` of Lean v4.36.0 gives.
    #[test]
    fn a_text_is_the_name_that_lean_reads() {
        for (text, name) in [
            ("Nat.add", "[Nat][add]"),
            ("«Nat.add»", "[Nat.add]"),
            ("Quot.«sound»", "[Quot][sound]"),
            ("«Quot.sound».x", "[Quot.sound][x]"),
            ("a.1.b", "[a]#1[b]"),
            ("a.«1».b", "[a][1][b]"),
            ("007", "#7"),
            ("18446744073709551615", "#18446744073709551615"),
            ("0", "#0"),
            ("0018446744073709551616", "##18446744073709551616"),
            ("«»", "[]"),
            ("«a«b»", "[a«b]"),
            ("«\0propext»", "[\0propext]"),
            ("x'.y?.z!.ℕ.a₁", "[x'][y?][z!][ℕ][a₁]"),
        ] {
            assert_eq!(all(read(text)), name, "{text}");
            assert_eq!(all(Some(printed(text).collect())), name, "{text}");
        }
        for text in [
            "",
            ".",
            "a.",
            ".a",
            "a..b",
            "a b",
            "1a",
            "«a",
            "a»",
            "«a»b",
            "a._@.b",
            "a.+",
            "\0propext",
            "₁",
            "a\n",
            " a",
        ] {
            assert_eq!(read(text), None, "{text}");
        }
    }

    /// spec 002 FR44: a name with macro scopes, which Lean prints without quotes, and reads as none.
    #[test]
    fn a_printed_name_with_macro_scopes_is_read() {
        let text = "_private.M.0.initFn._@.M.12._hygCtx._hyg.2";
        let name = "[_private][M]#0[initFn][_@][M]#12[_hygCtx][_hyg]#2";
        assert_eq!(all(Some(printed(text).collect())), name);
        assert_eq!(all(read(text)), "none");
        assert_eq!(printed("").count(), 0);
    }

    /// spec 002 FR44: a name in slean's source is one that Lean reads, with these parts; its check and [`read`] agree
    /// about every text of up to four of these pieces.
    #[test]
    fn a_name_in_the_source_is_what_lean_reads() {
        let pieces = ["a", "_", "0", "12", ".", "«", "»", "'", "é", "+", "\0", " "];
        let mut texts = vec![String::new()];
        for from in [0, 1, 13, 157] {
            let longer = texts[from..].iter();
            let longer = longer.flat_map(|t| pieces.map(|p| [t.as_str(), p].concat()));
            let longer: Vec<String> = longer.collect();
            texts.extend(longer);
        }
        let mut names = 0;
        for text in &texts {
            let lit = NameLit::wrong(text).is_none();
            let plain = |p: &Part<'_>| match p {
                Part::Str(s) => {
                    !s.contains('.') && (s.is_ascii() || text.contains(&format!("«{s}»")))
                }
                _ => true,
            };
            let digits = |w: &str| w.bytes().all(|c| c.is_ascii_digit());
            let zeros = |w: &str| w.len() > 1 && w.starts_with('0') && digits(w);
            let lean = read(text).filter(|p| p.iter().all(plain) && !text.split('.').any(zeros));
            assert_eq!(lit, lean.is_some(), "{text:?}");
            if let Some(parts) = lean {
                names += 1;
                assert_eq!(printed(text).collect::<Vec<_>>(), parts, "{text:?}");
            }
        }
        assert_eq!(texts.len(), 1 + 12 + 144 + 1728 + 20736);
        assert_eq!(names, 559);
    }
}
