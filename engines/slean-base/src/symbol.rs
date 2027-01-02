//! The symbol in C that Lean gives a name, and the name of a symbol: `src/Lean/Compiler/NameMangling.lean`, over the
//! parts of a name. So it serves every form that names have here: Lean's objects, the compiler's names, and the text
//! that an attribute of ours says (spec 002 FR43).

use crate::names::Part;

/// Writes the symbol of a name (`Lean.Name.mangle`), part by part, from the name's first one on.
pub struct Symbol<'s> {
    out: &'s mut String,
    /// Whether the part before ends in `_`; none before the first part.
    before: Option<bool>,
}

impl<'s> Symbol<'s> {
    /// A symbol behind what `out` holds, its prefix.
    pub fn new(out: &'s mut String) -> Symbol<'s> {
        Symbol { out, before: None }
    }

    pub fn part(&mut self, part: Part<'_>) {
        match part {
            Part::Str(s) => self.text(s),
            Part::Num(n) => self.number(n),
            Part::Big(_) => self.digits(&part.repr().unwrap_or_default()),
            Part::NoText(_) => self.text(&part.reading().unwrap_or_default()),
        }
    }

    /// A part that is text.
    pub fn text(&mut self, part: &str) {
        self.separate();
        let start = self.out.len();
        text(part, self.out);
        if self.before == Some(true) || needs_mark(&self.out.as_bytes()[start..]) {
            self.out.insert_str(start, "00");
        }
        self.before = Some(part.ends_with('_'));
    }

    /// A part that is a number.
    pub fn number(&mut self, n: u64) {
        // Written by hand: every private name has one (`_private.M.0`), and the interpreter asks for the symbol of each
        // constant that it loads.
        let mut digits = [0u8; 20];
        let (mut k, mut v) = (digits.len(), n);
        loop {
            k -= 1;
            digits[k] = b'0' + (v % 10) as u8;
            v /= 10;
            if v == 0 {
                break;
            }
        }
        self.digits(std::str::from_utf8(&digits[k..]).unwrap_or("0"));
    }

    /// A part that is a number of any size, in decimal digits.
    pub fn digits(&mut self, digits: &str) {
        self.separate();
        self.out.push_str(digits);
        self.out.push('_');
        self.before = Some(false);
    }

    fn separate(&mut self) {
        if self.before.is_some() {
            self.out.push('_');
        }
    }
}

/// The bytes that stand for themselves: ASCII's letters and digits (one load for each byte instead of three
/// comparisons).
static PLAIN: [bool; 256] = {
    let mut t = [false; 256];
    let mut c = 0;
    while c < 256 {
        t[c] = (c as u8).is_ascii_alphanumeric();
        c += 1;
    }
    t
};

/// The text `s` as it stands in a symbol, behind what `out` holds: letters and digits as they are, `_` twice, and any
/// other character as `_x`, `_u` or `_U` with its code point in 2, 4 or 8 hexadecimal digits.
pub fn text(s: &str, out: &mut String) {
    // Runs of letters and digits are copied at once, and the rest is written by hand: `write!` cost more than all else
    // about a symbol.
    let b = s.as_bytes();
    let (mut run, mut i) = (0, 0);
    while i < b.len() {
        if PLAIN[b[i] as usize] {
            i += 1;
            continue;
        }
        // (`i` is at a character's first byte: each byte before it was a whole one.)
        out.push_str(&s[run..i]);
        if b[i] == b'_' {
            out.push_str("__");
            i += 1;
        } else {
            let c = s[i..].chars().next().unwrap_or('\0');
            i += c.len_utf8();
            let v = u32::from(c);
            let (tag, digits) = match v {
                0..0x100 => ("_x", 2),
                0x100..0x10000 => ("_u", 4),
                _ => ("_U", 8),
            };
            out.push_str(tag);
            for k in (0..digits).rev() {
                out.push(char::from(
                    b"0123456789abcdef"[(v >> (4 * k)) as usize & 15],
                ));
            }
        }
        run = i;
    }
    out.push_str(&s[run..]);
}

/// `Lean.checkDisambiguation`: whether a part's text could be read as an escape or a number behind the `_` before it.
fn needs_mark(mangled: &[u8]) -> bool {
    let hex = |digits: usize, s: &[u8]| {
        s.len() >= digits
            && s[..digits]
                .iter()
                .all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
    };
    let after = mangled.iter().take_while(|&&c| c == b'_').count();
    match &mangled[after..] {
        [] => true,
        [b'x', s @ ..] => hex(2, s),
        [b'u', s @ ..] => hex(4, s),
        [b'U', s @ ..] => hex(8, s),
        [c, ..] => c.is_ascii_digit(),
    }
}

/// `Lean.mkMangledBoxedName`: from the symbol of `n` to the one of `n._boxed`.
pub fn boxed(symbol: &str) -> String {
    let more = match symbol.ends_with("__") {
        true => "_00__boxed",
        false => "___boxed",
    };
    [symbol, more].concat()
}

/// The symbol of `n` where `symbol` is the one of `n._boxed` ([`boxed`]), and else `symbol` itself.
pub fn unboxed(symbol: &str) -> &str {
    let of = |more: &&str| symbol.strip_suffix(*more);
    let more = ["_00__boxed", "___boxed"];
    more.iter().find_map(of).unwrap_or(symbol)
}

/// What the symbol of every package's declaration begins with, and no other symbol.
pub const OF_A_PACKAGE: &str = "lp_";

/// `Lean.mkPackageSymbolPrefix`: what the symbols of a package's declarations begin with, or of Lean's own.
pub fn package_prefix(package: Option<&str>) -> String {
    match package {
        None => "l_".to_string(),
        Some(p) => {
            let mut out = OF_A_PACKAGE.to_string();
            text(p, &mut out);
            out.push('_');
            out
        }
    }
}

/// `Lean.IRPhases`: which code of a module something is about.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Phases {
    Runtime,
    Comptime,
    All,
}

/// `Lean.mkModuleInitializationPrefix`.
pub fn phase_prefix(phases: Phases) -> &'static str {
    match phases {
        Phases::Runtime => "runtime_",
        Phases::Comptime => "meta_",
        Phases::All => "",
    }
}

/// What `Lean.mkModuleInitializationStem` puts before a module's symbol.
pub fn stem_prefix(package: Option<&str>) -> String {
    let mut out = String::new();
    if let Some(p) = package {
        text(p, &mut out);
        out.push('_');
    }
    out
}

/// What `Lean.mkModuleInitializationFunctionName` puts before a module's symbol.
pub fn initializer_prefix(package: Option<&str>, phases: Phases) -> String {
    [phase_prefix(phases), "initialize_", &stem_prefix(package)].concat()
}

/// slean's own name for the runtime's function `name` (spec 010 FR25). What slean compiles calls it by this one: C code that it's linked with can have a function of Lean's name, and none has one of this by
/// accident. Nor is anything exported under it by accident: the attribute refuses such a name (`Lean.isValidCppName`), and only a program that sets one past it has it.
pub fn of_sleans_own(name: &str) -> String {
    format!("{name}$slean")
}

/// Whether `symbol` begins as those that Lean's compiler gives a module's functions, constants and initializers do.
pub fn is_a_modules(symbol: &str) -> bool {
    let phases = [Phases::Runtime, Phases::Comptime].map(phase_prefix);
    let of_a_phase = phases.iter().find_map(|p| symbol.strip_prefix(*p));
    symbol.starts_with(&package_prefix(None))
        || symbol.starts_with(OF_A_PACKAGE)
        || of_a_phase.unwrap_or(symbol).starts_with("initialize_")
}

/// `Lean.Name.demangle`: the name whose symbol, without its prefix, is `s`: `with` puts one part after the other behind
/// `name`. For any other text it gives what Lean gives.
pub fn read<N>(s: &str, mut name: N, mut with: impl FnMut(N, Part<'_>) -> N) -> N {
    enum At {
        /// `nameStart`: before a part.
        Start,
        /// `demangleAux`: in a text, with the `_` that were read behind it.
        Text(String, usize),
        /// `decodeNum`: in a number.
        Number(String),
    }
    /// The text's end, or its part up to here: two `_` are one.
    fn ended(mut read: String, underscores: usize) -> String {
        read.extend(std::iter::repeat_n('_', underscores / 2));
        read
    }
    let mut rest = s.chars();
    let mut at = At::Start;
    loop {
        // What a digit begins: a number, or behind the mark `00` a text.
        let digit = |c: char, rest: &mut std::str::Chars<'_>| {
            if c == '0' && rest.as_str().starts_with('0') {
                rest.next();
                At::Text(String::new(), 0)
            } else {
                At::Number(c.to_string())
            }
        };
        let c = rest.next();
        at = match (at, c) {
            (At::Start, None) => return name,
            (At::Start, Some('_')) => At::Text(String::new(), 1),
            (At::Start, Some(c)) if c.is_ascii_digit() => digit(c, &mut rest),
            (At::Start, Some(c)) => At::Text(c.to_string(), 0),
            (At::Number(digits), None) => return with(name, Part::of(&digits)),
            (At::Number(mut digits), Some(c)) if c.is_ascii_digit() => {
                digits.push(c);
                At::Number(digits)
            }
            // The `_` that ends a number, and the one before the next part.
            (At::Number(digits), Some(_)) => {
                name = with(name, Part::of(&digits));
                rest.next();
                At::Start
            }
            (At::Text(read, n), None) => return with(name, Part::Str(&ended(read, n))),
            (At::Text(read, n), Some('_')) => At::Text(read, n + 1),
            (At::Text(read, n), Some(c)) if n % 2 == 0 => {
                let mut read = ended(read, n);
                read.push(c);
                At::Text(read, 0)
            }
            (At::Text(read, n), Some(c)) if c.is_ascii_digit() => {
                name = with(name, Part::Str(&ended(read, n)));
                digit(c, &mut rest)
            }
            (At::Text(read, n), Some(c)) => {
                let digits = match c {
                    'x' => 2,
                    'u' => 4,
                    'U' => 8,
                    _ => 0,
                };
                let hex = rest.as_str().get(..digits).filter(|h| {
                    digits > 0 && h.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
                });
                match hex.and_then(|h| u32::from_str_radix(h, 16).ok()) {
                    Some(v) => {
                        let mut read = ended(read, n);
                        // (`Char.ofNat`: NUL for what is no character.)
                        read.push(char::from_u32(v).unwrap_or('\0'));
                        rest = rest.as_str()[digits..].chars();
                        At::Text(read, 0)
                    }
                    None => {
                        name = with(name, Part::Str(&read));
                        let mut read = ended(String::new(), n);
                        read.push(c);
                        At::Text(read, 0)
                    }
                }
            }
        };
    }
}

/// `Lean.Name.demangle?`: what [`read`] gives, if `s` is that name's symbol.
pub fn read_exactly<N>(s: &str, name: N, mut with: impl FnMut(N, Part<'_>) -> N) -> Option<N> {
    let mut again = String::with_capacity(s.len());
    let mut symbol = Symbol::new(&mut again);
    let name = read(s, name, |name, part| {
        symbol.part(part);
        with(name, part)
    });
    (again == s).then_some(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    use super::Part::{Big, Num, Str};

    fn symbol(parts: &[Part<'_>]) -> String {
        let mut out = String::new();
        let mut symbol = Symbol::new(&mut out);
        parts.iter().for_each(|p| symbol.part(*p));
        out
    }
    fn shown(parts: &[Part<'_>]) -> String {
        parts.iter().copied().fold(String::new(), show)
    }
    fn show(before: String, p: Part<'_>) -> String {
        format!("{before}{p:?}")
    }

    /// spec 035 FR10: a symbol of the compiler's own is known by how it begins, whatever its package and its phase.
    #[test]
    fn a_modules_symbols_are_known() {
        for package in [None, Some("mathlib"), Some("a b")] {
            assert!(is_a_modules(&(package_prefix(package) + "Nat_add")));
            for phases in [Phases::Runtime, Phases::Comptime, Phases::All] {
                assert!(is_a_modules(
                    &(initializer_prefix(package, phases) + "Init")
                ));
            }
        }
        for other in ["main", "lean_initialize", "runtime_", "lp", "my_l_x", ""] {
            assert!(!is_a_modules(other), "{other}");
        }
    }

    /// The symbols that stock Lean v4.36.0's `Name.mangle` gives, and each read back.
    #[test]
    fn symbols_are_leans() {
        for (parts, want) in [
            (&[][..], ""),
            (&[Str("Lean"), Str("IR")], "Lean_IR"),
            (&[Str("foo_bar")], "foo__bar"),
            (&[Str("a"), Str("_private")], "a___private"),
            (
                &[Str("_private"), Str("Init"), Num(0), Str("x")],
                "__private_Init_0__x",
            ),
            (&[Str("x"), Str("1")], "x_001"),
            (&[Str("1x")], "001x"),
            (&[Str("a"), Str("b'")], "a_b_x27"),
            (&[Str("α")], "00_u03b1"),
            (&[Str("a"), Str("α")], "a_00_u03b1"),
            (&[Str("a_"), Str("b")], "a___00b"),
            (&[Str("a"), Str("x41")], "a_00x41"),
            (&[Str("a"), Str("x4g")], "a_x4g"),
            (&[Str("")], "00"),
            (&[Str(""), Str("")], "00_00"),
            (&[Str("a\0b")], "a_x00b"),
            (&[Str("𝒜")], "00_U0001d49c"),
            (
                &[Big("18446744073709551616"), Str("a")],
                "18446744073709551616__a",
            ),
            (&[Num(1), Num(2)], "1__2_"),
            (&[Str("__")], "00____"),
        ] {
            assert_eq!(symbol(parts), want, "{parts:?}");
            let read = read_exactly(want, String::new(), show);
            assert_eq!(read, Some(shown(parts)), "{want}");
            assert_eq!((unboxed(&boxed(want)), unboxed(want)), (want, want));
        }
    }

    /// Text that is no name's symbol is read as Lean reads it, and [`read_exactly`] says so.
    #[test]
    fn what_is_no_symbol_is_none() {
        for (s, parts) in [
            ("007", &[Str("7")][..]),
            ("1_007_", &[Num(1), Num(7)]),
            ("012_", &[Num(12)]),
            ("a_xzz", &[Str("a"), Str("xzz")]),
            ("_ud800", &[Str("\0")]),
        ] {
            assert_eq!(read(s, String::new(), show), shown(parts), "{s}");
        }
        for s in ["012_", "a_", "_ud800", "a.b", "0", "a_0", "é"] {
            assert_eq!(read_exactly(s, (), |(), _| ()), None, "{s}");
        }
        // as long as it likes, on any stack
        assert_eq!(read(&"1__".repeat(300_000), 0, |n, _| n + 1), 300_000);
    }

    /// Every name of up to three parts from these makes another symbol, and is read back from it.
    #[test]
    fn no_two_names_make_one_symbol() {
        let some = [
            "",
            "_",
            "__",
            "a",
            "a_",
            "_a",
            "0",
            "00",
            "1",
            "x",
            "x0",
            "x00",
            "x00_",
            "_x00",
            "u0000",
            "U00000000",
            "\0",
            ".",
            "«»",
            "é",
            "∀",
        ]
        .map(Str);
        let numbers = [Num(0), Num(1), Num(10), Big("18446744073709551616")];
        let some: Vec<Part> = some.into_iter().chain(numbers).collect();
        let mut names: Vec<Vec<Part>> = vec![vec![]];
        let mut from = 0;
        for _ in 0..3 {
            let to = names.len();
            for i in from..to {
                for p in &some {
                    let mut n = names[i].clone();
                    n.push(*p);
                    names.push(n);
                }
            }
            from = to;
        }
        let mut seen = std::collections::HashMap::new();
        for n in names {
            let s = symbol(&n);
            let read = read_exactly(&s, String::new(), show);
            assert_eq!(read, Some(shown(&n)), "{s}");
            assert_eq!(seen.insert(s.clone(), n.clone()), None, "{s}");
        }
    }
}
