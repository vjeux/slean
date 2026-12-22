//! Hierarchical Lean names as IR declarations use them: printing and C symbol mangling.
//!
//! Printing is a port of `src/Init/Data/ToString/Name.lean` and the character classes of
//! `src/Init/Meta/Defs.lean`; mangling is a port of `src/Lean/Compiler/NameMangling.lean`
//! (Lean v4.36.0).

use std::fmt::{self, Write};
use std::sync::Arc;

use crate::code::FxMap;
use slean_base::sync::{Mutex, OnceLock};

/// One component of a hierarchical name.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Comp {
    Str(Arc<str>),
    Num(u64),
}

/// A hierarchical name, root component first. Cloning is cheap.
///
/// spec 015 FR77: the function of that name which one module declares, where it says whose it is
/// ([`Name::of`]). Two are one name only when both are of the same module, or of none. No name read
/// from Lean's data says so, whatever its components are.
///
/// spec 015 FR92: with `true`, the name that slean gives the boxed version of a function ([`Name::boxed`]).
/// It has the components of a name that a program may give a function of its own, and is another name.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Name(Arc<[Comp]>, Option<Owner>, bool);

/// spec 015 FR77: a module of a precompiled library, as one build made it, for the names of what it
/// declares ([`Name::of`]). Only what reads such a library makes one ([`Owner::of`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Owner(u32);

impl Owner {
    /// The owner of what the build `version` of the module `m` declares: one for each of a process.
    pub(crate) fn of(m: &Name, version: [u8; 32]) -> Owner {
        type Owners = Mutex<FxMap<(Name, [u8; 32]), u32>>;
        static OWNERS: OnceLock<Owners> = OnceLock::new();
        let mut owners = OWNERS.get_or_init(Default::default).lock().unwrap();
        let next = owners.len() as u32;
        Owner(*owners.entry((m.clone(), version)).or_insert(next))
    }

    /// The owner of a name that several modules declare, where nothing says whose it is.
    pub(crate) const UNCLEAR: Owner = Owner(u32::MAX);
}

impl Default for Name {
    fn default() -> Name {
        Name::anonymous()
    }
}

impl Name {
    pub fn anonymous() -> Name {
        Name(Arc::from(Vec::new()), None, false)
    }

    /// The bytes this name's own allocations hold: its components' array and their strings
    /// (counted whole, though a clone shares them).
    pub fn heap_bytes(&self) -> usize {
        // An `Arc`'s two counts before its value.
        const COUNTS: usize = 2 * std::mem::size_of::<usize>();
        COUNTS
            + self.0.len() * std::mem::size_of::<Comp>()
            + self
                .0
                .iter()
                .map(|c| match c {
                    Comp::Str(s) => COUNTS + s.len(),
                    Comp::Num(_) => 0,
                })
                .sum::<usize>()
    }

    pub fn from_comps(comps: Vec<Comp>) -> Name {
        Name(Arc::from(comps), None, false)
    }

    /// spec 015 FR77: the function of this name that the module `owner` declares. (Its components are its
    /// own: [`Name::addr`] is one name's.)
    pub fn of(&self, owner: Owner) -> Name {
        Name(Arc::from(self.0.to_vec()), Some(owner), self.2)
    }

    /// Whose function it is, where it says so ([`Name::of`]).
    pub fn owner(&self) -> Option<Owner> {
        self.1
    }

    /// The name alone, whosever function it is.
    pub fn plain(&self) -> Name {
        match self.1 {
            Some(_) => Name(Arc::from(self.0.to_vec()), None, self.2),
            None => self.clone(),
        }
    }

    /// A name with these components, of the module this one is of: of its boxed version, or of the
    /// function it is the boxed version of.
    fn beside(&self, comps: Vec<Comp>) -> Name {
        Name(Arc::from(comps), self.1, false)
    }

    /// Splits on `.` into string components, like Lean's `String.toName` (no escapes).
    pub fn from_dotted(s: &str) -> Name {
        if s.is_empty() {
            return Name::anonymous();
        }
        Name::from_comps(s.split('.').map(|c| Comp::Str(c.into())).collect())
    }

    /// The name that [`Display`](fmt::Display) printed as `s` (Lean's `Name.toString`): a `«…»`
    /// component is a string component taken verbatim, any other all-digit component a numeric
    /// one (`_private.M.0.f`).
    pub fn parse_escaped(s: &str) -> Name {
        let mut comps = Vec::new();
        let mut rest = s;
        while !rest.is_empty() {
            let (comp, after) = if let Some(r) = rest.strip_prefix('«') {
                let end = r.find('»').unwrap_or(r.len());
                (
                    Comp::Str(r[..end].into()),
                    r.get(end + '»'.len_utf8()..).unwrap_or(""),
                )
            } else {
                let end = rest.find('.').unwrap_or(rest.len());
                let c = &rest[..end];
                let comp = match c.parse::<u64>() {
                    Ok(i) if c.bytes().all(|b| b.is_ascii_digit()) => Comp::Num(i),
                    _ => Comp::Str(c.into()),
                };
                (comp, &rest[end..])
            };
            comps.push(comp);
            rest = after.strip_prefix('.').unwrap_or(after);
        }
        Name::from_comps(comps)
    }

    pub fn comps(&self) -> &[Comp] {
        &self.0
    }

    /// The address of the name's components, the same for every clone of it: an identity for
    /// caches that keep a clone alive (so the address is not reused).
    pub fn addr(&self) -> usize {
        Arc::as_ptr(&self.0) as *const Comp as usize
    }

    pub fn is_anonymous(&self) -> bool {
        self.0.is_empty()
    }

    /// `Name.isPrefixOf`.
    pub fn is_prefix_of(&self, other: &Name) -> bool {
        other.0.starts_with(&self.0)
    }

    /// `n ++ s`, appending a string component.
    pub fn str(&self, s: &str) -> Name {
        let mut v = self.0.to_vec();
        v.push(Comp::Str(s.into()));
        self.beside(v)
    }

    /// `n ++ i`, appending a numeric component.
    pub fn num(&self, i: u64) -> Name {
        let mut v = self.0.to_vec();
        v.push(Comp::Num(i));
        self.beside(v)
    }

    /// spec 015 FR92: the name of the boxed version of the function of this name, where slean made it: no
    /// name read from Lean's data is this one, whatever its components are.
    pub fn boxed(&self) -> Name {
        Name(self.str("_boxed").0, self.1, true)
    }

    /// spec 015 FR92: whether Lean's compiler names functions that it makes so, after the one they are for:
    /// `f._redArg`, `f._lam_0`, `f._at_.g.spec_1`.
    pub fn is_like_the_compilers(&self) -> bool {
        self.last_str().is_some_and(|s| s.starts_with('_'))
            || self
                .0
                .iter()
                .any(|c| matches!(c, Comp::Str(s) if &**s == "_at_"))
    }

    /// The function whose boxed version has this name ([`Name::boxed`]).
    pub fn boxed_of(&self) -> Option<Name> {
        self.2.then(|| self.prefix())
    }

    /// The name without its last component.
    pub fn prefix(&self) -> Name {
        match self.0.split_last() {
            Some((_, init)) => self.beside(init.to_vec()),
            None => Name::anonymous(),
        }
    }

    pub fn last(&self) -> Option<&Comp> {
        self.0.last()
    }

    /// The last component if it is a string.
    pub fn last_str(&self) -> Option<&str> {
        match self.0.last() {
            Some(Comp::Str(s)) => Some(s),
            _ => None,
        }
    }

    /// `Name.isInaccessibleUserName`.
    fn is_inaccessible_user_name(&self) -> bool {
        for c in self.0.iter().rev() {
            match c {
                Comp::Str(s) => return s.contains('✝') || &**s == "_inaccessible",
                Comp::Num(_) => continue,
            }
        }
        false
    }

    /// `Name.hasMacroScopes`.
    pub fn has_macro_scopes(&self) -> bool {
        for c in self.0.iter().rev() {
            match c {
                Comp::Str(s) => return &**s == "_hyg",
                Comp::Num(_) => continue,
            }
        }
        false
    }

    /// `Name.toStringWithToken.maybePseudoSyntax`.
    fn maybe_pseudo_syntax(&self) -> bool {
        if self.0.len() == 1 && matches!(&self.0[0], Comp::Str(s) if &**s == "_") {
            return true;
        }
        match self.0.first() {
            Some(Comp::Str(s)) => s.starts_with('#') || s.starts_with('?'),
            _ => false,
        }
    }

    /// The name as Lean's C++ code prints it (`operator<<` on a `name`): its components joined with
    /// `.`, none escaped (`_@` stays bare where `Name.toString` writes `«_@»`), `[anonymous]` for the
    /// anonymous name. The interpreter's messages, ported from `ir_interpreter.cpp`, print names so.
    pub fn display_cpp(&self) -> String {
        self.to_string_escaped(false)
    }

    /// `Name.toString (escape := escape)`.
    pub fn to_string_escaped(&self, escape: bool) -> String {
        if self.0.is_empty() {
            return "[anonymous]".to_string();
        }
        let escape = escape
            && !self.is_inaccessible_user_name()
            && !self.has_macro_scopes()
            && !self.maybe_pseudo_syntax();
        let mut r = String::new();
        for (i, c) in self.0.iter().enumerate() {
            if i > 0 {
                r.push('.');
            }
            match c {
                Comp::Str(s) => {
                    if escape {
                        match escape_part(s) {
                            Some(e) => r.push_str(&e),
                            None => r.push_str(s),
                        }
                    } else {
                        r.push_str(s)
                    }
                }
                Comp::Num(n) => {
                    let _ = write!(r, "{n}");
                }
            }
        }
        r
    }

    /// `Name.hash`, the hash Lean caches in every name object: `mixHash` of the prefix's hash and
    /// the last component's (`String.hash`, or the number itself), from 1723 for `anonymous`.
    pub fn lean_hash(&self) -> u64 {
        self.0.iter().fold(1723, |h, c| {
            slean_base::hash::mix_hash(
                h,
                match c {
                    Comp::Str(s) => slean_base::hash::string_hash(s.as_bytes()),
                    Comp::Num(n) => *n,
                },
            )
        })
    }

    /// `Name.demangle?` (Lean.Compiler.NameMangling): the name whose mangling (`Name.mangle n ""`)
    /// is `s`, if any: `Name.demangle s`, checked by mangling it back.
    pub fn demangle(s: &str) -> Option<Name> {
        let chars: Vec<char> = s.chars().collect();
        let mut d = Demangler {
            s: &chars,
            comps: Vec::new(),
        };
        d.name_start(0)?;
        let n = Name::from_comps(d.comps);
        let mut back = String::with_capacity(s.len());
        mangle_aux(&n.0, &mut back);
        (back == s).then_some(n)
    }

    /// `Name.mangle pre`: the C symbol of this name with the given prefix (usually `l_`).
    pub fn mangle(&self, pre: &str) -> String {
        // Room for the usual symbol (a separator per component, few escapes): growing the string
        // a character at a time cost as much as mangling it.
        let len: usize = self
            .0
            .iter()
            .map(|c| match c {
                Comp::Str(s) => s.len() + 4,
                Comp::Num(_) => 8,
            })
            .sum();
        let mut r = String::with_capacity(pre.len() + len);
        r.push_str(pre);
        mangle_aux(&self.0, &mut r);
        r
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_string_escaped(true))
    }
}

fn is_letter_like(c: u32) -> bool {
    (0x3b1..=0x3c9).contains(&c) && c != 0x3bb
        || (0x391..=0x3A9).contains(&c) && c != 0x3A0 && c != 0x3A3
        || (0x3ca..=0x3fb).contains(&c)
        || (0x1f00..=0x1ffe).contains(&c)
        || (0x2100..=0x214f).contains(&c)
        || (0x1d49c..=0x1d59f).contains(&c)
        || (0x00c0..=0x00ff).contains(&c) && c != 0x00d7 && c != 0x00f7
        || (0x0100..=0x017f).contains(&c)
}

fn is_sub_script_alnum(c: u32) -> bool {
    (0x2080..=0x2089).contains(&c)
        || (0x2090..=0x209c).contains(&c)
        || (0x1d62..=0x1d6a).contains(&c)
        || c == 0x2c7c
}

fn is_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_letter_like(c as u32)
}

fn is_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || c == '_'
        || c == '\''
        || c == '!'
        || c == '?'
        || is_letter_like(c as u32)
        || is_sub_script_alnum(c as u32)
}

fn is_id_first_ascii(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

fn is_id_rest_ascii(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'\'' || c == b'!' || c == b'?'
}

fn needs_no_escape(s: &str) -> bool {
    let b = s.as_bytes();
    if is_id_first_ascii(b[0]) && b[1..].iter().all(|&c| is_id_rest_ascii(c)) {
        return true;
    }
    let mut cs = s.chars();
    let first = cs.next().unwrap();
    is_id_first(first) && cs.all(is_id_rest)
}

/// `Name.escapePart s (force := false)`.
fn escape_part(s: &str) -> Option<String> {
    if !s.is_empty() && needs_no_escape(s) {
        Some(s.to_string())
    } else if s.contains('»') {
        None
    } else {
        Some(format!("«{s}»"))
    }
}

/// `String.Internal.mangle`.
pub fn mangle_str(s: &str) -> String {
    let mut r = String::with_capacity(s.len());
    mangle_str_into(s, &mut r);
    r
}

/// The bytes `String.Internal.mangle` copies as they are: ASCII letters and digits (one table load
/// per byte instead of three range tests).
static PLAIN: [bool; 256] = {
    let mut t = [false; 256];
    let mut c = 0;
    while c < 256 {
        t[c] = (c as u8).is_ascii_alphanumeric();
        c += 1;
    }
    t
};

/// `String.Internal.mangle s`, appended to `r`. A component of letters and digits only (most of
/// them) is copied whole (spec 015 FR34: the interpreter mangles the name of every constant it
/// loads to look its symbol up).
fn mangle_str_into(s: &str, r: &mut String) {
    // Runs of letters and digits (ASCII: Lean's `Char.isAlpha`/`isDigit`) are found byte by byte
    // and copied whole; `_` doubles and any other character is escaped by its code point in
    // lowercase hexadecimal, written by hand (`write!` cost more than the rest of a symbol lookup;
    // decoding every character as one cost as much again as a byte test).
    let b = s.as_bytes();
    let (mut run, mut i) = (0, 0);
    while i < b.len() {
        let c = b[i];
        if PLAIN[c as usize] {
            i += 1;
            continue;
        }
        // `i` is at a character's first byte: every byte skipped so far was a whole character.
        r.push_str(&s[run..i]);
        if c == b'_' {
            r.push_str("__");
            i += 1;
            run = i;
            continue;
        }
        let ch = s[i..].chars().next().unwrap_or('\0');
        i += ch.len_utf8();
        run = i;
        let v = ch as u32;
        let (tag, digits) = match v {
            0..0x100 => ('x', 2),
            0x100..0x10000 => ('u', 4),
            _ => ('U', 8),
        };
        r.push('_');
        r.push(tag);
        for k in (0..digits).rev() {
            r.push(char::from(
                b"0123456789abcdef"[(v >> (4 * k)) as usize & 15],
            ));
        }
    }
    r.push_str(&s[run..]);
}

fn check_lower_hex(k: usize, s: &[u8]) -> bool {
    s.len() >= k
        && s[..k]
            .iter()
            .all(|&c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

/// `checkDisambiguation`: whether a mangled component could be confused with an escape.
fn check_disambiguation(s: &[u8]) -> bool {
    let mut i = 0;
    loop {
        match s.get(i) {
            None => return true,
            Some(b'_') => i += 1,
            Some(b'x') => return check_lower_hex(2, &s[i + 1..]),
            Some(b'u') => return check_lower_hex(4, &s[i + 1..]),
            Some(b'U') => return check_lower_hex(8, &s[i + 1..]),
            Some(c) if c.is_ascii_digit() => return true,
            Some(_) => return false,
        }
    }
}

fn need_disambiguation(prev: &[Comp], next: &str) -> bool {
    matches!(prev.last(), Some(Comp::Str(s)) if s.ends_with('_'))
        || check_disambiguation(next.as_bytes())
}

/// `Name.mangleAux`, appended to `r`: each component is mangled in place, and the disambiguating
/// `00` inserted before it when its mangled form needs one.
fn mangle_aux(n: &[Comp], r: &mut String) {
    let Some((last, init)) = n.split_last() else {
        return;
    };
    match last {
        Comp::Str(s) => {
            if init.is_empty() {
                let start = r.len();
                mangle_str_into(s, r);
                if check_disambiguation(&r.as_bytes()[start..]) {
                    r.insert_str(start, "00");
                }
            } else {
                mangle_aux(init, r);
                r.push('_');
                let start = r.len();
                mangle_str_into(s, r);
                if need_disambiguation(init, &r[start..]) {
                    r.insert_str(start, "00");
                }
            }
        }
        Comp::Num(i) => {
            if !init.is_empty() {
                mangle_aux(init, r);
                r.push('_');
            }
            // Written by hand, as the escapes are (every private name has one: `_private.M.0`).
            let mut digits = [0u8; 20];
            let (mut k, mut v) = (digits.len(), *i);
            loop {
                k -= 1;
                digits[k] = b'0' + (v % 10) as u8;
                v /= 10;
                if v == 0 {
                    break;
                }
            }
            r.push_str(std::str::from_utf8(&digits[k..]).unwrap_or("0"));
            r.push('_');
        }
    }
}

/// `Name.demangleAux` with its `decodeNum` and `nameStart` (Lean.Compiler.NameMangling, Lean
/// v4.36.0), over the characters `s` of a mangled name, adding the components it reads to
/// `comps`; `None` where a number does not fit in 64 bits (a component slean-ir cannot hold).
struct Demangler<'a> {
    s: &'a [char],
    comps: Vec<Comp>,
}

impl Demangler<'_> {
    fn push_str(&mut self, acc: String) {
        self.comps.push(Comp::Str(acc.into()));
    }

    /// `parseLowerHex? k s p 0`: `k` lowercase hexadecimal digits at `p`, and the position after.
    fn lower_hex(&self, k: usize, p: usize) -> Option<(usize, u32)> {
        let mut v = 0u32;
        for i in 0..k {
            let d = match *self.s.get(p + i)? {
                c @ '0'..='9' => c as u32 - 48,
                c @ 'a'..='f' => c as u32 - 87,
                _ => return None,
            };
            v = (v << 4) | d;
        }
        Some((p + k, v))
    }

    /// `demangleAux s p res acc ucount` (its tail calls as a loop).
    fn aux(&mut self, mut p: usize, mut acc: String, mut ucount: usize) -> Option<()> {
        let underscores = |n: usize| std::iter::repeat_n('_', n / 2);
        loop {
            let Some(&ch) = self.s.get(p) else {
                acc.extend(underscores(ucount));
                self.push_str(acc);
                return Some(());
            };
            p += 1;
            if ch == '_' {
                ucount += 1;
                continue;
            }
            if ucount % 2 == 0 {
                acc.extend(underscores(ucount));
                acc.push(ch);
                ucount = 0;
                continue;
            }
            if ch.is_ascii_digit() {
                let mut done = std::mem::take(&mut acc);
                done.extend(underscores(ucount));
                self.push_str(done);
                if ch == '0' && self.s.get(p) == Some(&'0') {
                    p += 1;
                    ucount = 0;
                    continue;
                }
                return self.decode_num(p, ch as u64 - 48);
            }
            let hex = match ch {
                'x' => self.lower_hex(2, p),
                'u' => self.lower_hex(4, p),
                'U' => self.lower_hex(8, p),
                _ => None,
            };
            if let Some((q, v)) = hex {
                acc.extend(underscores(ucount));
                // `Char.ofNat`: the null character for a value that is no character.
                acc.push(char::from_u32(v).unwrap_or('\0'));
                p = q;
                ucount = 0;
                continue;
            }
            let done = std::mem::take(&mut acc);
            self.push_str(done);
            acc.extend(underscores(ucount));
            acc.push(ch);
            ucount = 0;
        }
    }

    /// `decodeNum s p res n`: the digits of a numeric component, then the `_` after it and the
    /// separator before the next component.
    fn decode_num(&mut self, mut p: usize, mut n: u64) -> Option<()> {
        loop {
            let Some(&ch) = self.s.get(p) else {
                self.comps.push(Comp::Num(n));
                return Some(());
            };
            p += 1;
            if ch.is_ascii_digit() {
                n = n.checked_mul(10)?.checked_add(ch as u64 - 48)?;
                continue;
            }
            self.comps.push(Comp::Num(n));
            if p == self.s.len() {
                return Some(());
            }
            return self.name_start(p + 1);
        }
    }

    /// `nameStart s p res`.
    fn name_start(&mut self, mut p: usize) -> Option<()> {
        let Some(&ch) = self.s.get(p) else {
            return Some(());
        };
        p += 1;
        if ch.is_ascii_digit() {
            if ch == '0' && self.s.get(p) == Some(&'0') {
                return self.aux(p + 1, String::new(), 0);
            }
            return self.decode_num(p, ch as u64 - 48);
        }
        if ch == '_' {
            return self.aux(p, String::new(), 1);
        }
        self.aux(p, ch.to_string(), 0)
    }
}

/// `mkMangledBoxedName`: from the symbol of `n`, the symbol of `n._boxed`.
pub fn mangled_boxed_name(s: &str) -> String {
    if s.ends_with("__") {
        format!("{s}_00__boxed")
    } else {
        format!("{s}___boxed")
    }
}

/// `mkPackageSymbolPrefix`.
pub fn package_symbol_prefix(pkg: Option<&str>) -> String {
    match pkg {
        None => "l_".to_string(),
        Some(p) => format!("lp_{}_", mangle_str(p)),
    }
}

/// Which code of a module an initializer covers (`Lean.IRPhases`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IrPhases {
    Runtime,
    Comptime,
    All,
}

/// `mkModuleInitializationFunctionName`.
pub fn module_init_fn_name(module: &Name, pkg: Option<&str>, phases: IrPhases) -> String {
    let phase = match phases {
        IrPhases::Comptime => "meta_",
        IrPhases::Runtime => "runtime_",
        IrPhases::All => "",
    };
    let pre = match pkg {
        None => String::new(),
        Some(p) => format!("{}_", mangle_str(p)),
    };
    format!("{phase}initialize_{}", module.mangle(&pre))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 015 FR19: the interpreter's messages name a declaration as Lean's C++ `operator<<`
    /// does, unescaped: a hygienic `_@` component stays bare where `Name.toString` writes `«_@»`
    /// (perf-corpus-lake: verso-slides' "cannot evaluate code because '…' uses 'sorry'").
    #[test]
    fn names_display_as_cpp_does() {
        let n = Name::from_comps(vec![
            Comp::Str("Verso".into()),
            Comp::Str("_tmp".into()),
            Comp::Str("_@".into()),
            Comp::Str("VersoManual".into()),
            Comp::Str("_hyg".into()),
            Comp::Num(2278),
            Comp::Str("spec".into()),
        ]);
        assert_eq!(n.display_cpp(), "Verso._tmp._@.VersoManual._hyg.2278.spec");
        assert!(n.to_string().contains("«_@»"), "{n}");
        assert_eq!(Name::from_comps(vec![]).display_cpp(), "[anonymous]");
    }

    /// spec 002 FR5: `init!` names a computed constant by its printed name; a private one has a
    /// numeric component, and an escaped component holds dots.
    #[test]
    fn printed_names_parse_back() {
        let private = Name::from_dotted("_private.Lean.Parser.Term.Basic")
            .num(0)
            .str("Lean")
            .str("Parser")
            .str("binderDefaultM");
        assert_eq!(Name::parse_escaped(&private.to_string()), private);
        let escaped = Name::from_dotted("a").str("0").str("b.c").num(3);
        assert_eq!(Name::parse_escaped(&escaped.to_string()), escaped);
    }

    fn n(s: &str) -> Name {
        Name::from_dotted(s)
    }

    #[test]
    fn print() {
        assert_eq!(n("Lean.IR.declMapExt").to_string(), "Lean.IR.declMapExt");
        assert_eq!(Name::anonymous().to_string(), "[anonymous]");
        assert_eq!(n("a.b c").to_string(), "a.«b c»");
        assert_eq!(n("Nat.add").num(3).to_string(), "Nat.add.3");
        assert_eq!(n("x").str("").to_string(), "x.«»");
        assert_eq!(n("α.β₁").to_string(), "α.β₁");
        assert_eq!(n("_x.a✝").to_string(), "_x.a✝");
    }

    #[test]
    fn mangle() {
        assert_eq!(n("Lean.IR.declMapExt").mangle("l_"), "l_Lean_IR_declMapExt");
        assert_eq!(n("List.map").mangle("l_"), "l_List_map");
        assert_eq!(n("foo_bar").mangle("l_"), "l_foo__bar");
        assert_eq!(n("a").str("_private").mangle("l_"), "l_a___private");
        assert_eq!(
            n("_private.Init.Data").num(0).str("x").mangle("l_"),
            "l___private_Init_Data_0__x"
        );
        assert_eq!(n("x").str("1").mangle("l_"), "l_x_001");
        assert_eq!(n("1x").mangle("l_"), "l_001x");
        assert_eq!(n("a.b'").mangle("l_"), "l_a_b_x27");
        assert_eq!(n("α").mangle("l_"), "l_00_u03b1");
        assert_eq!(mangled_boxed_name("l_foo"), "l_foo___boxed");
        assert_eq!(mangled_boxed_name("l_foo__"), "l_foo___00__boxed");
        assert_eq!(
            module_init_fn_name(&n("Init.Data"), None, IrPhases::All),
            "initialize_Init_Data"
        );
        assert_eq!(
            module_init_fn_name(&n("Mathlib.Tactic"), Some("mathlib"), IrPhases::Comptime),
            "meta_initialize_mathlib_Mathlib_Tactic"
        );
    }

    /// `String.Internal.mangle` as Lean writes it, a character at a time (the reference for
    /// [`mangle_str_into`]).
    fn reference_mangle_str(s: &str) -> String {
        let mut r = String::new();
        for c in s.chars() {
            let v = c as u32;
            if c.is_ascii_alphanumeric() {
                r.push(c);
            } else if c == '_' {
                r.push_str("__");
            } else if v < 0x100 {
                let _ = write!(r, "_x{v:02x}");
            } else if v < 0x10000 {
                let _ = write!(r, "_u{v:04x}");
            } else {
                let _ = write!(r, "_U{v:08x}");
            }
        }
        r
    }

    /// `Name.mangleAux` as Lean writes it, one string per component (the reference for
    /// [`mangle_aux`], which mangles in place).
    fn reference_mangle(n: &[Comp]) -> String {
        let Some((last, init)) = n.split_last() else {
            return String::new();
        };
        match last {
            Comp::Str(s) => {
                let m = reference_mangle_str(s);
                if init.is_empty() {
                    if check_disambiguation(m.as_bytes()) {
                        format!("00{m}")
                    } else {
                        m
                    }
                } else {
                    let sep = if need_disambiguation(init, &m) {
                        "_00"
                    } else {
                        "_"
                    };
                    format!("{}{sep}{m}", reference_mangle(init))
                }
            }
            Comp::Num(i) if init.is_empty() => format!("{i}_"),
            Comp::Num(i) => format!("{}_{i}_", reference_mangle(init)),
        }
    }

    /// spec 015 FR34: mangling a name in place, a component of letters and digits copied whole,
    /// gives Lean's `Name.mangle`: every pair of components among escapes, underscores, digits,
    /// disambiguated starts, non-ASCII letters and numbers.
    #[test]
    fn mangling_in_place_matches_lean() {
        let comps = [
            Comp::Str("Lean".into()),
            Comp::Str("_closed_3".into()),
            Comp::Str("a_".into()),
            Comp::Str("x1".into()),
            Comp::Str("1x".into()),
            Comp::Str("_x41".into()),
            Comp::Str("u0041".into()),
            Comp::Str("U0001f600".into()),
            Comp::Str("\u{1f600}".into()),
            Comp::Str("\u{3b1}\u{2081}".into()),
            Comp::Str("a\u{271d}".into()),
            Comp::Str("b'".into()),
            Comp::Str("a.b c\u{ab}\u{7f}\u{100}\u{ffff}\u{10000}".into()),
            Comp::Str("".into()),
            Comp::Str("_".into()),
            Comp::Num(0),
            Comp::Num(42),
        ];
        for a in &comps {
            for b in &comps {
                for n in [vec![a.clone()], vec![a.clone(), b.clone()]] {
                    let name = Name::from_comps(n.clone());
                    assert_eq!(
                        name.mangle("l_"),
                        format!("l_{}", reference_mangle(&n)),
                        "{name:?}"
                    );
                }
            }
        }
    }

    /// spec 015 FR34: a mangled name demangles to the name it came from (`Name.demangle?`), every
    /// pair of components among escapes, underscores, digits, disambiguated starts, non-ASCII
    /// letters and numbers; a string no name mangles to is refused; `Lean.Shell`'s specializations
    /// of `IO.println` (which a program on `Lean` imports) demangle to names that mangle back.
    #[test]
    fn mangled_names_demangle_to_their_names() {
        let comps = [
            Comp::Str("Lean".into()),
            Comp::Str("_closed_3".into()),
            Comp::Str("a_".into()),
            Comp::Str("1x".into()),
            Comp::Str("_x41".into()),
            Comp::Str("\u{1f600}".into()),
            Comp::Str("\u{3b1}\u{2081}".into()),
            Comp::Str("b'".into()),
            Comp::Str("".into()),
            Comp::Str("_".into()),
            Comp::Str("__".into()),
            Comp::Num(0),
            Comp::Num(42),
        ];
        for a in &comps {
            for b in &comps {
                for c in [vec![a.clone()], vec![a.clone(), b.clone()]] {
                    let n = Name::from_comps(c);
                    assert_eq!(Name::demangle(&n.mangle("")).as_ref(), Some(&n), "{n:?}");
                }
            }
        }
        assert_eq!(Name::demangle(""), Some(Name::anonymous()));
        for bad in ["_x4", "a__b_", "_", "a.b", "99999999999999999999999_"] {
            let back = Name::demangle(bad).map(|n| n.mangle(""));
            assert!(back.is_none() || back.as_deref() == Some(bad), "{bad}");
        }
        for s in [
            "IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3",
            "IO_print___at___00IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3_spec__5",
        ] {
            let n = Name::demangle(s).expect(s);
            assert_eq!(n.mangle("l_"), format!("l_{s}"));
            assert_eq!(n.comps().first(), Some(&Comp::Str("IO".into())));
        }
    }

    /// spec 015 FR34: `Name.hash` as Lean caches it in name objects (Lean v4.36.0: `` `Nat.hash ``
    /// is `mixHash 1723 "Nat".hash`, a number component hashes as itself), 1723 for `anonymous`.
    #[test]
    fn names_hash_as_lean_does() {
        assert_eq!(Name::anonymous().lean_hash(), 1723);
        let nat = slean_base::hash::mix_hash(1723, 7337748955408223552);
        assert_eq!(n("Nat").lean_hash(), nat);
        assert_eq!(
            n("Nat").num(3).lean_hash(),
            slean_base::hash::mix_hash(nat, 3)
        );
        assert_eq!(
            n("Nat").str("add").lean_hash(),
            slean_base::hash::mix_hash(nat, slean_base::hash::string_hash(b"add"))
        );
    }
}
