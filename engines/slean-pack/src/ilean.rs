//! spec 017 DEC-10, FR62: the `.ilean` files of a pack's modules (Lean's index of each module's
//! declarations and references, the JSON `lean -i` writes) kept in the pack's `Ilean` section
//! instead of files of their own: just before `LakeTraces` and, like it, outside the pack's
//! content id. A module pack holds its module's (`lean -o M.slean -i M.ilean` writes no file); a
//! CDN install's package pack holds every package's, keyed as Lake's records are
//! (`<package>/lib/lean/A/B.ilean`, [`crate::lake_traces`]).
//!
//! Each `.ilean` is kept as a tree of values over one table of the section's strings, each string
//! once in the section (a package pack's modules share theirs, the references' keys, JSON of their
//! own, split into their two strings), from which the bytes `lean` wrote come back exactly
//! ([`Section::get`]); one that would not come back so is kept as its bytes. Mathlib's 8,713
//! `.ilean` files (280 MB of JSON) take 69 MB in one section.
//!
//! The bytes: [`MAGIC`], the number of strings and each string (its length, its bytes, most used
//! first), the number of `.ilean` files, then each one: its key's string number, its form (0: its
//! bytes, 1: its tree) and its payload's length and bytes. Numbers are LEB128.

use slean_olean::file::Version;
use std::collections::{BTreeMap, HashMap};

/// The section's first bytes (its layout's version in the last).
pub const MAGIC: [u8; 8] = *b"SLNILN01";

// ----- JSON as Lean writes it (`Json.compress`) -----

/// A JSON value as a reference's key is read ([`ref_ident`]): its strings and objects (their
/// fields in their order); any other value only checked.
enum Json {
    Str(String),
    Obj(Vec<(String, Json)>),
    Other,
}

struct Parser<'a> {
    s: &'a str,
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.s.as_bytes().get(self.at).copied()
    }

    fn eat(&mut self, c: u8) -> Option<()> {
        (self.peek()? == c).then(|| self.at += 1)
    }

    fn value(&mut self) -> Option<Json> {
        match self.peek()? {
            b'n' => self.word("null", Json::Other),
            b't' => self.word("true", Json::Other),
            b'f' => self.word("false", Json::Other),
            b'"' => self.string().map(Json::Str),
            b'[' => {
                self.at += 1;
                if self.eat(b']').is_some() {
                    return Some(Json::Other);
                }
                loop {
                    self.value()?;
                    if self.eat(b']').is_some() {
                        return Some(Json::Other);
                    }
                    self.eat(b',')?;
                }
            }
            b'{' => {
                self.at += 1;
                let mut entries = Vec::new();
                if self.eat(b'}').is_some() {
                    return Some(Json::Obj(entries));
                }
                loop {
                    let k = self.string()?;
                    self.eat(b':')?;
                    entries.push((k, self.value()?));
                    if self.eat(b'}').is_some() {
                        return Some(Json::Obj(entries));
                    }
                    self.eat(b',')?;
                }
            }
            _ => self.number(),
        }
    }

    fn word(&mut self, w: &str, v: Json) -> Option<Json> {
        self.s[self.at..].starts_with(w).then(|| {
            self.at += w.len();
            v
        })
    }

    fn number(&mut self) -> Option<Json> {
        self.number_text().map(|_| Json::Other)
    }

    fn number_text(&mut self) -> Option<&str> {
        let start = self.at;
        while self
            .peek()
            .is_some_and(|c| c.is_ascii_digit() || b"+-.eE".contains(&c))
        {
            self.at += 1;
        }
        let text = &self.s[start..self.at];
        (!text.is_empty()).then_some(text)
    }

    /// A string, its escapes read.
    fn string(&mut self) -> Option<String> {
        self.eat(b'"')?;
        let mut out = String::new();
        loop {
            let rest = &self.s[self.at..];
            let i = rest.find(['"', '\\'])?;
            out.push_str(&rest[..i]);
            self.at += i + 1;
            if rest.as_bytes()[i] == b'"' {
                return Some(out);
            }
            let c = self.peek()?;
            self.at += 1;
            match c {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\u{8}'),
                b'f' => out.push('\u{c}'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    let hi = self.hex4()?;
                    let c = if (0xd800..0xdc00).contains(&hi) {
                        self.eat(b'\\')?;
                        self.eat(b'u')?;
                        let lo = self.hex4()?;
                        char::from_u32(0x10000 + ((hi - 0xd800) << 10) + lo.checked_sub(0xdc00)?)?
                    } else {
                        char::from_u32(hi)?
                    };
                    out.push(c);
                }
                _ => return None,
            }
        }
    }

    fn hex4(&mut self) -> Option<u32> {
        let h = self.s.get(self.at..self.at + 4)?;
        self.at += 4;
        u32::from_str_radix(h, 16).ok()
    }
}

/// The natural number `text` writes, when it writes one as Lean writes it.
fn nat_of(text: &str) -> Option<u64> {
    let n: u64 = text.parse().ok()?;
    (n.to_string() == text).then_some(n)
}

fn parse(b: &[u8]) -> Option<Json> {
    let s = std::str::from_utf8(b).ok()?;
    let mut p = Parser { s, at: 0 };
    let v = p.value()?;
    (p.at == s.len()).then_some(v)
}

/// `s` as Lean's `Json.escape` writes it: `"`, `\`, newline and carriage return escaped by name,
/// the other characters below 0x20 as `\u00xx`, everything else as it is.
fn write_string(s: &str, out: &mut Vec<u8>) {
    out.push(b'"');
    let b = s.as_bytes();
    // Runs of bytes written as they are (UTF-8's other bytes are all 0x80 and above), then each
    // byte to escape.
    let mut from = 0;
    for (i, &c) in b.iter().enumerate() {
        if c >= 0x20 && c != b'"' && c != b'\\' {
            continue;
        }
        out.extend_from_slice(&b[from..i]);
        match c {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            c => {
                const HEX: &[u8; 16] = b"0123456789abcdef";
                out.extend_from_slice(b"\\u00");
                out.push(HEX[usize::from(c >> 4)]);
                out.push(HEX[usize::from(c & 15)]);
            }
        }
        from = i + 1;
    }
    out.extend_from_slice(&b[from..]);
    out.push(b'"');
}

/// `n` in decimal, as `Nat.repr` writes it.
fn write_nat(mut n: u64, out: &mut Vec<u8>) {
    let mut buf = [0u8; 20];
    let mut at = buf.len();
    loop {
        at -= 1;
        buf[at] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    out.extend_from_slice(&buf[at..]);
}

// ----- The references' keys -----

// A reference's key in an `.ilean` is its identifier's compressed JSON (`{"c":{"m":…,"n":…}}` for
// a constant, `{"f":{"i":…,"m":…}}` for a local): its tag and two strings.
const KEY: u8 = 0;
const KEY_CONST: u8 = 1;
const KEY_FVAR: u8 = 2;

/// The tag and two strings of a key that is a reference identifier's compressed JSON, when it
/// comes back as it is from them ([`ref_ident_text`]).
fn ref_ident(k: &str) -> Option<(u8, String, String)> {
    // The usual key: its two strings with nothing to unescape.
    let plain = |x: &str| !x.contains(['"', '\\']);
    for (tag, pre, mid) in [
        (KEY_CONST, r#"{"c":{"m":""#, r#"","n":""#),
        (KEY_FVAR, r#"{"f":{"i":""#, r#"","m":""#),
    ] {
        if let Some(rest) = k.strip_prefix(pre).and_then(|r| r.strip_suffix(r#""}}"#))
            && let Some((a, b)) = rest.split_once(mid)
            && plain(a)
            && plain(b)
        {
            return Some((tag, a.to_owned(), b.to_owned()));
        }
    }
    let Json::Obj(top) = parse(k.as_bytes())? else {
        return None;
    };
    let [(tag, Json::Obj(fields))] = &top[..] else {
        return None;
    };
    let (t, a, b) = match (tag.as_str(), &fields[..]) {
        ("c", [(m, Json::Str(a)), (n, Json::Str(b))]) if m == "m" && n == "n" => (KEY_CONST, a, b),
        ("f", [(i, Json::Str(a)), (m, Json::Str(b))]) if i == "i" && m == "m" => (KEY_FVAR, a, b),
        _ => return None,
    };
    (ref_ident_text(t, a, b) == k).then(|| (t, a.clone(), b.clone()))
}

/// The key a reference identifier's tag and two strings write.
fn ref_ident_text(tag: u8, a: &str, b: &str) -> String {
    let mut out = Vec::with_capacity(a.len() + b.len() + 24);
    write_ref_ident(tag, a, b, &mut out);
    String::from_utf8(out).expect("UTF-8 in, UTF-8 out")
}

/// [`ref_ident_text`], written to `out`.
fn write_ref_ident(tag: u8, a: &str, b: &str, out: &mut Vec<u8>) {
    let (open, mid): (&[u8], &[u8]) = if tag == KEY_CONST {
        (br#"{"c":{"m":"#, br#","n":"#)
    } else {
        (br#"{"f":{"i":"#, br#","m":"#)
    };
    out.extend_from_slice(open);
    write_string(a, out);
    out.extend_from_slice(mid);
    write_string(b, out);
    out.extend_from_slice(b"}}");
}

// ----- The trees -----

// Value tags.
const NULL: u8 = 0;
const FALSE: u8 = 1;
const TRUE: u8 = 2;
const NAT: u8 = 3;
const NUM: u8 = 4;
const STR: u8 = 5;
const ARR: u8 = 6;
const OBJ: u8 = 7;
/// An array of natural numbers only (the `.ilean` positions).
const NATS: u8 = 8;
/// An array of ranges only (a reference's usages): each four positions, and its parent
/// declaration's name or none (`[l₁, c₁, l₂, c₂]`, `[l₁, c₁, l₂, c₂, "parent"]`). Each range: a flags
/// byte ([`ONE_LINE`], [`PARENT`], [`SAME_PARENT`]), its first line as a difference from the range
/// before's (zigzag), its first column, then its length when on one line, else its last line and
/// column, and its parent's string when it has one other than the one before's.
const RANGES: u8 = 9;
/// A range on one line (`l₂ = l₁`, `c₂ ≥ c₁`).
const ONE_LINE: u8 = 1;
/// A range with its parent declaration's name.
const PARENT: u8 = 2;
/// Its parent is the last one an earlier range of the array had.
const SAME_PARENT: u8 = 4;

/// A range's four positions and its parent's string, when `n` is one ([`RANGES`]).
fn range_of(n: &Node) -> Option<([u64; 4], Option<u32>)> {
    let Node::Arr(a) = n else { return None };
    let nat = |i: usize| match a.get(i)? {
        Node::Nat(v) => Some(*v),
        _ => None,
    };
    let four = [nat(0)?, nat(1)?, nat(2)?, nat(3)?];
    match &a[4..] {
        [] => Some((four, None)),
        [Node::Str(p)] => Some((four, Some(*p))),
        _ => None,
    }
}

fn zigzag(d: u64) -> u64 {
    let d = d as i64;
    ((d << 1) ^ (d >> 63)) as u64
}

fn unzigzag(z: u64) -> u64 {
    ((z >> 1) as i64 ^ -((z & 1) as i64)) as u64
}

/// The ranges of a [`RANGES`] array, each to `f` with its parent (string `i` of the section:
/// `string(i)`).
fn read_ranges<'a>(
    r: &mut Reader<'_>,
    string: impl Fn(usize) -> Option<&'a str>,
    mut f: impl FnMut([u64; 4], Option<&'a str>) -> Option<()>,
) -> Option<()> {
    let n = r.varint()?;
    let (mut line, mut parent) = (0u64, None);
    for _ in 0..n {
        let flags = r.byte()?;
        if flags & !(ONE_LINE | PARENT | SAME_PARENT) != 0 {
            return None;
        }
        let l1 = line.wrapping_add(unzigzag(r.varint()?));
        let c1 = r.varint()?;
        let (l2, c2) = if flags & ONE_LINE != 0 {
            (l1, c1.checked_add(r.varint()?)?)
        } else {
            (r.varint()?, r.varint()?)
        };
        let p = match (flags & PARENT != 0, flags & SAME_PARENT != 0) {
            (false, false) => None,
            (true, false) => Some(string(usize::try_from(r.varint()?).ok()?)?),
            (true, true) => Some(parent?),
            (false, true) => return None,
        };
        if p.is_some() {
            parent = p;
        }
        f([l1, c1, l2, c2], p)?;
        line = l1;
    }
    Some(())
}

fn put_varint(out: &mut Vec<u8>, mut n: u64) {
    while n >= 0x80 {
        out.push((n as u8) | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn byte(&mut self) -> Option<u8> {
        let c = *self.b.get(self.at)?;
        self.at += 1;
        Some(c)
    }

    fn varint(&mut self) -> Option<u64> {
        let mut n = 0u64;
        for shift in (0..64).step_by(7) {
            let c = self.byte()?;
            n |= u64::from(c & 0x7f) << shift;
            if c < 0x80 {
                return Some(n);
            }
        }
        None
    }

    fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let b = self.b.get(self.at..self.at.checked_add(len)?)?;
        self.at += len;
        Some(b)
    }
}

/// An object key: a string, or a reference identifier's two strings, as numbers in its tree's
/// strings.
enum Key {
    Plain(u32),
    Ref(u8, u32, u32),
}

/// A value whose strings are numbers in its tree's strings.
enum Node {
    Null,
    Bool(bool),
    Nat(u64),
    Num(u32),
    Str(u32),
    Arr(Vec<Node>),
    Obj(Vec<(Key, Node)>),
}

/// One `.ilean` parsed, and its strings (each once) with how often it holds each.
struct Parsed {
    root: Node,
    strings: Vec<String>,
    counts: Vec<u64>,
}

/// An `.ilean` parsed for [`encode_prepared`] (none: not JSON), on any thread.
pub struct Prepared(Option<Parsed>);

/// `json` parsed for [`encode_prepared`]: straight into its tree, each string kept once.
pub fn prepare(json: &[u8]) -> Prepared {
    let Ok(s) = std::str::from_utf8(json) else {
        return Prepared(None);
    };
    let mut p = Direct {
        p: Parser { s, at: 0 },
        ids: HashMap::new(),
        strings: Vec::new(),
        counts: Vec::new(),
    };
    let root = p.value().filter(|_| p.p.at == s.len());
    Prepared(root.map(|root| Parsed {
        root,
        strings: p.strings.into_iter().map(|x| x.into_owned()).collect(),
        counts: p.counts,
    }))
}

/// [`prepare`]'s parser: [`Parser`]'s grammar, building [`Node`]s.
struct Direct<'a> {
    p: Parser<'a>,
    ids: HashMap<std::borrow::Cow<'a, str>, u32>,
    strings: Vec<std::borrow::Cow<'a, str>>,
    counts: Vec<u64>,
}

impl<'a> Direct<'a> {
    fn keep(&mut self, x: std::borrow::Cow<'a, str>) -> u32 {
        if let Some(&i) = self.ids.get(&x) {
            self.counts[i as usize] += 1;
            return i;
        }
        let i = self.strings.len() as u32;
        self.strings.push(x.clone());
        self.counts.push(1);
        self.ids.insert(x, i);
        i
    }

    /// A string: borrowed when it has no escape.
    fn string(&mut self) -> Option<std::borrow::Cow<'a, str>> {
        let s = self.p.s;
        let rest = s.get(self.p.at..)?.strip_prefix('"')?;
        let i = rest.find(['"', '\\'])?;
        if rest.as_bytes()[i] == b'"' {
            self.p.at += i + 2;
            return Some(std::borrow::Cow::Borrowed(&rest[..i]));
        }
        self.p.string().map(std::borrow::Cow::Owned)
    }

    fn value(&mut self) -> Option<Node> {
        match self.p.peek()? {
            b'n' => self.word("null", Node::Null),
            b't' => self.word("true", Node::Bool(true)),
            b'f' => self.word("false", Node::Bool(false)),
            b'"' => {
                let x = self.string()?;
                Some(Node::Str(self.keep(x)))
            }
            b'[' => {
                self.p.at += 1;
                let mut items = Vec::new();
                if self.p.eat(b']').is_some() {
                    return Some(Node::Arr(items));
                }
                loop {
                    items.push(self.value()?);
                    if self.p.eat(b']').is_some() {
                        return Some(Node::Arr(items));
                    }
                    self.p.eat(b',')?;
                }
            }
            b'{' => {
                self.p.at += 1;
                let mut entries = Vec::new();
                if self.p.eat(b'}').is_some() {
                    return Some(Node::Obj(entries));
                }
                loop {
                    let k = self.string()?;
                    let key = match ref_ident(&k) {
                        Some((tag, a, b)) => {
                            let a = self.keep(std::borrow::Cow::Owned(a));
                            let b = self.keep(std::borrow::Cow::Owned(b));
                            Key::Ref(tag, a, b)
                        }
                        None => Key::Plain(self.keep(k)),
                    };
                    self.p.eat(b':')?;
                    entries.push((key, self.value()?));
                    if self.p.eat(b'}').is_some() {
                        return Some(Node::Obj(entries));
                    }
                    self.p.eat(b',')?;
                }
            }
            _ => {
                let s = self.p.s;
                let start = self.p.at;
                self.p.number_text()?;
                let text = &s[start..self.p.at];
                Some(match nat_of(text) {
                    Some(n) => Node::Nat(n),
                    None => Node::Num(self.keep(std::borrow::Cow::Borrowed(text))),
                })
            }
        }
    }

    fn word(&mut self, w: &str, v: Node) -> Option<Node> {
        self.p.s[self.p.at..].starts_with(w).then(|| {
            self.p.at += w.len();
            v
        })
    }
}

/// `v` encoded, its tree's string `i` numbered `ids[i]` in the section.
fn encode_value(v: &Node, ids: &[u64], out: &mut Vec<u8>) {
    let id = |i: &u32| ids[*i as usize];
    match v {
        Node::Null => out.push(NULL),
        Node::Bool(false) => out.push(FALSE),
        Node::Bool(true) => out.push(TRUE),
        Node::Nat(n) => {
            out.push(NAT);
            put_varint(out, *n);
        }
        Node::Num(t) => {
            out.push(NUM);
            put_varint(out, id(t));
        }
        Node::Str(x) => {
            out.push(STR);
            put_varint(out, id(x));
        }
        Node::Arr(items)
            if !items.is_empty() && items.iter().all(|x| matches!(x, Node::Nat(_))) =>
        {
            out.push(NATS);
            put_varint(out, items.len() as u64);
            for x in items {
                if let Node::Nat(n) = x {
                    put_varint(out, *n);
                }
            }
        }
        Node::Arr(items) if !items.is_empty() && items.iter().all(|x| range_of(x).is_some()) => {
            out.push(RANGES);
            put_varint(out, items.len() as u64);
            let (mut line, mut parent) = (0u64, None);
            for x in items {
                let (n, p) = range_of(x).expect("a range");
                let one_line = n[2] == n[0] && n[3] >= n[1];
                let same = p.is_some() && p == parent;
                out.push(
                    if one_line { ONE_LINE } else { 0 }
                        | if p.is_some() { PARENT } else { 0 }
                        | if same { SAME_PARENT } else { 0 },
                );
                put_varint(out, zigzag(n[0].wrapping_sub(line)));
                put_varint(out, n[1]);
                if one_line {
                    put_varint(out, n[3] - n[1]);
                } else {
                    put_varint(out, n[2]);
                    put_varint(out, n[3]);
                }
                if let Some(p) = p {
                    if !same {
                        put_varint(out, id(&p));
                    }
                    parent = Some(p);
                }
                line = n[0];
            }
        }
        Node::Arr(items) => {
            out.push(ARR);
            put_varint(out, items.len() as u64);
            for x in items {
                encode_value(x, ids, out);
            }
        }
        Node::Obj(entries) => {
            out.push(OBJ);
            put_varint(out, entries.len() as u64);
            for (k, x) in entries {
                match k {
                    Key::Ref(tag, a, b) => {
                        out.push(*tag);
                        put_varint(out, id(a));
                        put_varint(out, id(b));
                    }
                    Key::Plain(k) => {
                        out.push(KEY);
                        put_varint(out, id(k));
                    }
                }
                encode_value(x, ids, out);
            }
        }
    }
}

/// A section's strings, by number.
trait Strings {
    fn at(&self, i: usize) -> Option<&str>;
}

impl Strings for [String] {
    fn at(&self, i: usize) -> Option<&str> {
        self.get(i).map(String::as_str)
    }
}

/// The strings of a section's bytes, by their place in them (none copied: [`open_owned`]).
struct Spans<'a> {
    bytes: &'a [u8],
    spans: &'a [(usize, usize)],
}

impl Strings for Spans<'_> {
    fn at(&self, i: usize) -> Option<&str> {
        let (at, len) = *self.spans.get(i)?;
        std::str::from_utf8(self.bytes.get(at..at + len)?).ok()
    }
}

fn decode_value<S: Strings + ?Sized>(
    r: &mut Reader<'_>,
    strings: &S,
    out: &mut Vec<u8>,
) -> Option<()> {
    let s = |r: &mut Reader<'_>| -> Option<&str> { strings.at(usize::try_from(r.varint()?).ok()?) };
    match r.byte()? {
        NULL => out.extend_from_slice(b"null"),
        FALSE => out.extend_from_slice(b"false"),
        TRUE => out.extend_from_slice(b"true"),
        NAT => write_nat(r.varint()?, out),
        NUM => out.extend_from_slice(s(r)?.as_bytes()),
        STR => write_string(s(r)?, out),
        NATS => {
            out.push(b'[');
            for i in 0..r.varint()? {
                if i > 0 {
                    out.push(b',');
                }
                write_nat(r.varint()?, out);
            }
            out.push(b']');
        }
        ARR => {
            out.push(b'[');
            for i in 0..r.varint()? {
                if i > 0 {
                    out.push(b',');
                }
                decode_value(r, strings, out)?;
            }
            out.push(b']');
        }
        RANGES => {
            out.push(b'[');
            let mut first = true;
            read_ranges(
                r,
                |i| strings.at(i),
                |n, p| {
                    if !first {
                        out.push(b',');
                    }
                    first = false;
                    out.push(b'[');
                    for (i, v) in n.iter().enumerate() {
                        if i > 0 {
                            out.push(b',');
                        }
                        write_nat(*v, out);
                    }
                    if let Some(p) = p {
                        out.push(b',');
                        write_string(p, out);
                    }
                    out.push(b']');
                    Some(())
                },
            )?;
            out.push(b']');
        }
        OBJ => {
            out.push(b'{');
            for i in 0..r.varint()? {
                if i > 0 {
                    out.push(b',');
                }
                match r.byte()? {
                    KEY => write_string(s(r)?, out),
                    tag @ (KEY_CONST | KEY_FVAR) => {
                        let a = s(r)?;
                        let b = s(r)?;
                        let mut key = Vec::with_capacity(a.len() + b.len() + 24);
                        write_ref_ident(tag, a, b, &mut key);
                        write_string(std::str::from_utf8(&key).ok()?, out);
                    }
                    _ => return None,
                }
                out.push(b':');
                decode_value(r, strings, out)?;
            }
            out.push(b'}');
        }
        _ => return None,
    }
    Some(())
}

/// spec 031 FR118: a held `.ilean` as its tree, for a reader that builds its own objects from it
/// without JSON text (the language server's `Ilean`: `Json.parse` and `fromJson?` were 8.9 s of
/// its 11.2 s references load on a Mathlib workspace). Objects keep their fields in their order.
pub enum Tree<'a> {
    Null,
    Bool(bool),
    Nat(u64),
    /// Any other number, as written.
    Num(&'a str),
    Str(&'a str),
    /// An array of natural numbers only (the positions).
    Nats(Vec<u64>),
    Arr(Vec<Tree<'a>>),
    Obj(Vec<(TreeKey<'a>, Tree<'a>)>),
}

/// An object's key in a [`Tree`]: a string, or a reference identifier (`{"c":{"m":…,"n":…}}`,
/// `{"f":{"i":…,"m":…}}` as `lean` writes it) as its two strings.
pub enum TreeKey<'a> {
    Str(&'a str),
    Const { module: &'a str, name: &'a str },
    Fvar { id: &'a str, module: &'a str },
}

fn tree_value<'a>(r: &mut Reader<'a>, strings: &Spans<'a>) -> Option<Tree<'a>> {
    let s = |r: &mut Reader<'a>| -> Option<&'a str> {
        let (at, len) = *strings.spans.get(usize::try_from(r.varint()?).ok()?)?;
        std::str::from_utf8(strings.bytes.get(at..at + len)?).ok()
    };
    Some(match r.byte()? {
        NULL => Tree::Null,
        FALSE => Tree::Bool(false),
        TRUE => Tree::Bool(true),
        NAT => Tree::Nat(r.varint()?),
        NUM => Tree::Num(s(r)?),
        STR => Tree::Str(s(r)?),
        NATS => {
            let n = r.varint()?;
            let mut v = Vec::with_capacity(usize::try_from(n.min(1 << 20)).ok()?);
            for _ in 0..n {
                v.push(r.varint()?);
            }
            Tree::Nats(v)
        }
        ARR => {
            let n = r.varint()?;
            let mut v = Vec::with_capacity(usize::try_from(n.min(1 << 20)).ok()?);
            for _ in 0..n {
                v.push(tree_value(r, strings)?);
            }
            Tree::Arr(v)
        }
        RANGES => {
            let mut v = Vec::new();
            let at = |i: usize| {
                let (at, len) = *strings.spans.get(i)?;
                std::str::from_utf8(strings.bytes.get(at..at + len)?).ok()
            };
            read_ranges(r, at, |n, p| {
                v.push(match p {
                    None => Tree::Nats(n.to_vec()),
                    Some(p) => Tree::Arr(vec![
                        Tree::Nat(n[0]),
                        Tree::Nat(n[1]),
                        Tree::Nat(n[2]),
                        Tree::Nat(n[3]),
                        Tree::Str(p),
                    ]),
                });
                Some(())
            })?;
            Tree::Arr(v)
        }
        OBJ => {
            let n = r.varint()?;
            let mut v = Vec::with_capacity(usize::try_from(n.min(1 << 20)).ok()?);
            for _ in 0..n {
                let k = match r.byte()? {
                    KEY => TreeKey::Str(s(r)?),
                    KEY_CONST => TreeKey::Const {
                        module: s(r)?,
                        name: s(r)?,
                    },
                    KEY_FVAR => TreeKey::Fvar {
                        id: s(r)?,
                        module: s(r)?,
                    },
                    _ => return None,
                };
                v.push((k, tree_value(r, strings)?));
            }
            Tree::Obj(v)
        }
        _ => return None,
    })
}

/// `f` over `items`, an item each on the threads the process's budget lends (spec 010 FR58), the
/// results in order (each item dropped on the thread that took it).
fn par_map<T: Send, R: Send>(items: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    let items: Vec<slean_base::sync::Mutex<Option<T>>> = items
        .into_iter()
        .map(|t| slean_base::sync::Mutex::new(Some(t)))
        .collect();
    slean_base::concurrency::par_map(items.len(), |k| {
        f(items[k]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
            .expect("each item taken once"))
    })
}

/// The section bytes holding `ileans` (key → the `.ilean`'s bytes): each parsed, its tree encoded
/// and checked to come back byte for byte (else its bytes kept), on the machine's threads.
pub fn encode(ileans: &BTreeMap<String, Vec<u8>>) -> Vec<u8> {
    let items: Vec<(&String, &Vec<u8>)> = ileans.iter().collect();
    let prepared = par_map(items.clone(), |(_, json)| prepare(json));
    encode_prepared(
        items
            .into_iter()
            .zip(prepared)
            .map(|((k, json), p)| (k.clone(), json.clone(), p))
            .collect(),
    )
}

/// The section bytes holding the `.ilean` files `items` (key, bytes, [`prepare`]d), in key order.
pub fn encode_prepared(mut items: Vec<(String, Vec<u8>, Prepared)>) -> Vec<u8> {
    items.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    items.dedup_by(|a, b| a.0 == b.0);
    let trees: Vec<Option<Parsed>> = items.iter_mut().map(|(_, _, p)| p.0.take()).collect();
    let items: Vec<(&String, &Vec<u8>)> = items.iter().map(|(k, j, _)| (k, j)).collect();
    // The table: the most used strings first (the shortest numbers), then by their bytes.
    let mut counts: HashMap<&str, u64> = HashMap::new();
    for (k, _) in &items {
        *counts.entry(k.as_str()).or_default() += 1;
    }
    for t in trees.iter().flatten() {
        for (x, n) in t.strings.iter().zip(&t.counts) {
            *counts.entry(x.as_str()).or_default() += n;
        }
    }
    let mut table: Vec<(&str, u64)> = counts.into_iter().collect();
    table.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    let ids: HashMap<&str, u64> = table
        .iter()
        .enumerate()
        .map(|(i, (s, _))| (*s, i as u64))
        .collect();
    let owned: Vec<String> = table.iter().map(|(s, _)| s.to_string()).collect();
    let remaps: Vec<Option<Vec<u64>>> = trees
        .iter()
        .map(|t| {
            t.as_ref()
                .map(|t| t.strings.iter().map(|x| ids[x.as_str()]).collect())
        })
        .collect();
    let key_ids: Vec<u64> = items.iter().map(|(k, _)| ids[k.as_str()]).collect();
    drop(ids);
    drop(table);
    let jobs: Vec<(&Vec<u8>, Option<(Node, Vec<u64>)>)> = items
        .iter()
        .zip(trees.into_iter().zip(remaps))
        .map(|((_, json), (tree, remap))| (*json, tree.zip(remap).map(|(t, r)| (t.root, r))))
        .collect();
    let payloads: Vec<(u8, Vec<u8>)> = par_map(jobs, |(json, tree)| {
        if let Some((root, remap)) = tree {
            let mut out = Vec::new();
            encode_value(&root, &remap, &mut out);
            let mut back = Vec::with_capacity(json.len());
            let mut r = Reader { b: &out, at: 0 };
            let ok = decode_value(&mut r, owned.as_slice(), &mut back).is_some()
                && r.at == out.len()
                && back == *json;
            if ok {
                return (1, out);
            }
        }
        (0, json.to_vec())
    });
    let mut out = Vec::with_capacity(payloads.iter().map(|(_, p)| p.len() + 8).sum::<usize>());
    out.extend_from_slice(&MAGIC);
    put_varint(&mut out, owned.len() as u64);
    for s in &owned {
        put_varint(&mut out, s.len() as u64);
        out.extend_from_slice(s.as_bytes());
    }
    put_varint(&mut out, key_ids.len() as u64);
    for (key, (mode, payload)) in key_ids.into_iter().zip(payloads) {
        put_varint(&mut out, key);
        out.push(mode);
        put_varint(&mut out, payload.len() as u64);
        out.extend_from_slice(&payload);
    }
    out
}

/// A section read: its bytes, its strings' and each `.ilean`'s place in them (opening one copies
/// only the keys: a Mathlib package pack's section opens in milliseconds).
pub struct Section {
    bytes: Bytes,
    /// Each string's offset and length in `bytes` (checked UTF-8).
    spans: Vec<(usize, usize)>,
    /// Key → (form, payload's range in `bytes`).
    entries: BTreeMap<String, (u8, std::ops::Range<usize>)>,
}

/// A section's bytes: read into memory, or a range of the pack file's mapping ([`held_of`]).
enum Bytes {
    Owned(Vec<u8>),
    Mapped(
        std::sync::Arc<slean_olean::archive::ReadOnlyMap>,
        std::ops::Range<usize>,
    ),
}

impl std::ops::Deref for Bytes {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Bytes::Owned(b) => b,
            Bytes::Mapped(m, r) => &m[r.clone()],
        }
    }
}

/// The section bytes `b` read (none: not a section of this layout, or cut short).
pub fn open(b: &[u8]) -> Option<Section> {
    open_owned(b.to_vec())
}

/// [`open`], the bytes kept.
pub fn open_owned(bytes: Vec<u8>) -> Option<Section> {
    open_bytes(Bytes::Owned(bytes))
}

/// [`open`] of the bytes `range` of the mapping `map`, kept mapped.
fn open_mapped(
    map: std::sync::Arc<slean_olean::archive::ReadOnlyMap>,
    range: std::ops::Range<usize>,
) -> Option<Section> {
    open_bytes(Bytes::Mapped(map, range))
}

fn open_bytes(bytes: Bytes) -> Option<Section> {
    let mut r = Reader { b: &bytes, at: 0 };
    if r.take(8)? != MAGIC {
        return None;
    }
    let n = r.varint()?;
    let mut spans = Vec::with_capacity(usize::try_from(n.min(1 << 24)).ok()?);
    for _ in 0..n {
        let len = usize::try_from(r.varint()?).ok()?;
        let at = r.at;
        std::str::from_utf8(r.take(len)?).ok()?;
        spans.push((at, len));
    }
    let mut entries = BTreeMap::new();
    for _ in 0..r.varint()? {
        let i = usize::try_from(r.varint()?).ok()?;
        let key = Spans {
            bytes: &bytes,
            spans: &spans,
        }
        .at(i)?
        .to_owned();
        let mode = r.byte()?;
        let len = usize::try_from(r.varint()?).ok()?;
        let at = r.at;
        r.take(len)?;
        entries.insert(key, (mode, at..at + len));
    }
    let complete = r.at == bytes.len();
    complete.then_some(Section {
        bytes,
        spans,
        entries,
    })
}

impl Section {
    /// Whether the section's bytes are the pack file's mapping ([`held_of`]).
    #[cfg(test)]
    fn mapped(&self) -> bool {
        matches!(self.bytes, Bytes::Mapped(..))
    }

    /// The keys of the `.ilean` files the section holds, in order.
    pub fn keys(&self) -> impl Iterator<Item = &str> {
        self.entries.keys().map(String::as_str)
    }

    /// Whether the section holds an `.ilean` at `key`.
    pub fn contains(&self, key: &str) -> bool {
        self.entries.contains_key(key)
    }

    /// The bytes of the `.ilean` at `key`, as `lean` wrote them.
    pub fn get(&self, key: &str) -> Option<Vec<u8>> {
        let (mode, range) = self.entries.get(key)?;
        let payload = self.bytes.get(range.clone())?;
        match mode {
            0 => Some(payload.to_vec()),
            1 => {
                let mut out = Vec::with_capacity(payload.len() * 4);
                let mut r = Reader { b: payload, at: 0 };
                let strings = Spans {
                    bytes: &self.bytes[..],
                    spans: &self.spans,
                };
                decode_value(&mut r, &strings, &mut out)?;
                (r.at == payload.len()).then_some(out)
            }
            _ => None,
        }
    }
}

impl Section {
    /// The tree of the `.ilean` at `key` (none for one kept as its bytes: [`Section::get`]).
    pub fn tree(&self, key: &str) -> Option<Tree<'_>> {
        let (mode, range) = self.entries.get(key)?;
        if *mode != 1 {
            return None;
        }
        let mut r = Reader {
            b: self.bytes.get(range.clone())?,
            at: 0,
        };
        let strings = Spans {
            bytes: &self.bytes[..],
            spans: &self.spans,
        };
        let t = tree_value(&mut r, &strings)?;
        (r.at == range.len()).then_some(t)
    }
}

/// `f` of the tree of the `.ilean` text `json` (a file of its own), parsed by [`prepare`]'s parser
/// for a reader that builds its own objects from it ([`Tree`]); none when it is not JSON.
pub fn with_text_tree<R>(json: &[u8], f: impl FnOnce(Tree<'_>) -> R) -> Option<R> {
    let parsed = prepare(json).0?;
    fn tree<'a>(n: &Node, strings: &'a [String]) -> Option<Tree<'a>> {
        let s = |i: &u32| strings.get(*i as usize).map(String::as_str);
        Some(match n {
            Node::Null => Tree::Null,
            Node::Bool(b) => Tree::Bool(*b),
            Node::Nat(n) => Tree::Nat(*n),
            Node::Num(i) => Tree::Num(s(i)?),
            Node::Str(i) => Tree::Str(s(i)?),
            // As the section keeps it: an array of naturals only, as its numbers.
            Node::Arr(items)
                if !items.is_empty() && items.iter().all(|x| matches!(x, Node::Nat(_))) =>
            {
                Tree::Nats(
                    items
                        .iter()
                        .filter_map(|x| match x {
                            Node::Nat(n) => Some(*n),
                            _ => None,
                        })
                        .collect(),
                )
            }
            Node::Arr(items) => Tree::Arr(
                items
                    .iter()
                    .map(|x| tree(x, strings))
                    .collect::<Option<_>>()?,
            ),
            Node::Obj(entries) => Tree::Obj(
                entries
                    .iter()
                    .map(|(k, v)| {
                        let k = match k {
                            Key::Plain(i) => TreeKey::Str(s(i)?),
                            Key::Ref(KEY_CONST, a, b) => TreeKey::Const {
                                module: s(a)?,
                                name: s(b)?,
                            },
                            Key::Ref(_, a, b) => TreeKey::Fvar {
                                id: s(a)?,
                                module: s(b)?,
                            },
                        };
                        Some((k, tree(v, strings)?))
                    })
                    .collect::<Option<_>>()?,
            ),
        })
    }
    tree(&parsed.root, &parsed.strings).map(f)
}

/// The bytes of the `.ilean` at `key` in the section bytes `b`.
pub fn decode_one(b: &[u8], key: &str) -> Option<Vec<u8>> {
    open(b)?.get(key)
}

/// The `Ilean` section of a module pack holding `json`, its own `.ilean` (under the module's
/// name).
pub fn module_section(module: &str, json: &[u8]) -> crate::write::Section {
    let mut one = BTreeMap::new();
    one.insert(module.to_owned(), json.to_vec());
    crate::write::Section {
        kind: crate::format::SectionKind::Ilean,
        level: 0,
        rows: 1,
        bytes: encode(&one),
    }
}

/// spec 017 FR62, spec 035 FR8: the raw pack `raw` with `ileans` (each `.ilean`'s key and bytes) in
/// its `Ilean` section, last (outside its content id) in place of any trailing sections it had: a
/// toolchain's core pack holds its modules' `.ilean` files so, keyed by their paths under its
/// `lib/lean` (`Init/Prelude.ilean`), with no file of their own.
pub fn with_ileans(raw: &[u8], ileans: &BTreeMap<String, Vec<u8>>) -> Result<Vec<u8>, String> {
    let section = encode(ileans);
    let rows = open(&section).map_or(0, |s| s.keys().count() as u64);
    crate::cdn::install::with_trailing(raw, &[(crate::format::SectionKind::Ilean, rows, &section)])
}

// ----- The `.ilean` files of a build, by the pack holding them -----

type HeldCell = Option<std::sync::Arc<Section>>;

/// The `Ilean` sections read so far, by pack path, with the version of the file they were read from
/// (read by a build's every job: Lake asks about each module's `.ilean` six times).
static HELD: slean_base::sync::RwLock<Option<HashMap<std::path::PathBuf, (Version, HeldCell)>>> =
    slean_base::sync::RwLock::new(None);

/// The least `Ilean` section kept mapped rather than read ([`held_of`]): a package pack's.
const MAPPED_SECTION_MIN: usize = 32 << 20;

fn held_of(pack: &std::path::Path) -> HeldCell {
    let version = slean_olean::file::open(pack).ok()?.number();
    let cached = || {
        HELD.read()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .and_then(|m| {
                m.get(pack)
                    .filter(|(v, _)| *v == version)
                    .map(|(_, c)| c.clone())
            })
    };
    if let Some(c) = cached() {
        return c;
    }
    // One reader at a time: a build's jobs ask for a package pack's at once.
    static LOADING: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
    let _one = LOADING.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(c) = cached() {
        return c;
    }
    // A package pack's section (Mathlib's: 450 MB) is mapped; a module pack's, which a build may
    // fill in place (`fill_slot`), is read.
    let kind = crate::format::SectionKind::Ilean;
    let cell = match crate::lake_traces::map_slot(pack, kind) {
        Some((map, range)) if range.len() >= MAPPED_SECTION_MIN => open_mapped(map, range),
        _ => crate::lake_traces::read_slot(pack, kind).and_then(open_owned),
    }
    .map(std::sync::Arc::new);
    HELD.write()
        .unwrap_or_else(|e| e.into_inner())
        .get_or_insert_with(HashMap::new)
        .insert(pack.to_path_buf(), (version, cell.clone()));
    cell
}

fn is_ilean_path(rel: &str) -> bool {
    rel.ends_with(".ilean")
}

/// Whether the `Ilean` section of the pack at `pack` is a core pack's ([`with_ileans`]): its keys
/// are paths of `.ilean` files, where a module pack's is its module's name.
fn holds_paths(pack: &std::path::Path) -> bool {
    held_of(pack).is_some_and(|s| s.keys().next().is_some_and(is_ilean_path))
}

/// The toolchain's core pack holding the `.ilean` at `path` and its key there (spec 035 FR8):
/// `lib/lean/core.slean` in a directory above it, keyed by `path` under that directory.
fn core_place(path: &std::path::Path) -> Option<(std::path::PathBuf, String)> {
    for dir in path.ancestors().skip(1) {
        let core = dir.join(crate::install::CORE);
        if std::fs::metadata(&core).is_ok_and(|m| m.is_file()) && holds_paths(&core) {
            let rel = path.strip_prefix(dir).ok()?;
            let key = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            return held_of(&core)
                .is_some_and(|s| s.contains(&key))
                .then_some((core, key));
        }
    }
    None
}

/// The pack that would hold the `.ilean` at `path` and its key there (none: a module pack's own),
/// where its module is one's (`crate::held::own_by`'s order): the module's own `.slean` beside it
/// (`lean -o M.slean -i M.ilean`, whatever the build directory is called: Lean's library built from
/// source has its own), else the toolchain's core pack above it when that holds it ([`core_place`]),
/// else, in a package's build directory, the first package pack of [`crate::lake_traces::packs_of`]
/// that exists.
fn place(path: &std::path::Path) -> Option<(std::path::PathBuf, Option<String>)> {
    use crate::held::Own;
    use crate::lake_traces::Holder;
    if !is_ilean_path(path.to_str()?) {
        return None;
    }
    // (Not observed: Lake's own look at the module's files is.)
    match crate::held::own_of(&path.with_extension("olean")) {
        Own::Pack(own) => return Some((own, None)),
        Own::Apart | Own::Other(_) => return None,
        Own::Unsaid => {}
    }
    if let Some((core, key)) = core_place(path) {
        return Some((core, Some(key)));
    }
    let (build, pkg, rel) = crate::lake_traces::split_if(path, is_ilean_path)?;
    let module = crate::lake_traces::module_of(&rel)?;
    crate::lake_traces::packs_of(&build, module)
        .into_iter()
        .find_map(|h| match h {
            Holder::Package(pack) if std::fs::metadata(&pack).is_ok() => {
                Some((pack, Some(format!("{pkg}/{rel}"))))
            }
            _ => None,
        })
}

/// The bytes of the `.ilean` at `path` when a pack holds its module's (spec 031 FR118): as `lean`
/// wrote them.
pub fn get(path: &std::path::Path) -> Option<Vec<u8>> {
    let (pack, key) = place(path)?;
    let section = held_of(&pack)?;
    match key {
        Some(k) => section.get(&k),
        None => {
            let first = section.keys().next()?.to_owned();
            section.get(&first)
        }
    }
}

/// `f` of the tree of the `.ilean` at `path` when a pack holds its module's (spec 031 FR118), for a
/// reader that builds its own objects from it ([`Tree`]); none when no pack holds it or it is kept
/// as its bytes.
pub fn with_tree<R>(path: &std::path::Path, f: impl FnOnce(Tree<'_>) -> R) -> Option<R> {
    let (pack, key) = place(path)?;
    let section = held_of(&pack)?;
    let key = match key {
        Some(k) => k,
        None => section.keys().next()?.to_owned(),
    };
    section.tree(&key).map(f)
}

/// Whether a pack holds the `.ilean` at `path`.
pub fn held(path: &std::path::Path) -> bool {
    holder(path).is_some()
}

/// The pack holding the `.ilean` at `path`, when one does.
pub fn holder(path: &std::path::Path) -> Option<std::path::PathBuf> {
    let (pack, key) = place(path)?;
    let section = held_of(&pack)?;
    let has = match key {
        Some(k) => section.contains(&k),
        None => section.keys().next().is_some(),
    };
    has.then_some(pack)
}

/// The `.ilean` the module pack at `pack` holds (its own), as `lean` wrote it.
pub fn of_module_pack(pack: &std::path::Path) -> Option<Vec<u8>> {
    let section = held_of(pack)?;
    let first = section.keys().next()?.to_owned();
    section.get(&first)
}

/// The `.ilean` files the packs under `dir` hold, at the paths `lean` would have written them: a
/// module pack's own, a toolchain core pack's (spec 035 FR8: each at its key under the pack's
/// directory), and a package pack's of its package but those of modules with a pack of their own
/// (spec 031 FR118: the language server lists them).
pub fn under(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut packs = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if e.file_type().is_ok_and(|t| t.is_dir()) {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "slean") {
                packs.push(p);
            }
        }
    }
    let mut out = std::collections::BTreeSet::new();
    for p in &packs {
        if p.file_name().is_some_and(|n| n == crate::install::CORE)
            && holds_paths(p)
            && let (Some(section), Some(lib)) = (held_of(p), p.parent())
        {
            for k in section.keys() {
                out.insert(lib.join(k));
            }
            continue;
        }
        let package = p
            .file_name()
            .is_some_and(|n| n == crate::cdn::install::PACK_FILE);
        if !package {
            if held_of(p).is_some_and(|s| s.keys().next().is_some()) {
                out.insert(p.with_extension("ilean"));
            }
            continue;
        }
        let Some((build, pkg, _)) =
            crate::lake_traces::split_if(&p.with_file_name("x.ilean"), is_ilean_path)
        else {
            continue;
        };
        let Some(section) = held_of(p) else {
            continue;
        };
        let prefix = format!("{pkg}/");
        for k in section.keys() {
            if let Some(rel) = k.strip_prefix(&prefix) {
                let path = build.join(rel);
                // A module with a pack of its own: its `.ilean` is that one's.
                if !path.with_extension("slean").exists() {
                    out.insert(path);
                }
            }
        }
    }
    out.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR62: every `.ilean` comes back from the section byte for byte: as a tree when its
    /// JSON is Lean's (the references' keys split into their two strings, every string kept once
    /// in the section), else as its bytes (a string escaped as Lean does not, bytes not JSON).
    /// spec 017 FR62: a reference's usages are kept as ranges ([`RANGES`]): lines as differences
    /// (down as well as up), one-line ranges as lengths, others with their last line and column,
    /// a parent named once while the next ranges keep it, and ranges without one; each comes back
    /// byte for byte, as a tree too.
    #[test]
    fn ranges_keep_lines_lengths_and_parents() {
        let json = br#"{"references":{"{\"c\":{\"m\":\"M\",\"n\":\"x\"}}":{"definition":[9,0,9,1],"usages":[[12,4,12,9,"M.f"],[12,20,12,21,"M.f"],[3,0,5,2,"M.f"],[40,1,40,2],[41,0,41,7,"M.g"],[41,8,41,9,"M.f"]]}}}"#.to_vec();
        let mut one = BTreeMap::new();
        one.insert("lib/lean/M.ilean".to_string(), json.clone());
        let bytes = encode(&one);
        let s = open(&bytes).unwrap();
        assert_eq!(s.entries["lib/lean/M.ilean"].0, 1, "its tree");
        assert_eq!(s.get("lib/lean/M.ilean").unwrap(), json);
        let (_, range) = &s.entries["lib/lean/M.ilean"];
        assert!(s.bytes[range.clone()].contains(&RANGES));
        let usages = match s.tree("lib/lean/M.ilean").unwrap() {
            Tree::Obj(f) => match &f[0].1 {
                Tree::Obj(refs) => match &refs[0].1 {
                    Tree::Obj(info) => match &info[1].1 {
                        Tree::Arr(u) => u.len(),
                        _ => 0,
                    },
                    _ => 0,
                },
                _ => 0,
            },
            _ => 0,
        };
        assert_eq!(usages, 6);
    }

    #[test]
    fn ileans_come_back_byte_for_byte() {
        let a = r#"{"decls":{"Lib.A.f":[1,4,1,5,1,0,1,25]},"directImports":[["Init",false,false,true]],"module":"Lib.A","references":{"{\"c\":{\"m\":\"Init.Prelude\",\"n\":\"Nat\"}}":{"definition":null,"usages":[[1,8,1,11],[2,3,2,6,"Lib.A.f"]]},"{\"f\":{\"i\":\"_uniq.12\",\"m\":\"Lib.A\"}}":{"definition":[3,1,3,2],"usages":[]},"{\"c\":{\"m\":\"Lib.A\",\"n\":\"we \\\"quote\\\"\"}}":{"definition":null,"usages":[[4,0,4,1]]}},"version":5}"#.as_bytes().to_vec();
        let b = r#"{"module":"Lib.B","uni":"λ x, ∀ é ✓","esc":"a\nb\rc\u0001d\\e\"f","num":-1.5e3,"nums":[0,1,128,16384],"empty":[],"obj":{},"t":true,"f":false,"n":null}"#.as_bytes().to_vec();
        let odd = b"{\"tab\":\"\\t\"}".to_vec();
        let junk = b"not json".to_vec();
        let mut ileans = BTreeMap::new();
        ileans.insert("lib/lean/Lib/A.ilean".to_string(), a.clone());
        ileans.insert("lib/lean/Lib/B.ilean".to_string(), b.clone());
        ileans.insert("lib/lean/Odd.ilean".to_string(), odd.clone());
        ileans.insert("lib/lean/Junk.ilean".to_string(), junk.clone());
        let bytes = encode(&ileans);
        let s = open(&bytes).unwrap();
        assert_eq!(
            s.keys().collect::<Vec<_>>(),
            [
                "lib/lean/Junk.ilean",
                "lib/lean/Lib/A.ilean",
                "lib/lean/Lib/B.ilean",
                "lib/lean/Odd.ilean"
            ]
        );
        for (k, json) in &ileans {
            assert_eq!(&s.get(k).unwrap(), json, "{k}");
        }
        assert_eq!(s.entries["lib/lean/Lib/A.ilean"].0, 1, "its tree");
        assert_eq!(s.entries["lib/lean/Lib/B.ilean"].0, 1, "its tree");
        assert_eq!(s.entries["lib/lean/Odd.ilean"].0, 0, "its bytes (`\\t`)");
        assert_eq!(s.entries["lib/lean/Junk.ilean"].0, 0, "its bytes");
        let strings = Spans {
            bytes: &s.bytes,
            spans: &s.spans,
        };
        let strings: Vec<&str> = (0..s.spans.len()).filter_map(|i| strings.at(i)).collect();
        assert!(
            strings.contains(&"Init.Prelude")
                && strings.contains(&"_uniq.12")
                && !strings
                    .iter()
                    .any(|x| x.contains("\"c\"") || x.contains("\"f\"")),
            "the references' keys split: {strings:?}"
        );
        assert_eq!(decode_one(&bytes, "lib/lean/Lib/A.ilean").unwrap(), a);
        assert!(decode_one(&bytes, "missing").is_none());
        assert!(open(&bytes[..bytes.len() - 1]).is_none(), "cut short");
    }

    /// spec 011 FR33: a module's `.ilean` is what its pack holds now, whose length and modification time are those of
    /// the pack before. Red first: it was the one before's.
    #[test]
    fn an_ilean_is_the_one_its_pack_holds_now() {
        let d = std::env::temp_dir().join(format!("slean-ilean-now-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("dep/.lake/build/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let pack = |json: &[u8]| {
            let sections = [
                module_section("A", json),
                crate::lake_traces::slot_section(),
            ];
            crate::write::to_bytes(crate::format::Profile::Module, "t", &sections).0
        };
        let (first, second) = (br#"{"module":"One"}"#, br#"{"module":"Two"}"#);
        let own = lib.join("A.slean");
        std::fs::write(&own, pack(first)).unwrap();
        let ilean = lib.join("A.ilean");
        assert_eq!(get(&ilean).as_deref(), Some(&first[..]));
        slean_test_env::store_over(&own, &pack(second));
        assert_eq!(get(&ilean).as_deref(), Some(&second[..]));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR62, spec 031 FR118: a module's `.ilean` is read from its own `.slean` when it has
    /// one, else from its package's CDN pack (under the package's name); the packs under a
    /// directory list them at the paths `lean` would have written them.
    #[test]
    fn ileans_are_read_from_the_pack_holding_their_module() {
        use crate::format::SectionKind;
        let d = std::env::temp_dir().join(format!("slean-pack-ileans-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("ws/.lake/packages/dep/.lake/build/lib/lean");
        std::fs::create_dir_all(lib.join("A")).unwrap();
        let str_section = || crate::write::Section {
            kind: SectionKind::Str,
            level: 0,
            rows: 1,
            bytes: vec![7u8; 10],
        };
        // A package pack with its slots, its `Ilean` one filled as a CDN install fills it.
        let bare = crate::write::to_bytes(crate::format::Profile::Package, "t", &[str_section()]).0;
        let package = lib.join(crate::cdn::install::PACK_FILE);
        crate::lake_traces::write_with_slots(&bare, &package).unwrap();
        let (b, c) = (
            br#"{"module":"A.B"}"#.to_vec(),
            br#"{"module":"A.C"}"#.to_vec(),
        );
        let mut all = BTreeMap::new();
        all.insert("dep/lib/lean/A/B.ilean".to_string(), b.clone());
        all.insert("dep/lib/lean/A/C.ilean".to_string(), c.clone());
        all.insert("other/lib/lean/X.ilean".to_string(), b"{}".to_vec());
        crate::lake_traces::fill_slot(&package, SectionKind::Ilean, &encode(&all), 3).unwrap();
        assert_eq!(get(&lib.join("A/B.ilean")), Some(b.clone()));
        assert!(held(&lib.join("A/C.ilean")) && !held(&lib.join("A/D.ilean")));
        assert_eq!(holder(&lib.join("A/C.ilean")), Some(package.clone()));
        // Built here: its own `.slean` holds its `.ilean`.
        let own = crate::write::to_bytes(
            crate::format::Profile::Module,
            "t",
            &[
                str_section(),
                module_section("A.B", br#"{"module":"A.B","own":true}"#),
                crate::lake_traces::slot_section(),
            ],
        )
        .0;
        std::fs::write(lib.join("A/B.slean"), own).unwrap();
        assert_eq!(
            get(&lib.join("A/B.ilean")).unwrap(),
            br#"{"module":"A.B","own":true}"#
        );
        assert_eq!(
            of_module_pack(&lib.join("A/B.slean")).unwrap(),
            br#"{"module":"A.B","own":true}"#
        );
        assert_eq!(
            under(&d.join("ws")),
            [lib.join("A/B.ilean"), lib.join("A/C.ilean")]
        );
        assert_eq!(get(&lib.join("A/C.ilean")), Some(c));
        // Its tree, for a reader that builds its own objects (the language server's `Ilean`).
        let module = with_tree(&lib.join("A/C.ilean"), |t| match t {
            Tree::Obj(fields) => fields.iter().find_map(|(k, v)| match (k, v) {
                (TreeKey::Str("module"), Tree::Str(m)) => Some(m.to_string()),
                _ => None,
            }),
            _ => None,
        });
        assert_eq!(module, Some(Some("A.C".to_string())));
        // A build directory of another name (Lean's library built from source: `build`): the
        // module's own `.slean` beside its `.ilean` holds it.
        let other = d.join("library/build/lib/lean/Init");
        std::fs::create_dir_all(&other).unwrap();
        std::fs::copy(lib.join("A/B.slean"), other.join("Prelude.slean")).unwrap();
        assert_eq!(
            get(&other.join("Prelude.ilean")).unwrap(),
            br#"{"module":"A.B","own":true}"#
        );
        assert!(held(&other.join("Prelude.ilean")) && !held(&other.join("Core.ilean")));
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR62: a package pack's large `Ilean` section is kept mapped from the pack file, not
    /// read into the process's heap (Mathlib's, 450 MB, was held by every lake build), and its
    /// `.ilean` files read from it as from a section read; a module pack's small one is read.
    #[test]
    fn a_large_ilean_section_is_kept_mapped() {
        use crate::format::SectionKind;
        let d = std::env::temp_dir().join(format!("slean-pack-mapped-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("ws/.lake/packages/dep/.lake/build/lib/lean");
        std::fs::create_dir_all(lib.join("A")).unwrap();
        let str_section = crate::write::Section {
            kind: SectionKind::Str,
            level: 0,
            rows: 1,
            bytes: vec![7u8; 10],
        };
        let bare = crate::write::to_bytes(crate::format::Profile::Package, "t", &[str_section]).0;
        let package = lib.join(crate::cdn::install::PACK_FILE);
        crate::lake_traces::write_with_slots(&bare, &package).unwrap();
        let big = format!(
            r#"{{"module":"A.B","pad":"{}"}}"#,
            "x".repeat(MAPPED_SECTION_MIN)
        );
        let mut all = BTreeMap::new();
        all.insert(
            "dep/lib/lean/A/B.ilean".to_string(),
            big.clone().into_bytes(),
        );
        crate::lake_traces::fill_slot(&package, SectionKind::Ilean, &encode(&all), 1).unwrap();
        let section = held_of(&package).expect("the package pack's section");
        assert!(
            section.mapped(),
            "a section of {} bytes is mapped",
            big.len()
        );
        assert_eq!(get(&lib.join("A/B.ilean")), Some(big.into_bytes()));
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 017 FR62, spec 031 FR118, spec 035 FR8: a toolchain's core pack holds its modules'
    /// `.ilean` files in its `Ilean` section, keyed by their paths under its `lib/lean`, with no
    /// file of their own: each is read at the path `lean` would have written it (a module of the
    /// top level's and a nested one's), the packs under the directory list them, and a path the
    /// core does not hold is not held. A module pack named `core` is a module pack.
    #[test]
    fn a_toolchains_core_pack_holds_its_modules_ileans() {
        use crate::format::SectionKind;
        let d = std::env::temp_dir().join(format!("slean-pack-core-ileans-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("tc/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let str_section = || crate::write::Section {
            kind: SectionKind::Str,
            level: 0,
            rows: 1,
            bytes: vec![7u8; 10],
        };
        let bare = crate::write::to_bytes(crate::format::Profile::Package, "t", &[str_section()]).0;
        let (init, prelude) = (
            br#"{"module":"Init"}"#.to_vec(),
            br#"{"module":"Init.Prelude"}"#.to_vec(),
        );
        let mut ileans = BTreeMap::new();
        ileans.insert("Init.ilean".to_string(), init.clone());
        ileans.insert("Init/Prelude.ilean".to_string(), prelude.clone());
        let core = with_ileans(&bare, &ileans).unwrap();
        // The content id is the pack's without its `.ilean` files.
        let (a, b) = (
            crate::raw::Pack::open(std::sync::Arc::new(bare.clone())).unwrap(),
            crate::raw::Pack::open(std::sync::Arc::new(core.clone())).unwrap(),
        );
        assert_eq!(a.content_id, b.content_id);
        std::fs::write(lib.join(crate::install::CORE), &core).unwrap();
        assert_eq!(get(&lib.join("Init.ilean")), Some(init));
        assert_eq!(get(&lib.join("Init/Prelude.ilean")), Some(prelude));
        assert!(held(&lib.join("Init/Prelude.ilean")) && !held(&lib.join("Init/Core.ilean")));
        assert_eq!(
            holder(&lib.join("Init.ilean")),
            Some(lib.join(crate::install::CORE))
        );
        // (In path order: `Init/…` before `Init.ilean`.)
        assert_eq!(
            under(&lib),
            [lib.join("Init/Prelude.ilean"), lib.join("Init.ilean")]
        );
        // A package's module named `core`: its pack is its own module's, never another's holder.
        let ws = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(ws.join("A")).unwrap();
        let module = crate::write::to_bytes(
            crate::format::Profile::Module,
            "t",
            &[
                str_section(),
                module_section("core", br#"{"module":"core"}"#),
                crate::lake_traces::slot_section(),
            ],
        )
        .0;
        std::fs::write(ws.join(crate::install::CORE), module).unwrap();
        assert!(!held(&ws.join("A/B.ilean")));
        assert_eq!(
            get(&ws.join("core.ilean")).unwrap(),
            br#"{"module":"core"}"#
        );
        assert_eq!(under(&ws), [ws.join("core.ilean")]);
        let _ = std::fs::remove_dir_all(d);
    }
}
