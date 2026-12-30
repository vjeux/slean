//! spec 017 DEC-10, FR62: the `.ilean` files of a pack's modules (Lean's index of each module's
//! declarations and references, the JSON `lean -i` writes) kept in the pack
//! instead of files of their own. A module pack holds its module's (`lean -o M.slean -i M.ilean` writes no file); a
//! CDN install's package pack holds every package's.
//!
//! Each `.ilean` is kept as a tree of values over one table of all their strings, each string
//! once (a package pack's modules share theirs, the references' keys, JSON of their
//! own, split into their two strings), from which the bytes `lean` wrote come back exactly
//! ([`get`]); one that would not come back so is kept as its bytes. In a file they're rows of two tables
//! ([`crate::form::layout::Table::Ilean`], [`crate::form::layout::Table::IleanStr`]).

use crate::form::read::Form;
use crate::raw::Pack;
use slean_base::json::{self, JResult, P, Value};
use slean_base::part::Part;
use std::borrow::Cow;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

// ----- JSON as Lean writes it (`Json.compress`) -----

/// The natural number `text` writes, when it writes one as Lean writes it.
fn nat_of(text: &str) -> Option<u64> {
    let n: u64 = text.parse().ok()?;
    (n.to_string() == text).then_some(n)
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
    let key = json::Tree::of(k).ok()?;
    let (tag, a, b) = match (key.get("c"), key.get("f")) {
        (Some(c), _) => (KEY_CONST, c.get("m")?, c.get("n")?),
        (_, Some(f)) => (KEY_FVAR, f.get("i")?, f.get("m")?),
        _ => return None,
    };
    let (a, b) = (a.as_str()?, b.as_str()?);
    (ref_ident_text(tag, a, b) == k).then(|| (tag, a.to_owned(), b.to_owned()))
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
    json::string(a, out);
    out.extend_from_slice(mid);
    json::string(b, out);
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

    /// How many of `n` things there can be in what's left, each of which has a byte at least.
    fn at_most(&self, n: u64) -> usize {
        let left = self.b.len() - self.at;
        usize::try_from(n).map_or(left, |n| n.min(left))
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

/// One `.ilean` parsed, and its strings, each once.
struct Parsed {
    root: Node,
    strings: Vec<String>,
}

/// How many arrays and objects are inside of each other at most in an `.ilean` that's kept as a tree. (Those that `lean` writes have five; one that somebody else
/// wrote, with more than this, is kept as its bytes.) So whoever goes through a tree needs little of the stack.
const DEEPEST: usize = 32;

/// `json` parsed straight into its tree; `None` where it's no JSON.
fn parsed(json: &[u8]) -> Option<Parsed> {
    let s = std::str::from_utf8(json).ok()?;
    let mut p = Direct {
        s,
        p: P::of_text(s, 0),
        ids: HashMap::new(),
        strings: Vec::new(),
    };
    let root = p.value(DEEPEST).ok().filter(|_| p.p.at_end())?;
    let strings = p.strings.into_iter().map(|x| x.into_owned()).collect();
    Some(Parsed { root, strings })
}

/// [`parsed`]'s reader: what Lean's parser reads, as [`Node`]s.
struct Direct<'a> {
    s: &'a str,
    p: P<'a>,
    ids: HashMap<Cow<'a, str>, u32>,
    strings: Vec<Cow<'a, str>>,
}

impl<'a> Direct<'a> {
    fn keep(&mut self, x: Cow<'a, str>) -> u32 {
        if let Some(&i) = self.ids.get(&x) {
            return i;
        }
        let i = self.strings.len() as u32;
        self.strings.push(x.clone());
        self.ids.insert(x, i);
        i
    }

    /// The value there, which is at most `deep` arrays and objects deep.
    fn value(&mut self, deep: usize) -> JResult<Node> {
        self.p.ws();
        let from = self.p.i;
        Ok(match self.p.value()? {
            Value::Null => Node::Null,
            Value::Bool(b) => Node::Bool(b),
            Value::Text(x) => Node::Str(self.keep(x)),
            Value::Number(_) => {
                let text = &self.s[from..self.p.i];
                match nat_of(text) {
                    Some(n) => Node::Nat(n),
                    None => Node::Num(self.keep(Cow::Borrowed(text))),
                }
            }
            Value::Array(_) | Value::Object(_) if deep == 0 => {
                return self.p.err("too deep for a tree");
            }
            Value::Array(mut a) => {
                let mut items = Vec::new();
                while a.next(&mut self.p)? {
                    items.push(self.value(deep - 1)?);
                }
                Node::Arr(items)
            }
            Value::Object(mut o) => {
                let mut entries = Vec::new();
                while let Some(k) = o.next_key(&mut self.p)? {
                    let key = match ref_ident(&k) {
                        Some((tag, a, b)) => {
                            let a = self.keep(Cow::Owned(a));
                            let b = self.keep(Cow::Owned(b));
                            Key::Ref(tag, a, b)
                        }
                        None => Key::Plain(self.keep(k)),
                    };
                    entries.push((key, self.value(deep - 1)?));
                }
                Node::Obj(entries)
            }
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

/// The trees' strings, by number.
trait Strings<'a> {
    fn at(&self, i: usize) -> Option<&'a str>;
}

impl<'a> Strings<'a> for &'a [String] {
    fn at(&self, i: usize) -> Option<&'a str> {
        self.get(i).map(String::as_str)
    }
}

/// Those of a file of the one form.
impl<'a> Strings<'a> for &'a Form {
    fn at(&self, i: usize) -> Option<&'a str> {
        self.ilean_string(i)
    }
}

/// Writes the value there, which is at most `deep` arrays and objects deep.
fn decode_value<'a>(
    r: &mut Reader<'_>,
    strings: &impl Strings<'a>,
    deep: usize,
    out: &mut Vec<u8>,
) -> Option<()> {
    let s = |r: &mut Reader<'_>| strings.at(usize::try_from(r.varint()?).ok()?);
    match r.byte()? {
        NULL => out.extend_from_slice(b"null"),
        FALSE => out.extend_from_slice(b"false"),
        TRUE => out.extend_from_slice(b"true"),
        NAT => write_nat(r.varint()?, out),
        NUM => out.extend_from_slice(s(r)?.as_bytes()),
        STR => json::string(s(r)?, out),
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
            let deep = deep.checked_sub(1)?;
            out.push(b'[');
            for i in 0..r.varint()? {
                if i > 0 {
                    out.push(b',');
                }
                decode_value(r, strings, deep, out)?;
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
                        json::string(p, out);
                    }
                    out.push(b']');
                    Some(())
                },
            )?;
            out.push(b']');
        }
        OBJ => {
            let deep = deep.checked_sub(1)?;
            out.push(b'{');
            for i in 0..r.varint()? {
                if i > 0 {
                    out.push(b',');
                }
                match r.byte()? {
                    KEY => json::string(s(r)?, out),
                    tag @ (KEY_CONST | KEY_FVAR) => {
                        let a = s(r)?;
                        let b = s(r)?;
                        let mut key = Vec::with_capacity(a.len() + b.len() + 24);
                        write_ref_ident(tag, a, b, &mut key);
                        json::string(std::str::from_utf8(&key).ok()?, out);
                    }
                    _ => return None,
                }
                out.push(b':');
                decode_value(r, strings, deep, out)?;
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

/// The value there, which is at most `deep` arrays and objects deep.
fn tree_value<'a>(r: &mut Reader<'a>, strings: &impl Strings<'a>, deep: usize) -> Option<Tree<'a>> {
    let s = |r: &mut Reader<'a>| strings.at(usize::try_from(r.varint()?).ok()?);
    Some(match r.byte()? {
        NULL => Tree::Null,
        FALSE => Tree::Bool(false),
        TRUE => Tree::Bool(true),
        NAT => Tree::Nat(r.varint()?),
        NUM => Tree::Num(s(r)?),
        STR => Tree::Str(s(r)?),
        NATS => {
            let n = r.varint()?;
            let mut v = Vec::with_capacity(r.at_most(n));
            for _ in 0..n {
                v.push(r.varint()?);
            }
            Tree::Nats(v)
        }
        ARR => {
            let (n, deep) = (r.varint()?, deep.checked_sub(1)?);
            let mut v = Vec::with_capacity(r.at_most(n));
            for _ in 0..n {
                v.push(tree_value(r, strings, deep)?);
            }
            Tree::Arr(v)
        }
        RANGES => {
            let mut v = Vec::new();
            read_ranges(
                r,
                |i| strings.at(i),
                |n, p| {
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
                },
            )?;
            Tree::Arr(v)
        }
        OBJ => {
            let (n, deep) = (r.varint()?, deep.checked_sub(1)?);
            let mut v = Vec::with_capacity(r.at_most(n));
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
                v.push((k, tree_value(r, strings, deep)?));
            }
            Tree::Obj(v)
        }
        _ => return None,
    })
}

// ----- Those of a file's modules, while it's made -----

/// An `.ilean` in the form that a file has it in: its form (0: its bytes, 1: its tree), and with that its bytes, in which a string is its number among `strings`.
struct Encoded {
    form: u8,
    bytes: Vec<u8>,
    strings: Vec<String>,
}

/// `json`, as a file has it: as a tree where that gives back just these bytes, else as they are.
fn encoded(json: &[u8]) -> Encoded {
    let tree = || {
        let Parsed { root, strings } = parsed(json)?;
        let ids: Vec<u64> = (0..strings.len() as u64).collect();
        let (mut bytes, mut back) = (Vec::new(), Vec::with_capacity(json.len()));
        encode_value(&root, &ids, &mut bytes);
        let mut r = Reader { b: &bytes, at: 0 };
        decode_value(&mut r, &strings.as_slice(), DEEPEST, &mut back)?;
        let form = 1;
        (r.at == bytes.len() && back == json).then_some(Encoded {
            form,
            bytes,
            strings,
        })
    };
    tree().unwrap_or_else(|| Encoded {
        form: 0,
        bytes: json.to_vec(),
        strings: Vec::new(),
    })
}

/// The value there once more, which is at most `deep` arrays and objects deep, each string's number as `new` has it.
fn renumber(
    r: &mut Reader<'_>,
    new: &mut impl FnMut(u64) -> Option<u64>,
    deep: usize,
    out: &mut Vec<u8>,
) -> Option<()> {
    let tag = r.byte()?;
    out.push(tag);
    let count = |r: &mut Reader<'_>, out: &mut Vec<u8>| {
        let n = r.varint()?;
        put_varint(out, n);
        Some(n)
    };
    match tag {
        NULL | FALSE | TRUE => {}
        NAT => _ = count(r, out)?,
        NUM | STR => put_varint(out, new(r.varint()?)?),
        NATS => {
            for _ in 0..count(r, out)? {
                count(r, out)?;
            }
        }
        ARR => {
            let deep = deep.checked_sub(1)?;
            for _ in 0..count(r, out)? {
                renumber(r, new, deep, out)?;
            }
        }
        RANGES => {
            for _ in 0..count(r, out)? {
                let flags = r.byte()?;
                out.push(flags);
                // (its first line and column, then how long it is, or its last line and column)
                for _ in 0..if flags & ONE_LINE != 0 { 3 } else { 4 } {
                    count(r, out)?;
                }
                if flags & (PARENT | SAME_PARENT) == PARENT {
                    put_varint(out, new(r.varint()?)?);
                }
            }
        }
        OBJ => {
            let deep = deep.checked_sub(1)?;
            for _ in 0..count(r, out)? {
                let key = r.byte()?;
                out.push(key);
                for _ in 0..if key == KEY { 1 } else { 2 } {
                    put_varint(out, new(r.varint()?)?);
                }
                renumber(r, new, deep, out)?;
            }
        }
        _ => return None,
    }
    Some(())
}

/// [`renumber`] of all of the tree `b`.
fn renumbered(b: &[u8], mut new: impl FnMut(u64) -> Option<u64>) -> Option<Vec<u8>> {
    let (mut r, mut out) = (Reader { b, at: 0 }, Vec::with_capacity(b.len()));
    renumber(&mut r, &mut new, DEEPEST, &mut out)?;
    (r.at == b.len()).then_some(out)
}

/// The `.ilean`s of a file's modules, one after the other, each string once.
#[derive(Default)]
pub(crate) struct Gathered {
    /// The strings, each with its number in the order in which they came.
    numbers: HashMap<String, u32>,
    /// How often each is there.
    counts: Vec<u64>,
    /// Of each module its form and with that its bytes, by these numbers; nothing for one without an `.ilean`.
    all: Vec<Vec<u8>>,
}

impl Gathered {
    /// Adds a module's, `json` as `lean` wrote it.
    pub fn add(&mut self, json: &[u8]) {
        let its = encoded(json);
        let its = self.one(its.form, &its.bytes, &its.strings.as_slice());
        self.all.push(its.expect("written here"));
    }

    /// Adds those of the modules in `pack`, none for one that has none.
    pub fn add_all_of(&mut self, pack: &Pack) -> Result<(), crate::raw::Error> {
        for m in 0..pack.modules()?.len() {
            let form = pack.form();
            let its = match form.has_ilean(m) {
                true => {
                    let its = form
                        .ilean(m)
                        .and_then(|(as_what, its)| self.one(as_what, its, &form));
                    its.ok_or(crate::raw::Error::Truncated("ileans"))?
                }
                false => Vec::new(),
            };
            self.all.push(its);
        }
        Ok(())
    }

    /// The `.ilean` `b` in the form `form`, whose strings are `strings`, by the numbers here.
    fn one<'a>(&mut self, form: u8, b: &[u8], strings: &impl Strings<'a>) -> Option<Vec<u8>> {
        let its = match form {
            0 => b.to_vec(),
            1 => {
                // (its own numbers, as far as they were met)
                let mut known: HashMap<u64, u32> = HashMap::new();
                renumbered(b, |i| {
                    let n = match known.get(&i) {
                        Some(n) => *n,
                        None => {
                            let s = strings.at(usize::try_from(i).ok()?)?;
                            let n = match self.numbers.get(s) {
                                Some(n) => *n,
                                None => {
                                    let n = u32::try_from(self.counts.len()).ok()?;
                                    self.numbers.insert(s.to_string(), n);
                                    self.counts.push(0);
                                    n
                                }
                            };
                            known.insert(i, n);
                            n
                        }
                    };
                    self.counts[n as usize] += 1;
                    Some(n.into())
                })?
            }
            _ => return None,
        };
        Some([&[form], &its[..]].concat())
    }

    /// The file's rows: of each module its `.ilean`, none at all where no module has one, and their strings.
    pub fn finished(self) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
        if self.all.iter().all(Vec::is_empty) {
            return Default::default();
        }
        // order: the most used first, which get the shortest numbers, then by their bytes; no two are the same
        let mut strings: Vec<(String, u32)> = self.numbers.into_iter().collect();
        strings.sort_unstable_by(|a, b| {
            let used = |n: u32| self.counts[n as usize];
            used(b.1).cmp(&used(a.1)).then_with(|| a.0.cmp(&b.0))
        });
        let mut new = vec![0; strings.len()];
        for (at, (_, n)) in (0u64..).zip(&strings) {
            new[*n as usize] = at;
        }
        let all = slean_base::desks::each(self.all.len(), |m| match self.all[m].split_first() {
            Some((1, its)) => {
                let its = renumbered(its, |n| Some(new[n as usize]));
                [&[1], &its.expect("written here")[..]].concat()
            }
            _ => self.all[m].clone(),
        });
        (
            all,
            strings.into_iter().map(|(s, _)| s.into_bytes()).collect(),
        )
    }
}

/// The bytes of the `.ilean` that `its` is in the form `form`, as `lean` wrote them.
fn text<'a>(form: u8, its: &[u8], strings: &impl Strings<'a>) -> Option<Vec<u8>> {
    match form {
        0 => Some(its.to_vec()),
        1 => {
            let mut out = Vec::with_capacity(its.len() * 4);
            let mut r = Reader { b: its, at: 0 };
            decode_value(&mut r, strings, DEEPEST, &mut out)?;
            (r.at == its.len()).then_some(out)
        }
        _ => None,
    }
}

/// Its tree; none where it's kept as its bytes.
fn tree<'a>(form: u8, its: &'a [u8], strings: &impl Strings<'a>) -> Option<Tree<'a>> {
    if form != 1 {
        return None;
    }
    let mut r = Reader { b: its, at: 0 };
    let t = tree_value(&mut r, strings, DEEPEST)?;
    (r.at == its.len()).then_some(t)
}

/// `f` of the tree of the `.ilean` text `json` (a file of its own), parsed by [`parsed`]'s parser
/// for a reader that builds its own objects from it ([`Tree`]); none when it is not JSON.
pub fn with_text_tree<R>(json: &[u8], f: impl FnOnce(Tree<'_>) -> R) -> Option<R> {
    let parsed = parsed(json)?;
    fn tree<'a>(n: &Node, strings: &'a [String]) -> Option<Tree<'a>> {
        let s = |i: &u32| strings.get(*i as usize).map(String::as_str);
        Some(match n {
            Node::Null => Tree::Null,
            Node::Bool(b) => Tree::Bool(*b),
            Node::Nat(n) => Tree::Nat(*n),
            Node::Num(i) => Tree::Num(s(i)?),
            Node::Str(i) => Tree::Str(s(i)?),
            // As a file keeps it: an array of naturals only, as its numbers.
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

/// What a module's own file is given of its `.ilean`, `json` as `lean` wrote it.
pub fn section(json: &[u8]) -> crate::write::Section {
    crate::write::Section::Ilean(json.to_vec())
}

// ----- The `.ilean`s that a pack holds -----

/// Those of a pack's modules, by the modules' rows.
#[derive(Clone)]
struct Ileans(Arc<Pack>);

/// Whose `.ilean` is asked for.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Whose {
    /// That of the module whose own the pack is.
    Own,
    /// In a toolchain's library: that of the module with this path.
    Library(String),
    /// Of the package of this name, that of the module with this path below its build directory.
    Package(String, String),
}

impl Ileans {
    /// The module whose `.ilean` `whose` names, if the pack has it.
    fn which(&self, whose: &Whose) -> Option<u32> {
        let Ileans(pack) = self;
        let row_of = |path: &str| {
            let (module, _) = Part::split(path)?;
            let name = slean_base::modname::of_path(Path::new(module))?;
            crate::held::row_of(pack, &name).ok()?
        };
        let row = match whose {
            Whose::Own => 0,
            Whose::Library(path) => row_of(path)?,
            Whose::Package(package, file) => {
                let path = file.strip_prefix("lib/lean/")?.trim_start_matches('/');
                let row = row_of(path)?;
                let is_its = pack.package_of(row).is_ok_and(|its| its == package);
                is_its.then_some(row)?
            }
        };
        has(pack, row).then_some(row)
    }

    fn get(&self, row: u32) -> Option<Vec<u8>> {
        let form = self.0.form();
        let (as_what, its) = form.ilean(row)?;
        text(as_what, its, &form)
    }

    fn with_tree<R>(&self, row: u32, f: impl FnOnce(Tree<'_>) -> R) -> Option<R> {
        let form = self.0.form();
        let (as_what, its) = form.ilean(row)?;
        tree(as_what, its, &form).map(f)
    }

    /// The paths of those that a library has, or of the package `package` those that its modules have, below its build directory.
    fn paths(&self, package: Option<&str>) -> Vec<PathBuf> {
        let Ileans(pack) = self;
        let names = crate::adapter::module_names(pack).unwrap_or_default();
        let lib = Path::new(if package.is_some() { "lib/lean" } else { "" });
        let is_its = |row: u32| {
            let of = |package: &str| pack.package_of(row).is_ok_and(|its| its == package);
            has(pack, row) && package.is_none_or(of)
        };
        let its = (0..).zip(&names).filter(|(row, _)| is_its(*row));
        its.map(|(_, name)| slean_base::modname::path(lib, name, Part::Ilean))
            .collect()
    }
}

/// Whether the pack `pack` has the `.ilean` of its module `row`.
fn has(pack: &Pack, row: u32) -> bool {
    pack.form().has_ilean(row)
}

/// The `.ilean`s in the pack at `pack`.
fn held_of(pack: &Path) -> Option<Ileans> {
    crate::install::open(pack).ok().map(Ileans)
}

fn is_ilean_path(rel: &str) -> bool {
    Part::Ilean.is(rel.as_ref())
}

/// The toolchain's core pack holding the `.ilean` at `path` and its path there (spec 035 FR8):
/// `lib/lean/core.slean` in a directory above it, by `path` under that directory.
fn core_place(path: &Path) -> Option<(PathBuf, Whose)> {
    for dir in path.ancestors().skip(1) {
        let core = dir.join(crate::install::CORE);
        if std::fs::metadata(&core).is_ok_and(|m| m.is_file()) && is_a_library(&core) {
            let rel = path.strip_prefix(dir).ok()?;
            let whose = Whose::Library(
                rel.components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join("/"),
            );
            return held_of(&core)?
                .which(&whose)
                .is_some()
                .then_some((core, whose));
        }
    }
    None
}

/// Whether the pack at `pack` is a toolchain's library: it has the modules' `.ilean`s by their paths ([`with_ileans`]), where a module pack has
/// one, its module's.
fn is_a_library(pack: &Path) -> bool {
    held_of(pack).is_some_and(|Ileans(pack)| {
        let rows = pack.modules().map_or(0, |modules| modules.len());
        pack.is() == crate::held::Is::Package && (0..rows).any(|row| has(&pack, row))
    })
}

/// The pack that would hold the `.ilean` at `path` and whose it is there,
/// where its module is one's (`crate::held::own_by`'s order): the module's own `.slean` beside it
/// (`lean -o M.slean -i M.ilean`, whatever the build directory is called: Lean's library built from
/// source has its own), else the toolchain's core pack above it when that holds it ([`core_place`]),
/// else, in a package's build directory, the first package pack of [`crate::lake_traces::packs_of`]
/// that exists.
fn place(path: &Path) -> Option<(PathBuf, Whose)> {
    use crate::held::Own;
    use crate::lake_traces::Holder;
    if !is_ilean_path(path.to_str()?) {
        return None;
    }
    // (Not observed: Lake's own look at the module's files is.)
    match crate::held::own_by(&Part::Olean.beside(path), &crate::held::Now) {
        Own::Pack(own) => return Some((own, Whose::Own)),
        Own::Files | Own::Nothing | Own::Other(_) => return None,
        Own::Unsaid => {}
    }
    if let Some(place) = core_place(path) {
        return Some(place);
    }
    let (build, pkg, rel) = crate::lake_traces::split_if(path, is_ilean_path)?;
    let module = crate::lake_traces::module_of(&rel)?;
    crate::lake_traces::packs_of(&build, module)
        .into_iter()
        .find_map(|h| match h {
            Holder::Package(pack) if std::fs::metadata(&pack).is_ok() => Some(pack),
            _ => None,
        })
        .map(|pack| (pack, Whose::Package(pkg, rel)))
}

/// The bytes of the `.ilean` at `path` when a pack holds its module's (spec 031 FR118): as `lean`
/// wrote them.
pub fn get(path: &Path) -> Option<Vec<u8>> {
    let (pack, whose) = place(path)?;
    let held = held_of(&pack)?;
    held.get(held.which(&whose)?)
}

/// `f` of the tree of the `.ilean` at `path` when a pack holds its module's (spec 031 FR118), for a
/// reader that builds its own objects from it ([`Tree`]); none when no pack holds it or it is kept
/// as its bytes.
pub fn with_tree<R>(path: &Path, f: impl FnOnce(Tree<'_>) -> R) -> Option<R> {
    let (pack, whose) = place(path)?;
    let held = held_of(&pack)?;
    held.with_tree(held.which(&whose)?, f)
}

/// Whether a pack holds the `.ilean` at `path`.
pub fn held(path: &Path) -> bool {
    holder(path).is_some()
}

/// The pack holding the `.ilean` at `path`, when one does.
pub fn holder(path: &Path) -> Option<PathBuf> {
    let (pack, whose) = place(path)?;
    held_of(&pack)?.which(&whose)?;
    Some(pack)
}

/// Whether the module's pack `pack` has its `.ilean`.
pub fn is_in(pack: &Pack) -> bool {
    has(pack, 0)
}

/// The `.ilean` the module pack at `pack` holds (its own), as `lean` wrote it.
pub fn of_module_pack(pack: &Path) -> Option<Vec<u8>> {
    let held = held_of(pack)?;
    held.get(held.which(&Whose::Own)?)
}

/// Whether the pack `pack` has the `.ilean` of its module `row`.
pub fn is_of_row(pack: &Pack, row: u32) -> bool {
    has(pack, row)
}

/// The `.ilean` of the module `row` of the pack `pack`, as `lean` wrote it.
pub fn of_row(pack: &Arc<Pack>, row: u32) -> Option<Vec<u8>> {
    has(pack, row).then(|| Ileans(pack.clone()).get(row))?
}

/// The `.ilean` files that the pack at `p` holds, at the paths `lean` would have written them: a
/// module pack's own, a toolchain core pack's (spec 035 FR8: each at its path under the pack's
/// directory), and a package pack's of its package, of the modules that the pack is
/// (`crate::held::own_by`; spec 031 FR118: the language server lists them).
pub fn held_in(p: &Path) -> Vec<PathBuf> {
    use crate::held::{Now, Own, own_by};
    let says = |file: &Path| own_by(&Part::Olean.beside(file), &Now);
    if p.file_name().is_some_and(|n| n == crate::install::CORE)
        && is_a_library(p)
        && let (Some(held), Some(lib)) = (held_of(p), p.parent())
    {
        return held.paths(None).iter().map(|path| lib.join(path)).collect();
    }
    if !is_a_package_s(p) {
        let is_the_module = matches!(says(p), Own::Pack(_));
        let holds = is_the_module && held_of(p).is_some_and(|h| h.which(&Whose::Own).is_some());
        return holds.then(|| Part::Ilean.beside(p)).into_iter().collect();
    }
    let Some((build, pkg, _)) = crate::lake_traces::split_if(&Part::Ilean.beside(p), is_ilean_path)
    else {
        return Vec::new();
    };
    let Some(held) = held_of(p) else {
        return Vec::new();
    };
    let paths = held
        .paths(Some(&pkg))
        .into_iter()
        .map(|rel| build.join(rel));
    // (a module that was built since has its `.ilean` elsewhere, or none)
    paths.filter(|path| says(path) == Own::Unsaid).collect()
}

/// Whether the pack at `p` is a package's, by its name.
pub fn is_a_package_s(p: &Path) -> bool {
    p.file_name()
        .is_some_and(|n| n == crate::cdn::install::PACK_FILE)
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::name;

    /// The rows that a file has of the modules' `.ilean`s `all`, and their strings.
    fn rows(all: &[&[u8]]) -> (Vec<Vec<u8>>, Vec<String>) {
        let mut its = Gathered::default();
        all.iter().for_each(|json| its.add(json));
        let (rows, strings) = its.finished();
        let strings = strings.into_iter().map(|s| String::from_utf8(s).unwrap());
        (rows, strings.collect())
    }

    /// spec 017 FR62: a reference's usages are kept as ranges ([`RANGES`]): lines as differences
    /// (down as well as up), one-line ranges as lengths, others with their last line and column,
    /// a parent named once while the next ranges keep it, and ranges without one; each comes back
    /// byte for byte, as a tree too.
    #[test]
    fn ranges_keep_lines_lengths_and_parents() {
        let json = br#"{"references":{"{\"c\":{\"m\":\"M\",\"n\":\"x\"}}":{"definition":[9,0,9,1],"usages":[[12,4,12,9,"M.f"],[12,20,12,21,"M.f"],[3,0,5,2,"M.f"],[40,1,40,2],[41,0,41,7,"M.g"],[41,8,41,9,"M.f"]]}}}"#;
        let (rows, strings) = rows(&[json]);
        let strings = strings.as_slice();
        let (form, its) = rows[0].split_first().unwrap();
        assert_eq!(*form, 1, "its tree");
        assert_eq!(text(*form, its, &strings).unwrap(), json);
        assert!(its.contains(&RANGES));
        let usages = match tree(*form, its, &strings).unwrap() {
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

    /// spec 017 FR62: every `.ilean` comes back byte for byte: as a tree when its
    /// JSON is Lean's (the references' keys split into their two strings, every string kept once
    /// in the file, the most used first), else as its bytes (a string escaped as Lean does not, bytes not JSON).
    #[test]
    fn ileans_come_back_byte_for_byte() {
        let a = r#"{"decls":{"Lib.A.f":[1,4,1,5,1,0,1,25]},"directImports":[["Init",false,false,true]],"module":"Lib.A","references":{"{\"c\":{\"m\":\"Init.Prelude\",\"n\":\"Nat\"}}":{"definition":null,"usages":[[1,8,1,11],[2,3,2,6,"Lib.A.f"]]},"{\"f\":{\"i\":\"_uniq.12\",\"m\":\"Lib.A\"}}":{"definition":[3,1,3,2],"usages":[]},"{\"c\":{\"m\":\"Lib.A\",\"n\":\"we \\\"quote\\\"\"}}":{"definition":null,"usages":[[4,0,4,1]]}},"version":5}"#.as_bytes();
        let b = r#"{"module":"Lib.B","uni":"λ x, ∀ é ✓","esc":"a\nb\rc\u0001d\\e\"f","num":-1.5e3,"nums":[0,1,128,16384],"empty":[],"obj":{},"t":true,"f":false,"n":null}"#.as_bytes();
        let odd = b"{\"tab\":\"\\t\"}";
        let ileans = [&b"not json"[..], a, b, odd];
        let (rows, strings) = rows(&ileans);
        // (two of them as their trees)
        assert_eq!(rows.iter().map(|r| r[0]).collect::<Vec<_>>(), [0, 1, 1, 0]);
        for (row, json) in rows.iter().zip(ileans) {
            assert_eq!(text(row[0], &row[1..], &strings.as_slice()).unwrap(), json);
        }
        let of = |s: &str| strings.iter().filter(|x| *x == s).count();
        assert_eq!(
            [
                of("Init.Prelude"),
                of("_uniq.12"),
                of("Lib.A"),
                of("module")
            ],
            [1; 4]
        );
        let whole = |x: &String| x.contains("\"c\"") || x.contains("\"f\"");
        assert!(
            !strings.iter().any(whole),
            "the references' keys split: {strings:?}"
        );
        // (three of them are there three times, and none more often)
        assert_eq!(strings[..3], ["Lib.A", "definition", "usages"]);
        let its = &rows[1][1..];
        assert!(
            text(1, &its[..its.len() - 1], &strings.as_slice()).is_none(),
            "cut short"
        );
        assert!(
            text(1, its, &&strings[..3]).is_none(),
            "a string that there isn't"
        );
        // As a library has them: each module's by the strings of all of them, of its own file's rows.
        let mut all = Gathered::default();
        for json in ileans {
            let module = crate::adapter::empty_module(&name!("M").into(), vec![section(json)]);
            all.add_all_of(&Pack::of_bytes(module).unwrap()).unwrap();
        }
        let strings: Vec<Vec<u8>> = strings.into_iter().map(String::into_bytes).collect();
        assert_eq!(all.finished(), (rows, strings));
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
            let ilean = section(json);
            crate::adapter::empty_module(&name!("A").into(), vec![ilean])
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
    /// one, else from its package's CDN pack (under the package's name); each pack lists those it
    /// holds at the paths `lean` would have written them.
    #[test]
    fn ileans_are_read_from_the_pack_holding_their_module() {
        let d = std::env::temp_dir().join(format!("slean-pack-ileans-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("ws/.lake/packages/dep/.lake/build/lib/lean");
        std::fs::create_dir_all(lib.join("A")).unwrap();
        // What the CDN publishes of two packages.
        let package = lib.join(crate::cdn::install::PACK_FILE);
        let (b, c) = (
            br#"{"module":"A.B"}"#.to_vec(),
            br#"{"module":"A.C"}"#.to_vec(),
        );
        let modules = [
            ("dep", name!("A.B")),
            ("dep", name!("A.C")),
            ("other", name!("X")),
        ];
        let packs = modules.map(|(of, module)| {
            let pack = crate::adapter::empty_module(&module.into(), Vec::new());
            (of, Pack::of_bytes(pack).unwrap())
        });
        let ileans = [
            ("dep/lib/lean/A/B.ilean".to_string(), b.clone()),
            ("dep/lib/lean/A/C.ilean".to_string(), c.clone()),
            ("other/lib/lean/X.ilean".to_string(), b"{}".to_vec()),
        ];
        std::fs::write(&package, crate::cdn::object::make(packs, ileans).unwrap()).unwrap();
        assert_eq!(get(&lib.join("A/B.ilean")), Some(b.clone()));
        assert!(held(&lib.join("A/C.ilean")) && !held(&lib.join("A/D.ilean")));
        assert_eq!(holder(&lib.join("A/C.ilean")), Some(package.clone()));
        // Built here: its own `.slean` holds its `.ilean`.
        let own = section(br#"{"module":"A.B","own":true}"#);
        let own = crate::adapter::empty_module(&name!("A.B").into(), vec![own]);
        std::fs::write(lib.join("A/B.slean"), own).unwrap();
        assert_eq!(
            get(&lib.join("A/B.ilean")).unwrap(),
            br#"{"module":"A.B","own":true}"#
        );
        assert_eq!(
            of_module_pack(&lib.join("A/B.slean")).unwrap(),
            br#"{"module":"A.B","own":true}"#
        );
        assert_eq!(held_in(&lib.join("A/B.slean")), [lib.join("A/B.ilean")]);
        assert_eq!(held_in(&package), [lib.join("A/C.ilean")]);
        assert!(held_in(&lib.join("A/D.slean")).is_empty());
        assert_eq!(get(&lib.join("A/C.ilean")), Some(c));
        // spec 017 FR81: of modules that stock Lake has built since, or taken over, no pack does.
        let stocks = ["A/B.olean", "A/C.trace"].map(|f| lib.join(f));
        for f in &stocks {
            std::fs::write(f, b"{}").unwrap();
        }
        assert!(held_in(&lib.join("A/B.slean")).is_empty() && held_in(&package).is_empty());
        assert!(!held(&lib.join("A/B.ilean")) && !held(&lib.join("A/C.ilean")));
        for f in &stocks {
            std::fs::remove_file(f).unwrap();
        }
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

    /// spec 017 FR62, spec 031 FR118, spec 035 FR8: a toolchain's library holds its modules'
    /// `.ilean` files, with no file of their own: each is read at the path `lean` would have written it (a module of the
    /// top level's and a nested one's), the pack lists them, and a path the
    /// core does not hold is not held. A module's own file named `core` is a module's.
    #[test]
    fn a_toolchains_core_pack_holds_its_modules_ileans() {
        let d = std::env::temp_dir().join(format!("slean-pack-core-ileans-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let lib = d.join("tc/lib/lean");
        std::fs::create_dir_all(&lib).unwrap();
        let modules = |ileans: [Option<Vec<u8>>; 2]| {
            let modules = [name!("Init"), name!("Init.Prelude")]
                .into_iter()
                .zip(ileans);
            let modules = modules.map(|(module, ilean)| crate::merge::Module {
                pack: Pack::of_bytes(crate::adapter::empty_module(&module.into(), Vec::new()))
                    .unwrap(),
                package: None,
                ilean,
            });
            crate::merge::of(modules).unwrap()
        };
        let (init, prelude) = (
            br#"{"module":"Init"}"#.to_vec(),
            br#"{"module":"Init.Prelude"}"#.to_vec(),
        );
        let core = modules([Some(init.clone()), Some(prelude.clone())]);
        assert!(!is_in(&Pack::of_bytes(modules([None, None])).unwrap()));
        std::fs::write(lib.join(crate::install::CORE), core).unwrap();
        assert_eq!(get(&lib.join("Init.ilean")), Some(init));
        assert_eq!(get(&lib.join("Init/Prelude.ilean")), Some(prelude));
        assert!(held(&lib.join("Init/Prelude.ilean")) && !held(&lib.join("Init/Core.ilean")));
        assert_eq!(
            holder(&lib.join("Init.ilean")),
            Some(lib.join(crate::install::CORE))
        );
        assert_eq!(
            held_in(&lib.join(crate::install::CORE)),
            [lib.join("Init.ilean"), lib.join("Init/Prelude.ilean")]
        );
        // A package's module named `core`: its pack is its own module's, never another's holder.
        let ws = d.join("ws/.lake/build/lib/lean");
        std::fs::create_dir_all(ws.join("A")).unwrap();
        let module = section(br#"{"module":"core"}"#);
        let module = crate::adapter::empty_module(&name!("core").into(), vec![module]);
        std::fs::write(ws.join(crate::install::CORE), module).unwrap();
        assert!(!held(&ws.join("A/B.ilean")));
        assert_eq!(
            get(&ws.join("core.ilean")).unwrap(),
            br#"{"module":"core"}"#
        );
        assert_eq!(
            held_in(&ws.join(crate::install::CORE)),
            [ws.join("core.ilean")]
        );
        let _ = std::fs::remove_dir_all(d);
    }
}
