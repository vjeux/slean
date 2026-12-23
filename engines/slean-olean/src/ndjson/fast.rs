//! A fast path for the records lean4export writes most. Its output is canonical JSON
//! (sorted keys, no whitespace), so a name, level or expression record is matched byte by
//! byte against its one possible layout. A line with any other shape (a declaration,
//! metadata, an escape in a string, an unusual number) returns `None` and goes to the
//! general parser, which gives the same records for the lines this one accepts.

#![forbid(unsafe_code)]

use crate::ndjson::parse::{Arenas, Comp, ERec, FastDecl, FastRec, LRec, NumSpan, Span};
use slean_term::BinderInfo;
use slean_term::decl::{DefinitionSafety, ReducibilityHints};

struct C<'a> {
    s: &'a [u8],
    i: usize,
    /// The record ends at a newline (`s` runs on past it) rather than at the end of `s`.
    nl: bool,
}

impl C<'_> {
    #[inline(always)]
    fn lit<const N: usize>(&mut self, l: &[u8; N]) -> Option<()> {
        let end = self.i + N;
        let b: &[u8; N] = self.s.get(self.i..end)?.try_into().ok()?;
        if b == l {
            self.i = end;
            Some(())
        } else {
            None
        }
    }

    /// A JSON number of at most 19 digits (so it fits a `u64`) with no leading zero.
    /// Eight digits at a time from one unaligned load when the buffer has room (SWAR:
    /// the first non-digit byte is found with a carry-free per-byte test, and the
    /// digits are combined pairwise with three multiplications).
    #[inline(always)]
    fn num(&mut self) -> Option<u64> {
        let s = self.s;
        let start = self.i;
        if let Some(b) = s.get(start..start + 8) {
            let w = u64::from_le_bytes(b.try_into().expect("8 bytes"));
            let x = w ^ 0x3030_3030_3030_3030;
            // The high bit of each byte that is not a digit (`x >= 10`); a carry out of a
            // non-digit byte only reaches later bytes, so the first such bit is exact.
            let t = (x.wrapping_add(0x7676_7676_7676_7676) | x) & 0x8080_8080_8080_8080;
            let n = (t.trailing_zeros() / 8) as usize;
            if n == 0 || (n > 1 && b[0] == b'0') {
                return None;
            }
            let mut v = x << (8 * (8 - n));
            v = (v.wrapping_mul(10).wrapping_add(v >> 8)) & 0x00ff_00ff_00ff_00ff;
            v = (v.wrapping_mul(100).wrapping_add(v >> 16)) & 0x0000_ffff_0000_ffff;
            v = (v.wrapping_mul(10000).wrapping_add(v >> 32)) & 0x0000_0000_ffff_ffff;
            if n < 8 {
                self.i = start + n;
                return Some(v);
            }
            // Eight digits so far: the rest one at a time (at most 19 in all).
            let mut i = start + 8;
            while let Some(&c) = s.get(i) {
                let d = c.wrapping_sub(b'0');
                if d > 9 {
                    break;
                }
                v = v.wrapping_mul(10).wrapping_add(u64::from(d));
                i += 1;
            }
            if i - start > 19 {
                return None;
            }
            self.i = i;
            return Some(v);
        }
        let mut i = start;
        let mut v: u64 = 0;
        while let Some(&c) = s.get(i) {
            let d = c.wrapping_sub(b'0');
            if d > 9 {
                break;
            }
            v = v.wrapping_mul(10).wrapping_add(u64::from(d));
            i += 1;
        }
        let n = i - start;
        if n == 0 || n > 19 || (s[start] == b'0' && n > 1) {
            return None;
        }
        self.i = i;
        Some(v)
    }

    /// The body of a string without escapes or control characters, up to its closing
    /// quote (which is consumed).
    #[inline(always)]
    fn plain_str(&mut self) -> Option<&str> {
        let s = self.s;
        let start = self.i;
        let rel = memchr::memchr2(b'"', b'\\', &s[start..])?;
        let end = start + rel;
        if s[end] != b'"' {
            return None;
        }
        let body = &s[start..end];
        if body.iter().any(|&c| c < 0x20) {
            return None;
        }
        self.i = end + 1;
        std::str::from_utf8(body).ok()
    }

    #[inline(always)]
    fn done(&self) -> Option<()> {
        if self.nl {
            (self.s.get(self.i) == Some(&b'\n')).then_some(())
        } else {
            (self.i == self.s.len()).then_some(())
        }
    }
}

fn binder_info(c: &mut C<'_>) -> Option<BinderInfo> {
    let s = c.s.get(c.i..)?;
    let (bi, n) = if s.starts_with(b"default\"") {
        (BinderInfo::Default, 8)
    } else if s.starts_with(b"implicit\"") {
        (BinderInfo::Implicit, 9)
    } else if s.starts_with(b"instImplicit\"") {
        (BinderInfo::InstImplicit, 13)
    } else if s.starts_with(b"strictImplicit\"") {
        (BinderInfo::StrictImplicit, 15)
    } else {
        return None;
    };
    c.i += n;
    Some(bi)
}

/// `"binderInfo":"…","body":B,"name":N,"type":T}` (after the opening brace).
fn binder(c: &mut C<'_>) -> Option<(u64, u64, u64, BinderInfo)> {
    c.lit(b"\"binderInfo\":\"")?;
    let bi = binder_info(c)?;
    c.lit(b",\"body\":")?;
    let body = c.num()?;
    c.lit(b",\"name\":")?;
    let name = c.num()?;
    c.lit(b",\"type\":")?;
    let ty = c.num()?;
    c.lit(b"}")?;
    Some((name, ty, body, bi))
}

/// The record on `line`, if it has one of the common layouts.
#[inline]
pub fn fast_line(line: &[u8], ar: &mut Arenas) -> Option<FastRec> {
    let mut c = C {
        s: line,
        i: 0,
        nl: false,
    };
    record(&mut c, ar)
}

impl C<'_> {
    /// The ids of a list whose `[` is read, up to and with its `]`, pushed to `ar`.
    #[inline(always)]
    fn ids(&mut self, ar: &mut Arenas) -> Option<NumSpan> {
        let start = ar.nums.len() as u32;
        if self.lit(b"]").is_none() {
            loop {
                ar.nums.push(self.num()?);
                if self.lit(b",").is_none() {
                    self.lit(b"]")?;
                    break;
                }
            }
        }
        Some(NumSpan {
            start,
            len: ar.nums.len() as u32 - start,
        })
    }
}

/// A theorem's or a definition's line (`{"thm":{…}}`, `{"def":{…}}`, without its newline: 712 K
/// of Mathlib's 722 K declarations) in the layout lean4export writes, read without the general
/// parser's keys and values in between: the record [`crate::ndjson::parse::parse_line`] gives,
/// or `None` for any other line, which that parser then reads.
pub fn decl_line(line: &[u8], ar: &mut Arenas) -> Option<FastDecl> {
    let start = ar.nums.len();
    let d = decl_fields(line, ar);
    if d.is_none() {
        ar.nums.truncate(start);
    }
    d
}

/// [`decl_line`], its lists pushed to `ar` (the caller drops them if it gives `None`).
#[inline(always)]
fn decl_fields(line: &[u8], ar: &mut Arenas) -> Option<FastDecl> {
    let mut c = C {
        s: line,
        i: 0,
        nl: false,
    };
    let thm = match line.get(2)? {
        b't' => true,
        b'd' => false,
        _ => return None,
    };
    if thm {
        c.lit(b"{\"thm\":{\"all\":[")?;
    } else {
        c.lit(b"{\"def\":{\"all\":[")?;
    }
    let all = c.ids(ar)?;
    let hints = if thm {
        None
    } else {
        c.lit(b",\"hints\":")?;
        Some(if c.lit(b"\"abbrev\"").is_some() {
            ReducibilityHints::Abbrev
        } else if c.lit(b"\"opaque\"").is_some() {
            ReducibilityHints::Opaque
        } else {
            c.lit(b"{\"regular\":")?;
            // The height modulo 2^32, as the general parser takes it.
            let h = c.num()? as u32;
            c.lit(b"}")?;
            ReducibilityHints::Regular(h)
        })
    };
    c.lit(b",\"levelParams\":[")?;
    let lps = c.ids(ar)?;
    c.lit(b",\"name\":")?;
    let name = c.num()?;
    let safety = if thm {
        None
    } else {
        c.lit(b",\"safety\":")?;
        Some(if c.lit(b"\"safe\"").is_some() {
            DefinitionSafety::Safe
        } else if c.lit(b"\"unsafe\"").is_some() {
            DefinitionSafety::Unsafe
        } else {
            c.lit(b"\"partial\"")?;
            DefinitionSafety::Partial
        })
    };
    c.lit(b",\"type\":")?;
    let ty = c.num()?;
    c.lit(b",\"value\":")?;
    let value = c.num()?;
    c.lit(b"}}")?;
    c.done()?;
    Some(FastDecl {
        name,
        lps,
        ty,
        value,
        all,
        def: hints.zip(safety),
    })
}

/// Up to eight literal bytes as the word they make (the first in the low byte) and the mask of
/// their bytes, for [`at`].
const fn lit(b: &[u8]) -> (u64, u64) {
    assert!(b.len() <= 8, "a word holds eight bytes");
    let mut v = 0u64;
    let mut k = 0;
    while k < b.len() {
        v |= (b[k] as u64) << (8 * k);
        k += 1;
    }
    let mask = if b.len() == 8 {
        u64::MAX
    } else {
        (1 << (8 * b.len())) - 1
    };
    (v, mask)
}

/// Whether the literal `l` ([`lit`]) is at `w[i..]`, compared a word at a time (a line read in a
/// window keeps eight bytes after each of its literals' starts inside the window: a number has
/// at most 16 digits).
#[inline(always)]
fn at<const N: usize>(w: &[u8; N], i: usize, l: (u64, u64)) -> Option<()> {
    let x = u64::from_le_bytes(*w.get(i..)?.first_chunk::<8>()?);
    (x & l.1 == l.0).then_some(())
}

/// Bytes [`binder_line`] reads at once: a binder line of four ids of up to 16 digits fits.
const BINDER_WIN: usize = 160;

/// The binder record at the start of `buf`, `{"forallE":{"binderInfo":"…","body":B,"name":N,
/// "type":T},"ie":I}` or `{"ie":I,"lam":{"binderInfo":"…","body":B,"name":N,"type":T}}` ending
/// at a newline (one line in eight of an export): its id, the record, and the position of that
/// newline, read in a window of bytes as [`app_line`] reads applications; `None` for anything
/// else (and near the buffer's end), which [`fast_record`] then reads.
#[inline(always)]
pub fn binder_line(buf: &[u8]) -> Option<(u64, ERec, usize)> {
    let w = buf.first_chunk::<BINDER_WIN>()?;
    let lam = match w[2] {
        b'f' => false,
        b'i' => true,
        _ => return None,
    };
    let mut i;
    let mut id = 0;
    if lam {
        if w[..6] != *b"{\"ie\":" {
            return None;
        }
        i = 6;
        id = window_num(w, &mut i)?;
        if w[i..i + 22] != *b",\"lam\":{\"binderInfo\":\"" {
            return None;
        }
        i += 22;
    } else {
        if w[..26] != *b"{\"forallE\":{\"binderInfo\":\"" {
            return None;
        }
        i = 26;
    }
    let bi = match (w[i], w[i + 2]) {
        (b'd', _) if w[i..i + 16] == *b"default\",\"body\":" => {
            i += 16;
            BinderInfo::Default
        }
        (b'i', b'p') if w[i..i + 17] == *b"implicit\",\"body\":" => {
            i += 17;
            BinderInfo::Implicit
        }
        (b'i', b's') if w[i..i + 21] == *b"instImplicit\",\"body\":" => {
            i += 21;
            BinderInfo::InstImplicit
        }
        (b's', _) if w[i..i + 23] == *b"strictImplicit\",\"body\":" => {
            i += 23;
            BinderInfo::StrictImplicit
        }
        _ => return None,
    };
    let body = window_num(w, &mut i)?;
    if w[i..i + 8] != *b",\"name\":" {
        return None;
    }
    i += 8;
    let name = window_num(w, &mut i)?;
    if w[i..i + 8] != *b",\"type\":" {
        return None;
    }
    i += 8;
    let ty = window_num(w, &mut i)?;
    if lam {
        if w[i..i + 3] != *b"}}\n" {
            return None;
        }
        return Some((id, ERec::Lam(name, ty, body, bi), i + 2));
    }
    if w[i..i + 7] != *b"},\"ie\":" {
        return None;
    }
    i += 7;
    id = window_num(w, &mut i)?;
    if w[i] != b'}' || w[i + 1] != b'\n' {
        return None;
    }
    Some((id, ERec::Pi(name, ty, body, bi), i + 1))
}

/// The application record at the start of `buf`, `{"app":{"arg":A,"fn":F},"ie":I}` ending at a
/// newline (nine lines in ten of an export): `(I, F, A)` and the position of that newline. The
/// lines [`fast_record`] reads as `ERec::App(F, A)` of id `I`, without the dispatch on the kind
/// and the record in between.
#[inline(always)]
pub fn app_line(buf: &[u8]) -> Option<(u64, u64, u64, usize)> {
    // With a fixed window of bytes in hand, positions are checked against a constant and the
    // ids are read a word at a time.
    if let Some(w) = buf.first_chunk::<APP_WIN>() {
        return app_window(w);
    }
    let mut c = C {
        s: buf,
        i: 0,
        nl: true,
    };
    c.lit(b"{\"app\":{\"arg\":")?;
    let a = c.num()?;
    c.lit(b",\"fn\":")?;
    let f = c.num()?;
    c.lit(b"},\"ie\":")?;
    let id = c.num()?;
    c.lit(b"}")?;
    c.done()?;
    Some((id, f, a, c.i))
}

/// Bytes [`const_line`] reads at once.
const CONST_WIN: usize = 160;

/// The constant record at the start of `buf`, `{"const":{"name":N,"us":[L,…]},"ie":I}` ending at
/// a newline (one line in fifty): its id, the record (its levels pushed to `ar`), and the
/// position of the newline, read in a window of bytes as applications are; `None` for anything
/// else (a longer line included), which [`fast_record`] then reads.
#[inline(always)]
pub fn const_line(buf: &[u8], ar: &mut Arenas) -> Option<(u64, ERec, usize)> {
    let w = buf.first_chunk::<CONST_WIN>()?;
    // `{"const":{"name":`, seventeen bytes as three words.
    at(w, 0, lit(b"{\"const\""))?;
    at(w, 8, lit(b":{\"name\""))?;
    at(w, 9, lit(b"{\"name\":"))?;
    let mut i = 17;
    let name = window_num(w, &mut i)?;
    at(w, i, lit(b",\"us\":["))?;
    i += 7;
    let start = ar.nums.len();
    if w[i] == b']' {
        i += 1;
    } else {
        loop {
            // A level's number and what follows it stay inside the window.
            let Some(l) = (i + 24 <= CONST_WIN)
                .then(|| window_num(w, &mut i))
                .flatten()
            else {
                ar.nums.truncate(start);
                return None;
            };
            ar.nums.push(l);
            match w.get(i) {
                Some(b',') => i += 1,
                Some(b']') => {
                    i += 1;
                    break;
                }
                _ => {
                    ar.nums.truncate(start);
                    return None;
                }
            }
        }
    }
    let us = NumSpan {
        start: start as u32,
        len: (ar.nums.len() - start) as u32,
    };
    let tail = at(w, i, lit(b"},\"ie\":")).and_then(|()| {
        i += 7;
        if i + 24 > CONST_WIN {
            return None;
        }
        let id = window_num(w, &mut i)?;
        at(w, i, lit(b"}\n"))?;
        Some(id)
    });
    match tail {
        Some(id) => Some((id, ERec::Const(name, us), i + 1)),
        None => {
            ar.nums.truncate(start);
            None
        }
    }
}

/// The record at the start of `buf` if it has one of the common layouts and ends at a
/// newline, with the position of that newline (so the line needs no separate scan).
#[inline]
pub fn fast_record(buf: &[u8], ar: &mut Arenas) -> Option<(FastRec, usize)> {
    // Names (one line in 26) read in a window of bytes, as applications are.
    if buf.get(3) == Some(&b'n')
        && let Some((id, pre, comp, nl)) = name_line(buf)
    {
        let comp = match comp {
            NameComp::Str(s) => Comp::Str(push_str(ar, s)),
            NameComp::Num(n) => Comp::Num(n),
        };
        return Some((FastRec::Name { id, pre, comp }, nl));
    }
    let mut c = C {
        s: buf,
        i: 0,
        nl: true,
    };
    let r = record(&mut c, ar)?;
    Some((r, c.i))
}

#[inline(always)]
fn record(c: &mut C<'_>, ar: &mut Arenas) -> Option<FastRec> {
    let line = c.s;
    c.lit(b"{\"")?;
    match *line.get(2)? {
        b'a' => {
            c.lit(b"app\":{\"arg\":")?;
            let a = c.num()?;
            c.lit(b",\"fn\":")?;
            let f = c.num()?;
            c.lit(b"},\"ie\":")?;
            let id = c.num()?;
            c.lit(b"}")?;
            c.done()?;
            Some(FastRec::Expr {
                id,
                e: ERec::App(f, a),
            })
        }
        b'b' => {
            c.lit(b"bvar\":")?;
            let i = c.num()?;
            c.lit(b",\"ie\":")?;
            let id = c.num()?;
            c.lit(b"}")?;
            c.done()?;
            Some(FastRec::Expr {
                id,
                e: ERec::BVar(i),
            })
        }
        b'c' => {
            c.lit(b"const\":{\"name\":")?;
            let name = c.num()?;
            c.lit(b",\"us\":[")?;
            let start = ar.nums.len();
            if c.lit(b"]").is_none() {
                loop {
                    let Some(l) = c.num() else {
                        ar.nums.truncate(start);
                        return None;
                    };
                    ar.nums.push(l);
                    if c.lit(b",").is_some() {
                        continue;
                    }
                    if c.lit(b"]").is_some() {
                        break;
                    }
                    ar.nums.truncate(start);
                    return None;
                }
            }
            let us = NumSpan {
                start: start as u32,
                len: (ar.nums.len() - start) as u32,
            };
            let tail = c.lit(b"},\"ie\":").and_then(|()| {
                let id = c.num()?;
                c.lit(b"}")?;
                c.done()?;
                Some(id)
            });
            match tail {
                Some(id) => Some(FastRec::Expr {
                    id,
                    e: ERec::Const(name, us),
                }),
                None => {
                    ar.nums.truncate(start);
                    None
                }
            }
        }
        b'f' => {
            c.lit(b"forallE\":{")?;
            let (n, t, b, bi) = binder(c)?;
            c.lit(b",\"ie\":")?;
            let id = c.num()?;
            c.lit(b"}")?;
            c.done()?;
            Some(FastRec::Expr {
                id,
                e: ERec::Pi(n, t, b, bi),
            })
        }
        b'i' => match *line.get(3)? {
            b'e' => {
                c.lit(b"ie\":")?;
                let id = c.num()?;
                c.lit(b",\"")?;
                let e = match *line.get(c.i)? {
                    b'l' if line.get(c.i + 1) == Some(&b'a') => {
                        c.lit(b"lam\":{")?;
                        let (n, t, b, bi) = binder(c)?;
                        ERec::Lam(n, t, b, bi)
                    }
                    b'l' => {
                        c.lit(b"letE\":{\"body\":")?;
                        let b = c.num()?;
                        c.lit(b",\"name\":")?;
                        let n = c.num()?;
                        c.lit(b",\"nondep\":")?;
                        let nd = if c.lit(b"false").is_some() {
                            false
                        } else {
                            c.lit(b"true")?;
                            true
                        };
                        c.lit(b",\"type\":")?;
                        let t = c.num()?;
                        c.lit(b",\"value\":")?;
                        let v = c.num()?;
                        c.lit(b"}")?;
                        ERec::Let(n, t, v, b, nd)
                    }
                    b's' if line.get(c.i + 1) == Some(&b'o') => {
                        c.lit(b"sort\":")?;
                        ERec::Sort(c.num()?)
                    }
                    b'p' => {
                        c.lit(b"proj\":{\"idx\":")?;
                        let i = c.num()?;
                        c.lit(b",\"struct\":")?;
                        let x = c.num()?;
                        c.lit(b",\"typeName\":")?;
                        let s = c.num()?;
                        c.lit(b"}")?;
                        ERec::Proj(s, i, x)
                    }
                    b'n' => {
                        c.lit(b"natVal\":\"")?;
                        let start = c.i;
                        let v = c.num()?;
                        if c.i - start > 19 {
                            return None;
                        }
                        c.lit(b"\"")?;
                        ERec::NatSmall(v)
                    }
                    b's' => {
                        c.lit(b"strVal\":\"")?;
                        let s = c.plain_str()?;
                        let span = push_str(ar, s);
                        ERec::Str(span)
                    }
                    _ => return None,
                };
                c.lit(b"}")?;
                c.done()?;
                Some(FastRec::Expr { id, e })
            }
            b'l' => {
                c.lit(b"il\":")?;
                let id = c.num()?;
                c.lit(b",\"")?;
                let l = match *line.get(c.i)? {
                    b's' => {
                        c.lit(b"succ\":")?;
                        LRec::Succ(c.num()?)
                    }
                    b'm' => {
                        c.lit(b"max\":[")?;
                        let a = c.num()?;
                        c.lit(b",")?;
                        let b = c.num()?;
                        c.lit(b"]")?;
                        LRec::Max(a, b)
                    }
                    b'i' => {
                        c.lit(b"imax\":[")?;
                        let a = c.num()?;
                        c.lit(b",")?;
                        let b = c.num()?;
                        c.lit(b"]")?;
                        LRec::IMax(a, b)
                    }
                    b'p' => {
                        c.lit(b"param\":")?;
                        LRec::Param(c.num()?)
                    }
                    _ => return None,
                };
                c.lit(b"}")?;
                c.done()?;
                Some(FastRec::Level { id, l })
            }
            b'n' => {
                c.lit(b"in\":")?;
                let id = c.num()?;
                c.lit(b",\"")?;
                let (pre, comp) = match *line.get(c.i)? {
                    b's' => {
                        c.lit(b"str\":{\"pre\":")?;
                        let pre = c.num()?;
                        c.lit(b",\"str\":\"")?;
                        let s = c.plain_str()?;
                        (pre, Comp::Str(push_str(ar, s)))
                    }
                    b'n' => {
                        c.lit(b"num\":{\"i\":")?;
                        let i = c.num()?;
                        c.lit(b",\"pre\":")?;
                        let pre = c.num()?;
                        (pre, Comp::Num(i))
                    }
                    _ => return None,
                };
                c.lit(b"}}")?;
                c.done()?;
                Some(FastRec::Name { id, pre, comp })
            }
            _ => None,
        },
        _ => None,
    }
}

fn push_str(ar: &mut Arenas, s: &str) -> Span {
    let start = ar.text.len() as u32;
    ar.text.push_str(s);
    Span {
        start,
        len: s.len() as u32,
    }
}

#[cfg(test)]
mod tests {
    use crate::ndjson::{fast, parse};

    /// spec 014 FR11: the fast path gives the general parser's record for every line it accepts,
    /// and accepts the common layouts.
    #[test]
    fn fast_path_agrees_with_the_parser() {
        let lines: &[(&str, bool)] = &[
            (r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#, true),
            (r#"{"in":907,"num":{"i":26,"pre":906}}"#, true),
            (r#"{"in":5,"str":{"pre":1,"str":"h\u00e9"}}"#, false),
            (r#"{"in":5,"str":{"pre":1,"str":"héllo"}}"#, true),
            (r#"{"il":1,"succ":0}"#, true),
            (r#"{"il":25,"imax":[2,5]}"#, true),
            (r#"{"il":10,"max":[3,7]}"#, true),
            (r#"{"il":2,"param":6}"#, true),
            (r#"{"ie":0,"sort":1}"#, true),
            (r#"{"bvar":2,"ie":8}"#, true),
            (r#"{"const":{"name":1,"us":[]},"ie":1}"#, true),
            (r#"{"const":{"name":5,"us":[2,3,4]},"ie":26}"#, true),
            (r#"{"app":{"arg":6,"fn":5},"ie":7}"#, true),
            (
                r#"{"forallE":{"binderInfo":"default","body":1,"name":4,"type":1},"ie":2}"#,
                true,
            ),
            (
                r#"{"ie":3919,"lam":{"binderInfo":"implicit","body":3918,"name":102,"type":1}}"#,
                true,
            ),
            (
                r#"{"ie":3919,"lam":{"binderInfo":"instImplicit","body":3918,"name":102,"type":1}}"#,
                true,
            ),
            (
                r#"{"ie":3919,"lam":{"binderInfo":"strictImplicit","body":3918,"name":102,"type":1}}"#,
                true,
            ),
            (
                r#"{"ie":3093,"letE":{"body":3092,"name":757,"nondep":false,"type":3047,"value":3083}}"#,
                true,
            ),
            (
                r#"{"ie":3093,"letE":{"body":3092,"name":757,"nondep":true,"type":3047,"value":3083}}"#,
                true,
            ),
            (r#"{"ie":253,"natVal":"1"}"#, true),
            (
                r#"{"ie":253,"natVal":"123456789012345678901234567890"}"#,
                false,
            ),
            (r#"{"ie":253,"natVal":"007"}"#, false),
            (r#"{"ie":9055,"strVal":"Lean"}"#, true),
            (r#"{"ie":9055,"strVal":"a\"b"}"#, false),
            (
                r#"{"ie":175,"proj":{"idx":0,"struct":5,"typeName":33}}"#,
                true,
            ),
            (r#"{"ie":7, "app":{"arg":6,"fn":5}}"#, false),
            (r#"{"app":{"fn":5,"arg":6},"ie":7}"#, false),
            (
                r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#,
                false,
            ),
        ];
        for &(line, fast) in lines {
            let mut a = parse::Arenas::default();
            let mut b = parse::Arenas::default();
            let general = parse::parse_line(line.as_bytes(), &mut a).expect(line);
            assert!(
                fast::decl_line(line.as_bytes(), &mut parse::Arenas::default()).is_none(),
                "{line}"
            );
            match fast::fast_line(line.as_bytes(), &mut b) {
                Some(r) => {
                    assert!(fast, "the fast path should decline {line}");
                    assert_eq!(format!("{r:?}"), format!("{general:?}"), "{line}");
                    assert_eq!(a.text, b.text, "{line}");
                    assert_eq!(a.nums, b.nums, "{line}");
                }
                None => assert!(!fast, "the fast path should accept {line}"),
            }
        }
    }
}

/// Bytes [`app_line`] reads at once when the buffer has them: a line of three ids of up to 16
/// digits each, with its newline, fits.
const APP_WIN: usize = 96;

/// Bytes [`name_line`] reads at once: a name line of two ids of up to 16 digits and a string
/// of up to 25 bytes fits (with the eight bytes [`at`] reads at its end).
const NAME_WIN: usize = 96;

/// A name record's last component as [`name_line`] reads it: a string (borrowed from the line)
/// or a number.
pub enum NameComp<'a> {
    /// `"str"`
    Str(&'a str),
    /// `"num"`
    Num(u64),
}

/// The name record at the start of `buf`, `{"in":I,"str":{"pre":P,"str":"S"}}` or
/// `{"in":I,"num":{"i":N,"pre":P}}` ending at a newline, read in a window of bytes as
/// applications are: `(I, P, its component, the position of the newline)`, a string borrowed
/// from `buf`; `None` for anything else (a string with an escape, a longer one), which
/// [`fast_record`] then reads.
#[inline(always)]
pub fn name_line(buf: &[u8]) -> Option<(u64, u64, NameComp<'_>, usize)> {
    let w = buf.first_chunk::<NAME_WIN>()?;
    at(w, 0, lit(b"{\"in\":"))?;
    let mut i = 6;
    let id = window_num(w, &mut i)?;
    if at(w, i, lit(b",\"str\":{")).is_some() {
        at(w, i + 8, lit(b"\"pre\":"))?;
        i += 14;
        let pre = window_num(w, &mut i)?;
        at(w, i, lit(b",\"str\":\""))?;
        i += 8;
        // The string up to its closing quote, without escapes or control characters.
        let q = plain_end(w, i)?;
        let body = &w[i..i + q];
        let s = match crate::text::ascii(body) {
            Some(s) => s,
            None => std::str::from_utf8(body).ok()?,
        };
        i += q + 1;
        at(w, i, lit(b"}}\n"))?;
        return Some((id, pre, NameComp::Str(s), i + 2));
    }
    at(w, i, lit(b",\"num\":{"))?;
    at(w, i + 8, lit(b"\"i\":"))?;
    i += 12;
    let n = window_num(w, &mut i)?;
    at(w, i, lit(b",\"pre\":"))?;
    i += 7;
    let pre = window_num(w, &mut i)?;
    at(w, i, lit(b"}}\n"))?;
    Some((id, pre, NameComp::Num(n), i + 2))
}

/// The length of the string at `w[i..]` up to its closing quote, when no escape or control
/// character comes before it and it ends at least 8 bytes before the window's end; `None`
/// otherwise. A word at a time: the first quote, backslash or byte below 0x20 of a word is found
/// exactly by a borrow-free per-byte test (a borrow only reaches bytes after the first match).
#[inline(always)]
fn plain_end<const N: usize>(w: &[u8; N], i: usize) -> Option<usize> {
    const ONES: u64 = 0x0101_0101_0101_0101;
    const HIGH: u64 = 0x8080_8080_8080_8080;
    let mut k = i;
    while k + 16 <= N {
        let x = u64::from_le_bytes(*w[k..].first_chunk::<8>()?);
        let zero = |v: u64| v.wrapping_sub(ONES) & !v & HIGH;
        let quote = zero(x ^ (ONES * u64::from(b'"')));
        // A backslash, or a byte below 0x20 (an ASCII byte less 0x20 borrows).
        let bad = zero(x ^ (ONES * u64::from(b'\\'))) | (x.wrapping_sub(ONES * 0x20) & !x & HIGH);
        if quote | bad != 0 {
            let q = quote.trailing_zeros();
            if bad.trailing_zeros() < q {
                return None;
            }
            return Some(k - i + (q / 8) as usize);
        }
        k += 8;
    }
    None
}

/// [`app_line`] on a window of [`APP_WIN`] bytes.
#[inline(always)]
fn app_window(w: &[u8; APP_WIN]) -> Option<(u64, u64, u64, usize)> {
    // The 14-byte prefix as two overlapping words.
    at(w, 0, lit(b"{\"app\":{"))?;
    at(w, 6, lit(b":{\"arg\":"))?;
    let mut i = 14;
    let a = window_num(w, &mut i)?;
    at(w, i, lit(b",\"fn\":"))?;
    i += 6;
    let f = window_num(w, &mut i)?;
    at(w, i, lit(b"},\"ie\":"))?;
    i += 7;
    let id = window_num(w, &mut i)?;
    at(w, i, lit(b"}\n"))?;
    Some((id, f, a, i + 1))
}

/// A JSON number of 1 to 16 digits without a leading zero at `w[*i..]` (`None` for anything
/// else, longer numbers included: [`fast_record`] reads those), sixteen bytes at a time with
/// SSE4.1 on builds that target it ([`crate::digits`]), a word at a time otherwise.
#[cfg(all(target_arch = "x86_64", target_feature = "sse4.1"))]
#[inline(always)]
fn window_num<const N: usize>(w: &[u8; N], i: &mut usize) -> Option<u64> {
    let (v, n) = crate::digits::number(w, *i)?;
    *i += n;
    Some(v)
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse4.1")))]
use words::window_num;

/// [`window_num`] a word at a time, on builds that do not target SSE4.1.
#[cfg(not(all(target_arch = "x86_64", target_feature = "sse4.1")))]
mod words {
    /// Powers of ten up to an eight-digit word.
    const POW10: [u64; 9] = [
        1,
        10,
        100,
        1_000,
        10_000,
        100_000,
        1_000_000,
        10_000_000,
        100_000_000,
    ];

    /// The eight bytes of `w` from `i`, the first in the low byte.
    #[inline(always)]
    fn word<const N: usize>(w: &[u8; N], i: usize) -> u64 {
        u64::from_le_bytes(w[i..i + 8].try_into().expect("8 bytes"))
    }

    /// How many bytes of `x` (bytes minus `'0'`, the first in the low byte) are digits before the
    /// first that is not, at most 8 (a carry out of a non-digit byte only reaches later bytes).
    #[inline(always)]
    fn digit_count(x: u64) -> usize {
        let t = (x.wrapping_add(0x7676_7676_7676_7676) | x) & 0x8080_8080_8080_8080;
        (t.trailing_zeros() / 8) as usize
    }

    /// The number written by the digits in the high bytes of `v` (the first digit lowest), up to
    /// eight, combined pairwise with three multiplications.
    #[inline(always)]
    fn fold_digits(mut v: u64) -> u64 {
        v = (v.wrapping_mul(10).wrapping_add(v >> 8)) & 0x00ff_00ff_00ff_00ff;
        v = (v.wrapping_mul(100).wrapping_add(v >> 16)) & 0x0000_ffff_0000_ffff;
        (v.wrapping_mul(10000).wrapping_add(v >> 32)) & 0x0000_0000_ffff_ffff
    }

    /// A JSON number of 1 to 16 digits without a leading zero at `w[*i..]` (`None` for anything
    /// else, longer numbers included: [`super::fast_record`] reads those), a word at a time.
    #[inline(always)]
    pub(super) fn window_num<const N: usize>(w: &[u8; N], i: &mut usize) -> Option<u64> {
        const ZEROS: u64 = 0x3030_3030_3030_3030;
        let x = word(w, *i) ^ ZEROS;
        let n = digit_count(x);
        if n < 8 {
            if n == 0 || (n > 1 && x & 0xff == 0) {
                return None;
            }
            *i += n;
            return Some(fold_digits(x << (8 * (8 - n))));
        }
        if x & 0xff == 0 {
            return None;
        }
        let y = word(w, *i + 8) ^ ZEROS;
        let m = digit_count(y);
        if m == 8 && w[*i + 16].is_ascii_digit() {
            return None;
        }
        *i += 8 + m;
        let hi = fold_digits(x);
        Some(if m == 0 {
            hi
        } else {
            hi * POW10[m] + fold_digits(y << (8 * (8 - m)))
        })
    }
}

#[cfg(test)]
mod decl_tests {
    use crate::ndjson::{fast, parse};

    /// spec 014 FR11: a theorem's or a definition's line read by the declaration fast path gives
    /// the general parser's record (every hint and safety, empty and longer lists, heights past
    /// 2^32), and the fast path declines every other layout, which the general parser reads (or
    /// refuses).
    #[test]
    fn decl_lines_agree_with_the_parser() {
        let lines: &[(&str, bool)] = &[
            (
                r#"{"thm":{"all":[485],"levelParams":[],"name":485,"type":1906,"value":1909}}"#,
                true,
            ),
            (
                r#"{"thm":{"all":[603,7],"levelParams":[2,65],"name":603,"type":2302,"value":2327}}"#,
                true,
            ),
            (
                r#"{"def":{"all":[20],"hints":"abbrev","levelParams":[2],"name":20,"safety":"safe","type":56,"value":59}}"#,
                true,
            ),
            (
                r#"{"def":{"all":[56],"hints":{"regular":1},"levelParams":[],"name":56,"safety":"unsafe","type":164,"value":227}}"#,
                true,
            ),
            (
                r#"{"def":{"all":[5,6],"hints":"opaque","levelParams":[1,2,3],"name":5,"safety":"partial","type":1,"value":2}}"#,
                true,
            ),
            (
                r#"{"def":{"all":[5],"hints":{"regular":4294967297},"levelParams":[],"name":5,"safety":"safe","type":1,"value":2}}"#,
                true,
            ),
            (
                r#"{"thm":{"levelParams":[],"all":[485],"name":485,"type":1906,"value":1909}}"#,
                false,
            ),
            (
                r#"{"thm":{"all":[485], "levelParams":[],"name":485,"type":1906,"value":1909}}"#,
                false,
            ),
            (
                r#"{"thm":{"all":[0485],"levelParams":[],"name":485,"type":1906,"value":1909}}"#,
                false,
            ),
            (
                r#"{"def":{"all":[20],"hints":{"regular":01},"levelParams":[2],"name":20,"safety":"safe","type":56,"value":59}}"#,
                false,
            ),
            (
                r#"{"opaque":{"all":[1],"isUnsafe":false,"levelParams":[],"name":1,"type":2,"value":3}}"#,
                false,
            ),
            (
                r#"{"thm":{"all":[485],"levelParams":[],"name":485,"type":1906,"value":1909}} "#,
                false,
            ),
        ];
        for &(line, fast) in lines {
            let mut ar = parse::Arenas::default();
            match fast::decl_line(line.as_bytes(), &mut ar) {
                Some(d) => {
                    assert!(fast, "the fast path should decline {line}");
                    let mut a = parse::Arenas::default();
                    let general = parse::parse_line(line.as_bytes(), &mut a).expect(line);
                    assert_eq!(
                        format!("{:?}", parse::Rec::Decl(Box::new(d.drec(&ar)))),
                        format!("{general:?}"),
                        "{line}"
                    );
                }
                None => assert!(!fast, "the fast path should accept {line}"),
            }
        }
    }
}

#[cfg(test)]
mod window_tests {
    use super::*;

    fn padded(line: &str) -> Vec<u8> {
        let mut b = line.as_bytes().to_vec();
        b.push(b'\n');
        b.resize(b.len() + APP_WIN, b' ');
        b
    }

    /// spec 014 FR11: an application line read in a window of bytes gives the ids the reader
    /// gives without one (ids of 1 to 16 digits, each digit count on each side of a word), and
    /// gives nothing for a leading zero or an id past 16 digits, which the general fast path
    /// then reads.
    #[test]
    fn app_lines_read_in_a_window_agree() {
        let ids = [
            0u64,
            7,
            10,
            9_999_999,
            12_345_678,
            99_999_999,
            100_000_000,
            123_456_789_012,
            9_999_999_999_999_999,
        ];
        for &a in &ids {
            for &f in &ids {
                for &e in &ids {
                    let line = format!("{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{e}}}");
                    let want = Some((e, f, a, line.len()));
                    assert_eq!(app_line(&padded(&line)), want, "{line}");
                    let mut short = line.clone().into_bytes();
                    short.push(b'\n');
                    assert_eq!(app_line(&short), want, "{line} (no window)");
                }
            }
        }
        for bad in [
            "{\"app\":{\"arg\":01,\"fn\":2},\"ie\":3}",
            "{\"app\":{\"arg\":1,\"fn\":012345678},\"ie\":3}",
            "{\"app\":{\"arg\":1,\"fn\":2},\"ie\":3 }",
            "{\"app\":{\"arg\":1,\"fn\":2},\"ie\":}",
        ] {
            assert_eq!(app_line(&padded(bad)), None, "{bad}");
        }
        let long = "{\"app\":{\"arg\":1,\"fn\":2},\"ie\":12345678901234567}";
        assert_eq!(app_line(&padded(long)), None);
        let mut ar = Arenas::default();
        assert!(fast_record(&padded(long), &mut ar).is_some());
    }
}

#[cfg(test)]
mod name_line_tests {
    use super::*;

    /// spec 014 FR11: a name line read in a window of bytes gives the record the general fast
    /// path gives (ids of each digit count, strings of each length, numeric components), and
    /// nothing for a layout it does not read (an escape, a leading zero, a string too long for
    /// the window), which the general fast path then reads alike.
    #[test]
    fn name_lines_read_in_a_window_agree() {
        let mut lines = Vec::new();
        for id in [1u64, 10, 4_273_914, 12_345_678, 123_456_789_012] {
            for s in [
                "x",
                "Nat",
                "αβ",
                "_hyg",
                "a_very_long_component_name_x",
                "",
                "abcdefg",
                "abcdefgh",
                "abcdefghi",
                "abcdefghijklmnop",
                "abcdefghijklmnopqrstuvw",
                "a\u{1}b",
                "abcdefghij\u{1f}",
                "~\u{7f}é",
                r#"a\"b"#,
                r#"abcdefgh\\"#,
            ] {
                lines.push(format!(
                    r#"{{"in":{id},"str":{{"pre":{},"str":"{s}"}}}}"#,
                    id / 2
                ));
            }
            for n in [0u64, 7, 123_456] {
                lines.push(format!(
                    r#"{{"in":{id},"num":{{"i":{n},"pre":{}}}}}"#,
                    id / 3
                ));
            }
        }
        for line in [
            r#"{"in":1,"str":{"pre":0,"str":"a"b"}}"#,
            r#"{"in":01,"str":{"pre":0,"str":"x"}}"#,
            r#"{"in":1,"num":{"pre":0,"i":1}}"#,
            r#"{"in":1,"str":{"pre":0,"str":"x"}} "#,
        ] {
            lines.push(line.to_string());
        }
        for line in &lines {
            let mut b = line.as_bytes().to_vec();
            b.push(b'\n');
            let mut padded = b.clone();
            padded.resize(b.len() + NAME_WIN, b' ');
            let (mut a1, mut a2) = (Arenas::default(), Arenas::default());
            let window = name_line(&padded).map(|(id, pre, comp, nl)| {
                let comp = match comp {
                    NameComp::Str(s) => Comp::Str(push_str(&mut a1, s)),
                    NameComp::Num(n) => Comp::Num(n),
                };
                (FastRec::Name { id, pre, comp }, nl)
            });
            let mut c = C {
                s: &b,
                i: 0,
                nl: true,
            };
            let general = record(&mut c, &mut a2).map(|r| (r, c.i));
            if window.is_some() {
                assert_eq!(format!("{window:?}"), format!("{general:?}"), "{line}");
                assert_eq!(a1.text, a2.text, "{line}");
            }
            assert_eq!(
                format!("{:?}", fast_record(&padded, &mut Arenas::default())),
                format!("{:?}", general),
                "{line}"
            );
        }
    }
}

#[cfg(test)]
mod binder_window_tests {
    use super::*;

    fn padded(line: &str) -> Vec<u8> {
        let mut b = line.as_bytes().to_vec();
        b.push(b'\n');
        b.resize(b.len() + BINDER_WIN, b' ');
        b
    }

    /// spec 014 FR11: a binder line read in a window of bytes gives the record the general
    /// fast path gives (both binders, every binder info, ids of 1 to 16 digits), and nothing
    /// for a line the general fast path must read.
    #[test]
    fn binder_lines_read_in_a_window_agree() {
        let ids = [0u64, 7, 12_345_678, 123_456_789, 9_999_999_999_999_999];
        let infos = ["default", "implicit", "instImplicit", "strictImplicit"];
        for &bi in &infos {
            for &a in &ids {
                for &b in &ids {
                    let pi = format!(
                        "{{\"forallE\":{{\"binderInfo\":\"{bi}\",\"body\":{a},\"name\":{b},\"type\":{a}}},\"ie\":{b}}}"
                    );
                    let lam = format!(
                        "{{\"ie\":{a},\"lam\":{{\"binderInfo\":\"{bi}\",\"body\":{b},\"name\":{a},\"type\":{b}}}}}"
                    );
                    for line in [pi, lam] {
                        let buf = padded(&line);
                        let mut ar = Arenas::default();
                        let Some((FastRec::Expr { id, e }, nl)) = fast_record(&buf, &mut ar) else {
                            panic!("the general fast path reads {line}");
                        };
                        assert_eq!(
                            format!("{:?}", binder_line(&buf)),
                            format!("{:?}", Some((id, e, nl))),
                            "{line}"
                        );
                        assert_eq!(nl, line.len(), "{line}");
                    }
                }
            }
        }
        for bad in [
            "{\"forallE\":{\"binderInfo\":\"other\",\"body\":1,\"name\":2,\"type\":3},\"ie\":4}",
            "{\"forallE\":{\"binderInfo\":\"default\",\"body\":01,\"name\":2,\"type\":3},\"ie\":4}",
            "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":3}} ",
            "{\"ie\":4,\"letE\":{\"body\":1,\"name\":2,\"nondep\":false,\"type\":3,\"value\":5}}",
        ] {
            assert!(binder_line(&padded(bad)).is_none(), "{bad}");
        }
        // No window near the buffer's end: the general fast path reads the line.
        let short =
            b"{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":3}}\n";
        assert!(binder_line(short).is_none());
    }
}

#[cfg(test)]
mod const_line_tests {
    use super::*;

    /// spec 014 FR11: a constant's line read in a window of bytes gives the record the general
    /// fast path gives (no levels, one, several, ids of each digit count), and nothing for a
    /// layout it does not read (a leading zero, a missing bracket, a space, a list too long for
    /// the window), which the general fast path then reads alike or refuses.
    #[test]
    fn const_lines_read_in_a_window_agree() {
        let mut lines = Vec::new();
        for id in [1u64, 26, 4_273_914, 123_456_789_012] {
            for us in ["", "2", "2,3,4", "7,12345678,0", "1,2,3,4,5,6,7,8"] {
                lines.push(format!(
                    r#"{{"const":{{"name":{},"us":[{us}]}},"ie":{id}}}"#,
                    id / 2
                ));
            }
        }
        let long: Vec<String> = (0..20).map(|k| (1_000_000 + k).to_string()).collect();
        lines.push(format!(
            r#"{{"const":{{"name":5,"us":[{}]}},"ie":9}}"#,
            long.join(",")
        ));
        for line in [
            r#"{"const":{"name":01,"us":[]},"ie":1}"#,
            r#"{"const":{"name":1,"us":[02]},"ie":1}"#,
            r#"{"const":{"name":1,"us":[2},"ie":1}"#,
            r#"{"const":{"name":1,"us":[2,]},"ie":1}"#,
            r#"{"const":{"name":1,"us": []},"ie":1}"#,
            r#"{"const":{"name":1,"us":[]},"ie":1} "#,
            r#"{"const":{"us":[],"name":1},"ie":1}"#,
        ] {
            lines.push(line.to_string());
        }
        for line in &lines {
            let mut b = line.as_bytes().to_vec();
            b.push(b'\n');
            let mut padded = b.clone();
            padded.resize(b.len() + CONST_WIN, b' ');
            let (mut a1, mut a2) = (Arenas::default(), Arenas::default());
            let window =
                const_line(&padded, &mut a1).map(|(id, e, nl)| (FastRec::Expr { id, e }, nl));
            let mut c = C {
                s: &b,
                i: 0,
                nl: true,
            };
            let general = record(&mut c, &mut a2).map(|r| (r, c.i));
            if window.is_some() {
                assert_eq!(format!("{window:?}"), format!("{general:?}"), "{line}");
                assert_eq!(a1.nums, a2.nums, "{line}");
            } else {
                assert!(a1.nums.is_empty(), "{line}: levels left behind");
            }
        }
    }
}
