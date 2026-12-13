//! The compact form of a frozen store (spec 018 FR11): what [`Frozen::to_bytes`] writes, without
//! what can be recomputed. Each object is its view in a few varints (an expression's children as
//! zigzag distances from its own id, which are mostly small), and nothing derived is kept: the
//! hashes, flags, loose bound variable ranges and supports of names, levels, level lists and
//! expressions, the string and level-list entries' offsets, and the indexes are recomputed by
//! [`compact_to_bytes`] with the code interning uses, which writes the store file `to_bytes` would.
//! Ids are kept as they are, unused slots included: a database's records and proofs hold them.
//!
//! Layout (little-endian): magic "SLTERMc1", u32 `HASH_VERSION`, u32 counts per kind (8), then
//! eight streams (u64 length, then the bytes): strings, names, levels, level lists, expressions,
//! and the natural number, metadata and syntax records as `to_bytes` writes them.

use crate::ids::*;
use crate::mapped::{
    HOLE, Reader, S_EXPRS, S_INDEX, S_LEVELS, S_LIST_ARENA, S_LIST_ENTRIES, S_MDATAS, S_NAMES,
    S_NATS, S_STR_ARENA, S_STR_ENTRIES, S_SYNTAXES, SECTIONS, assemble, boxed_sections,
    index_section, list_hole, padded, put_u32, put_u64, put_var, read_boxed, str_hole,
};
use crate::node::*;
use crate::store::{
    Frozen, K_EXPR, K_LEVEL, K_LIST, K_MDATA, K_NAME, K_NAT, K_STR, K_SYNTAX, KINDS,
};

const MAGIC: &[u8; 8] = b"SLTERMc1";

fn zigzag(v: i64) -> u64 {
    ((v << 1) ^ (v >> 63)) as u64
}

fn unzigzag(v: u64) -> i64 {
    ((v >> 1) as i64) ^ -((v & 1) as i64)
}

/// The distance from `at` to the child `child`, as a zigzag varint.
fn put_rel(out: &mut Vec<u8>, at: u32, child: u32) {
    put_var(out, zigzag(i64::from(at) - i64::from(child)));
}

const E_BVAR: u8 = 1;
const E_FVAR: u8 = 2;
const E_MVAR: u8 = 3;
const E_SORT: u8 = 4;
const E_CONST: u8 = 5;
const E_APP: u8 = 6;
const E_LAM: u8 = 7;
const E_PI: u8 = 8;
const E_LET: u8 = 9;
const E_NAT_SMALL: u8 = 10;
const E_NAT_BIG: u8 = 11;
const E_STR: u8 = 12;
const E_MDATA: u8 = 13;
const E_PROJ: u8 = 14;

fn binder_bits(bi: BinderInfo) -> u8 {
    match bi {
        BinderInfo::Default => 0,
        BinderInfo::Implicit => 1,
        BinderInfo::StrictImplicit => 2,
        BinderInfo::InstImplicit => 3,
    }
}

fn binder_of(bits: u8) -> BinderInfo {
    match bits & 3 {
        0 => BinderInfo::Default,
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        _ => BinderInfo::InstImplicit,
    }
}

impl Frozen {
    /// The compact form of this store (see the module documentation).
    pub fn to_compact(&self) -> Vec<u8> {
        let d = &self.data;
        let n: [u32; KINDS] = std::array::from_fn(|k| d.len(k));
        let mut streams: Vec<Vec<u8>> = vec![Vec::new(); 5];

        let out = &mut streams[0];
        d.strs.for_each_slot(n[K_STR], |_, e| {
            if str_hole(e, d.str_base) {
                out.push(0);
            } else {
                let s = e.as_str_in(d.str_base);
                put_var(out, s.len() as u64 + 1);
                out.extend_from_slice(s.as_bytes());
            }
        });

        let out = &mut streams[1];
        d.names.for_each_slot(n[K_NAME], |i, x| {
            if x.is_hole() {
                out.push(0);
                return;
            }
            match x.view() {
                NameView::Anonymous => out.push(1),
                NameView::Str(p, s) => {
                    out.push(2);
                    put_rel(out, i, p.0);
                    put_var(out, u64::from(s.0));
                }
                NameView::Num(p, v) => {
                    out.push(3);
                    put_rel(out, i, p.0);
                    put_var(out, v);
                }
            }
        });

        let out = &mut streams[2];
        d.levels.for_each_slot(n[K_LEVEL], |i, x| {
            if x.kind() == LevelKind::Hole {
                out.push(0);
                return;
            }
            match x.view() {
                LevelView::Zero => out.push(1),
                LevelView::Succ(l) => {
                    out.push(2);
                    put_rel(out, i, l.0);
                }
                LevelView::Max(a, b) => {
                    out.push(3);
                    put_rel(out, i, a.0);
                    put_rel(out, i, b.0);
                }
                LevelView::IMax(a, b) => {
                    out.push(4);
                    put_rel(out, i, a.0);
                    put_rel(out, i, b.0);
                }
                LevelView::Param(p) => {
                    out.push(5);
                    put_var(out, u64::from(p.0));
                }
                LevelView::MVar(m) => {
                    out.push(6);
                    put_var(out, u64::from(m.0));
                }
            }
        });

        let out = &mut streams[3];
        d.lists.for_each_slot(n[K_LIST], |_, e| {
            if list_hole(e, d.list_base) {
                out.push(0);
            } else {
                let ls = e.as_slice_in(d.list_base);
                put_var(out, ls.len() as u64 + 1);
                for l in ls {
                    put_var(out, u64::from(l.0));
                }
            }
        });

        let out = &mut streams[4];
        d.exprs.for_each_slot(n[K_EXPR], |i, x| {
            if x.is_hole() {
                out.push(0);
                return;
            }
            match x.view() {
                ExprView::BVar(v) => {
                    out.push(E_BVAR);
                    put_var(out, u64::from(v));
                }
                ExprView::FVar(f) => {
                    out.push(E_FVAR);
                    put_var(out, u64::from(f.0));
                }
                ExprView::MVar(m) => {
                    out.push(E_MVAR);
                    put_var(out, u64::from(m.0));
                }
                ExprView::Sort(l) => {
                    out.push(E_SORT);
                    put_var(out, u64::from(l.0));
                }
                ExprView::Const(c, ls) => {
                    out.push(E_CONST);
                    put_var(out, u64::from(c.0));
                    put_var(out, u64::from(ls.0));
                }
                ExprView::App(f, a) => {
                    out.push(E_APP);
                    put_rel(out, i, f.0);
                    put_rel(out, i, a.0);
                }
                ExprView::Lam(x, t, b, bi) => {
                    out.push(E_LAM | binder_bits(bi) << 4);
                    put_var(out, u64::from(x.0));
                    put_rel(out, i, t.0);
                    put_rel(out, i, b.0);
                }
                ExprView::Pi(x, t, b, bi) => {
                    out.push(E_PI | binder_bits(bi) << 4);
                    put_var(out, u64::from(x.0));
                    put_rel(out, i, t.0);
                    put_rel(out, i, b.0);
                }
                ExprView::Let(x, t, v, b, non_dep) => {
                    out.push(E_LET | u8::from(non_dep) << 4);
                    put_var(out, u64::from(x.0));
                    put_rel(out, i, t.0);
                    put_rel(out, i, v.0);
                    put_rel(out, i, b.0);
                }
                ExprView::NatSmall(v) => {
                    out.push(E_NAT_SMALL);
                    put_var(out, v);
                }
                ExprView::NatBig(v) => {
                    out.push(E_NAT_BIG);
                    put_var(out, u64::from(v.0));
                }
                ExprView::Str(s) => {
                    out.push(E_STR);
                    put_var(out, u64::from(s.0));
                }
                ExprView::MData(m, e) => {
                    out.push(E_MDATA);
                    put_var(out, u64::from(m.0));
                    put_rel(out, i, e.0);
                }
                ExprView::Proj(s, idx, e) => {
                    out.push(E_PROJ);
                    put_var(out, u64::from(s.0));
                    put_var(out, u64::from(idx));
                    put_rel(out, i, e.0);
                }
            }
        });

        streams.extend(boxed_sections(d, &n));
        let mut out = Vec::new();
        out.extend_from_slice(MAGIC);
        put_u32(&mut out, crate::hash::HASH_VERSION);
        for &c in &n {
            put_u32(&mut out, c);
        }
        for s in &streams {
            put_u64(&mut out, s.len() as u64);
            out.extend_from_slice(s);
        }
        out
    }
}

/// The views of the decoder's arrays, for [`ExprNode::build`].
struct Env<'a> {
    exprs: &'a [ExprNode],
    names: &'a [NameNode],
    levels: &'a [LevelNode],
    lists: &'a [(u64, u8)],
    strs: &'a [u64],
    nats: &'a [u64],
    mdatas: &'a [u64],
}

impl NodeEnv for Env<'_> {
    fn e(&self, e: ExprId) -> &ExprNode {
        &self.exprs[e.0 as usize]
    }
    fn name_hash(&self, n: NameId) -> u64 {
        self.names[n.0 as usize].hash
    }
    fn level_info(&self, l: LevelId) -> (u64, u8) {
        let x = &self.levels[l.0 as usize];
        (x.hash, x.flags)
    }
    fn levels_info(&self, ls: LevelsId) -> (u64, u8) {
        self.lists[ls.0 as usize]
    }
    fn str_hash(&self, s: StrId) -> u64 {
        self.strs[s.0 as usize]
    }
    fn nat_hash(&self, n: NatId) -> u64 {
        self.nats[n.0 as usize]
    }
    fn mdata_hash(&self, m: MDataId) -> u64 {
        self.mdatas[m.0 as usize]
    }
}

/// An id `at - distance`, which must be below `n`.
fn rel(r: &mut Reader, at: u32, n: u32) -> Result<u32, String> {
    let v = i64::from(at) - unzigzag(r.var()?);
    u32::try_from(v)
        .ok()
        .filter(|&v| v < n)
        .ok_or_else(|| "slean-term compact store: a reference out of range".to_string())
}

/// Up to three children of an object, and how many.
type Kids = ([u32; 3], usize);

/// The expression children of an expression view.
fn expr_kids(v: &ExprView) -> Kids {
    match *v {
        ExprView::App(f, a) => ([f.0, a.0, 0], 2),
        ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => ([t.0, b.0, 0], 2),
        ExprView::Let(_, t, v, b, _) => ([t.0, v.0, b.0], 3),
        ExprView::MData(_, e) | ExprView::Proj(_, _, e) => ([e.0, 0, 0], 1),
        _ => ([0; 3], 0),
    }
}

/// The level children of a level view.
fn level_kids(v: &LevelView) -> Kids {
    match *v {
        LevelView::Succ(l) => ([l.0, 0, 0], 1),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => ([a.0, b.0, 0], 2),
        _ => ([0; 3], 0),
    }
}

/// Builds the objects `deferred` (whose children were not all built when they were read: a store
/// built by several threads hands out ids in blocks, so a child can have a larger id), each after
/// its children, which must be built (`ready`) or deferred themselves. `kids` refuses a child that
/// is not an object; a cycle is refused here.
fn build_deferred(
    deferred: &[u32],
    ready: &mut [bool],
    kids: impl Fn(u32) -> Result<Kids, String>,
    mut build: impl FnMut(u32) -> Result<(), String>,
) -> Result<(), String> {
    let mut on_stack: std::collections::HashSet<u32> = Default::default();
    let mut stack: Vec<u32> = Vec::new();
    for &i in deferred {
        if ready[i as usize] {
            continue;
        }
        stack.push(i);
        on_stack.insert(i);
        while let Some(&t) = stack.last() {
            let (ks, k) = kids(t)?;
            match ks[..k].iter().copied().find(|&c| !ready[c as usize]) {
                Some(c) if on_stack.contains(&c) => {
                    return Err("slean-term compact store: a cycle".into());
                }
                Some(c) => {
                    on_stack.insert(c);
                    stack.push(c);
                }
                None => {
                    build(t)?;
                    ready[t as usize] = true;
                    on_stack.remove(&t);
                    stack.pop();
                }
            }
        }
    }
    Ok(())
}

/// The bytes of a name node in its `#[repr(C)]` layout, padding zeroed.
fn name_bytes(x: &NameNode, out: &mut Vec<u8>) {
    let mut b = [0u8; std::mem::size_of::<NameNode>()];
    b[std::mem::offset_of!(NameNode, kind)] = x.kind;
    let p = std::mem::offset_of!(NameNode, prefix);
    b[p..p + 4].copy_from_slice(&x.prefix.to_le_bytes());
    let p = std::mem::offset_of!(NameNode, payload);
    b[p..p + 8].copy_from_slice(&x.payload.to_le_bytes());
    let p = std::mem::offset_of!(NameNode, hash);
    b[p..p + 8].copy_from_slice(&x.hash.to_le_bytes());
    out.extend_from_slice(&b);
}

fn level_bytes(x: &LevelNode, out: &mut Vec<u8>) {
    let mut b = [0u8; std::mem::size_of::<LevelNode>()];
    b[std::mem::offset_of!(LevelNode, kind)] = x.kind as u8;
    b[std::mem::offset_of!(LevelNode, flags)] = x.flags;
    let p = std::mem::offset_of!(LevelNode, a);
    b[p..p + 4].copy_from_slice(&x.a.to_le_bytes());
    let p = std::mem::offset_of!(LevelNode, b);
    b[p..p + 4].copy_from_slice(&x.b.to_le_bytes());
    let p = std::mem::offset_of!(LevelNode, hash);
    b[p..p + 8].copy_from_slice(&x.hash.to_le_bytes());
    out.extend_from_slice(&b);
}

fn expr_bytes(x: &ExprNode, out: &mut Vec<u8>) {
    let mut b = [0u8; std::mem::size_of::<ExprNode>()];
    b[std::mem::offset_of!(ExprNode, kind)] = x.kind as u8;
    b[std::mem::offset_of!(ExprNode, bits)] = x.bits;
    let p = std::mem::offset_of!(ExprNode, lbr);
    b[p..p + 2].copy_from_slice(&x.lbr.to_le_bytes());
    for (off, v) in [
        (std::mem::offset_of!(ExprNode, a), x.a),
        (std::mem::offset_of!(ExprNode, b), x.b),
        (std::mem::offset_of!(ExprNode, c), x.c),
        (std::mem::offset_of!(ExprNode, d), x.d),
        (std::mem::offset_of!(ExprNode, hf), x.hf),
    ] {
        b[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&b);
}

/// The node records of a section, padded with zeroed records to whole chunks.
fn records<T>(xs: &[T], write: impl Fn(&T, &mut Vec<u8>)) -> Vec<u8> {
    let size = std::mem::size_of::<T>();
    let mut out = Vec::with_capacity(padded(xs.len() as u32) * size);
    for x in xs {
        write(x, &mut out);
    }
    out.resize(padded(xs.len() as u32) * size, 0);
    out
}

/// What the expression reader checks references against.
struct Refs<'a> {
    names: &'a [NameNode],
    level_ok: &'a [bool],
    list_ok: &'a [bool],
    str_ok: &'a [bool],
    nat_ok: &'a [bool],
    mdata_ok: &'a [bool],
    n_exprs: u32,
}

fn err(m: &str) -> String {
    format!("slean-term compact store: {m}")
}

/// An id that must be below `n` and, by `ok`, an object of its kind.
fn checked(r: &mut Reader, ok: impl Fn(usize) -> bool, what: &str) -> Result<u32, String> {
    let v = r.id()?;
    if ok(v as usize) {
        Ok(v)
    } else {
        Err(err(&format!("{what} is not one")))
    }
}

/// Reads the expression record of id `i` (`None`: an unused slot), checking every reference
/// but to expressions, which only must be ids below the count.
fn read_expr(r: &mut Reader, i: u32, refs: &Refs) -> Result<Option<ExprView>, String> {
    let ne = refs.n_exprs;
    let name = |r: &mut Reader| -> Result<NameId, String> {
        checked(
            r,
            |v| refs.names.get(v).is_some_and(|x| !x.is_hole()),
            "an expression's name",
        )
        .map(NameId)
    };
    let t = r.byte()?;
    Ok(match t & 15 {
        0 if t == 0 => None,
        E_BVAR => Some(ExprView::BVar(r.id()?)),
        E_FVAR => Some(ExprView::FVar(FVarId(r.id()?))),
        E_MVAR => Some(ExprView::MVar(name(r)?)),
        E_SORT => Some(ExprView::Sort(LevelId(checked(
            r,
            |v| refs.level_ok.get(v).copied().unwrap_or(false),
            "a sort's level",
        )?))),
        E_CONST => {
            let c = name(r)?;
            let ls = checked(
                r,
                |v| refs.list_ok.get(v).copied().unwrap_or(false),
                "a constant's level list",
            )?;
            Some(ExprView::Const(c, LevelsId(ls)))
        }
        E_APP => Some(ExprView::App(
            ExprId(rel(r, i, ne)?),
            ExprId(rel(r, i, ne)?),
        )),
        E_LAM | E_PI => {
            let x = name(r)?;
            let ty = ExprId(rel(r, i, ne)?);
            let b = ExprId(rel(r, i, ne)?);
            let bi = binder_of(t >> 4);
            Some(if t & 15 == E_LAM {
                ExprView::Lam(x, ty, b, bi)
            } else {
                ExprView::Pi(x, ty, b, bi)
            })
        }
        E_LET => Some(ExprView::Let(
            name(r)?,
            ExprId(rel(r, i, ne)?),
            ExprId(rel(r, i, ne)?),
            ExprId(rel(r, i, ne)?),
            t >> 4 & 1 != 0,
        )),
        E_NAT_SMALL => Some(ExprView::NatSmall(r.var()?)),
        E_NAT_BIG => Some(ExprView::NatBig(NatId(checked(
            r,
            |v| refs.nat_ok.get(v).copied().unwrap_or(false),
            "a literal's number",
        )?))),
        E_STR => Some(ExprView::Str(StrId(checked(
            r,
            |v| refs.str_ok.get(v).copied().unwrap_or(false),
            "a literal's string",
        )?))),
        E_MDATA => {
            let m = checked(
                r,
                |v| refs.mdata_ok.get(v).copied().unwrap_or(false),
                "an expression's metadata",
            )?;
            Some(ExprView::MData(MDataId(m), ExprId(rel(r, i, ne)?)))
        }
        E_PROJ => Some(ExprView::Proj(name(r)?, r.id()?, ExprId(rel(r, i, ne)?))),
        _ => return Err(err("expression tag")),
    })
}

/// The store file ([`Frozen::to_bytes`]) of the store whose compact form is `c`. A malformed
/// input is refused with an error; the result is a store file like any other, which
/// [`Frozen::open_mapped`] checks again (spec 003 FR14).
pub fn compact_to_bytes(c: &[u8]) -> Result<Vec<u8>, String> {
    if c.len() < 12 + 4 * KINDS || &c[..8] != MAGIC {
        return Err(err("not a compact store"));
    }
    let u32_at = |o: usize| u32::from_le_bytes(c[o..o + 4].try_into().unwrap());
    if u32_at(8) != crate::hash::HASH_VERSION {
        return Err(err("another hash version"));
    }
    let n: [u32; KINDS] = std::array::from_fn(|k| u32_at(12 + 4 * k));
    let mut pos = 12 + 4 * KINDS;
    let mut streams: Vec<&[u8]> = Vec::with_capacity(8);
    for _ in 0..8 {
        let len = c
            .get(pos..pos + 8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
            .and_then(|l| usize::try_from(l).ok())
            .ok_or_else(|| err("truncated"))?;
        let s = pos
            .checked_add(8)
            .and_then(|a| Some((a, a.checked_add(len)?)))
            .and_then(|(a, b)| c.get(a..b))
            .ok_or_else(|| err("truncated"))?;
        streams.push(s);
        pos += 8 + len;
    }
    // Every object takes at least a byte of its stream: no count is trusted past that (before
    // anything is sized by it).
    for (k, s) in [
        (K_STR, 0),
        (K_NAME, 1),
        (K_LEVEL, 2),
        (K_LIST, 3),
        (K_EXPR, 4),
        (K_NAT, 5),
        (K_MDATA, 6),
        (K_SYNTAX, 7),
    ] {
        if n[k] as usize > streams[s].len() {
            return Err(err("a count larger than its stream"));
        }
    }
    let mut sections: Vec<Vec<u8>> = vec![Vec::new(); SECTIONS];

    // Strings: entries (arena offset, length, 0, hash) and the arena.
    let ns = n[K_STR];
    let mut str_hash = vec![0u64; ns as usize];
    let mut str_ok = vec![false; ns as usize];
    {
        let mut r = Reader {
            b: streams[0],
            pos: 0,
        };
        let mut e = Vec::with_capacity(padded(ns) * 24);
        let mut a = Vec::new();
        for i in 0..ns as usize {
            let l = r.var()?;
            if l == 0 {
                put_u64(&mut e, HOLE);
                put_u32(&mut e, 0);
                put_u32(&mut e, 0);
                put_u64(&mut e, 0);
                continue;
            }
            let len = usize::try_from(l - 1).map_err(|_| err("a string's length"))?;
            let b = r
                .pos
                .checked_add(len)
                .and_then(|end| r.b.get(r.pos..end))
                .ok_or_else(|| err("truncated string"))?;
            r.pos += len;
            let s = std::str::from_utf8(b).map_err(|_| err("a string is not UTF-8"))?;
            let h = crate::hash::lean_string_hash(s);
            put_u64(&mut e, a.len() as u64);
            put_u32(
                &mut e,
                u32::try_from(len).map_err(|_| err("a string's length"))?,
            );
            put_u32(&mut e, 0);
            put_u64(&mut e, h);
            a.extend_from_slice(b);
            str_hash[i] = h;
            str_ok[i] = true;
        }
        e.resize(padded(ns) * 24, 0);
        sections[S_STR_ENTRIES] = e;
        sections[S_STR_ARENA] = a;
    }

    // Names, each hashed over its prefix's hash.
    let nn = n[K_NAME];
    let mut names = vec![NameNode::default(); nn as usize];
    let mut ready = vec![false; nn as usize];
    let mut deferred: Vec<u32> = Vec::new();
    let name_hash = |names: &[NameNode], x: &NameNode| -> u64 {
        let p = names[x.prefix as usize].hash;
        if x.kind == NAME_STR {
            crate::hash::name_str_hash(p, str_hash[x.payload as usize])
        } else {
            crate::hash::name_num_hash(p, x.payload)
        }
    };
    {
        let mut r = Reader {
            b: streams[1],
            pos: 0,
        };
        for i in 0..nn {
            let mut x = NameNode::default();
            match r.byte()? {
                0 => {}
                1 => x = NameNode::ANONYMOUS,
                t @ (2 | 3) => {
                    x.kind = if t == 2 { NAME_STR } else { NAME_NUM };
                    x.prefix = rel(&mut r, i, nn)?;
                    x.payload = r.var()?;
                    if t == 2 && !str_ok.get(x.payload as usize).copied().unwrap_or(false) {
                        return Err(err("a name's string is not a string"));
                    }
                }
                _ => return Err(err("name tag")),
            }
            let p = x.prefix as usize;
            if x.kind == NAME_STR || x.kind == NAME_NUM {
                if p < i as usize && names[p].is_hole() {
                    return Err(err("a name's prefix is not a name"));
                }
                if ready[p] {
                    x.hash = name_hash(&names, &x);
                    ready[i as usize] = true;
                } else {
                    deferred.push(i);
                }
            } else {
                // Holes count as built (they are never children: see the checks).
                ready[i as usize] = true;
            }
            names[i as usize] = x;
        }
    }
    {
        let cell = std::cell::RefCell::new(&mut names);
        build_deferred(
            &deferred,
            &mut ready,
            |i| {
                let names = cell.borrow();
                let p = names[i as usize].prefix;
                if names[p as usize].is_hole() {
                    return Err(err("a name's prefix is not a name"));
                }
                Ok(([p, 0, 0], 1))
            },
            |i| {
                let mut names = cell.borrow_mut();
                let x = names[i as usize];
                names[i as usize].hash = name_hash(&names, &x);
                Ok(())
            },
        )?;
    }
    sections[S_NAMES] = records(&names, name_bytes);

    // Levels.
    let nl = n[K_LEVEL];
    let mut lviews: Vec<Option<LevelView>> = Vec::with_capacity(nl as usize);
    let mut levels = vec![LevelNode::default(); nl as usize];
    let mut ready = vec![false; nl as usize];
    let mut deferred: Vec<u32> = Vec::new();
    let level_name = |r: &mut Reader| -> Result<NameId, String> {
        checked(
            r,
            |v| names.get(v).is_some_and(|x| !x.is_hole()),
            "a level's name",
        )
        .map(NameId)
    };
    let build_level = |levels: &[LevelNode], v: LevelView| -> LevelNode {
        LevelNode::build(
            v,
            |l| {
                let c = &levels[l.0 as usize];
                (c.hash, c.flags)
            },
            |m| names[m.0 as usize].hash,
        )
    };
    {
        let mut r = Reader {
            b: streams[2],
            pos: 0,
        };
        for i in 0..nl {
            let v = match r.byte()? {
                0 => None,
                1 => Some(LevelView::Zero),
                2 => Some(LevelView::Succ(LevelId(rel(&mut r, i, nl)?))),
                3 => Some(LevelView::Max(
                    LevelId(rel(&mut r, i, nl)?),
                    LevelId(rel(&mut r, i, nl)?),
                )),
                4 => Some(LevelView::IMax(
                    LevelId(rel(&mut r, i, nl)?),
                    LevelId(rel(&mut r, i, nl)?),
                )),
                5 => Some(LevelView::Param(level_name(&mut r)?)),
                6 => Some(LevelView::MVar(level_name(&mut r)?)),
                _ => return Err(err("level tag")),
            };
            match v {
                None => ready[i as usize] = true,
                Some(v) => {
                    let (ks, k) = level_kids(&v);
                    if ks[..k]
                        .iter()
                        .any(|&c| c < i && lviews[c as usize].is_none())
                    {
                        return Err(err("a level's child is not a level"));
                    }
                    if ks[..k].iter().all(|&c| ready[c as usize]) {
                        levels[i as usize] = build_level(&levels, v);
                        ready[i as usize] = true;
                    } else {
                        deferred.push(i);
                    }
                }
            }
            lviews.push(v);
        }
    }
    {
        let cell = std::cell::RefCell::new(&mut levels);
        build_deferred(
            &deferred,
            &mut ready,
            |i| {
                let (ks, k) = lviews[i as usize]
                    .as_ref()
                    .map(level_kids)
                    .ok_or_else(|| err("a level's child is not a level"))?;
                if ks[..k].iter().any(|&c| lviews[c as usize].is_none()) {
                    return Err(err("a level's child is not a level"));
                }
                Ok((ks, k))
            },
            |i| {
                let mut levels = cell.borrow_mut();
                let v = lviews[i as usize].expect("a level");
                levels[i as usize] = build_level(&levels, v);
                Ok(())
            },
        )?;
    }
    let level_ok: Vec<bool> = lviews.iter().map(Option::is_some).collect();
    drop(lviews);
    sections[S_LEVELS] = records(&levels, level_bytes);

    // Level lists: entries (arena byte offset, length, flags, hash) and the arena of ids.
    let nli = n[K_LIST];
    let mut list_info = vec![(0u64, 0u8); nli as usize];
    let mut list_ok = vec![false; nli as usize];
    {
        let mut r = Reader {
            b: streams[3],
            pos: 0,
        };
        let mut e = Vec::with_capacity(padded(nli) * 24);
        let mut a: Vec<u8> = Vec::new();
        let mut ids: Vec<u32> = Vec::new();
        for i in 0..nli as usize {
            let l = r.var()?;
            if l == 0 {
                put_u64(&mut e, HOLE);
                put_u32(&mut e, 0);
                put_u32(&mut e, 0);
                put_u64(&mut e, 0);
                continue;
            }
            let off = a.len() as u64;
            ids.clear();
            for _ in 0..l - 1 {
                let v = checked(
                    &mut r,
                    |v| level_ok.get(v).copied().unwrap_or(false),
                    "a list's level",
                )?;
                ids.push(v);
                put_u32(&mut a, v);
            }
            let (h, f) = crate::terms::levels_hash_flags_with(ids.iter().map(|&v| {
                let x = &levels[v as usize];
                (x.hash, x.flags)
            }));
            put_u64(&mut e, off);
            put_u32(&mut e, ids.len() as u32);
            put_u32(&mut e, u32::from(f));
            put_u64(&mut e, h);
            list_info[i] = (h, f);
            list_ok[i] = true;
        }
        e.resize(padded(nli) * 24, 0);
        sections[S_LIST_ENTRIES] = e;
        sections[S_LIST_ARENA] = a;
    }

    // The boxed objects, as they are; their hashes, for the expressions' and the indexes.
    let (nats, mdatas, syntaxes) = read_boxed([streams[5], streams[6], streams[7]], &n)?;
    let boxed_hash = |len: u32, get: &dyn Fn(u32) -> Option<u64>| -> Vec<Option<u64>> {
        (0..len).map(get).collect()
    };
    let nat_hash = boxed_hash(n[K_NAT], &|i| {
        nats.try_get(i).filter(|e| !e.ptr.is_null()).map(|e| e.hash)
    });
    let mdata_hash = boxed_hash(n[K_MDATA], &|i| {
        mdatas
            .try_get(i)
            .filter(|e| !e.ptr.is_null())
            .map(|e| e.hash)
    });
    let syntax_hash = boxed_hash(n[K_SYNTAX], &|i| {
        syntaxes
            .try_get(i)
            .filter(|e| !e.ptr.is_null())
            .map(|e| e.hash)
    });
    drop((nats, mdatas, syntaxes));
    sections[S_NATS] = streams[5].to_vec();
    sections[S_MDATAS] = streams[6].to_vec();
    sections[S_SYNTAXES] = streams[7].to_vec();

    // Expressions, built as they are read when their children are built (nearly all), else
    // after the rest (`build_deferred`, reading them again from where they start).
    let ne = n[K_EXPR];
    let nat_ok: Vec<bool> = nat_hash.iter().map(Option::is_some).collect();
    let mdata_ok: Vec<bool> = mdata_hash.iter().map(Option::is_some).collect();
    let nats_h: Vec<u64> = nat_hash.iter().map(|h| h.unwrap_or(0)).collect();
    let mdatas_h: Vec<u64> = mdata_hash.iter().map(|h| h.unwrap_or(0)).collect();
    let refs = Refs {
        names: &names,
        level_ok: &level_ok,
        list_ok: &list_ok,
        str_ok: &str_ok,
        nat_ok: &nat_ok,
        mdata_ok: &mdata_ok,
        n_exprs: ne,
    };
    let mut exprs = vec![ExprNode::default(); ne as usize];
    let mut ready = vec![false; ne as usize];
    let mut is_expr = vec![false; ne as usize];
    // The expressions read before their children were built, with their views, by id.
    let mut deferred: Vec<(u32, ExprView)> = Vec::new();
    let env = |exprs: &[ExprNode], v: ExprView| -> ExprNode {
        ExprNode::build(
            v,
            &Env {
                exprs,
                names: &names,
                levels: &levels,
                lists: &list_info,
                strs: &str_hash,
                nats: &nats_h,
                mdatas: &mdatas_h,
            },
        )
    };
    {
        let mut r = Reader {
            b: streams[4],
            pos: 0,
        };
        for i in 0..ne {
            match read_expr(&mut r, i, &refs)? {
                None => ready[i as usize] = true,
                Some(v) => {
                    is_expr[i as usize] = true;
                    let (ks, k) = expr_kids(&v);
                    if ks[..k].iter().any(|&c| c < i && !is_expr[c as usize]) {
                        return Err(err("an expression's child is not an expression"));
                    }
                    if ks[..k].iter().all(|&c| c < i && ready[c as usize]) {
                        exprs[i as usize] = env(&exprs, v);
                        ready[i as usize] = true;
                    } else {
                        deferred.push((i, v));
                    }
                }
            }
        }
    }
    if !deferred.is_empty() {
        // `deferred` is in id order: a binary search finds a view.
        let view = |i: u32| -> Result<ExprView, String> {
            deferred
                .binary_search_by_key(&i, |d| d.0)
                .map(|k| deferred[k].1)
                .map_err(|_| err("an expression's child is not an expression"))
        };
        let ids: Vec<u32> = deferred.iter().map(|d| d.0).collect();
        let cell = std::cell::RefCell::new(&mut exprs);
        build_deferred(
            &ids,
            &mut ready,
            |i| {
                let (ks, k) = expr_kids(&view(i)?);
                if ks[..k].iter().any(|&c| !is_expr[c as usize]) {
                    return Err(err("an expression's child is not an expression"));
                }
                Ok((ks, k))
            },
            |i| {
                let v = view(i)?;
                let x = env(&cell.borrow(), v);
                cell.borrow_mut()[i as usize] = x;
                Ok(())
            },
        )?;
    }
    sections[S_EXPRS] = records(&exprs, expr_bytes);

    // Indexes: every object by its hash, in id order (as `to_bytes`).
    let count = |ok: &[bool]| ok.iter().filter(|&&b| b).count();
    let name_ok: Vec<bool> = names.iter().map(|x| !x.is_hole()).collect();
    sections[S_INDEX + K_NAME] = index_section(
        count(&name_ok),
        (0..nn)
            .filter(|&i| name_ok[i as usize])
            .map(|i| (i, names[i as usize].hash)),
    );
    sections[S_INDEX + K_STR] = index_section(
        count(&str_ok),
        (0..ns)
            .filter(|&i| str_ok[i as usize])
            .map(|i| (i, str_hash[i as usize])),
    );
    sections[S_INDEX + K_LEVEL] = index_section(
        count(&level_ok),
        (0..nl)
            .filter(|&i| level_ok[i as usize])
            .map(|i| (i, levels[i as usize].hash)),
    );
    sections[S_INDEX + K_LIST] = index_section(
        count(&list_ok),
        (0..nli)
            .filter(|&i| list_ok[i as usize])
            .map(|i| (i, list_info[i as usize].0)),
    );
    sections[S_INDEX + K_EXPR] = index_section(
        count(&is_expr),
        (0..ne)
            .filter(|&i| is_expr[i as usize])
            .map(|i| (i, exprs[i as usize].hash())),
    );
    drop(exprs);
    for (k, h) in [
        (K_NAT, &nat_hash),
        (K_MDATA, &mdata_hash),
        (K_SYNTAX, &syntax_hash),
    ] {
        sections[S_INDEX + k] = index_section(
            h.iter().filter(|x| x.is_some()).count(),
            h.iter()
                .enumerate()
                .filter_map(|(i, x)| x.map(|x| (i as u32, x))),
        );
    }
    Ok(assemble(&n, &sections))
}

/// Whether two store files are the same store: every section byte for byte, except the padding
/// bytes of name and level records, which `to_bytes` copies as they are in memory.
#[cfg(test)]
pub(crate) fn same_store_files(a: &[u8], b: &[u8]) -> Result<(), String> {
    use crate::mapped::S_NAMES as SN;
    let header = |x: &[u8]| -> Vec<(usize, usize)> {
        let table = 8 + 4 * 5 + 4 * KINDS + 4;
        (0..SECTIONS)
            .map(|i| {
                let t = table + 16 * i;
                let off = u64::from_le_bytes(x[t..t + 8].try_into().unwrap()) as usize;
                let len = u64::from_le_bytes(x[t + 8..t + 16].try_into().unwrap()) as usize;
                (off, len)
            })
            .collect()
    };
    let (ha, hb) = (header(a), header(b));
    if a[..8 + 4 * 5 + 4 * KINDS] != b[..8 + 4 * 5 + 4 * KINDS] {
        return Err("headers differ".into());
    }
    for s in 0..SECTIONS {
        let (sa, sb) = (
            &a[ha[s].0..ha[s].0 + ha[s].1],
            &b[hb[s].0..hb[s].0 + hb[s].1],
        );
        if sa.len() != sb.len() {
            return Err(format!("section {s}: {} vs {} bytes", sa.len(), sb.len()));
        }
        let (size, fields): (usize, Vec<std::ops::Range<usize>>) = match s {
            x if x == SN => (
                std::mem::size_of::<NameNode>(),
                vec![
                    std::mem::offset_of!(NameNode, kind)..std::mem::offset_of!(NameNode, kind) + 1,
                    std::mem::offset_of!(NameNode, prefix)
                        ..std::mem::offset_of!(NameNode, prefix) + 4,
                    std::mem::offset_of!(NameNode, payload)
                        ..std::mem::offset_of!(NameNode, payload) + 8,
                    std::mem::offset_of!(NameNode, hash)..std::mem::offset_of!(NameNode, hash) + 8,
                ],
            ),
            S_LEVELS => (
                std::mem::size_of::<LevelNode>(),
                vec![
                    std::mem::offset_of!(LevelNode, kind)
                        ..std::mem::offset_of!(LevelNode, kind) + 2,
                    std::mem::offset_of!(LevelNode, a)..std::mem::offset_of!(LevelNode, a) + 4,
                    std::mem::offset_of!(LevelNode, b)..std::mem::offset_of!(LevelNode, b) + 4,
                    std::mem::offset_of!(LevelNode, hash)
                        ..std::mem::offset_of!(LevelNode, hash) + 8,
                ],
            ),
            _ => {
                if sa != sb {
                    let at = sa.iter().zip(sb).position(|(x, y)| x != y).unwrap();
                    return Err(format!("section {s} differs at byte {at}"));
                }
                continue;
            }
        };
        for (i, (ra, rb)) in sa.chunks(size).zip(sb.chunks(size)).enumerate() {
            for f in &fields {
                if ra[f.clone()] != rb[f.clone()] {
                    return Err(format!("section {s}: record {i} differs"));
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinderInfo, Store, TermsMut};

    /// A store with every kind of object, built by two builders (whose id blocks leave unused
    /// slots), frozen.
    fn sample() -> Frozen {
        let store = Store::new();
        let mut b1 = store.builder();
        let mut b2 = store.builder();
        let u = b1.mk_name_from_dotted("u");
        let pu = b1.mk_param(u);
        let s = b1.mk_sort(pu);
        let x = b2.mk_name_from_dotted("x.y");
        let z = b2.mk_name_num(x, 3);
        let v0 = b2.mk_bvar(0);
        let v1 = b1.mk_bvar(1);
        let app = b1.mk_app(v1, v0);
        let lam = b2.mk_lam(z, s, app, BinderInfo::InstImplicit);
        let pi = b1.mk_pi(x, s, lam, BinderInfo::Implicit);
        let ls = b2.intern_levels(&[pu, pu]);
        let c = b2.mk_const(u, ls);
        let lit = b1.mk_str_lit("hé");
        let big = b2.mk_nat_lit(&(num_bigint::BigUint::from(1u8) << 100));
        let small = b1.mk_nat_small(7);
        let l = b2.mk_let(x, c, lit, app, true);
        let p = b1.mk_proj(u, 2, l);
        let m = b2.intern_mdata(crate::KVMap(vec![(x, crate::DataValue::Bool(true))]));
        let md = b1.mk_mdata(m, pi);
        let _ = (big, small, p, md);
        drop((b1, b2));
        store.freeze()
    }

    /// spec 018 FR11: a store's compact form unpacks to the store file `to_bytes` writes (every
    /// section the same, ids and unused slots kept), and is smaller; the sample has an expression
    /// whose child has a larger id (built after it is read).
    #[test]
    fn compact_form_unpacks_to_the_same_store_file() {
        let f = sample();
        let ne = f.data.len(K_EXPR);
        let later_child = (0..ne).any(|i| {
            let x = crate::terms::Terms::expr(&f, ExprId(i));
            !x.is_hole() && {
                let (ks, k) = expr_kids(&x.view());
                ks[..k].iter().any(|&c| c > i)
            }
        });
        assert!(later_child, "the sample exercises building after reading");
        let full = f.to_bytes();
        let c = f.to_compact();
        assert!(c.len() * 4 < full.len(), "{} vs {}", c.len(), full.len());
        let back = compact_to_bytes(&c).unwrap();
        same_store_files(&full, &back).unwrap();
        // The unpacked file opens and validates (spec 003 FR14).
        let mapped = Frozen::open_mapped(std::sync::Arc::new(back)).unwrap();
        mapped.validate().unwrap();
    }

    /// spec 003 FR14: a truncated compact store, or one whose expression refers past the end, is
    /// refused with an error.
    #[test]
    fn malformed_compact_stores_are_refused() {
        let c = sample().to_compact();
        // A count larger than its stream is refused before anything is sized by it.
        let mut huge = c.clone();
        let k = 12 + 4 * K_EXPR;
        huge[k..k + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(compact_to_bytes(&huge).is_err());
        // A string longer than any stream (its length a varint near 2^64) is refused.
        let mut long = c.clone();
        let s0 = 12 + 4 * KINDS + 8;
        let first = long.iter().skip(s0).position(|&b| b != 0).unwrap() + s0;
        long.splice(
            first..first + 1,
            [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01],
        );
        assert!(compact_to_bytes(&long).is_err());
        for cut in [4, 20, c.len() / 2, c.len() - 1] {
            assert!(compact_to_bytes(&c[..cut]).is_err(), "cut at {cut}");
        }
        // The expression stream is the fifth; its last record's last child points far back.
        let mut bad = c.clone();
        let last = bad.len() - 1;
        let _ = last;
        let mut pos = 12 + 4 * KINDS;
        for _ in 0..4 {
            let len = u64::from_le_bytes(bad[pos..pos + 8].try_into().unwrap()) as usize;
            pos += 8 + len;
        }
        let len = u64::from_le_bytes(bad[pos..pos + 8].try_into().unwrap()) as usize;
        let start = pos + 8;
        // Rewrite the first application's first child distance to a huge one.
        let s = &mut bad[start..start + len];
        let app = s.iter().position(|&t| t == E_APP).expect("an application");
        s[app + 1] = 0x7e;
        assert!(compact_to_bytes(&bad).is_err());
    }
}
