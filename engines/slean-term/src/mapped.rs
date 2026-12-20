//! A store's backing bytes and its validation: [`Frozen::validate`] checks every id a store holds
//! before the store is handed out (spec 003 FR14), so that reads through them, unchecked, stay
//! in bounds: the store a pack's expression rows are read in place into
//! ([`crate::Store::freeze_over_expr_rows`]) is checked so.

use crate::chunked::Chunked;
use crate::ids::ExprId;
use crate::mdata::{DataValue, NatValue, Preresolved, SourceInfo, Substring, SyntaxNode};
use crate::node::*;
use crate::store::{
    BoxEntry, Frozen, K_BYTES, K_EXPR, K_LEVEL, K_LIST, K_MDATA, K_NAME, K_NAT, K_STR, K_SYNTAX,
};
use crate::terms::Terms;
use std::sync::Arc;

/// The bytes a store's expression rows are read in place from (an `Mmap`, a `Vec<u8>`, ...).
pub type Backing = Arc<dyn AsRef<[u8]> + Send + Sync>;

/// Number of ids reserved per kind (an upper bound on the objects: unused slots are holes).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TermCounts {
    /// Names.
    pub names: u32,
    /// Strings.
    pub strs: u32,
    /// Universe levels.
    pub levels: u32,
    /// Lists of universe levels.
    pub level_lists: u32,
    /// Expressions.
    pub exprs: u32,
    /// Natural numbers of at least 64 bits.
    pub nats: u32,
    /// Metadata maps.
    pub mdatas: u32,
    /// Syntax nodes.
    pub syntaxes: u32,
    /// Byte arrays (`Literal.byteArrayVal`, Lean v4.38).
    pub bytes: u32,
}

impl Frozen {
    /// The number of ids reserved per kind.
    pub fn counts(&self) -> TermCounts {
        let d = &self.data;
        TermCounts {
            names: d.len(K_NAME),
            strs: d.len(K_STR),
            levels: d.len(K_LEVEL),
            level_lists: d.len(K_LIST),
            exprs: d.len(K_EXPR),
            nats: d.len(K_NAT),
            mdatas: d.len(K_MDATA),
            syntaxes: d.len(K_SYNTAX),
            bytes: d.len(K_BYTES),
        }
    }

    /// Checks that every id stored in the store refers to an existing object of its kind
    /// ([`crate::Store::freeze_over_expr_rows`] runs it before handing out a store whose
    /// expressions are a pack's rows: spec 003 FR14).
    pub fn validate(&self) -> Result<(), String> {
        let c = self.counts();
        let d = &self.data;
        // Which ids hold an object: a reference to an unused slot (a hole) is as bad as one
        // past the end (a hole box is null).
        let names = Bits::of(c.names, |i| {
            d.names.try_get(i).is_some_and(|x| !x.is_hole())
        });
        let strs = Bits::of(c.strs, |i| {
            d.strs.try_get(i).is_some_and(|e| !e.ptr.is_null())
        });
        let levels = Bits::of(c.levels, |i| {
            d.levels
                .try_get(i)
                .is_some_and(|x| x.kind() != LevelKind::Hole)
        });
        let lists = Bits::of(c.level_lists, |i| {
            d.lists.try_get(i).is_some_and(|e| !e.ptr.is_null())
        });
        let exprs = Bits::of_par(c.exprs, |i| {
            d.exprs.try_get(i).is_some_and(|x| !x.is_hole())
        });
        let nats = boxed_bits(&d.nats, c.nats);
        let mdatas = boxed_bits(&d.mdatas, c.mdatas);
        let syntaxes = boxed_bits(&d.syntaxes, c.syntaxes);
        let bytes = Bits::of(c.bytes, |i| {
            d.bytes.try_get(i).is_some_and(|e| !e.ptr.is_null())
        });
        let mut bad: Option<String> = None;
        let mut note = |what: &str, i: u32| {
            if bad.is_none() {
                bad = Some(format!("{what} {i}"));
            }
        };
        if let Some(i) = first_bad(&names, |i| match d.names.get(i).view() {
            NameView::Anonymous => true,
            NameView::Str(p, s) => names.has(p.0) && strs.has(s.0),
            NameView::Num(p, _) => names.has(p.0),
        }) {
            note("name", i);
        }
        for i in levels.iter() {
            let good = match d.levels.get(i).view() {
                LevelView::Zero => true,
                LevelView::Succ(a) => levels.has(a.0),
                LevelView::Max(a, b) | LevelView::IMax(a, b) => levels.has(a.0) && levels.has(b.0),
                LevelView::Param(n) | LevelView::MVar(n) => names.has(n.0),
            };
            if !good {
                note("level", i);
            }
        }
        for i in lists.iter() {
            if d.lists.get(i).as_slice().iter().any(|l| !levels.has(l.0)) {
                note("level list", i);
            }
        }
        if let Some(i) = first_bad(&exprs, |i| match d.expr_view(ExprId(i)) {
            ExprView::BVar(_) | ExprView::NatSmall(_) | ExprView::FVar(_) => true,
            ExprView::MVar(n) => names.has(n.0),
            ExprView::Sort(l) => levels.has(l.0),
            ExprView::Const(n, ls) => names.has(n.0) && lists.has(ls.0),
            ExprView::App(f, a) => exprs.has(f.0) && exprs.has(a.0),
            ExprView::Lam(n, t, b, _) | ExprView::Pi(n, t, b, _) => {
                names.has(n.0) && exprs.has(t.0) && exprs.has(b.0)
            }
            ExprView::Let(n, t, v, b, _) => {
                names.has(n.0) && exprs.has(t.0) && exprs.has(v.0) && exprs.has(b.0)
            }
            ExprView::NatBig(n) => nats.has(n.0),
            ExprView::Str(s) => strs.has(s.0),
            ExprView::ByteArray(b) => bytes.has(b.0),
            ExprView::MData(m, e) => mdatas.has(m.0) && exprs.has(e.0),
            ExprView::Proj(n, _, e) => names.has(n.0) && exprs.has(e.0),
        }) {
            note("expr", i);
        }
        let nat_ok = |v: &NatValue| match v {
            NatValue::Small(_) => true,
            NatValue::Big(n) => nats.has(n.0),
        };
        for i in mdatas.iter() {
            let good = d.mdatas.get(i).get().0.iter().all(|(k, v)| {
                names.has(k.0)
                    && match v {
                        DataValue::String(s) => strs.has(s.0),
                        DataValue::Bool(_) => true,
                        DataValue::Name(n) => names.has(n.0),
                        DataValue::Nat(v) | DataValue::Int { mag: v, .. } => nat_ok(v),
                        DataValue::Syntax(s) => syntaxes.has(s.0),
                    }
            });
            if !good {
                note("metadata", i);
            }
        }
        let sub_ok = |s: &Substring| strs.has(s.str.0);
        let info_ok = |info: &SourceInfo| match info {
            SourceInfo::Original {
                leading, trailing, ..
            } => sub_ok(leading) && sub_ok(trailing),
            SourceInfo::Synthetic { .. } | SourceInfo::None => true,
        };
        for i in syntaxes.iter() {
            let good = match d.syntaxes.get(i).get() {
                SyntaxNode::Missing => true,
                SyntaxNode::Node { info, kind, args } => {
                    info_ok(info) && names.has(kind.0) && args.iter().all(|a| syntaxes.has(a.0))
                }
                SyntaxNode::Atom { info, val } => info_ok(info) && strs.has(val.0),
                SyntaxNode::Ident {
                    info,
                    raw_val,
                    val,
                    preresolved,
                } => {
                    info_ok(info)
                        && sub_ok(raw_val)
                        && names.has(val.0)
                        && preresolved.iter().all(|p| match p {
                            Preresolved::Namespace(n) => names.has(n.0),
                            Preresolved::Decl(n, fs) => {
                                names.has(n.0) && fs.iter().all(|f| strs.has(f.0))
                            }
                        })
                }
            };
            if !good {
                note("syntax", i);
            }
        }
        match bad {
            Some(b) => Err(format!("slean-term store: {b} refers to a missing object")),
            None => Ok(()),
        }
    }
}

/// One bit per id: whether the slot holds an object.
struct Bits(Vec<u64>, u32);

/// Threads for the passes over a whole kind (the expressions are most of a store).
fn threads() -> usize {
    std::thread::available_parallelism().map_or(1, |t| t.get().min(8))
}

impl Bits {
    /// The ids `0..n` that `live` accepts.
    fn of(n: u32, live: impl Fn(u32) -> bool) -> Bits {
        let mut v = vec![0u64; (n as usize).div_ceil(64)];
        for i in 0..n {
            if live(i) {
                v[(i / 64) as usize] |= 1 << (i % 64);
            }
        }
        Bits(v, n)
    }

    /// [`Bits::of`], decided a word of 64 ids at a time on a few threads.
    fn of_par(n: u32, live: impl Fn(u32) -> bool + Sync) -> Bits {
        let mut v = vec![0u64; (n as usize).div_ceil(64)];
        let per = v.len().div_ceil(threads()).max(1);
        let live = &live;
        std::thread::scope(|s| {
            for (k, words) in v.chunks_mut(per).enumerate() {
                s.spawn(move || {
                    for (j, w) in words.iter_mut().enumerate() {
                        let first = ((k * per + j) * 64) as u64;
                        for b in 0..64u64 {
                            let i = first + b;
                            if i < u64::from(n) && live(i as u32) {
                                *w |= 1 << b;
                            }
                        }
                    }
                });
            }
        });
        Bits(v, n)
    }

    #[inline]
    fn has(&self, i: u32) -> bool {
        i < self.1 && self.0[(i / 64) as usize] & (1 << (i % 64)) != 0
    }

    fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        (0..self.1).filter(|&i| self.has(i))
    }
}

/// The holes of a table of boxed objects (null boxes, or chunks never written).
fn boxed_bits<T>(t: &Chunked<BoxEntry<T>>, n: u32) -> Bits {
    Bits::of(n, |i| t.try_get(i).is_some_and(|b| !b.ptr.is_null()))
}

/// The first live id that `ok` refuses, checked on a few threads (the expressions are most
/// of a store, and the names most of the rest).
fn first_bad(live: &Bits, ok: impl Fn(u32) -> bool + Sync) -> Option<u32> {
    let n = live.1;
    let threads = threads();
    let per = n.div_ceil(threads as u32).max(1);
    let ok = &ok;
    std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads as u32)
            .map(|t| {
                s.spawn(move || {
                    let start = (u64::from(t) * u64::from(per)).min(u64::from(n)) as u32;
                    let end = (u64::from(start) + u64::from(per)).min(u64::from(n)) as u32;
                    (start..end).find(|&i| live.has(i) && !ok(i))
                })
            })
            .collect();
        hs.into_iter()
            .filter_map(|h| h.join().expect("validation thread"))
            .min()
    })
}
