//! `Frozen::to_bytes` / `Frozen::open_mapped` round trips.

use slean_term::*;
use std::sync::Arc;

/// Bytes with 8-byte alignment, like a file mapping: the first `.1` bytes of the words.
struct Aligned(Arc<Vec<u64>>, usize);

impl AsRef<[u8]> for Aligned {
    fn as_ref(&self) -> &[u8] {
        // SAFETY: viewing initialized `u64`s as bytes.
        unsafe { std::slice::from_raw_parts(self.0.as_ptr() as *const u8, self.1) }
    }
}

fn aligned(b: &[u8]) -> Backing {
    Arc::new(Aligned(Arc::new(words(b)), b.len()))
}

/// `b` as little-endian words, its last one zero-padded.
fn words(b: &[u8]) -> Vec<u64> {
    b.chunks(8)
        .map(|c| {
            let mut w = [0u8; 8];
            w[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(w)
        })
        .collect()
}

/// Sets byte `i` of little-endian words `w` to `v`.
fn set_byte(w: &mut [u64], i: usize, v: u8) {
    let s = 8 * (i % 8);
    w[i / 8] = (w[i / 8] & !(0xff << s)) | (u64::from(v) << s);
}

/// A store with every kind of object, interned from several threads (which leaves holes).
fn sample() -> (Frozen, Vec<ExprId>) {
    let store = Store::new();
    let roots: Vec<ExprId> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..4)
            .map(|t| {
                let store = &store;
                s.spawn(move || {
                    let mut b = store.builder();
                    let nat = b.mk_name_from_dotted("Nat");
                    let x = b.mk_name_from_dotted(&format!("x.{t}"));
                    let u = b.mk_name_from_dotted("u");
                    let lu = b.mk_param(u);
                    let l1 = b.mk_succ(lu);
                    let l2 = b.mk_max(l1, lu);
                    let ls = b.intern_levels(&[l2, lu]);
                    let c = b.mk_const(nat, ls);
                    let v = b.mk_bvar(t);
                    let big = b.mk_nat_from_limbs(&[1, 2, 3]);
                    let s = b.mk_str_lit("héllo ✝");
                    let k = b.mk_name_from_dotted("_inaccessible");
                    let syn_info = SourceInfo::Synthetic {
                        pos: 3,
                        end_pos: 7,
                        canonical: true,
                    };
                    let atom_str = b.intern_str("(");
                    let atom = b.intern_syntax(SyntaxNode::Atom {
                        info: syn_info,
                        val: atom_str,
                    });
                    let kind = b.mk_name_from_dotted("Lean.Parser.Term.paren");
                    let node = b.intern_syntax(SyntaxNode::Node {
                        info: SourceInfo::None,
                        kind,
                        args: vec![atom],
                    });
                    let big_id = match b.expr_view(big) {
                        ExprView::NatBig(n) => n,
                        _ => unreachable!(),
                    };
                    let m = b.intern_mdata(KVMap(vec![
                        (k, DataValue::Bool(true)),
                        (k, DataValue::Syntax(node)),
                        (
                            k,
                            DataValue::Int {
                                neg: true,
                                mag: NatValue::Big(big_id),
                            },
                        ),
                    ]));
                    let md = b.mk_mdata(m, s);
                    let app = b.mk_app(c, v);
                    let app2 = b.mk_app(app, big);
                    let app3 = b.mk_app(app2, md);
                    let lam = b.mk_lam(x, c, app3, BinderInfo::Implicit);
                    let prj = b.mk_proj(nat, 2, lam);
                    b.mk_let(x, c, prj, v, true)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    (store.freeze(), roots)
}

#[test]
fn mapped_store_has_the_same_objects() {
    let (frozen, roots) = sample();
    let bytes = frozen.to_bytes();
    let mapped = Frozen::open_mapped(aligned(&bytes)).unwrap();
    assert!(mapped.is_mapped() && !frozen.is_mapped());
    assert_eq!(mapped.counts(), frozen.counts());
    mapped.validate().unwrap();
    let mut n = 0;
    frozen.for_each_expr(|id, node, cold| {
        n += 1;
        let m = mapped.expr(id);
        assert_eq!(mapped.expr_view(id), node.view(cold));
        assert_eq!(mapped.expr_hash(id), cold.hash());
        assert_eq!(m.loose_bvar_range(), node.loose_bvar_range());
        assert_eq!(m.flags(), node.flags());
        match node.view(cold) {
            ExprView::Const(c, ls) => {
                assert_eq!(frozen.name_to_string(c), mapped.name_to_string(c));
                assert_eq!(frozen.levels(ls), mapped.levels(ls));
            }
            ExprView::NatBig(x) => assert_eq!(frozen.nat(x), mapped.nat(x)),
            ExprView::Str(s) => assert_eq!(frozen.str(s), mapped.str(s)),
            ExprView::MData(md, _) => {
                assert_eq!(frozen.mdata(md), mapped.mdata(md));
                for (_, v) in &frozen.mdata(md).0 {
                    if let DataValue::Syntax(s) = v {
                        assert_eq!(frozen.syntax(*s), mapped.syntax(*s));
                    }
                }
            }
            _ => {}
        }
    });
    assert!(n > 20);
    frozen.for_each_name(|id, node| {
        assert_eq!(mapped.name(id).view(), node.view());
        assert_eq!(mapped.name_hash(id), node.hash());
    });
    // A second serialization of the mapped store is identical.
    assert_eq!(mapped.to_bytes(), bytes);
    drop(roots);
}

#[test]
fn local_overlay_finds_mapped_nodes() {
    let (frozen, roots) = sample();
    let mapped = Frozen::open_mapped(aligned(&frozen.to_bytes())).unwrap();
    let mut local = mapped.local();
    // Re-interning existing objects through the overlay gives their base ids.
    let nat = local.mk_name_from_dotted("Nat");
    assert!(!nat.is_local());
    let u = local.mk_name_from_dotted("u");
    let lu = local.mk_param(u);
    assert!(!lu.is_local());
    for &r in &roots {
        // Rebuild each root bottom-up through the overlay.
        let rebuilt = rebuild(&mapped, &mut local, r);
        assert_eq!(rebuilt, r);
    }
    // A new object gets a local id.
    let fresh = local.mk_name_from_dotted("not.in.the.base");
    assert!(fresh.is_local());
}

fn rebuild(base: &Frozen, local: &mut Local<'_>, e: ExprId) -> ExprId {
    let name = |local: &mut Local<'_>, n: NameId| {
        let s = base.name_to_string(n);
        local.mk_name_from_dotted(&s)
    };
    match base.expr_view(e) {
        ExprView::BVar(i) => local.mk_bvar(i),
        ExprView::Const(c, ls) => {
            let c = name(local, c);
            let ls: Vec<LevelId> = base.levels(ls).to_vec();
            let ls = local.intern_levels(&ls);
            local.mk_const(c, ls)
        }
        ExprView::App(f, a) => {
            let f = rebuild(base, local, f);
            let a = rebuild(base, local, a);
            local.mk_app(f, a)
        }
        ExprView::Lam(n, t, b, bi) => {
            let n = name(local, n);
            let t = rebuild(base, local, t);
            let b = rebuild(base, local, b);
            local.mk_lam(n, t, b, bi)
        }
        ExprView::Let(n, t, v, b, nd) => {
            let n = name(local, n);
            let t = rebuild(base, local, t);
            let v = rebuild(base, local, v);
            let b = rebuild(base, local, b);
            local.mk_let(n, t, v, b, nd)
        }
        ExprView::Proj(s, i, x) => {
            let s = name(local, s);
            let x = rebuild(base, local, x);
            local.mk_proj(s, i, x)
        }
        ExprView::NatBig(n) => {
            let v = base.nat(n).clone();
            local.mk_nat_lit(&v)
        }
        ExprView::Str(s) => {
            let s = base.str(s).to_string();
            local.mk_str_lit(&s)
        }
        ExprView::MData(m, x) => {
            let kv = base.mdata(m).clone();
            let m = local.intern_mdata(kv);
            let x = rebuild(base, local, x);
            local.mk_mdata(m, x)
        }
        v => panic!("unexpected node {v:?}"),
    }
}

#[test]
fn rejects_corrupt_files() {
    let (frozen, _) = sample();
    let bytes = frozen.to_bytes();
    assert!(Frozen::open_mapped(aligned(b"garbage")).is_err());
    let mut truncated = bytes.clone();
    truncated.truncate(bytes.len() / 2);
    assert!(Frozen::open_mapped(aligned(&truncated)).is_err());
}

/// spec 003 FR14: a string entry outside its arena is refused when the store is opened.
#[test]
fn validate_catches_bad_string_offsets() {
    let (frozen, _) = sample();
    let mut bytes = frozen.to_bytes();
    // Section table: 16-byte (offset, len) entries after the 64-byte header; strings' entries
    // are section 3. Point the first string past its arena: opening refuses the file
    // (spec 003 FR14).
    let t = 64 + 16 * 3;
    let off = u64::from_le_bytes(bytes[t..t + 8].try_into().unwrap()) as usize;
    bytes[off..off + 8].copy_from_slice(&(1u64 << 40).to_le_bytes());
    let err = open_err(&bytes);
    assert!(err.contains("string 0"), "{err}");
}

/// Why opening `bytes` fails.
fn open_err(bytes: &[u8]) -> String {
    match Frozen::open_mapped(aligned(bytes)) {
        Ok(_) => panic!("the corrupted store opened"),
        Err(e) => e,
    }
}

/// Section `i`'s byte range (the section table follows the 64-byte header).
fn section(bytes: &[u8], i: usize) -> std::ops::Range<usize> {
    let t = 64 + 16 * i;
    let off = u64::from_le_bytes(bytes[t..t + 8].try_into().unwrap()) as usize;
    let len = u64::from_le_bytes(bytes[t + 8..t + 16].try_into().unwrap()) as usize;
    off..off + len
}

/// Sections of the format: the node arrays, the expressions' cold halves (10), then (from 11) one
/// index per kind.
const S_LEVELS: usize = 1;
const S_EXPRS: usize = 2;
const S_STR_INDEX: usize = 11 + 1;
const S_EXPR_INDEX: usize = 11 + 4;

/// The byte offset of the first expression node of kind `kind` (16-byte nodes, the kind in
/// the first byte, the first child in bytes 4..8).
fn first_node(bytes: &[u8], kind: u8) -> usize {
    let r = section(bytes, S_EXPRS);
    (r.start..r.end)
        .step_by(16)
        .find(|&o| bytes[o] == kind)
        .expect("a node of that kind")
}

const APP: u8 = 6;

fn u32_at(bytes: &[u8], o: usize) -> u32 {
    u32::from_le_bytes(bytes[o..o + 4].try_into().unwrap())
}

/// spec 003 FR14: a level's or an expression's kind byte outside its enum is refused before
/// any node is read.
#[test]
fn refuses_a_node_kind_outside_its_enum() {
    let (frozen, _) = sample();
    let good = frozen.to_bytes();
    let mut bytes = good.clone();
    let o = first_node(&bytes, APP);
    bytes[o] = 200;
    assert!(open_err(&bytes).contains("node kind"));
    let mut bytes = good;
    let r = section(&bytes, S_LEVELS);
    let o = (r.start..r.end)
        .step_by(24)
        .find(|&o| bytes[o] != 0)
        .unwrap();
    bytes[o] = 7;
    assert!(open_err(&bytes).contains("node kind"));
}

/// spec 003 FR14: a child id past the end of its kind is refused when the store is opened.
#[test]
fn refuses_a_child_past_the_end() {
    let (frozen, _) = sample();
    let mut bytes = frozen.to_bytes();
    let o = first_node(&bytes, APP);
    let past = frozen.counts().exprs + 5;
    bytes[o + 4..o + 8].copy_from_slice(&past.to_le_bytes());
    let err = open_err(&bytes);
    assert!(err.contains("refers to a missing object"), "{err}");
}

/// spec 003 FR14: a child that is an unused slot (a hole) is refused like a missing one.
#[test]
fn refuses_a_child_that_is_an_unused_slot() {
    let (frozen, _) = sample();
    let mut bytes = frozen.to_bytes();
    let o = first_node(&bytes, APP);
    let child = u32_at(&bytes, o + 4) as usize;
    let at = section(&bytes, S_EXPRS).start + 16 * child;
    bytes[at..at + 16].fill(0);
    let err = open_err(&bytes);
    assert!(err.contains("refers to a missing object"), "{err}");
}

/// spec 003 FR14: an index slot holding a string id that is not a string is refused (a
/// lookup would read the entry it names).
#[test]
fn refuses_an_index_slot_of_a_missing_string() {
    let (frozen, _) = sample();
    let mut bytes = frozen.to_bytes();
    let r = section(&bytes, S_STR_INDEX);
    let slot = (r.start..r.end)
        .step_by(8)
        .find(|&o| u32_at(&bytes, o + 4) != 0)
        .unwrap();
    let past = frozen.counts().strs + 10;
    bytes[slot + 4..slot + 8].copy_from_slice(&past.to_le_bytes());
    let err = open_err(&bytes);
    assert!(err.contains("string index"), "{err}");
}

/// spec 003 FR14: an expression index whose every slot is full of ids past the end makes a
/// lookup miss: it neither loops nor reads past the expressions.
#[test]
fn a_corrupted_expression_index_misses() {
    let (frozen, _) = sample();
    let mut bytes = frozen.to_bytes();
    let r = section(&bytes, S_EXPR_INDEX);
    let past = frozen.counts().exprs + 1;
    for o in (r.start..r.end).step_by(8) {
        bytes[o + 4..o + 8].copy_from_slice(&past.to_le_bytes());
    }
    let mapped = Frozen::open_mapped(aligned(&bytes)).expect("the slots are bounded at lookup");
    let mut local = mapped.local();
    let e = local.mk_bvar(0);
    assert_ne!(e.0 & LOCAL_BIT, 0, "the lookup missed: a new local node");
}

/// Opens the first `len` bytes of `buf` as a store without letting a panic escape: `None` for a
/// panic, else whether it opened. A store that opens is read whole, through every reader that
/// follows an id or an arena offset, as the kernel would; it is dropped before this returns.
fn open_and_read(buf: &Arc<Vec<u64>>, len: usize) -> Option<bool> {
    let bytes: Backing = Arc::new(Aligned(buf.clone(), len));
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let Ok(store) = Frozen::open_mapped(bytes) else {
            return false;
        };
        store.for_each_expr(|_, node, cold| {
            let _ = (node.view(cold), cold.hash(), node.flags());
            match node.view(cold) {
                ExprView::Const(c, ls) => {
                    let _ = (store.name_to_string(c), store.levels(ls));
                }
                ExprView::MVar(n) | ExprView::Proj(n, _, _) => {
                    let _ = store.name_to_string(n);
                }
                ExprView::Lam(n, _, _, _) | ExprView::Pi(n, _, _, _) | ExprView::Let(n, ..) => {
                    let _ = store.name_to_string(n);
                }
                ExprView::NatBig(x) => {
                    let _ = store.nat(x);
                }
                ExprView::Str(s) => {
                    let _ = store.str(s);
                }
                ExprView::MData(md, _) => {
                    for (k, v) in &store.mdata(md).0 {
                        let _ = store.name_to_string(*k);
                        if let DataValue::Syntax(s) = v {
                            let _ = store.syntax(*s);
                        }
                    }
                }
                _ => {}
            }
        });
        store.for_each_name(|id, _| {
            let _ = (store.name_to_string(id), store.name_hash(id));
        });
        true
    }))
    .ok()
}

/// spec 003 FR14: a store file cut short anywhere, any byte of its header and section table
/// changed, or bytes changed across its sections is refused, or opens to a store that reads back
/// whole without a panic: opening trusts no byte it has not checked. (The negative control: the
/// untouched file opens.)
#[test]
fn every_truncation_and_corruption_is_refused_or_read_safely() {
    let (frozen, _) = sample();
    let good = frozen.to_bytes();
    let total = good.len();
    let mut buf = Arc::new(words(&good));
    assert_eq!(
        open_and_read(&buf, total),
        Some(true),
        "the untouched store opens"
    );
    let table_end = section(&good, 0).start;
    let (mut cases, mut opened) = (0usize, 0usize);
    let mut tally = |r: Option<bool>, what: &dyn Fn() -> String| {
        cases += 1;
        match r {
            None => panic!("{}: panicked", what()),
            Some(true) => opened += 1,
            Some(false) => {}
        }
    };
    // Every 8th length through the header and the section table, then 40 lengths spread over the
    // sections (a store pads its arrays to whole chunks: 7.9 MB here, 12 ms an open).
    let spread = move |n: usize| (0..n).map(move |i| table_end + (total - table_end) * i / n);
    for len in (0..table_end).step_by(8).chain(spread(40)) {
        tally(open_and_read(&buf, len), &|| format!("cut at {len}"));
    }
    // Every header and section-table byte changed (its top bit flipped, or set to 0xff), and the
    // low byte of each of their fields off by one; 100 bytes spread over the sections and every
    // byte of each node array's first two nodes. Changed in place, then restored.
    let firsts: Vec<usize> = [0usize, 1, 2]
        .into_iter()
        .flat_map(|s| {
            let r = section(&good, s);
            r.start..(r.start + 48).min(r.end)
        })
        .collect();
    let header = (0..table_end)
        .map(|at| (at, if at % 2 == 0 { good[at] ^ 0x80 } else { 0xff }))
        .chain((8..table_end).step_by(4).map(|at| (at, good[at] ^ 0x01)));
    let body = spread(100).chain(firsts).map(|at| (at, good[at] ^ 0x5a));
    for (at, v) in header.chain(body) {
        if v == good[at] {
            continue;
        }
        set_byte(Arc::get_mut(&mut buf).expect("no store left open"), at, v);
        tally(open_and_read(&buf, total), &|| {
            format!("byte {at} set to {v:#x}")
        });
        set_byte(
            Arc::get_mut(&mut buf).expect("no store left open"),
            at,
            good[at],
        );
    }
    assert!(cases > 500, "{cases} cases");
    // Some changes leave a valid store (a hash bit, a pad byte): those read back whole above.
    assert!(opened < cases, "corruption was never refused");
}
