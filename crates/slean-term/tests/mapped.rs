//! `Frozen::to_bytes` / `Frozen::open_mapped` round trips.

use slean_term::*;
use std::sync::Arc;

/// Bytes with 8-byte alignment, like a file mapping.
struct Aligned(Vec<u64>, usize);

impl AsRef<[u8]> for Aligned {
    fn as_ref(&self) -> &[u8] {
        // SAFETY: viewing initialized `u64`s as bytes.
        unsafe { std::slice::from_raw_parts(self.0.as_ptr() as *const u8, self.1) }
    }
}

fn aligned(b: &[u8]) -> Backing {
    let mut v = vec![0u64; b.len().div_ceil(8)];
    // SAFETY: the vector has at least `b.len()` bytes.
    unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), v.as_mut_ptr() as *mut u8, b.len()) };
    Arc::new(Aligned(v, b.len()))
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
    frozen.for_each_expr(|id, node| {
        n += 1;
        let m = mapped.expr(id);
        assert_eq!(m.view(), node.view());
        assert_eq!(m.hash(), node.hash());
        assert_eq!(m.loose_bvar_range(), node.loose_bvar_range());
        assert_eq!(m.flags(), node.flags());
        match node.view() {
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

#[test]
fn validate_catches_bad_string_offsets() {
    let (frozen, _) = sample();
    let mut bytes = frozen.to_bytes();
    // Section table: 16-byte (offset, len) entries after the 64-byte header; strings' entries
    // are section 3. Point the first string past its arena.
    let t = 64 + 16 * 3;
    let off = u64::from_le_bytes(bytes[t..t + 8].try_into().unwrap()) as usize;
    bytes[off..off + 8].copy_from_slice(&(1u64 << 40).to_le_bytes());
    let mapped = Frozen::open_mapped(aligned(&bytes)).unwrap();
    let err = mapped.validate().unwrap_err();
    assert!(err.contains("string 0"), "{err}");
}
