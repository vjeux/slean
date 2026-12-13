//! Fingerprints are content hashes: the same in any store (ids do not matter), the parallel
//! table builder agrees with the memoized fingerprinter, and distinct content gets distinct
//! fingerprints where it must (binder names, binder infos).

use rustc_hash::FxHashMap;
use slean_db::fp::{Fingerprinter, OwnedFpTables, name_dotted};
use slean_olean::closure::{SearchPath, mod_name, open_closure};
use slean_olean::decode::Decoder;
use slean_olean::term::TermsSink;
use slean_term::{BinderInfo, Frozen, NameId, Store, Terms, TermsMut};
use std::path::PathBuf;

fn lib() -> PathBuf {
    let root = match std::env::var_os("LEAN_SYSROOT") {
        Some(p) => PathBuf::from(p),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-prefix")
                .output()
                .expect("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH");
            PathBuf::from(String::from_utf8(out.stdout).unwrap().trim())
        }
    };
    root.join("lib").join("lean")
}

/// Every constant type of a closure: (name string, type id) in a fresh store.
fn types(root: &str) -> (Frozen, Vec<(String, slean_term::ExprId)>) {
    let closure = open_closure(&SearchPath::new(vec![lib()]), &[mod_name(root)]).unwrap();
    let store = Store::new();
    let mut b = store.builder();
    let mut v = Vec::new();
    for m in &closure {
        let mut sink = TermsSink(&mut b);
        let mut dec = Decoder::new(&m.image, &mut sink);
        for &c in &m.data.constants {
            let ci = dec.constant(c).unwrap();
            v.push((*ci.name(), ci.cv().ty));
        }
    }
    drop(b);
    let t = store.freeze();
    let v = v
        .into_iter()
        .map(|(n, ty)| (t.name_to_string(n), ty))
        .collect();
    (t, v)
}

/// spec 018 FR6: fingerprints do not depend on the term store.
#[test]
fn fingerprints_are_store_independent() {
    let (small, small_types) = types("Init.Prelude");
    let (big, big_types) = types("Init.Core");
    let small_fps = OwnedFpTables::build(&small);
    let big_fps = OwnedFpTables::build(&big);
    let big_by_name: FxHashMap<&str, slean_term::ExprId> =
        big_types.iter().map(|(n, e)| (n.as_str(), *e)).collect();
    let mut compared = 0;
    for (n, e) in &small_types {
        let other = big_by_name[n.as_str()];
        assert_eq!(
            small_fps.exprs[e.0 as usize], big_fps.exprs[other.0 as usize],
            "the type of {n} has different fingerprints in two stores"
        );
        compared += 1;
    }
    assert!(compared > 1000);
    // Names: the table and the string form agree.
    let mut l = big.local();
    let n = l.mk_name_from_dotted("Nat.add");
    assert!(!n.is_local());
    assert_eq!(big_fps.names[n.0 as usize], name_dotted("Nat.add"));
}

/// spec 018 FR7: the stored tables are the fingerprinter's.
#[test]
fn table_builder_matches_fingerprinter() {
    let (t, ts) = types("Init.Prelude");
    let tables = OwnedFpTables::build(&t);
    let mut f = Fingerprinter::new(None);
    for (_, e) in ts.iter().step_by(7) {
        assert_eq!(f.expr(&t, *e), tables.exprs[e.0 as usize]);
    }
    // With the tables as base, local nodes on top hash like the same nodes in a store.
    let mut local = t.local();
    let ty = ts[0].1;
    let x = local.mk_name_from_dotted("x");
    let lam = local.mk_lam(x, ty, ty, BinderInfo::Implicit);
    let mut with_base = Fingerprinter::new(Some(tables.view()));
    let a = with_base.expr(&local, lam);
    let mut plain = Fingerprinter::new(None);
    assert_eq!(a, plain.expr(&local, lam));
    // Binder names and binder infos are part of the content.
    let y = local.mk_name_from_dotted("y");
    let lam_y = local.mk_lam(y, ty, ty, BinderInfo::Implicit);
    let lam_d = local.mk_lam(x, ty, ty, BinderInfo::Default);
    assert_ne!(a, with_base.expr(&local, lam_y));
    assert_ne!(a, with_base.expr(&local, lam_d));
    let _ = NameId::ANONYMOUS;
}

/// The database's constant fingerprints are the ones computed from the `.olean` files directly,
/// in an unrelated store (proofs included).
/// spec 018 FR3: constant fingerprints are content hashes.
#[test]
fn database_constant_fingerprints_are_content_hashes() {
    use slean_db::fp::constant_fps;
    use slean_db::{Db, build};
    let search = SearchPath::new(vec![lib()]);
    let roots = [mod_name("Init.Core")];
    let (bytes, _) = build(&search, &roots).unwrap();
    let db = Db::from_vec(bytes).unwrap();
    assert_eq!(db.fp_version(), slean_db::fp::FP_VERSION);
    // Expected: decode every constant (theorem values included) into a fresh store.
    let closure = open_closure(&search, &roots).unwrap();
    let store = Store::new();
    let mut b = store.builder();
    let mut expected: FxHashMap<String, (u128, u128)> = FxHashMap::default();
    let mut decoded = Vec::new();
    for m in &closure {
        let mut sink = TermsSink(&mut b);
        let mut dec = Decoder::new(&m.image, &mut sink);
        for &c in &m.data.constants {
            decoded.push(dec.constant(c).unwrap());
        }
    }
    drop(b);
    let t = store.freeze();
    let mut f = Fingerprinter::new(None);
    for ci in &decoded {
        let mut names = Fingerprinter::new(None);
        let mut exprs: Vec<(slean_term::ExprId, u128)> = Vec::new();
        let mut want = |e: slean_term::ExprId| {
            let v = f.expr(&t, e);
            exprs.push((e, v));
            v
        };
        let fps = constant_fps(ci, |n| names.name(&t, n), &mut want, None);
        expected.insert(t.name_to_string(*ci.name()), fps);
    }
    let mut compared = 0;
    for (i, rec) in db.consts().iter().enumerate() {
        // The private version (the exported one of a `module` file may differ: a theorem there can
        // be an axiom).
        if rec.vis & slean_db::format::vis::PRIVATE == 0 {
            continue;
        }
        let name = db.terms().name_to_string(NameId(rec.name));
        if let Some(want) = expected.get(&name) {
            assert_eq!(db.const_fps(i as u32), *want, "fingerprints of {name}");
            compared += 1;
        }
    }
    assert!(compared > 4000, "only {compared} constants compared");
}

/// Extension entry fingerprints depend only on the entries: a module's arrays get the same
/// fingerprints in two databases of different closures, and distinct entries differ.
/// spec 018 FR4: extension entry fingerprints depend on the entries alone; the entries' own are
/// stored for the indexed extensions (instances, simp sets), every other array has its hash only.
#[test]
fn extension_entry_fingerprints_are_content_hashes() {
    use slean_db::{Db, build};
    let search = SearchPath::new(vec![lib()]);
    let small = Db::from_vec(build(&search, &[mod_name("Init.Prelude")]).unwrap().0).unwrap();
    let big = Db::from_vec(build(&search, &[mod_name("Init.Core")]).unwrap().0).unwrap();
    let m_small = small.module_index("Init.Prelude").unwrap();
    let m_big = big.module_index("Init.Prelude").unwrap();
    let (a, b) = (small.ext_arrays(m_small), big.ext_arrays(m_big));
    assert!(a.len() > 10, "only {} extensions with entries", a.len());
    assert_eq!(a.len(), b.len());
    let mut entries = 0;
    for (x, y) in a.iter().zip(b) {
        assert_eq!(
            small.terms().name_to_string(small.ext_name(x.ext)),
            big.terms().name_to_string(big.ext_name(y.ext))
        );
        assert_eq!(x.hash, y.hash);
        assert_eq!(small.ext_entry_fps(x), big.ext_entry_fps(y));
        entries += x.count;
    }
    assert!(entries > 1000);
    let named = |n: &str| {
        a.iter()
            .find(|x| small.terms().name_to_string(small.ext_name(x.ext)) == n)
            .unwrap_or_else(|| panic!("{n} entries"))
    };
    // An indexed extension's entries are stored, and distinct entries differ.
    let insts = named("Lean.Meta.instanceExtension");
    let fps = small.ext_entry_fps(insts);
    assert!(fps.len() > 10 && fps.len() == insts.count as usize);
    let distinct: rustc_hash::FxHashSet<u128> = fps.iter().copied().collect();
    assert_eq!(distinct.len(), fps.len());
    // Any other extension's array keeps its hash over its entries, not their fingerprints.
    let decl_ranges = named("Lean.declRangeExt");
    assert!(decl_ranges.count > 100);
    assert!(small.ext_entry_fps(decl_ranges).is_empty());
    assert_ne!(decl_ranges.hash, 0);
}

/// Index Merkle fingerprints depend on the environment's content only: the same environment in
/// two databases of different closures has the same instance and simp roots, node for node, and
/// a larger environment changes the roots.
/// spec 018 FR5: index fingerprints depend on the environment's content alone.
#[test]
fn index_merkle_fingerprints_are_content_hashes() {
    use slean_db::{Db, build};
    let search = SearchPath::new(vec![lib()]);
    let small = Db::from_vec(build(&search, &[mod_name("Init.Core")]).unwrap().0).unwrap();
    let big = Db::from_vec(
        build(&search, &[mod_name("Init.Data.List.Basic")])
            .unwrap()
            .0,
    )
    .unwrap();
    let env_small = small.env(&[small.module_index("Init.Core").unwrap()]);
    let env_big = big.env(&[big.module_index("Init.Core").unwrap()]);
    let (a, b) = (
        small.instances().merkle(&env_small),
        big.instances().merkle(&env_big),
    );
    assert!(a.nodes.len() > 100);
    assert_eq!(a.nodes.len(), b.nodes.len());
    assert_eq!(a.root, b.root);
    let mut sa: Vec<u128> = a.nodes.values().copied().collect();
    let mut sb: Vec<u128> = b.nodes.values().copied().collect();
    sa.sort_unstable();
    sb.sort_unstable();
    assert_eq!(sa, sb);
    let whole = big.env(&big.roots());
    assert_ne!(big.instances().merkle(&whole).root, a.root);
    // Simp sets present in both.
    let (ss, sb) = (small.simp(), big.simp());
    let s1 = ss.set("Lean.Meta.simpExtension").unwrap();
    let s2 = sb.set("Lean.Meta.simpExtension").unwrap();
    for post in [false, true] {
        assert_eq!(
            ss.merkle(s1, post, &env_small).root,
            sb.merkle(s2, post, &env_big).root
        );
    }
}

/// spec 018 FR7: the name fingerprints, hashed as their serialization streams, are the
/// serialization's (`Buf`).
#[test]
fn name_fingerprints_hash_their_serialization() {
    use slean_db::fp::{Buf, name_num, name_str};
    let p = name_dotted("Nat");
    assert_eq!(
        name_str(p, "add"),
        Buf::new(b"N").u8(1).fp(p).bytes(b"add").finish()
    );
    assert_eq!(name_num(p, 3), Buf::new(b"N").u8(2).fp(p).u64(3).finish());
}
