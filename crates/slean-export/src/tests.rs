use crate::*;

const SMALL: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb","version":"4.35.0"}}}
{"in":1,"str":{"pre":0,"str":"Nat"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"in":2,"str":{"pre":1,"str":"zero"}}
{"in":3,"str":{"pre":1,"str":"succ"}}
{"const":{"name":1,"us":[]},"ie":1}
{"in":4,"str":{"pre":0,"str":"n"}}
{"forallE":{"binderInfo":"default","body":1,"name":4,"type":1},"ie":2}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
{"natVal":"123456789012345678901234567890","ie":3}
{"strVal":"h\u00e9llo","ie":4}
"#;

#[test]
fn reads_a_small_export() {
    for threads in [1, 3] {
        let e = read_bytes(SMALL.as_bytes(), threads).expect("read");
        let m = e.meta.as_ref().expect("meta");
        assert_eq!(m.lean_version, "4.35.0");
        assert_eq!(m.format_version, "3.1.0");
        assert_eq!(e.decls.len(), 1);
        let ExportDecl::Constant(ConstantInfo::Axiom(ax)) = &e.decls[0] else {
            panic!("expected an axiom");
        };
        let s = &e.store;
        assert_eq!(s.name_to_string(ax.cval.name), "Nat.zero");
        match s.expr_view(ax.cval.ty) {
            ExprView::Const(n, ls) => {
                assert_eq!(s.name_to_string(n), "Nat");
                assert!(s.levels(ls).is_empty());
            }
            v => panic!("{v:?}"),
        }
    }
}

#[test]
fn accepts_sparse_and_out_of_order_ids() {
    let text = r#"{"in":2,"str":{"pre":0,"str":"foo"}}
{"il":2,"succ":0}
{"il":1,"succ":2}
{"ie":4,"sort":1}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":4}}
"#;
    let e = read_bytes(text.as_bytes(), 1).expect("read");
    let ExportDecl::Constant(c) = &e.decls[0] else {
        panic!()
    };
    let s = &e.store;
    let ExprView::Sort(l) = s.expr_view(c.cval().ty) else {
        panic!()
    };
    let LevelView::Succ(l1) = s.level_view(l) else {
        panic!()
    };
    assert_eq!(s.level_view(l1), LevelView::Succ(LevelId::ZERO));
}

#[test]
fn rejects_undefined_and_duplicate_ids() {
    let undefined = "{\"ie\":0,\"sort\":5}\n";
    let e = read_bytes(undefined.as_bytes(), 1).err().expect("error");
    assert_eq!(e.line, Some(1));
    assert!(e.msg.contains("undefined level"), "{}", e.msg);
    let dup = "{\"ie\":0,\"sort\":0}\n{\"ie\":0,\"bvar\":0}\n";
    let e = read_bytes(dup.as_bytes(), 1).err().expect("error");
    assert_eq!(e.line, Some(2));
    let garbage = "{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"wat\":0}\n";
    assert!(read_bytes(garbage.as_bytes(), 1).is_err());
}

#[test]
fn chunk_boundaries_do_not_matter() {
    // Many lines and several threads: the result must not depend on chunking.
    let mut text = String::new();
    text.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    text.push_str("{\"ie\":0,\"sort\":0}\n");
    for i in 1..200_000u64 {
        text.push_str(&format!(
            "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":1,\"type\":0}},\"ie\":{}}}\n",
            i - 1,
            i
        ));
    }
    text.push_str(
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":199999}}\n",
    );
    let a = read_bytes(text.as_bytes(), 1).expect("read");
    let b = read_bytes(text.as_bytes(), 8).expect("read");
    let ha = match &a.decls[0] {
        ExportDecl::Constant(c) => a.store.expr(c.cval().ty).hash(),
        _ => panic!(),
    };
    let hb = match &b.decls[0] {
        ExportDecl::Constant(c) => b.store.expr(c.cval().ty).hash(),
        _ => panic!(),
    };
    assert_eq!(ha, hb);
    assert_eq!(a.lines, 200_002);
    assert_eq!(b.lines, 200_002);
}

/// spec 014 FR5: names, levels and literals defined all through the file, with many
/// chunks on several threads: the fast path (chunks fixed up and built while later ones
/// are parsed) gives the store that one thread gives, node for node.
#[test]
fn names_and_levels_across_chunks_do_not_matter() {
    let mut text = String::new();
    text.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    text.push_str("{\"ie\":0,\"sort\":0}\n");
    let (mut name, mut level, mut ie) = (1u64, 0u64, 1u64);
    for i in 1..120_000u64 {
        if i % 700 == 0 {
            name += 1;
            text.push_str(&format!(
                "{{\"in\":{name},\"str\":{{\"pre\":{},\"str\":\"n{i}\"}}}}\n",
                name - 1
            ));
            level += 1;
            text.push_str(&format!("{{\"il\":{level},\"succ\":{}}}\n", level - 1));
            text.push_str(&format!("{{\"ie\":{ie},\"sort\":{level}}}\n"));
            ie += 1;
            text.push_str(&format!(
                "{{\"const\":{{\"name\":{name},\"us\":[{level},{}]}},\"ie\":{ie}}}\n",
                level - 1
            ));
            ie += 1;
            text.push_str(&format!("{{\"strVal\":\"s{i}\",\"ie\":{ie}}}\n"));
            ie += 1;
            text.push_str(&format!(
                "{{\"natVal\":\"{}{i}\",\"ie\":{ie}}}\n",
                "9".repeat(30)
            ));
            ie += 1;
        }
        text.push_str(&format!(
            "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":{name},\"type\":0}},\"ie\":{ie}}}\n",
            ie - 1
        ));
        ie += 1;
    }
    text.push_str(&format!(
        "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{name},\"type\":{}}}}}\n",
        ie - 1
    ));
    let src = SliceSource(text.as_bytes());
    let one = read_fast(&src, text.len() as u64, 1, ReadOptions::default())
        .expect("the fast path, one thread");
    // What `slean check --digest` compares: names, levels and literals by their content
    // hashes, not their ids (which a parallel read assigns in any order).
    let shape = |s: &slean_term::Frozen, id: u32| {
        let n = s.expr(ExprId(id));
        let kids = match n.view() {
            ExprView::App(f, a) => [f.0, a.0, u32::MAX],
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => [t.0, b.0, u32::MAX],
            ExprView::Let(_, t, v, b, _) => [t.0, v.0, b.0],
            _ => [u32::MAX; 3],
        };
        (n.kind(), n.hash(), n.loose_bvar_range(), n.flags(), kids)
    };
    for threads in [3, 8] {
        let many = read_fast(&src, text.len() as u64, threads, ReadOptions::default())
            .expect("the fast path");
        for id in 0..ie as u32 {
            assert_eq!(
                shape(&one.store, id),
                shape(&many.store, id),
                "expression {id}, {threads} threads"
            );
        }
        assert_eq!(one.decls.len(), many.decls.len());
    }
}

/// spec 014 FR5: the names the parsers intern themselves (while the thread interning records
/// in file order is behind) are the names that thread would intern: the same expressions and
/// declaration names at any thread count and either split of the work; and a name defined
/// twice still sends the read to the general parser, which reports it.
#[test]
fn names_interned_by_parsers_do_not_matter() {
    // Names whose prefixes are anonymous, just before, a few lines back or hundreds of names
    // back (often in an earlier chunk), with numeric components.
    let mut text = String::new();
    text.push_str("{\"ie\":0,\"sort\":0}\n");
    let (mut name, mut ie) = (0u64, 1u64);
    for i in 0..60_000u64 {
        name += 1;
        let pre = match i % 4 {
            0 => 0,
            1 => name - 1,
            2 => name.saturating_sub(500),
            _ => name.saturating_sub(2),
        };
        text.push_str(&format!(
            "{{\"in\":{name},\"str\":{{\"pre\":{pre},\"str\":\"n{}\"}}}}\n",
            i % 97
        ));
        if i % 3 == 0 {
            name += 1;
            text.push_str(&format!(
                "{{\"in\":{name},\"num\":{{\"i\":{i},\"pre\":{}}}}}\n",
                name - 1
            ));
        }
        text.push_str(&format!(
            "{{\"const\":{{\"name\":{name},\"us\":[]}},\"ie\":{ie}}}\n"
        ));
        ie += 1;
        text.push_str(&format!(
            "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":{name},\"type\":0}},\"ie\":{ie}}}\n",
            ie - 1
        ));
        ie += 1;
        if i % 1000 == 999 {
            text.push_str(&format!(
                "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{name},\"type\":{}}}}}\n",
                ie - 1
            ));
        }
    }
    let src = SliceSource(text.as_bytes());
    let len = text.len() as u64;
    assert!(chunking(len, 3).1 > 8, "several chunks per parser");
    let shape = |s: &slean_term::Frozen, id: u32| {
        let n = s.expr(ExprId(id));
        let kids = match n.view() {
            ExprView::App(f, a) => [f.0, a.0, u32::MAX],
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => [t.0, b.0, u32::MAX],
            _ => [u32::MAX; 3],
        };
        (n.kind(), n.hash(), n.loose_bvar_range(), n.flags(), kids)
    };
    let names = |e: &Export| -> Vec<String> {
        e.decls
            .iter()
            .map(|d| match d {
                ExportDecl::Constant(c) => e.store.name_to_string(c.name()),
                _ => panic!("only axioms"),
            })
            .collect()
    };
    // The records thread interns every name.
    let base =
        read_fast_with(&src, len, 1, usize::MAX, ReadOptions::default()).expect("the fast path");
    assert_eq!(base.decls.len(), 60);
    for (threads, help_lag) in [(1, 0), (3, 0), (8, 0), (3, 1), (8, usize::MAX)] {
        let e = read_fast_with(&src, len, threads, help_lag, ReadOptions::default())
            .expect("the fast path");
        for id in 0..ie as u32 {
            assert_eq!(
                shape(&base.store, id),
                shape(&e.store, id),
                "expression {id}, {threads} threads, help after {help_lag} chunks"
            );
        }
        assert_eq!(names(&base), names(&e), "{threads} threads, {help_lag}");
    }
    let twice = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n\
                 {\"in\":1,\"str\":{\"pre\":0,\"str\":\"b\"}}\n\
                 {\"ie\":0,\"sort\":0}\n";
    let src = SliceSource(twice.as_bytes());
    assert!(read_fast_with(&src, twice.len() as u64, 1, 0, ReadOptions::default()).is_none());
    match read_bytes(twice.as_bytes(), 1) {
        Err(err) => assert!(err.to_string().contains("defined twice"), "{err}"),
        Ok(_) => panic!("a name defined twice must be rejected"),
    }
}

/// The fast path gives the general parser's record for every line it accepts, and accepts
/// the common layouts.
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

/// spec 014 FR5: a store whose expression index is built after the read (on first lookup, or
/// ahead of it) is the same store, and its lookups find the read's expressions.
#[test]
fn a_deferred_index_finds_the_same_expressions() {
    let opts = ReadOptions { defer_index: true };
    for threads in [1, 3] {
        let plain = read_bytes(SMALL.as_bytes(), threads).expect("read");
        for ahead in [false, true] {
            let src = SliceSource(SMALL.as_bytes());
            let deferred = read_fast(&src, SMALL.len() as u64, threads, opts).expect("fast path");
            if ahead {
                deferred.store.build_deferred_index();
            }
            assert_eq!(deferred.decls.len(), plain.decls.len());
            // Every expression of the export (`Prop`, `Nat`, `Nat → Nat` and two literals),
            // interned again through an overlay, is the read's own id.
            let mut local = deferred.store.local();
            for id in 0..5 {
                let view = deferred.store.expr(ExprId(id)).view();
                assert_eq!(
                    local.intern_expr(view),
                    ExprId(id),
                    "{threads} threads, built ahead: {ahead}"
                );
            }
        }
    }
}
