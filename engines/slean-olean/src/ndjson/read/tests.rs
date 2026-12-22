use super::*;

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

/// An export's first line.
const META: &str = "{\"meta\":{}}\n";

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
    let e = read_bytes(format!("{META}{text}").as_bytes(), 1).expect("read");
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
    let mut text = String::from(META);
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
        ExportDecl::Constant(c) => *a.store.expr(c.cval().ty),
        _ => panic!(),
    };
    let hb = match &b.decls[0] {
        ExportDecl::Constant(c) => *b.store.expr(c.cval().ty),
        _ => panic!(),
    };
    assert_eq!(ha, hb);
    assert_eq!(a.lines, 200_003);
    assert_eq!(b.lines, 200_003);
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
    // What `slean-kcheck --digest` compares: names, levels and literals by their content
    // hashes, not their ids (which a parallel read assigns in any order).
    let shape = |s: &slean_term::Frozen, id: u32| {
        let n = s.expr(ExprId(id));
        let kids = match s.expr_view(ExprId(id)) {
            ExprView::App(f, a) => [f.0, a.0, u32::MAX],
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => [t.0, b.0, u32::MAX],
            ExprView::Let(_, t, v, b, _) => [t.0, v.0, b.0],
            _ => [u32::MAX; 3],
        };
        (
            n.kind(),
            s.expr_leaf_hash(ExprId(id)),
            n.loose_bvar_range(),
            n.flags(),
            kids,
        )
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

/// spec 014 FR13: chunks that define no expression (theorems whose proof was written before) and
/// lines longer than a chunk (a name of 2 MiB) come between the others, and the read ends, with
/// every declaration and expression, on any number of threads, again and again: a chunk with nothing
/// to build once took the place of the next one's, and the read never ended (gruszka-verify on the RH
/// export, Dec 15).
#[test]
fn chunks_without_expressions_and_long_lines_are_read() {
    const ROUNDS: u64 = 3;
    const THEOREMS: u64 = 20_000;
    const EXPRS: u64 = 40_000;
    let mut text = String::from(META);
    text.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n{\"ie\":0,\"sort\":0}\n");
    text.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n");
    let (mut name, mut ie) = (1u64, 1u64);
    let theorem = |name: u64, value: u64| {
        format!(
            "{{\"thm\":{{\"all\":[{name}],\"levelParams\":[],\"name\":{name},\"type\":0,\"value\":{value}}}}}\n"
        )
    };
    for r in 0..ROUNDS {
        for i in 0..THEOREMS {
            name += 1;
            let long = if i == 7 {
                "n".repeat(2 << 20)
            } else {
                String::new()
            };
            text.push_str(&format!(
                "{{\"in\":{name},\"str\":{{\"pre\":0,\"str\":\"t{long}_{r}_{i}\"}}}}\n"
            ));
            text.push_str(&theorem(name, ie - 1));
        }
        for _ in 0..EXPRS {
            text.push_str(&format!(
                "{{\"app\":{{\"arg\":0,\"fn\":{}}},\"ie\":{ie}}}\n",
                ie - 1
            ));
            ie += 1;
        }
    }
    let (size, src) = (text.len() as u64, SliceSource(text.as_bytes()));
    assert!(chunking(size, 8).0 == 1 << 20 && THEOREMS * 100 > 1 << 20);
    for threads in [1, 3, 8, 8, 8, 8] {
        let e = read_fast(&src, size, threads, ReadOptions::default()).expect("the fast path");
        assert_eq!(
            e.decls.len() as u64,
            1 + ROUNDS * THEOREMS,
            "{threads} threads"
        );
        assert_eq!(u64::from(e.store.expr_capacity()), ie, "{threads} threads");
        let Some(ExportDecl::Constant(last)) = e.decls.last() else {
            panic!("a theorem");
        };
        assert_eq!(last.value().map(|v| u64::from(v.0)), Some(ie - 1 - EXPRS));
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
            i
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
        let kids = match s.expr_view(ExprId(id)) {
            ExprView::App(f, a) => [f.0, a.0, u32::MAX],
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => [t.0, b.0, u32::MAX],
            _ => [u32::MAX; 3],
        };
        (
            n.kind(),
            s.expr_leaf_hash(ExprId(id)),
            n.loose_bvar_range(),
            n.flags(),
            kids,
        )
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

/// spec 014 FR5, DEC-15: a store whose index is built after the read (on first lookup, or ahead
/// of it) is the same store, its lookups find the read's leaves, and an overlay gives a compound
/// term its own id (the deferred index holds the leaves alone).
#[test]
fn a_deferred_index_finds_the_leaves() {
    let opts = ReadOptions {
        defer_index: true,
        ..ReadOptions::default()
    };
    for threads in [1, 3] {
        let plain = read_bytes(SMALL.as_bytes(), threads).expect("read");
        for ahead in [false, true] {
            let src = SliceSource(SMALL.as_bytes());
            let deferred = read_fast(&src, SMALL.len() as u64, threads, opts).expect("fast path");
            if ahead {
                deferred.store.build_deferred_index();
            }
            assert_eq!(deferred.decls.len(), plain.decls.len());
            // The export's leaves (`Prop`, `Nat` and two literals), interned again through an
            // overlay, are the read's own ids; its one compound term (`Nat → Nat`) is the
            // overlay's, with the same view.
            let mut local = deferred.store.local();
            for id in 0..5 {
                let node = deferred.store.expr(ExprId(id));
                let again = local.intern_expr(deferred.store.expr_view(ExprId(id)));
                if node.kind().is_leaf() {
                    assert_eq!(again, ExprId(id), "{threads} threads, built ahead: {ahead}");
                } else {
                    assert_ne!(again, ExprId(id), "{threads} threads, built ahead: {ahead}");
                    assert_eq!(local.expr_view(again), deferred.store.expr_view(ExprId(id)));
                }
            }
        }
    }
}

/// spec 014 FR21: an expression id is claimed by the first write only, at any id below the
/// bound, so two parsers never write one slot (slean-term's bulk writers, spec 003 FR2).
#[test]
fn claims_are_taken_once() {
    let s = Store::new();
    let bulk = s.bulk_exprs(200_001, true);
    let raw = RawExpr {
        kind: ExprKind::BVar,
        bits: 0,
        a: 0,
        b: 0,
        c: 0,
        d: 0,
    };
    for id in [0u64, 1, 63, 64, 65_535, 65_536, 199_999, 200_000] {
        let w = bulk.writer();
        assert!(w.claim_write(id, raw), "first claim of {id}");
        assert!(!w.claim_write(id, raw), "second claim of {id}");
        assert!(
            !bulk.writer().claim_write(id, raw),
            "another writer's claim of {id}"
        );
    }
    let w = bulk.writer();
    assert!(
        !w.claim_write(200_001, raw),
        "an id at the bound is never claimed"
    );
    assert!(!w.claim_write(200_064, raw));
    assert!(!w.claim_write(1 << 40, raw));
}

/// spec 014 FR21: a run of applications claims each of its ids once, a word of the claims at a
/// time: a run reaching an id claimed before (at either end, in any word) or the bound is refused
/// (and the bulk load given up), and the ids around a run are free.
#[test]
fn runs_of_applications_are_claimed_once() {
    let s = Store::new();
    s.reserve_exprs(4096);
    let bulk = s.bulk_exprs(1000, true);
    let apps = |n: usize| vec![(ExprKind::App, 0u32, 0u32); n];
    let raw = RawExpr {
        kind: ExprKind::BVar,
        bits: 0,
        a: 0,
        b: 0,
        c: 0,
        d: 0,
    };
    let w = bulk.writer();
    // Ids 1..=200: four words, ending mid-word.
    assert!(w.claim_write_run(1, &apps(200)));
    assert!(bulk.writer().claim_write(0, raw), "the id before it");
    assert!(
        bulk.writer().claim_write_run(201, &apps(63)),
        "the ids after it, up to a word's end"
    );
    assert!(!bulk.writer().claim_write_run(200, &apps(1)), "its last id");
    assert!(!bulk.writer().claim_write_run(0, &apps(2)), "its first id");
    assert!(!bulk.writer().claim_write(130, raw), "an id inside it");
    assert!(
        !bulk.writer().claim_write_run(100, &apps(500)),
        "a run over it"
    );
    assert!(w.claim_write_run(900, &apps(0)), "an empty run");
    assert!(
        !bulk.writer().claim_write_run(990, &apps(11)),
        "a run past the bound"
    );
    assert!(
        bulk.writer().claim_write_run(990, &apps(10)),
        "a run up to the bound"
    );
    let held = w.finish().expect("one range").expect("ids");
    assert_eq!(held.range(), 1..201);
}

/// spec 014 FR21: a file that defines expression ids a second time in later chunks (each chunk's
/// own ids consecutive) is read by the slow path, which reports it, at any thread count: the fast
/// path's parsers find the ids claimed instead of writing their slots again.
#[test]
fn an_id_defined_in_two_chunks_is_refused() {
    let mut text = String::new();
    text.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    text.push_str("{\"ie\":0,\"sort\":0}\n");
    let line = |i: u64| {
        format!(
            "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":1,\"type\":0}},\"ie\":{i}}}\n",
            i - 1
        )
    };
    for i in 1..60_000u64 {
        text.push_str(&line(i));
    }
    for i in 1..60_000u64 {
        text.push_str(&line(i));
    }
    let src = SliceSource(text.as_bytes());
    for threads in [1, 4, 8] {
        assert!(
            read_fast(&src, text.len() as u64, threads, ReadOptions::default()).is_none(),
            "{threads} threads"
        );
        let e = read_bytes(text.as_bytes(), threads)
            .err()
            .expect("a duplicate");
        assert!(e.msg.contains("defined twice"), "{}", e.msg);
        assert_eq!(e.line, Some(60_002), "{threads} threads");
    }
}

/// spec 014 FR21: applications defined a second time in later chunks are refused as binders are
/// ([`an_id_defined_in_two_chunks_is_refused`]): the runs that would write them again find their
/// ids claimed.
#[test]
fn an_application_defined_in_two_chunks_is_refused() {
    let mut text = String::new();
    text.push_str("{\"ie\":0,\"sort\":0}\n");
    let line = |i: u64| format!("{{\"app\":{{\"arg\":0,\"fn\":{}}},\"ie\":{i}}}\n", i - 1);
    for _ in 0..2 {
        for i in 1..60_000u64 {
            text.push_str(&line(i));
        }
    }
    let src = SliceSource(text.as_bytes());
    for threads in [1, 4, 8] {
        assert!(
            read_fast(&src, text.len() as u64, threads, ReadOptions::default()).is_none(),
            "{threads} threads"
        );
        let e = read_bytes(text.as_bytes(), threads)
            .err()
            .expect("a duplicate");
        assert!(e.msg.contains("defined twice"), "{}", e.msg);
        assert_eq!(e.line, Some(60_001), "{threads} threads");
    }
}

/// spec 014 FR21: every reference names an object of an earlier line, on the fast path as on the
/// slow one: a declaration naming an expression defined after it, and an expression naming one
/// defined after it (with ids that still look dense), are refused.
#[test]
fn a_reference_to_a_later_line_is_refused() {
    let decl_first = r#"{"in":1,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":1}}
{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":1}
"#;
    let expr_first = r#"{"in":1,"str":{"pre":0,"str":"x"}}
{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":1}
{"ie":0,"sort":0}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":1}}
"#;
    for (text, line) in [(decl_first, 3), (expr_first, 2)] {
        let src = SliceSource(text.as_bytes());
        for threads in [1, 3] {
            assert!(
                read_fast(&src, text.len() as u64, threads, ReadOptions::default()).is_none(),
                "{text}"
            );
            let e = read_bytes(text.as_bytes(), threads)
                .err()
                .expect("a later line");
            assert!(e.msg.contains("undefined expression"), "{}", e.msg);
            assert_eq!(e.line, Some(line), "{text}");
        }
    }
    // The same files in file order are read, by the fast path.
    let ordered = r#"{"in":1,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":1}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":1}}
"#;
    let src = SliceSource(ordered.as_bytes());
    let e = read_fast(&src, ordered.len() as u64, 1, ReadOptions::default()).expect("fast");
    assert_eq!(e.decls.len(), 1);
}

/// An export with every kind of record but `mdata` (which only the general parser reads), its ids
/// consecutive in file order; the last lines define one more name, level and expression.
const EVERY_KIND: &str = r#"{"meta":{}}
{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":1,"str":"mk"}}
{"in":3,"num":{"i":7,"pre":2}}
{"in":4,"str":{"pre":0,"str":"u"}}
{"il":1,"succ":0}
{"il":2,"param":4}
{"il":3,"max":[1,2]}
{"il":4,"imax":[3,2]}
{"ie":0,"sort":4}
{"const":{"name":1,"us":[1,2]},"ie":1}
{"ie":2,"proj":{"idx":0,"struct":1,"typeName":1}}
{"app":{"arg":1,"fn":2},"ie":3}
{"ie":4,"lam":{"binderInfo":"default","body":3,"name":4,"type":0}}
{"forallE":{"binderInfo":"implicit","body":4,"name":3,"type":1},"ie":5}
{"ie":6,"letE":{"body":5,"name":2,"nondep":false,"type":4,"value":3}}
{"bvar":3,"ie":7}
{"ie":8,"natVal":"12"}
{"ie":9,"natVal":"123456789012345678901234567890"}
{"ie":10,"strVal":"h\u00e9 \"fn\":9"}
{"axiom":{"isUnsafe":false,"levelParams":[4],"name":1,"type":0}}
{"def":{"all":[2,3],"hints":{"regular":1},"levelParams":[4],"name":2,"safety":"safe","type":0,"value":6}}
{"thm":{"all":[3],"levelParams":[4],"name":3,"type":0,"value":7}}
{"opaque":{"all":[1],"isUnsafe":false,"levelParams":[2,4],"name":4,"type":0,"value":8}}
{"quot":{"kind":"lift","levelParams":[4],"name":1,"type":9}}
{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[4],"name":2,"numFields":0,"numParams":0,"type":1}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[4],"name":3,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":4}],"type":5}],"types":[{"all":[1],"ctors":[2],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[4],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
{"in":5,"str":{"pre":0,"str":"later"}}
{"il":5,"succ":4}
{"ie":11,"sort":5}
"#;

/// Each place where a line of `text` refers to a name, a level or an expression: the line, what it
/// refers to, the bytes of the id in the line, and the id the line's next such record would have
/// (one of a later line, or its own).
fn references(text: &str) -> Vec<(usize, &'static str, std::ops::Range<usize>, usize)> {
    let mut defined = [
        ("name", "\"in\":", 1),
        ("level", "\"il\":", 1),
        ("expression", "\"ie\":", 0),
    ];
    let mut out = Vec::new();
    for (l, line) in text.lines().enumerate() {
        let (b, mut key, mut i) = (line.as_bytes(), "", 0);
        while i < b.len() {
            let at = i;
            if b[i] == b'"' {
                i += 1;
                while b[i] != b'"' {
                    i += 1 + usize::from(b[i] == b'\\');
                }
                if b.get(i + 1) == Some(&b':') {
                    key = &line[at + 1..i];
                }
            } else if b[i].is_ascii_digit() {
                while b[i + 1].is_ascii_digit() {
                    i += 1;
                }
                let what = match key {
                    "pre" | "param" | "name" | "typeName" | "levelParams" | "all" | "ctors"
                    | "ctor" | "induct" => 0,
                    "succ" | "max" | "imax" | "sort" | "us" => 1,
                    "type" | "value" | "body" | "fn" | "arg" | "struct" | "rhs" | "expr" => 2,
                    _ => 3,
                };
                if let Some(&(what, _, next)) = defined.get(what) {
                    out.push((l, what, at..i + 1, next));
                }
            }
            i += 1;
        }
        for (_, id, n) in &mut defined {
            *n += usize::from(line.contains(*id));
        }
    }
    out
}

/// spec 014 FR21: a line may refer only to what an earlier line defines, whatever refers (a name's
/// prefix, a level, an expression, a declaration of any kind) and whatever it refers to: an id of
/// a later line, a line's own id and an id no line defines are refused at every such place, by
/// the fast path (which leaves the file to the general parser) and by the general parser, keeping
/// binder names or not, as Lean's reader refuses them (`LeanExport/Parse.lean`).
#[test]
fn each_reference_is_to_an_earlier_line() {
    // `mdata` too, by the general parser alone.
    let mdata = EVERY_KIND.replace(
        "{\"ie\":11,\"sort\":5}\n",
        "{\"ie\":11,\"mdata\":{\"data\":{},\"expr\":10}}\n{\"ie\":12,\"sort\":5}\n",
    );
    for (text, has_mdata) in [(EVERY_KIND, false), (&mdata, true)] {
        let sites = references(text);
        for what in ["name", "level", "expression"] {
            assert!(sites.iter().filter(|s| s.1 == what).count() >= 8, "{what}");
        }
        for skip_binder_names in [false, true] {
            let opts = ReadOptions {
                skip_binder_names,
                ..ReadOptions::default()
            };
            let src = SliceSource(text.as_bytes());
            let fast = read_fast(&src, text.len() as u64, 2, opts);
            assert_eq!(fast.is_none(), has_mdata, "the file itself");
            assert!(read_source(&src, text.len() as u64, 2, opts).is_ok());
            for (line, what, at, next) in &sites {
                for id in [*next, 999] {
                    let bad: String = text
                        .lines()
                        .enumerate()
                        .map(|(l, s)| match l == *line {
                            true => format!("{}{id}{}\n", &s[..at.start], &s[at.end..]),
                            false => format!("{s}\n"),
                        })
                        .collect();
                    let src = SliceSource(bad.as_bytes());
                    let size = bad.len() as u64;
                    let place = format!("line {}, {what} {id}, at byte {}", line + 1, at.start);
                    assert!(read_fast(&src, size, 2, opts).is_none(), "{place}");
                    let e = read_source(&src, size, 2, opts).err().expect(&place);
                    assert_eq!(e.line, Some(*line as u64 + 1), "{place}: {}", e.msg);
                    assert_eq!(
                        e.msg,
                        format!("reference to undefined {what} {id}"),
                        "{place}"
                    );
                }
            }
        }
    }
}

/// spec 014 FR21: a reference to a name or a level that only a later chunk defines is refused on any
/// number of threads, however far ahead the parsers of the later chunks are.
#[test]
fn a_reference_to_a_later_chunk_is_refused() {
    let mut text = String::from(META);
    text.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n{\"ie\":0,\"sort\":0}\n");
    text.push_str("REFERENCE\n");
    for i in 2..60_000u64 {
        text.push_str(&format!(
            "{{\"app\":{{\"arg\":0,\"fn\":{}}},\"ie\":{i}}}\n",
            i - 1
        ));
    }
    text.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"y\"}}\n{\"il\":1,\"succ\":0}\n");
    let lam = |name| {
        format!(r#"{{"ie":1,"lam":{{"binderInfo":"default","body":0,"name":{name},"type":0}}}}"#)
    };
    let cnst = |name, us| format!(r#"{{"const":{{"name":{name},"us":[{us}]}},"ie":1}}"#);
    for (reference, what) in [
        (lam(1), None),
        (cnst(1, 0), None),
        (lam(2), Some("undefined name 2")),
        (cnst(2, 0), Some("undefined name 2")),
        (cnst(1, 1), Some("undefined level 1")),
        (
            r#"{"ie":1,"sort":1}"#.to_string(),
            Some("undefined level 1"),
        ),
    ] {
        let text = text.replacen("REFERENCE", &reference, 1);
        let (src, size) = (SliceSource(text.as_bytes()), text.len() as u64);
        for threads in [1, 3, 8] {
            assert!(chunking(size, threads).1 > 1, "several chunks");
            for skip_binder_names in [false, true] {
                let opts = ReadOptions {
                    skip_binder_names,
                    ..ReadOptions::default()
                };
                let fast = read_fast(&src, size, threads, opts);
                assert_eq!(fast.is_some(), what.is_none(), "{reference}");
                let r = read_source(&src, size, threads, opts);
                match (r, what) {
                    (Ok(_), None) => {}
                    (Err(e), Some(what)) => {
                        assert!(e.msg.contains(what), "{}", e.msg);
                        assert_eq!(e.line, Some(4), "{reference}");
                    }
                    (r, _) => panic!("{reference}: {:?}", r.err()),
                }
            }
        }
    }
}

/// spec 014 FR21: what Lean's reader refuses besides (`LeanExport/Parse.lean` and its JSON parser)
/// is refused: a file whose first line is not the metadata, metadata on another line, a blank
/// line, a key repeated in an object, a field left out or of another type. What it accepts is
/// accepted: keys in any order, white space, CRLF line ends, no final newline, an empty file.
#[test]
fn a_file_lean_s_reader_refuses_is_refused() {
    let read = |text: &str| {
        let opts = ReadOptions {
            skip_binder_names: true,
            ..ReadOptions::default()
        };
        [1, 3].map(|threads| {
            read_source(
                &SliceSource(text.as_bytes()),
                text.len() as u64,
                threads,
                opts,
            )
            .err()
            .map(|e| e.to_string())
        })
    };
    let with = |from: &str, to: &str| {
        assert_eq!(EVERY_KIND.matches(from).count(), 1, "{from}");
        EVERY_KIND.replace(from, to)
    };
    let after = EVERY_KIND.strip_prefix(META).expect("the metadata first");
    let last = "{\"ie\":11,\"sort\":5}\n";
    let mdata = |body: &str| with(last, &format!("{{\"ie\":11,\"mdata\":{body}}}\n"));
    for (what, text) in [
        ("no metadata", after.to_string()),
        (
            "metadata second",
            with(
                "{\"il\":1,\"succ\":0}\n",
                &format!("{{\"il\":1,\"succ\":0}}\n{META}"),
            ),
        ),
        ("metadata twice", format!("{META}{EVERY_KIND}")),
        ("a blank first line", format!("\n{EVERY_KIND}")),
        ("a blank line", with(last, &format!("\n{last}"))),
        ("a blank last line", format!("{EVERY_KIND}\n")),
        ("a last line of spaces", format!("{EVERY_KIND}  \n")),
        ("a key twice", with("\"fn\":2", "\"fn\":2,\"fn\":2")),
        (
            "a record's id twice",
            with("{\"bvar\":3,", "{\"ie\":7,\"bvar\":3,"),
        ),
        (
            "a key twice in an inductive type",
            with("\"isRec\":false", "\"isRec\":false,\"isRec\":false"),
        ),
        ("no nondep", with("\"nondep\":false,", "")),
        ("nondep misspelled", with("nondep", "nonDep")),
        (
            "natVal a number",
            with("\"natVal\":\"12\"", "\"natVal\":12"),
        ),
        ("mdata without data", mdata("{\"expr\":10}")),
        ("mdata's data no object", mdata("{\"data\":[],\"expr\":10}")),
        (
            "a key twice in mdata's data",
            mdata("{\"data\":{\"a\":1,\"a\":2},\"expr\":10}"),
        ),
        (
            "a malformed number in mdata's data",
            mdata("{\"data\":{\"a\":1.2.3},\"expr\":10}"),
        ),
    ] {
        for r in read(&text) {
            assert!(r.is_some(), "accepted: {what}");
        }
    }
    let spaced = EVERY_KIND.replace(':', ": ").replace("{\"", "{ \"");
    for (what, text) in [
        ("the file itself", EVERY_KIND.to_string()),
        ("spaces", spaced),
        ("CRLF", EVERY_KIND.replace('\n', "\r\n")),
        ("no final newline", EVERY_KIND.trim_end().to_string()),
        (
            "keys in another order",
            with("\"arg\":1,\"fn\":2", "\"fn\":2,\"arg\":1"),
        ),
        (
            "mdata",
            mdata("{\"expr\":10,\"data\":{\"a\":[-1.5e+3,null,\"x\"]}}"),
        ),
        ("the metadata alone", META.to_string()),
        ("an empty file", String::new()),
    ] {
        assert_eq!(read(&text), [None, None], "{what}");
    }
}

/// spec 014 FR22: an `mdata` node is read as one of an empty map, whatever the file says is in it, as
/// Lean's reader reads it, on any number of threads.
#[test]
fn metadata_is_kept_as_one_empty_map() {
    let text = r#"{"in":1,"str":{"pre":0,"str":"Eq"}}
{"in":2,"str":{"pre":0,"str":"P"}}
{"in":3,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"ie":1,"mdata":{"data":{"k":{"bool":true}},"expr":0}}
{"forallE":{"binderInfo":"default","body":1,"name":3,"type":0},"ie":2}
{"forallE":{"binderInfo":"default","body":0,"name":3,"type":2},"ie":3}
{"ie":4,"mdata":{"data":{},"expr":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":3}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":4}}
"#;
    for threads in [1, 3] {
        let e = read_bytes(format!("{META}{text}").as_bytes(), threads).expect("read");
        let ty = |k: usize| match &e.decls[k] {
            ExportDecl::Constant(c) => c.cval().ty,
            _ => panic!("an axiom"),
        };
        let ExprView::Pi(_, inner, _, _) = e.store.expr_view(ty(0)) else {
            panic!("`(P → Prop) → Prop`");
        };
        let ExprView::Pi(_, _, body, _) = e.store.expr_view(inner) else {
            panic!("`P → Prop`");
        };
        assert_eq!(body, ty(1), "one map, {threads} threads");
        let ExprView::MData(m, x) = e.store.expr_view(body) else {
            panic!("the metadata");
        };
        assert!(e.store.mdata(m).0.is_empty());
        assert!(matches!(e.store.expr_view(x), ExprView::Sort(_)));
    }
}

/// Lean 4.38's export of `inductive LFalse : Prop` (lean4export 3.2.0, as gruszka's
/// `good_renov_020_LFalse.ndjson` writes it): an inductive type with Lean 4.38's five flags.
const LFALSE_438: &str = r#"{"in":1,"str":{"pre":0,"str":"LFalse"}}
{"ie":0,"sort":0}
{"in":2,"str":{"pre":1,"str":"rec"}}
{"in":3,"str":{"pre":0,"str":"u"}}
{"il":1,"param":3}
{"in":4,"str":{"pre":0,"str":"motive"}}
{"in":5,"str":{"pre":0,"str":"t"}}
{"const":{"name":1,"us":[]},"ie":1}
{"ie":2,"sort":1}
{"forallE":{"binderInfo":"default","body":2,"name":5,"type":1},"ie":3}
{"bvar":1,"ie":4}
{"bvar":0,"ie":5}
{"app":{"arg":5,"fn":4},"ie":6}
{"forallE":{"binderInfo":"default","body":6,"name":5,"type":1},"ie":7}
{"forallE":{"binderInfo":"default","body":7,"name":4,"type":3},"ie":8}
{"inductive":{"ctors":[],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[3],"name":2,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":8}],"types":[{"all":[1],"ctors":[],"hasEta":false,"hasLargeElim":true,"hasProjections":false,"isImpredicative":false,"isK":false,"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}
"#;

/// spec 014 FR27: an export of Lean 4.38 (its inductive types with the five flags, or with some of
/// them) is refused, with the line, on any number of threads: slean checks Lean v4.36.0's kernel's
/// declarations alone (spec 036 DEC-4).
#[test]
fn lean_4_38s_inductive_flags_are_refused() {
    let partial = LFALSE_438.replace("\"isK\":false,", "");
    let line = LFALSE_438.lines().count() as u64;
    for text in [LFALSE_438, &partial] {
        for threads in [1, 3] {
            let Err(err) = read_bytes(text.as_bytes(), threads) else {
                panic!("an export with Lean 4.38's flags read");
            };
            assert_eq!(err.line, Some(line), "{err:?}");
            assert!(err.to_string().contains("Lean 4.38"), "{err}");
        }
    }
    assert!(read_bytes(SMALL.as_bytes(), 2).is_ok());
}

/// spec 014 FR55: an export read keeps its binders' names and infos, on the fast path and on the
/// slow one; with `skip_binder_names` it keeps neither (they read back anonymous and the
/// default), and still refuses a binder whose name is not a name.
#[test]
fn binder_names_are_kept_unless_a_checker_skips_them() {
    let text = |name: u32| {
        format!(
            r#"{{"in":1,"str":{{"pre":0,"str":"Nat"}}}}
{{"in":2,"str":{{"pre":1,"str":"zero"}}}}
{{"const":{{"name":1,"us":[]}},"ie":0}}
{{"in":3,"str":{{"pre":0,"str":"n"}}}}
{{"forallE":{{"binderInfo":"implicit","body":0,"name":{name},"type":0}},"ie":1}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}}}
"#
        )
    };
    let good = text(3);
    let src = SliceSource(good.as_bytes());
    let size = good.len() as u64;
    for skip in [false, true] {
        let opts = ReadOptions {
            skip_binder_names: skip,
            ..ReadOptions::default()
        };
        let fast = read_fast(&src, size, 2, opts).expect("fast path");
        let slow = read_slow(&src, size, 2, !skip).expect("slow path");
        for e in [&fast, &slow] {
            let ExportDecl::Constant(ConstantInfo::Axiom(ax)) = &e.decls[0] else {
                panic!("expected an axiom");
            };
            let (s, ty) = (&e.store, ax.cval.ty);
            let (name, info) = (s.binder_name(ty), s.binder_info(ty));
            if skip {
                assert_eq!((name, info), (NameId::ANONYMOUS, BinderInfo::Default));
            } else {
                assert_eq!(s.name_to_string(name), "n");
                assert_eq!(info, BinderInfo::Implicit);
            }
        }
        let bad = text(9);
        let src = SliceSource(bad.as_bytes());
        let err = read_source(&src, bad.len() as u64, 2, opts)
            .err()
            .expect("a binder naming no name is refused");
        assert!(err.msg.contains("undefined name"), "{}", err.msg);
    }
}

/// spec 014 FR71: a read without binder names interns a name only once something but a binder
/// names it (a constant, a declaration, a universe parameter, with their prefixes): the names
/// only binders give (`n`, `x.y`, and `x.3000000000`, a macro scope's number) are not in the
/// store, which is otherwise the store of a read that interns every name (its digest); a
/// binder-only name whose prefix is undefined is still refused (positive control: the same names
/// when binders are kept).
#[test]
fn a_name_only_binders_give_is_not_interned() {
    let text = |pre_of_y: u32| {
        format!(
            r#"{{"in":1,"str":{{"pre":0,"str":"Nat"}}}}
{{"in":2,"str":{{"pre":1,"str":"zero"}}}}
{{"in":3,"str":{{"pre":0,"str":"u"}}}}
{{"const":{{"name":1,"us":[]}},"ie":0}}
{{"in":4,"str":{{"pre":0,"str":"n"}}}}
{{"in":5,"str":{{"pre":0,"str":"x"}}}}
{{"in":6,"str":{{"pre":{pre_of_y},"str":"y"}}}}
{{"in":7,"num":{{"pre":5,"i":3000000000}}}}
{{"forallE":{{"binderInfo":"default","body":0,"name":4,"type":0}},"ie":1}}
{{"forallE":{{"binderInfo":"default","body":1,"name":6,"type":0}},"ie":2}}
{{"forallE":{{"binderInfo":"default","body":2,"name":7,"type":0}},"ie":3}}
{{"axiom":{{"isUnsafe":false,"levelParams":[3],"name":2,"type":3}}}}
"#
        )
    };
    let names = |e: &Export| {
        let mut v = Vec::new();
        e.store
            .for_each_name(|n, _| v.push(e.store.name_to_string(n)));
        v.sort();
        v
    };
    let good = text(5);
    let src = SliceSource(good.as_bytes());
    let size = good.len() as u64;
    let skip = ReadOptions {
        skip_binder_names: true,
        ..ReadOptions::default()
    };
    let lazy = read_fast(&src, size, 2, skip).expect("fast path");
    let every = read_slow(&src, size, 2, false).expect("slow path");
    let kept = read_fast(&src, size, 2, ReadOptions::default()).expect("fast path");
    let (ln, en, kn) = (names(&lazy), names(&every), names(&kept));
    for n in ["Nat", "Nat.zero", "u"] {
        assert!(ln.iter().any(|m| m == n), "{n} is interned: {ln:?}");
    }
    for n in ["n", "x", "x.y"] {
        assert!(
            !ln.iter().any(|m| m == n),
            "{n} names only a binder: {ln:?}"
        );
        assert!(
            en.iter().any(|m| m == n),
            "{n} is interned by a read of every name: {en:?}"
        );
        assert!(
            kn.iter().any(|m| m == n),
            "{n} is kept with the binders: {kn:?}"
        );
    }
    assert!(ln.len() < en.len());
    // The stores agree on everything else: names, levels and literals by their content hashes
    // (what `slean-kcheck --digest` compares), the binders anonymous in both.
    let shape = |s: &slean_term::Frozen, id: u32| {
        let n = s.expr(ExprId(id));
        (
            n.kind(),
            s.expr_leaf_hash(ExprId(id)),
            n.loose_bvar_range(),
            n.flags(),
        )
    };
    for id in 0..4 {
        assert_eq!(
            shape(&lazy.store, id),
            shape(&every.store, id),
            "expression {id}"
        );
    }
    let ExportDecl::Constant(ConstantInfo::Axiom(ax)) = &lazy.decls[0] else {
        panic!("expected an axiom");
    };
    assert_eq!(lazy.store.name_to_string(ax.cval.name), "Nat.zero");
    assert_eq!(lazy.store.name_to_string(ax.cval.level_params[0]), "u");
    let bad = text(9);
    let src = SliceSource(bad.as_bytes());
    let err = read_source(&src, bad.len() as u64, 2, skip)
        .err()
        .expect("a binder-only name whose prefix is undefined is refused");
    assert!(err.msg.contains("undefined name"), "{}", err.msg);
}

/// spec 014 FR11, FR21: runs of application and binder lines longer than a batch, with every
/// binder info, between names (ASCII and not, numeric ones), levels, constants (level lists
/// shared, and longer than the fix-up's table of lists keeps) and the records no batch takes
/// (sorts, variables, `let`s, projections): the fast path (binders batched with applications,
/// names and constants read in windows) gives the store the general parser gives, node for
/// node, keeping binder names or not.
#[test]
fn batched_lines_read_as_the_general_parser_reads_them() {
    let mut t = String::new();
    let mut line = |s: String| {
        t.push_str(&s);
        t.push('\n');
    };
    line(r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#.to_string());
    line(r#"{"in":2,"str":{"pre":1,"str":"αβ"}}"#.to_string());
    line(r#"{"in":3,"num":{"i":7,"pre":2}}"#.to_string());
    line(r#"{"in":4,"str":{"pre":0,"str":"x"}}"#.to_string());
    line(r#"{"il":1,"param":4}"#.to_string());
    line(r#"{"il":2,"succ":1}"#.to_string());
    line(r#"{"ie":0,"sort":2}"#.to_string());
    // Each expression once (the export shares them all): level lists repeat under other names.
    let consts = [
        (1, ""),
        (2, "1"),
        (3, "1,2"),
        (1, "2,1"),
        (1, "1"),
        (3, "1,2,1,2,1"),
        (2, "1,2,1,2,1"),
        (2, "2"),
    ];
    for (k, (name, us)) in consts.iter().enumerate() {
        line(format!(
            r#"{{"const":{{"name":{name},"us":[{us}]}},"ie":{}}}"#,
            1 + k
        ));
    }
    let infos = ["default", "implicit", "instImplicit", "strictImplicit"];
    let mut ie = 1 + consts.len() as u64;
    for i in 0..700u64 {
        // The line before as the function or body makes each line's expression its own.
        let (f, a) = (ie - 1, i % ie);
        let s = match i % 11 {
            4 | 9 => format!(
                r#"{{"forallE":{{"binderInfo":"{}","body":{f},"name":{},"type":{a}}},"ie":{ie}}}"#,
                infos[(i % 4) as usize],
                1 + i % 4
            ),
            5 => format!(
                r#"{{"ie":{ie},"lam":{{"binderInfo":"{}","body":{f},"name":{},"type":{a}}}}}"#,
                infos[(i / 11 % 4) as usize],
                4 - i % 4
            ),
            10 if i % 3 == 0 => format!(r#"{{"bvar":{i},"ie":{ie}}}"#),
            10 if i % 3 == 1 => format!(
                r#"{{"ie":{ie},"letE":{{"body":{f},"name":4,"nondep":false,"type":{a},"value":{f}}}}}"#
            ),
            10 => format!(r#"{{"ie":{ie},"proj":{{"idx":0,"struct":{f},"typeName":1}}}}"#),
            _ => format!(r#"{{"app":{{"arg":{a},"fn":{f}}},"ie":{ie}}}"#),
        };
        line(s);
        ie += 1;
    }
    line(format!(
        r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":2,"type":{}}}}}"#,
        ie - 1
    ));
    let src = SliceSource(t.as_bytes());
    let size = t.len() as u64;
    let shape = |s: &slean_term::Frozen, id: u32| {
        let n = s.expr(ExprId(id));
        let (kids, binder) = match s.expr_view(ExprId(id)) {
            ExprView::App(f, a) => ([f.0, a.0, u32::MAX], None),
            ExprView::Lam(x, t, b, bi) | ExprView::Pi(x, t, b, bi) => {
                ([t.0, b.0, u32::MAX], Some((s.name_to_string(x), bi)))
            }
            ExprView::Let(_, t, v, b, _) => ([t.0, v.0, b.0], None),
            _ => ([u32::MAX; 3], None),
        };
        (
            n.kind(),
            s.expr_leaf_hash(ExprId(id)),
            n.loose_bvar_range(),
            n.flags(),
            kids,
            binder,
        )
    };
    for skip in [false, true] {
        let opts = ReadOptions {
            skip_binder_names: skip,
            ..ReadOptions::default()
        };
        let slow = read_slow(&src, size, 2, !skip).expect("the general parser");
        for threads in [1, 3] {
            let fast = read_fast(&src, size, threads, opts).expect("the fast path");
            for id in 0..ie as u32 {
                assert_eq!(
                    shape(&fast.store, id),
                    shape(&slow.store, id),
                    "expression {id}, {threads} threads, binder names skipped: {skip}"
                );
            }
            assert_eq!(fast.decls.len(), slow.decls.len());
        }
    }
}

/// spec 014 FR21: a binder naming no name is refused, however many binders before it named the
/// names that share its slot in the fix-up's table of names checked.
#[test]
fn a_binder_naming_no_name_after_many_that_do_is_refused() {
    let mut t = String::from(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"y\"}}\n{\"ie\":0,\"sort\":0}\n",
    );
    let mut ie = 1u64;
    for name in [1u64, 2, 1, 1, 2, 1, 257, 1] {
        for _ in 0..40 {
            t.push_str(&format!(
                "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":{name},\"type\":0}},\"ie\":{ie}}}\n",
                ie - 1
            ));
            ie += 1;
        }
    }
    t.push_str(&format!(
        "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":{}}}}}\n",
        ie - 1
    ));
    let opts = ReadOptions {
        skip_binder_names: true,
        ..ReadOptions::default()
    };
    let src = SliceSource(t.as_bytes());
    let err = read_source(&src, t.len() as u64, 2, opts)
        .err()
        .expect("a binder naming no name is refused");
    assert!(err.msg.contains("undefined name"), "{}", err.msg);
}

/// spec 014 FR13: a held range's cold fields (a `let`'s name and body, a projection's
/// structure, a constant's chunk-relative levels) read back and are rewritten in any order, the
/// lookups starting from where the last one ended (a fix-up reads them in id order).
#[test]
fn held_cold_fields_in_any_order() {
    let s = Store::new();
    s.reserve_exprs(1024);
    let bulk = s.bulk_exprs(1000, true);
    let w = bulk.writer();
    let raw = |id: u32| match id % 4 {
        0 => RawExpr {
            kind: ExprKind::Let,
            bits: 0,
            a: id + 1,
            b: 0,
            c: 0,
            d: id + 2,
        },
        1 => RawExpr {
            kind: ExprKind::Proj,
            bits: 0,
            a: id + 3,
            b: 1,
            c: 0,
            d: 0,
        },
        2 => RawExpr {
            kind: ExprKind::Const,
            bits: 0,
            a: id + 4,
            b: 0,
            c: id + 5,
            d: id % 7,
        },
        _ => RawExpr {
            kind: ExprKind::BVar,
            bits: 0,
            a: id,
            b: 0,
            c: 0,
            d: 0,
        },
    };
    for id in 1..200u32 {
        assert!(w.claim_write(u64::from(id), raw(id)));
    }
    let mut held = w.finish().expect("one range").expect("ids");
    let fields = |r: RawExpr| (r.kind, r.bits, r.a, r.b, r.c, r.d);
    let mut order: Vec<u32> = (1..200).collect();
    order.extend((1..200).rev());
    order.extend((1..200).map(|k| 1 + (k * 37) % 199));
    for &id in &order {
        assert_eq!(fields(held.read(id)), fields(raw(id)), "expression {id}");
    }
    // Rewritten backwards (a constant's levels once interned, as the fix-up does), then read
    // in id order.
    let fixed = |id: u32| {
        let mut r = raw(id);
        if r.kind == ExprKind::Const {
            (r.b, r.c, r.d) = (id + 9, 0, 0);
        }
        r
    };
    for id in (1..200u32).rev() {
        held.write(id, fixed(id));
    }
    for id in 1..200u32 {
        assert_eq!(fields(held.read(id)), fields(fixed(id)), "expression {id}");
    }
}

/// spec 014 FR21: a constant whose levels name no level is refused, after constants whose
/// level lists the fix-up keeps that are its own list's prefix (the lists it keeps are told
/// apart by their lengths, so the largest id does not pass for the end of a shorter list).
#[test]
fn a_level_list_naming_no_level_after_its_prefix_is_refused() {
    let t = format!(
        r#"{{"in":1,"str":{{"pre":0,"str":"x"}}}}
{{"in":2,"str":{{"pre":0,"str":"y"}}}}
{{"il":1,"param":1}}
{{"ie":0,"sort":1}}
{{"const":{{"name":1,"us":[1]}},"ie":1}}
{{"const":{{"name":2,"us":[1,{}]}},"ie":2}}
{{"app":{{"arg":1,"fn":2}},"ie":3}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":1,"type":3}}}}
"#,
        u64::MAX
    );
    let src = SliceSource(t.as_bytes());
    let err = read_source(&src, t.len() as u64, 2, ReadOptions::default())
        .err()
        .expect("a level list naming no level is refused");
    assert!(err.msg.contains("undefined level"), "{}", err.msg);
}

/// spec 014 FR57: the reader finds whether every declaration's terms name only constants declared
/// before them (`Export::names_only_earlier`), a literal naming its type: `Nat` declared before a
/// literal a later declaration's type holds is earlier; a declaration before `Nat` whose type
/// holds a literal, or a constant named and never declared, is not.
#[test]
fn the_reader_finds_whether_terms_name_only_earlier_constants() {
    let names = r#"{"in":1,"str":{"pre":0,"str":"Nat"}}
{"in":2,"str":{"pre":0,"str":"a"}}
{"in":3,"str":{"pre":0,"str":"b"}}
{"ie":0,"sort":0}
"#;
    let nat = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n";
    // `b : 5`, its type a literal (only the names matter here, not types).
    let lit = "{\"natVal\":\"5\",\"ie\":1}\n";
    let b = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":1}}\n";
    // `a : b` names `b`, declared after it.
    let names_b = "{\"const\":{\"name\":3,\"us\":[]},\"ie\":2}\n";
    let a = "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":2}}\n";
    for (text, earlier) in [
        (format!("{names}{nat}{lit}{b}"), true),
        (format!("{names}{lit}{b}{nat}"), false),
        (format!("{names}{nat}{lit}{b}{names_b}{a}"), true),
        (format!("{names}{nat}{lit}{names_b}{a}{b}"), false),
        (format!("{names}{nat}{names_b}"), false),
    ] {
        for threads in [1, 3] {
            let e = read_bytes(format!("{META}{text}").as_bytes(), threads).expect("read");
            assert_eq!(e.names_only_earlier, earlier, "{text}");
        }
    }
}

/// spec 014 FR82: a line of as many bytes as its strings' places have no number is an error, and one
/// a chunk's end or the file's cuts short of that is read to its end.
#[test]
fn a_line_too_long_for_its_places_is_an_error() {
    const MIB: usize = 1 << 20;
    let end = |line: usize, more: usize, most: u32| {
        let mut text = vec![b'x'; line];
        text.push(b'\n');
        text.extend(vec![b'y'; more]);
        let (src, mut rb) = (SliceSource(&text), ReadBuf::default());
        line_end(&src, text.len() as u64, &mut rb, 0, 0, most)
    };
    // (The buffer grows by 1 MiB: a line is refused once as many bytes of it are read.)
    let most = 2 * MIB as u32;
    assert_eq!(end(10, 5, most), Ok(10));
    assert_eq!(end(2 * MIB - 1, 5, most), Ok(2 * MIB - 1));
    assert!(end(2 * MIB, 5, most).is_err());
    assert!(end(5 * MIB, 0, most).is_err());
    assert_eq!(end(2 * MIB, 5, most + 1), Ok(2 * MIB));
}
