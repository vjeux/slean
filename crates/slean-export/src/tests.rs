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
