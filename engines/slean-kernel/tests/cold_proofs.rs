//! Theorems' proofs out of memory (spec 014 FR26): with `ReadOptions::cold_proofs`, the store
//! holds the expressions the declarations' types and the other constants' values reach in
//! memory, and the others after them, in file order, in a file whose pages leave memory once
//! read (`Export::slab`, `Frozen::evict_exprs`).
//!
//! The exports are written here in lean4export's format: a proposition `T`, an axiom `t : T`, a
//! definition `idT : T → T := fun x : T => x` (so that the function is in the store), and many
//! theorems `th_i : T`, each proved by `t` under `i % 9 + 1` applications of `fun x : T => x`;
//! the first theorem of each depth writes its proof's new expressions on lines before it, the
//! others use those again (expressions of earlier lines, which the store does not hold either).

use slean_kernel::CheckOptions;
use slean_kernel::nbe::check_export_nbe;
use slean_olean::ndjson::{Export, ReadOptions, read_file_with};
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, ExprView, LevelsId, Local, Terms, TermsMut};
use std::fmt::Write as _;

/// Theorems in the export: enough lines for several chunks of the reader.
const THEOREMS: usize = 40_000;

/// The export, with theorem `th_{wrong}` (if any) proved by `fun x : T => x`, of type `T → T`.
fn export(wrong: Option<usize>) -> String {
    export_padded(wrong, 0)
}

/// [`export`] with `pad` unused expressions first, which move every expression id after them.
fn export_padded(wrong: Option<usize>, pad: u64) -> String {
    let o = pad;
    let mut s = String::from("{\"meta\":{}}\n");
    s.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n");
    s.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"t\"}}\n");
    s.push_str("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    s.push_str("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"idT\"}}\n");
    for j in 0..o {
        writeln!(s, "{{\"ie\":{j},\"sort\":0}}").unwrap();
    }
    writeln!(s, "{{\"ie\":{},\"sort\":0}}", o).unwrap();
    writeln!(s, "{{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":{}}}", o + 1).unwrap();
    writeln!(
        s,
        "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":{o}}}}}"
    )
    .unwrap();
    writeln!(
        s,
        "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":{}}}}}",
        o + 1
    )
    .unwrap();
    writeln!(s, "{{\"bvar\":0,\"ie\":{}}}", o + 2).unwrap();
    writeln!(
        s,
        "{{\"ie\":{},\"lam\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":3,\"type\":{}}}}}",
        o + 3,
        o + 2,
        o + 1
    )
    .unwrap();
    writeln!(
        s,
        "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":3,\"type\":{}}},\"ie\":{}}}",
        o + 1,
        o + 1,
        o + 4
    )
    .unwrap();
    writeln!(
        s,
        "{{\"def\":{{\"all\":[4],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":4,\"safety\":\"safe\",\"type\":{},\"value\":{}}}}}",
        o + 4,
        o + 3
    )
    .unwrap();
    // Only proofs name `t`.
    writeln!(s, "{{\"const\":{{\"name\":2,\"us\":[]}},\"ie\":{}}}", o + 5).unwrap();
    let mut next_expr = o + 6;
    let mut next_name = 5u64;
    // The proof of each depth, once written.
    let mut proofs: Vec<u64> = vec![o + 5];
    for i in 0..THEOREMS {
        let depth = i % 9 + 1;
        while proofs.len() <= depth {
            let prev = *proofs.last().expect("a proof");
            writeln!(
                s,
                "{{\"app\":{{\"arg\":{prev},\"fn\":{}}},\"ie\":{next_expr}}}",
                o + 3
            )
            .unwrap();
            proofs.push(next_expr);
            next_expr += 1;
        }
        writeln!(
            s,
            "{{\"in\":{next_name},\"str\":{{\"pre\":0,\"str\":\"th_{i}\"}}}}"
        )
        .unwrap();
        let value = if wrong == Some(i) {
            o + 3
        } else {
            proofs[depth]
        };
        writeln!(
            s,
            "{{\"thm\":{{\"all\":[{next_name}],\"levelParams\":[],\"name\":{next_name},\"type\":{},\"value\":{value}}}}}",
            o + 1
        )
        .unwrap();
        next_name += 1;
    }
    s
}

/// `text` written to a file of its own and read, with theorems' proofs out of memory when
/// `cold`.
fn read(text: &str, tag: &str, cold: bool) -> Export {
    let dir = std::env::temp_dir().join(format!("slean-cold-proofs-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let path = dir.join("export.ndjson");
    std::fs::write(&path, text).expect("write the export");
    let opts = ReadOptions {
        cold_proofs: cold,
        ..ReadOptions::default()
    };
    let ex = read_file_with(&path, 4, opts).expect("read the export");
    let _ = std::fs::remove_dir_all(&dir);
    ex
}

/// The check of `ex` on `threads` workers.
fn check(ex: Export, threads: usize) -> Result<(), String> {
    let (store, decls) = (&ex.store, &ex.decls);
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, move || {
                let opts = CheckOptions {
                    threads,
                    ..CheckOptions::default()
                };
                check_export_nbe(store, decls, &opts)
                    .result
                    .map_err(|e| e.to_string())
            })
            .expect("a thread")
            .join()
            .expect("the check")
    })
}

/// A term's shape, its names spelled out, for comparing terms of two stores.
fn shape<T: Terms>(t: &T, e: ExprId, out: &mut String) {
    match t.expr_view(e) {
        ExprView::BVar(i) => write!(out, "#{i}").unwrap(),
        ExprView::Sort(_) => out.push_str("Sort"),
        ExprView::Const(n, _) => out.push_str(&t.name_to_string(n)),
        ExprView::App(f, a) => {
            out.push('(');
            shape(t, f, out);
            out.push(' ');
            shape(t, a, out);
            out.push(')');
        }
        ExprView::Lam(n, ty, b, _) => {
            write!(out, "(fun {} : ", t.name_to_string(n)).unwrap();
            shape(t, ty, out);
            out.push_str(" => ");
            shape(t, b, out);
            out.push(')');
        }
        ExprView::Pi(n, ty, b, _) => {
            write!(out, "(({} : ", t.name_to_string(n)).unwrap();
            shape(t, ty, out);
            out.push_str(") -> ");
            shape(t, b, out);
            out.push(')');
        }
        v => write!(out, "{v:?}").unwrap(),
    }
}

/// spec 014 FR26: the proofs are out of memory, and the check accepts what it accepts with every
/// expression in memory, on one worker and on several.
#[test]
fn a_check_with_proofs_out_of_memory_accepts_what_the_store_accepts() {
    let text = export(None);
    let ex = read(&text, "accept", true);
    let bounds = ex.slab.as_ref().expect("proofs in a file");
    let (held, total) = (bounds[0], *bounds.last().expect("bounds"));
    // The memory holds the types, `idT`'s value and the sort, not the proofs' applications.
    assert!(held < 10, "the store holds {held} of {total} in memory");
    assert_eq!(bounds.len(), ex.decls.len() + 1);
    assert!(ex.names_only_earlier);
    check(ex, 1).expect("accepted on one worker");
    check(read(&text, "accept4", true), 4).expect("accepted on four workers");
    check(read(&text, "full", false), 4).expect("accepted with every expression held");
}

/// spec 014 FR26: a theorem whose proof is out of memory is still checked: a wrong proof is
/// rejected, wherever it is in the file.
#[test]
fn a_wrong_proof_out_of_memory_is_rejected() {
    for wrong in [0, 1, THEOREMS / 2, THEOREMS - 1] {
        let text = export(Some(wrong));
        let err = check(read(&text, &format!("wrong{wrong}"), true), 4)
            .expect_err("a wrong proof rejected");
        assert!(err.contains(&format!("th_{wrong}")), "{err}");
    }
}

/// spec 014 FR26: a proof out of memory is the term the store holds when it holds every
/// expression in memory, at an id after the store's in-memory ones, in file order (a
/// declaration's own between its bounds), and stays so once its pages left memory.
#[test]
fn proofs_out_of_memory_are_the_terms_read() {
    let text = export(None);
    let full = read(&text, "shape-full", false);
    let ex = read(&text, "shape-cold", true);
    let bounds = ex.slab.as_ref().expect("proofs in a file");
    for evicted in [false, true] {
        if evicted {
            ex.store
                .evict_exprs(bounds[0]..*bounds.last().expect("bounds"));
        }
        let mut checked = 0;
        for (k, (d, f)) in ex.decls.iter().zip(&full.decls).enumerate() {
            let (
                ExportDecl::Constant(ConstantInfo::Thm(t)),
                ExportDecl::Constant(ConstantInfo::Thm(u)),
            ) = (d, f)
            else {
                continue;
            };
            assert!(t.value.0 >= bounds[0], "theorem {k}'s proof is in the file");
            assert!(
                t.value.0 < bounds[k + 1],
                "theorem {k}'s proof is before its line"
            );
            let (mut a, mut b) = (String::new(), String::new());
            shape(&ex.store, t.value, &mut a);
            shape(&full.store, u.value, &mut b);
            assert_eq!(a, b, "theorem {k}");
            checked += 1;
        }
        assert_eq!(checked, THEOREMS);
    }
}

/// spec 014 FR26: a leaf only proofs hold is not in the deferred index of the store's leaves (an
/// overlay's equal leaf gets an id of its own, as its compound terms do: spec 014 DEC-15), so that
/// building it reads no page of the file; a held leaf is found there.
#[test]
fn a_leaf_only_proofs_hold_is_not_indexed() {
    let dir = std::env::temp_dir().join(format!("slean-cold-leaves-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let path = dir.join("export.ndjson");
    std::fs::write(&path, export(None)).expect("write the export");
    // As a checker reads it: the leaves indexed when first looked up.
    let opts = ReadOptions {
        cold_proofs: true,
        defer_index: true,
        ..ReadOptions::default()
    };
    let ex = read_file_with(&path, 4, opts).expect("read the export");
    let _ = std::fs::remove_dir_all(&dir);
    let held = ex.slab.as_ref().expect("proofs in a file")[0];
    let mut l = Local::new(&ex.store);
    let (t_ty, t) = (l.mk_name_from_dotted("T"), l.mk_name_from_dotted("t"));
    let ty = l.mk_const(t_ty, LevelsId::EMPTY);
    assert!(!ty.is_local() && ty.0 < held, "`T` is the store's: {ty:?}");
    let proof_leaf = l.mk_const(t, LevelsId::EMPTY);
    assert!(proof_leaf.is_local(), "`t` gets its own id: {proof_leaf:?}");
}

/// An export of [`export`]'s `T`, `t` and `idT`, then theorem `shared : T := idT t` (its proof's
/// application on the line before it), `fillers` axioms `c_i : T` each with a theorem
/// `th_i : T := idT c_i` (two expressions of its own: the constant and the application), and
/// last `far : T := idT (idT t)`, whose own application names the first theorem's from
/// `2 * fillers` expressions after it.
fn export_far(fillers: u64) -> String {
    let mut s = String::from("{\"meta\":{}}\n");
    for (i, n) in ["T", "t", "x", "idT", "shared", "far"].iter().enumerate() {
        writeln!(
            s,
            "{{\"in\":{},\"str\":{{\"pre\":0,\"str\":\"{n}\"}}}}",
            i + 1
        )
        .unwrap();
    }
    s.push_str("{\"ie\":0,\"sort\":0}\n");
    s.push_str("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n");
    s.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n");
    s.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n");
    s.push_str("{\"bvar\":0,\"ie\":2}\n");
    s.push_str(
        "{\"ie\":3,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
    );
    s.push_str(
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1},\"ie\":4}\n",
    );
    s.push_str("{\"def\":{\"all\":[4],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":4,\"safety\":\"safe\",\"type\":4,\"value\":3}}\n");
    s.push_str("{\"const\":{\"name\":2,\"us\":[]},\"ie\":5}\n");
    s.push_str("{\"app\":{\"arg\":5,\"fn\":3},\"ie\":6}\n");
    s.push_str("{\"thm\":{\"all\":[5],\"levelParams\":[],\"name\":5,\"type\":1,\"value\":6}}\n");
    let (mut e, mut n) = (7u64, 7u64);
    for i in 0..fillers {
        writeln!(s, "{{\"in\":{n},\"str\":{{\"pre\":0,\"str\":\"c_{i}\"}}}}").unwrap();
        writeln!(
            s,
            "{{\"in\":{},\"str\":{{\"pre\":0,\"str\":\"th_{i}\"}}}}",
            n + 1
        )
        .unwrap();
        writeln!(
            s,
            "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{n},\"type\":1}}}}"
        )
        .unwrap();
        writeln!(s, "{{\"const\":{{\"name\":{n},\"us\":[]}},\"ie\":{e}}}").unwrap();
        writeln!(s, "{{\"app\":{{\"arg\":{e},\"fn\":3}},\"ie\":{}}}", e + 1).unwrap();
        writeln!(
            s,
            "{{\"thm\":{{\"all\":[{0}],\"levelParams\":[],\"name\":{0},\"type\":1,\"value\":{1}}}}}",
            n + 1,
            e + 1
        )
        .unwrap();
        (e, n) = (e + 2, n + 2);
    }
    writeln!(s, "{{\"app\":{{\"arg\":6,\"fn\":3}},\"ie\":{e}}}").unwrap();
    writeln!(
        s,
        "{{\"thm\":{{\"all\":[6],\"levelParams\":[],\"name\":6,\"type\":1,\"value\":{e}}}}}"
    )
    .unwrap();
    s
}

/// spec 014 FR26: a proof's expression that an expression 2^16 ids or more after it names stays
/// in memory, with what it reaches: in the file, each later read of it faulted its page back in.
/// Named from nearer, it goes to the file like the other proofs' expressions; either way the
/// check accepts.
#[test]
fn a_proof_expression_named_from_afar_stays_in_memory() {
    for (fillers, afar) in [(40_000, true), (1_000, false)] {
        let ex = read(&export_far(fillers), &format!("far-{fillers}"), true);
        let held = ex.slab.as_ref().expect("proofs in a file")[0];
        let value = |k: usize| match &ex.decls[k] {
            ExportDecl::Constant(ConstantInfo::Thm(t)) => t.value,
            d => panic!("declaration {k} is a theorem: {d:?}"),
        };
        let shared = value(3);
        let far = value(ex.decls.len() - 1);
        let ExprView::App(_, arg) = ex.store.expr_view(far) else {
            panic!("`far`'s proof is an application");
        };
        assert_eq!(arg, shared, "`far` names `shared`'s proof");
        assert!(far.0 >= held, "`far`'s own application is in the file");
        assert!(value(5).0 >= held, "a filler's proof is in the file");
        assert_eq!(
            shared.0 < held,
            afar,
            "`shared`'s proof, named from {} expressions after it",
            2 * fillers
        );
        check(ex, 4).expect("accepted");
    }
}

/// spec 014 FR26: a line longer than the margin a scan of the held expressions reads past its
/// chunk (a name of 100 KB here, one every 4,000 theorems, so that some run past a chunk's end) is
/// read whole: the proofs still go to the file, on one thread or several.
#[test]
fn lines_longer_than_a_scans_margin_are_read_whole() {
    let mut text = String::new();
    let long = "n".repeat(100_000);
    let mut theorems = 0;
    for line in export(None).lines() {
        theorems += usize::from(line.contains("\"th_"));
        if line.contains("\"th_") && theorems % 4_000 == 0 {
            text.push_str(&line.replace("th_", &format!("{long}th_")));
        } else {
            text.push_str(line);
        }
        text.push('\n');
    }
    assert!(text.lines().filter(|l| l.len() > 100_000).count() > 2);
    for threads in [1, 3, 8] {
        let dir =
            std::env::temp_dir().join(format!("slean-cold-long-{}-{threads}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        let path = dir.join("export.ndjson");
        std::fs::write(&path, &text).expect("write the export");
        let opts = ReadOptions {
            cold_proofs: true,
            ..ReadOptions::default()
        };
        let ex = read_file_with(&path, threads, opts).expect("read the export");
        let _ = std::fs::remove_dir_all(&dir);
        let held = ex.slab.as_ref().expect("proofs in a file")[0];
        assert!(
            held < 10,
            "{threads} threads: the store holds {held} in memory"
        );
        check(ex, 4).expect("accepted");
    }
}

/// An export whose reader chunks alternate between lines with no expression the store holds
/// (theorems whose value is one proof written before) and lines of one definition's value (a
/// chain of `idT` applications, which the store holds), `rounds` times.
fn alternating(rounds: usize) -> String {
    let mut s = String::from("{\"meta\":{}}\n");
    s.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n");
    s.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"t\"}}\n");
    s.push_str("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    s.push_str("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"idT\"}}\n");
    s.push_str("{\"ie\":0,\"sort\":0}\n");
    s.push_str("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n");
    s.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n");
    s.push_str("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":1}}\n");
    s.push_str("{\"bvar\":0,\"ie\":2}\n");
    s.push_str(
        "{\"ie\":3,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
    );
    s.push_str(
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1},\"ie\":4}\n",
    );
    s.push_str(
        "{\"def\":{\"all\":[4],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":4,\"safety\":\"safe\",\"type\":4,\"value\":3}}\n",
    );
    s.push_str("{\"const\":{\"name\":2,\"us\":[]},\"ie\":5}\n");
    s.push_str("{\"const\":{\"name\":4,\"us\":[]},\"ie\":6}\n");
    // The theorems' proof, `(fun x : T => x) t`: only theorems name it.
    s.push_str("{\"app\":{\"arg\":5,\"fn\":3},\"ie\":7}\n");
    let (mut next_expr, mut next_name, mut chain) = (8u64, 5u64, 5u64);
    for r in 0..rounds {
        for i in 0..15_000 {
            writeln!(
                s,
                "{{\"in\":{next_name},\"str\":{{\"pre\":0,\"str\":\"th_{r}_{i}\"}}}}"
            )
            .unwrap();
            writeln!(
                s,
                "{{\"thm\":{{\"all\":[{next_name}],\"levelParams\":[],\"name\":{next_name},\"type\":1,\"value\":7}}}}"
            )
            .unwrap();
            next_name += 1;
        }
        for _ in 0..30_000 {
            writeln!(
                s,
                "{{\"app\":{{\"arg\":{chain},\"fn\":6}},\"ie\":{next_expr}}}"
            )
            .unwrap();
            chain = next_expr;
            next_expr += 1;
        }
        writeln!(
            s,
            "{{\"in\":{next_name},\"str\":{{\"pre\":0,\"str\":\"d_{r}\"}}}}"
        )
        .unwrap();
        writeln!(
            s,
            "{{\"def\":{{\"all\":[{next_name}],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":{next_name},\"safety\":\"safe\",\"type\":1,\"value\":{chain}}}}}"
        )
        .unwrap();
        next_name += 1;
    }
    s
}

/// spec 014 FR26: a chunk of the reader holding no expression the store keeps in memory (its
/// expressions all in the file, or none) comes between chunks that do; read on many threads, again and again, the
/// store holds every expression it must (a chunk with nothing to build once took the place of the
/// next one's, and the read never ended: gruszka-verify on the RH export, Dec 15).
#[test]
fn chunks_holding_nothing_do_not_stop_the_read() {
    let text = alternating(6);
    let dir = std::env::temp_dir().join(format!("slean-cold-chunks-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let path = dir.join("export.ndjson");
    std::fs::write(&path, &text).expect("write the export");
    let want = 8 + 6 * 30_000 - 1;
    for round in 0..12 {
        for cold in [true, false] {
            let opts = ReadOptions {
                cold_proofs: cold,
                ..ReadOptions::default()
            };
            let ex = read_file_with(&path, 8, opts).expect("read the export");
            assert_eq!(ex.decls.len(), 6 * 15_001 + 3, "round {round}");
            match &ex.slab {
                Some(b) => assert_eq!(u64::from(b[0]), want, "round {round}"),
                None => assert!(!cold, "round {round}: nothing left out"),
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}
