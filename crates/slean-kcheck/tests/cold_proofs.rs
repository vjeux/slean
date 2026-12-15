//! Theorems' values the store leaves out (spec 014 FR26): with `ReadOptions::cold_proofs`, the
//! store holds only the expressions the declarations' types and the other constants' values
//! reach, and a check decodes a theorem's value from the read's encoding into its overlay.
//!
//! The exports are written here in lean4export's format: a proposition `T`, an axiom `t : T`, a
//! definition `idT : T → T := fun x : T => x` (so that the function is in the store), and many
//! theorems `th_i : T`, each proved by `t` under `i % 9 + 1` applications of `fun x : T => x`;
//! the first theorem of each depth writes its proof's new expressions on lines before it, the
//! others use those again (expressions of earlier lines, which the store does not hold either).

use slean_kcheck::ColdValues;
use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, TheoremSource};
use slean_ndjson::{Export, ReadOptions, read_file_with};
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, ExprView, Local, Terms};
use std::fmt::Write as _;
use std::sync::Arc;

/// Theorems in the export: enough lines for several chunks of the reader.
const THEOREMS: usize = 40_000;

/// The export, with theorem `th_{wrong}` (if any) proved by `fun x : T => x`, of type `T → T`.
fn export(wrong: Option<usize>) -> String {
    export_padded(wrong, 0)
}

/// [`export`] with `pad` unused expressions first, which move every expression id after them.
fn export_padded(wrong: Option<usize>, pad: u64) -> String {
    let o = pad;
    let mut s = String::new();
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

/// `text` written to a file of its own and read, with the store leaving theorems' values out
/// when `cold`.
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

/// The check of `ex` on `threads` workers, its left-out values decoded by [`ColdValues`].
fn check(mut ex: Export, threads: usize) -> Result<(), String> {
    let values = ex
        .cold
        .take()
        .map(|c| TheoremSource(Arc::new(ColdValues(c))));
    let (store, decls) = (&ex.store, &ex.decls);
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, move || {
                let opts = CheckOptions {
                    threads,
                    theorem_values: values,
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

/// spec 014 FR26: the store leaves the proofs out, and the check accepts what it accepts with
/// every expression held, on one worker and on several.
#[test]
fn a_check_with_values_left_out_accepts_what_the_store_accepts() {
    let text = export(None);
    let ex = read(&text, "accept", true);
    let cold = ex.cold.as_ref().expect("values left out");
    let (held, total) = cold.held();
    // The store holds the types, `idT`'s value and the sort, not the proofs' applications.
    assert!(held < 10, "the store holds {held} of {total}");
    assert_eq!(cold.theorems(), THEOREMS);
    assert!(cold.earlier_only());
    check(ex, 1).expect("accepted on one worker");
    check(read(&text, "accept4", true), 4).expect("accepted on four workers");
    check(read(&text, "full", false), 4).expect("accepted with every expression held");
}

/// spec 014 FR26: a theorem whose value the store leaves out is still checked: a wrong proof is
/// rejected, wherever it is in the file.
#[test]
fn a_wrong_proof_left_out_is_rejected() {
    for wrong in [0, 1, THEOREMS / 2, THEOREMS - 1] {
        let text = export(Some(wrong));
        let err = check(read(&text, &format!("wrong{wrong}"), true), 4)
            .expect_err("a wrong proof rejected");
        assert!(err.contains(&format!("th_{wrong}")), "{err}");
    }
}

/// spec 014 FR26: a value left out decodes to the term the store holds when it holds every
/// expression.
#[test]
fn values_left_out_decode_to_the_terms_read() {
    let text = export(None);
    let full = read(&text, "shape-full", false);
    let ex = read(&text, "shape-cold", true);
    let cold = ex.cold.as_ref().expect("values left out");
    let mut local = Local::new(&ex.store);
    let mut checked = 0;
    for (d, f) in ex.decls.iter().zip(&full.decls) {
        let (
            ExportDecl::Constant(ConstantInfo::Thm(t)),
            ExportDecl::Constant(ConstantInfo::Thm(u)),
        ) = (d, f)
        else {
            continue;
        };
        assert_eq!(t.value, ExprId::NONE);
        let mut a = String::new();
        let e = cold
            .decode_value(t.cval.name, &mut local, 1)
            .expect("decoded");
        shape(&local, e, &mut a);
        let mut b = String::new();
        shape(&full.store, u.value, &mut b);
        assert_eq!(a, b);
        checked += 1;
    }
    assert_eq!(checked, THEOREMS);
}

/// spec 014 FR26: values of two exports decoded one after the other on one thread are each its
/// own file's: what a thread read from one file is never taken for the other's lines.
#[test]
fn two_exports_decode_on_one_thread() {
    let texts = [export_padded(None, 0), export_padded(Some(7), 333)];
    let full: Vec<Export> = texts
        .iter()
        .enumerate()
        .map(|(i, t)| read(t, &format!("two-full{i}"), false))
        .collect();
    let cold: Vec<Export> = texts
        .iter()
        .enumerate()
        .map(|(i, t)| read(t, &format!("two-cold{i}"), true))
        .collect();
    let mut locals: Vec<Local<'_>> = cold.iter().map(|e| Local::new(&e.store)).collect();
    let theorems = |e: &Export| -> Vec<(slean_term::NameId, ExprId)> {
        e.decls
            .iter()
            .filter_map(|d| match d {
                ExportDecl::Constant(ConstantInfo::Thm(t)) => Some((t.cval.name, t.value)),
                _ => None,
            })
            .collect()
    };
    let (ta, tb) = (theorems(&full[0]), theorems(&full[1]));
    let (ca, cb) = (theorems(&cold[0]), theorems(&cold[1]));
    for i in (0..THEOREMS).step_by(97) {
        for (which, (c, f)) in [(&ca, &ta), (&cb, &tb)].into_iter().enumerate() {
            let e = cold[which]
                .cold
                .as_ref()
                .expect("values left out")
                .decode_value(c[i].0, &mut locals[which], 1 + which as u64)
                .expect("decoded");
            let (mut a, mut b) = (String::new(), String::new());
            shape(&locals[which], e, &mut a);
            shape(&full[which].store, f[i].1, &mut b);
            assert_eq!(a, b, "theorem {i} of export {which}");
        }
    }
}
