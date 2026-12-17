//! Theorem values kept outside the store (spec 014 FR12): a theorem whose value is
//! `ExprId::NONE` is checked with the value its `TheoremValues` source decodes into the
//! checker's overlay, and a slean-db database's declarations are checked that way.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure, TheoremSource, TheoremValues};
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, Local, NameId, TermsMut};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Axioms `T : Prop` and `t : T`, a theorem `th : T := t`, and a theorem `uses : T := th`
/// (unfolding nothing, but naming the first theorem).
const EXPORT: &str = r#"{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":0,"str":"t"}}
{"in":3,"str":{"pre":0,"str":"th"}}
{"in":4,"str":{"pre":0,"str":"uses"}}
{"in":5,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"const":{"name":1,"us":[]},"ie":1}
{"const":{"name":2,"us":[]},"ie":2}
{"const":{"name":3,"us":[]},"ie":3}
{"bvar":0,"ie":4}
{"ie":5,"lam":{"binderInfo":"default","body":4,"name":5,"type":1}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":1,"value":2}}
{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":3}}
"#;

/// Gives each theorem the value it was read with, or `fun x : T => x` (of type `T → T`) for
/// the theorem named `wrong`; counts the values it gives.
struct Values {
    right: Vec<(NameId, ExprId)>,
    wrong: Option<NameId>,
    lam: ExprId,
    given: AtomicUsize,
}

impl TheoremValues for Values {
    fn value(&self, name: NameId, _local: &mut Local<'_>) -> Result<ExprId, String> {
        self.given.fetch_add(1, Ordering::Relaxed);
        if Some(name) == self.wrong {
            return Ok(self.lam);
        }
        self.right
            .iter()
            .find(|p| p.0 == name)
            .map(|p| p.1)
            .ok_or_else(|| "no such theorem".into())
    }
}

/// The export's declarations with every theorem value left out, checked with `wrong`'s value
/// replaced as above.
fn check(wrong: Option<&str>, source: bool) -> (slean_kernel::CheckReport, usize) {
    let ex = slean_olean::ndjson::read_bytes(EXPORT.as_bytes(), 1).expect("read the export");
    let mut decls = ex.decls.clone();
    let mut right = Vec::new();
    for d in &mut decls {
        if let ExportDecl::Constant(ConstantInfo::Thm(t)) = d {
            right.push((t.cval.name, t.value));
            t.value = ExprId::NONE;
        }
    }
    let wrong = wrong.map(|w| ex.store.local().mk_name_from_dotted(w));
    let values = Arc::new(Values {
        right,
        wrong,
        lam: ExprId(5),
        given: AtomicUsize::new(0),
    });
    let opts = CheckOptions {
        threads: 2,
        theorem_values: source.then(|| TheoremSource(values.clone())),
        renovation: None,
        ..CheckOptions::default()
    };
    let report = check_export_nbe(&ex.store, &decls, &opts);
    (report, values.given.load(Ordering::Relaxed))
}

/// spec 014 FR12: theorems whose values are left out are checked with the values their
/// source gives: accepted with the right ones (each loaded), rejected with a wrong one.
#[test]
fn theorem_values_come_from_their_source() {
    let (r, given) = check(None, true);
    assert!(r.result.is_ok(), "{:?}", r.result);
    assert!(given >= 2, "both theorem values were loaded ({given})");
    let (r, _) = check(Some("th"), true);
    let e = r
        .result
        .expect_err("a theorem with a wrong value is rejected");
    assert_eq!(e.error.failure, Failure::Reject, "{e:?}");
}

/// spec 014 FR12: without a source, a theorem whose value is left out is declined, not
/// accepted.
#[test]
fn a_theorem_value_without_a_source_is_declined() {
    let (r, given) = check(None, false);
    let e = r.result.expect_err("nothing to check the theorem with");
    assert_eq!(e.error.failure, Failure::Decline, "{e:?}");
    assert_eq!(given, 0);
}

/// spec 014 FR12: `slean check --olean --db=PATH` accepts a database built from the
/// toolchain's `Init.Prelude` closure, loading its proofs from the database.
#[test]
fn a_database_is_checked_with_its_proofs() {
    let Some(lib) = std::env::var_os("LEAN_SYSROOT")
        .map(|p| std::path::PathBuf::from(p).join("lib").join("lean"))
    else {
        eprintln!("LEAN_SYSROOT unset: skipped");
        return;
    };
    let (bytes, _) = slean_db::build(
        &slean_olean::closure::SearchPath::new(vec![lib]),
        &[slean_olean::closure::mod_name("Init.Prelude")],
    )
    .expect("build the database");
    let dir = std::env::temp_dir().join(format!("slean-kcheck-db-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("prelude.sleandb");
    std::fs::write(&path, bytes).expect("write the database");
    let code = slean_kernel::kcheck::olean_check::main(&[
        "--olean".into(),
        format!("--db={}", path.display()),
        "-j".into(),
        "2".into(),
    ]);
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(code, 0, "every declaration accepted");
}

/// spec 014 FR26: `slean check --olean --cold-proofs` accepts the toolchain's `Init.Core`
/// closure with its theorems' proofs left out of the store, each decoded from its module's
/// `.olean` file when its check needs it.
#[test]
fn an_olean_closure_is_checked_with_its_proofs_left_out() {
    let Some(lib) = std::env::var_os("LEAN_SYSROOT")
        .map(|p| std::path::PathBuf::from(p).join("lib").join("lean"))
    else {
        eprintln!("LEAN_SYSROOT unset: skipped");
        return;
    };
    let code = slean_kernel::kcheck::olean_check::main(&[
        "--olean".into(),
        "--cold-proofs".into(),
        "--roots=Init.Core".into(),
        "-j".into(),
        "4".into(),
        lib.display().to_string(),
    ]);
    assert_eq!(code, 0, "every declaration accepted");
}
