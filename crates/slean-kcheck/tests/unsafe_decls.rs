//! Unsafe and partial constants on the evaluation-based checker (spec 014 FR15): it checks them as
//! the reference port does, in Lean's safety modes (an unsafe declaration may use unsafe
//! constants, a partial one partial ones, a safe one neither), an unsafe or partial definition with
//! itself and its block visible while its value is checked (`add_mutual`).

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure, check_export_with};

const META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"x","version":"4.36.0"}}}"#;

/// `Type`, an unsafe axiom `T : Type`, and the names and constants `a`, `b` the cases use.
const BASE: &[&str] = &[
    r#"{"il": 1, "succ": 0}"#,
    r#"{"sort": 1, "ie": 0}"#,
    r#"{"in": 1, "str": {"pre": 0, "str": "T"}}"#,
    r#"{"axiom": {"name": 1, "type": 0, "levelParams": [], "isUnsafe": true}}"#,
    r#"{"const": {"name": 1, "us": []}, "ie": 1}"#,
    r#"{"in": 2, "str": {"pre": 0, "str": "a"}}"#,
    r#"{"in": 3, "str": {"pre": 0, "str": "b"}}"#,
    r#"{"const": {"name": 2, "us": []}, "ie": 2}"#,
    r#"{"const": {"name": 3, "us": []}, "ie": 3}"#,
];

/// A definition record: `name : type := value`, of this safety and block (`all`).
fn def(name: u32, ty: u32, value: u32, all: &[u32], safety: &str) -> String {
    let all: Vec<String> = all.iter().map(u32::to_string).collect();
    format!(
        r#"{{"def": {{"name": {name}, "type": {ty}, "value": {value}, "levelParams": [], "all": [{}], "hints": "opaque", "safety": "{safety}"}}}}"#,
        all.join(", ")
    )
}

/// Both kernels' verdicts on the export of `BASE` and `decls`: `None` accepted, else the
/// rejection's message.
fn verdicts(decls: &[String]) -> [Option<String>; 2] {
    let mut text = String::from(META);
    for l in BASE
        .iter()
        .map(|s| s.to_string())
        .chain(decls.iter().cloned())
    {
        text.push('\n');
        text.push_str(&l);
    }
    text.push('\n');
    let ex = slean_ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
    let opts = CheckOptions {
        threads: 1,
        ..CheckOptions::default()
    };
    let verdict = |r: Result<(), slean_kernel::CheckError>| match r {
        Ok(()) => None,
        Err(e) => {
            assert_eq!(e.error.failure, Failure::Reject, "{e}");
            Some(e.error.msg)
        }
    };
    [
        verdict(check_export_nbe(&ex.store, &ex.decls, &opts).result),
        verdict(check_export_with(&ex.store, &ex.decls, &opts).result),
    ]
}

/// spec 014 FR15: an unsafe definition may use an unsafe constant and itself, a safe one may
/// not use it; a partial definition may call itself, a safe one may not use it; an unsafe mutual
/// block's members see each other while their values are checked, and members of no common
/// block do not (positive control): the same verdicts from both kernels.
#[test]
fn unsafe_and_partial_constants_are_checked_in_lean_s_safety_modes() {
    let cases: Vec<(Vec<String>, Option<&str>)> = vec![
        // `unsafe def a : T := a`
        (vec![def(2, 1, 2, &[2], "unsafe")], None),
        // `def b : T := a` after it: a safe declaration that uses unsafe ones.
        (
            vec![def(2, 1, 2, &[2], "unsafe"), def(3, 1, 2, &[3], "safe")],
            Some("it uses unsafe declaration 'T'"),
        ),
        // `partial def a : Type := a`, then `def b : Type := a`.
        (vec![def(2, 0, 2, &[2], "partial")], None),
        (
            vec![def(2, 0, 2, &[2], "partial"), def(3, 0, 2, &[3], "safe")],
            Some("safe declaration must not contain partial declaration 'a'"),
        ),
        // A partial definition may not use an unsafe constant: `partial def a : T := a`.
        (
            vec![def(2, 1, 2, &[2], "partial")],
            Some("it uses unsafe declaration 'T'"),
        ),
        // `unsafe def a : T := b` and `unsafe def b : T := a`, one block, then two blocks.
        (
            vec![
                def(2, 1, 3, &[2, 3], "unsafe"),
                def(3, 1, 2, &[2, 3], "unsafe"),
            ],
            None,
        ),
        (
            vec![def(2, 1, 3, &[2], "unsafe"), def(3, 1, 2, &[3], "unsafe")],
            Some("unknown constant 'b'"),
        ),
    ];
    for (decls, want) in &cases {
        let [nbe, reference] = verdicts(decls);
        assert_eq!(
            nbe.is_some(),
            reference.is_some(),
            "{decls:?}: {nbe:?} {reference:?}"
        );
        match want {
            None => assert!(nbe.is_none(), "{decls:?}: {nbe:?}"),
            Some(m) => {
                for (kernel, got) in [("nbe", &nbe), ("reference", &reference)] {
                    let got = got.as_deref().unwrap_or("accepted");
                    assert!(got.contains(m), "{kernel}, {decls:?}: {got}");
                }
            }
        }
    }
}
