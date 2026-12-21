//! Unsafe and partial constants on the evaluation-based checker (spec 014 FR15): it checks them in
//! Lean's safety modes (an unsafe declaration may use unsafe constants, a partial one partial
//! ones, a safe one neither), an unsafe or partial definition with itself and its block visible
//! while its value is checked (`add_mutual`).

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};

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

/// The kernel's verdict on the export of `BASE` and `decls`: `None` accepted, else the
/// rejection's message.
fn verdict(decls: &[String]) -> Option<String> {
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
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
    let opts = CheckOptions {
        threads: 1,
        ..CheckOptions::default()
    };
    match check_export_nbe(&ex.store, &ex.decls, &opts).result {
        Ok(()) => None,
        Err(e) => {
            assert_eq!(e.error.failure(), Failure::Reject, "{e}");
            Some(e.error.msg().to_string())
        }
    }
}

/// spec 014 FR15: an unsafe definition may use an unsafe constant and itself, a safe one may
/// not use it; a partial definition may call itself, a safe one may not use it; an unsafe mutual
/// block's members see each other while their values are checked, and members of no common
/// block do not (positive control).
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
        let got = verdict(decls);
        match want {
            None => assert!(got.is_none(), "{decls:?}: {got:?}"),
            Some(m) => {
                let got = got.as_deref().unwrap_or("accepted");
                assert!(got.contains(m), "{decls:?}: {got}");
            }
        }
    }
}
