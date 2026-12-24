//! A declaration whose terms are nested under more binders than 16 bits count, or have a variable of any number, is
//! judged as any other (spec 014 FR6).

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};

/// `axiom deep : ∀ (x₀ … xₙ₋₁ : Prop), #var`: for the variable `n - 1`, a closed type whose innermost
/// term is the outermost binder's.
fn export(n: u32, var: u32) -> String {
    let mut s = String::from("{\"meta\":{}}\n");
    s.push_str("{\"ie\":0,\"sort\":0}\n");
    s.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    s.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"deep\"}}\n");
    s.push_str(&format!("{{\"bvar\":{var},\"ie\":1}}\n"));
    for k in 0..n {
        s.push_str(&format!(
            "{{\"forallE\":{{\"binderInfo\":\"default\",\"body\":{},\"name\":1,\"type\":0}},\"ie\":{}}}\n",
            k + 1,
            k + 2
        ));
    }
    s.push_str(&format!(
        "{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":{}}}}}\n",
        n + 1
    ));
    s
}

fn check(text: &str, threads: usize) -> Result<(), slean_kernel::CheckError> {
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), threads).expect("read the export");
    let opts = CheckOptions {
        threads,
        ..CheckOptions::default()
    };
    check_export_nbe(&ex.store, &ex.decls, &opts).result
}

/// spec 014 FR6: a valid declaration is accepted under any number of binders, and refused with a
/// variable that none of them binds.
#[test]
fn a_declaration_nested_under_65536_binders_is_judged() {
    for threads in [1, 4] {
        for n in [1_000, 65_534, 65_535, 65_536, 200_000] {
            check(&export(n, n - 1), threads).unwrap_or_else(|e| panic!("{n} binders: {e}"));
            let err = check(&export(n, n), threads).expect_err("a loose variable");
            assert_eq!(err.error.failure(), Failure::Reject, "{n} binders: {err}");
        }
    }
}

/// spec 014 FR6: a variable is loose whatever its number, past the ranges that a node keeps too.
#[test]
fn a_variable_of_any_number_is_loose() {
    let last = (1 << 31) - 1;
    for var in [
        last - 2,
        last - 1,
        last,
        last + 1,
        last + 9,
        last + 10,
        u32::MAX,
    ] {
        let err = check(&export(10, var), 1).expect_err("a loose variable");
        assert_eq!(err.error.failure(), Failure::Reject, "{var}: {err}");
    }
}
