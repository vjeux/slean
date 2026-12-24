//! The store keeps loose bound variable ranges up to 65,534 and saturates beyond, so a
//! declaration with a term nested under 65,535 binders or more is declined: its closedness
//! cannot be read off its nodes (spec 014 FR6).

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, Failure};

/// `axiom deep : ∀ (x₀ … xₙ₋₁ : Prop), x₀`: a closed type whose innermost term is the
/// variable `n - 1` binders up.
fn export(n: u32) -> String {
    let mut s = String::from("{\"meta\":{}}\n");
    s.push_str("{\"ie\":0,\"sort\":0}\n");
    s.push_str("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
    s.push_str("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"deep\"}}\n");
    s.push_str(&format!("{{\"bvar\":{},\"ie\":1}}\n", n - 1));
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

/// spec 014 FR6: a valid declaration nested under 65,536 binders is declined (a limit of the
/// store, not a verdict); the same declaration under 1,000 binders is accepted.
#[test]
fn a_declaration_nested_under_65536_binders_is_declined() {
    for threads in [1, 4] {
        let err = check(&export(65_536), threads).expect_err("a decline");
        assert_eq!(err.error.failure(), Failure::Decline, "{err}");
        check(&export(1_000), threads).expect("the shallower declaration is accepted");
    }
}
