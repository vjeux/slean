//! Literals stand for the built-in `Nat` and `String`, and the quotient package's names are its
//! own (spec 014 FR20).
//!
//! The exports are adversarial tests of gruszka (github.com/jasisz/gruszka, `tests/adv`, commit
//! 5f61b5dc, MIT OR Apache-2.0), lean4export's format:
//! - `bad_issue5_*`: a `Nat` or `String` that is not the built-in inductive type (a proposition
//!   `False`, safe or unsafe; missing; a `Nat` whose `Nat.succ` is a definition), and a theorem
//!   of `False` (or an unsafe use) proved by a literal;
//! - `bad_m24s_quot_*`: a name of the quotient package declared as something else (an axiom
//!   `Quot`, `Quot.mk`, `Quot.lift` or `Quot.ind`; a definition `Quot`), the last using the
//!   quotient rule on its own `Quot` to prove `0 = 1`;
//! - `good_issue5_nat_literals`: literals of the built-in `Nat`, accepted.

use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckError, CheckOptions};
use std::sync::mpsc;
use std::time::Duration;

macro_rules! export {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!("data/gruszka/", $name, ".ndjson")),
        )
    };
}

const BAD: &[(&str, &str)] = &[
    export!("bad_issue5_nat_missing"),
    export!("bad_issue5_nat_safe_def"),
    export!("bad_issue5_nat_succ_not_ctor"),
    export!("bad_issue5_string_missing"),
    export!("bad_issue5_string_safe_def"),
    export!("bad_issue5_unsafe_nat"),
    export!("bad_issue5_unsafe_nat_explicit"),
    export!("bad_issue5_unsafe_string"),
    export!("bad_m24s_quot_axiom_ctor"),
    export!("bad_m24s_quot_axiom_ind"),
    export!("bad_m24s_quot_axiom_lift"),
    export!("bad_m24s_quot_axiom_type"),
    export!("bad_m24s_quot_def_type_kind"),
    export!("bad_m24s_quot_def_zero_eq_one"),
];

const GOOD: &[(&str, &str)] = &[export!("good_issue5_nat_literals")];

/// The kernel's verdict.
fn verdict(text: &'static str) -> Result<(), CheckError> {
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
            let opts = CheckOptions {
                threads: 2,
                ..CheckOptions::default()
            };
            tx.send(check_export_nbe(&ex.store, &ex.decls, &opts).result)
                .ok();
        })
        .expect("spawn");
    rx.recv_timeout(Duration::from_secs(60))
        .expect("the check terminates")
}

/// spec 014 FR20: a literal of a `Nat` or `String` that is not the built-in, and a name of the
/// quotient package declared as anything but its quotient constant, are rejected: no theorem of `False` or `0 = 1` gets through.
#[test]
fn literals_and_quotients_need_the_built_ins() {
    for &(name, text) in BAD {
        let r = verdict(text);
        assert!(r.is_err(), "{name} is accepted");
    }
}

/// spec 014 FR20: literals of the built-in `Nat` are accepted.
#[test]
fn literals_of_the_built_ins_are_accepted() {
    for &(name, text) in GOOD {
        let r = verdict(text);
        assert!(r.is_ok(), "{name}: {r:?}");
    }
}

/// spec 014 FR20: the built-ins' shapes look through annotations. Lean's `Nat.add` and its kin
/// take `@& Nat` arguments, `mdata` in the types its environment holds (the export reader
/// strips it); reading them as not built-in left `lean`'s fast kernel unfolding `Nat.ble` and
/// `Nat.land` on literals, and rejecting `_sparseCasesOn` and omega's proofs (main 5c3c37975).
#[test]
fn built_in_operations_may_carry_annotations() {
    use slean_kernel::builtins::{Builtins, nat_ops};
    use slean_kernel::names::Names;
    use slean_term::decl::{
        ConstantInfo, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal,
    };
    use slean_term::decl::{DefinitionSafety, ReducibilityHints};
    use slean_term::{BinderInfo, ExprId, LevelId, LevelsId, Local, NameId, Store, TermsMut};
    use std::collections::HashMap;

    let frozen = Store::new().freeze();
    let mut l = Local::new(&frozen);
    let n = Names::new(&mut l);
    let cv = |name: NameId, ty: ExprId| ConstantVal {
        name,
        level_params: Vec::new(),
        ty,
    };
    let nat = l.mk_const(n.nat, LevelsId::EMPTY);
    let one = l.mk_succ(LevelId::ZERO);
    let ty = l.mk_sort(one);
    let x = l.mk_name_from_dotted("x");
    let borrowed = l.intern_mdata(Default::default());
    let at_nat = l.mk_mdata(borrowed, nat);
    let nat_to_nat = l.mk_pi(x, nat, nat, BinderInfo::Default);
    // `@& Nat → @& Nat → Nat`
    let inner = l.mk_pi(x, at_nat, nat, BinderInfo::Default);
    let op_ty = l.mk_pi(x, at_nat, inner, BinderInfo::Default);
    let mut env: HashMap<NameId, ConstantInfo> = HashMap::new();
    env.insert(
        n.nat,
        ConstantInfo::Induct(InductiveVal {
            cval: cv(n.nat, ty),
            num_params: 0,
            num_indices: 0,
            all: vec![n.nat],
            ctors: vec![n.nat_zero, n.nat_succ],
            num_nested: 0,
            is_rec: true,
            is_unsafe: false,
            is_reflexive: false,
        }),
    );
    for (c, cidx, t, fields) in [(n.nat_zero, 0, nat, 0), (n.nat_succ, 1, nat_to_nat, 1)] {
        env.insert(
            c,
            ConstantInfo::Ctor(ConstructorVal {
                cval: cv(c, t),
                induct: n.nat,
                cidx,
                num_params: 0,
                num_fields: fields,
                is_unsafe: false,
            }),
        );
    }
    env.insert(
        n.nat_add,
        ConstantInfo::Defn(DefinitionVal {
            cval: cv(n.nat_add, op_ty),
            value: ExprId::NONE,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![n.nat_add],
        }),
    );
    let b = Builtins::of(&l, &n, &|c| env.get(&c).cloned());
    assert!(b.nat);
    let add = nat_ops(&n)
        .iter()
        .position(|&c| c == n.nat_add)
        .expect("Nat.add");
    assert!(b.nat_op(add), "{b:?}");
}

/// spec 014 FR20: the quotient package's records may come in a references-first order:
/// `Quot.lift`'s type names `Quot` but not `Quot.mk`, so it may come before `Quot.mk` (as
/// slean-olean orders a module's records for leanchecker); `Quot.ind`, whose type names
/// `Quot.mk`, may not come before it. (`data/quot-package.ndjson`: lean4export of a `prelude` file
/// with `Eq` and `init_quot`, Lean v4.36.0.)
#[test]
fn the_quotient_package_may_come_references_first() {
    use slean_term::Terms;
    let text = include_str!("data/quot-package.ndjson");
    let check = |order: &[&str]| {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
        let name = |d: &slean_term::decl::ExportDecl| match d {
            slean_term::decl::ExportDecl::Constant(c) => ex.store.name_to_string(c.name()),
            _ => String::new(),
        };
        let (mut quots, mut decls): (Vec<_>, Vec<_>) = ex
            .decls
            .iter()
            .cloned()
            .partition(|d| name(d).starts_with("Quot"));
        for n in order {
            let i = quots
                .iter()
                .position(|d| name(d) == *n)
                .expect("a quot record");
            decls.push(quots.remove(i));
        }
        let opts = CheckOptions {
            threads: 1,
            ..CheckOptions::default()
        };
        check_export_nbe(&ex.store, &decls, &opts).result.is_ok()
    };
    assert!(check(&["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]));
    assert!(check(&["Quot", "Quot.lift", "Quot.mk", "Quot.ind"]));
    assert!(!check(&["Quot", "Quot.lift", "Quot.ind", "Quot.mk"]));
}

/// spec 014 FR22: Lean's kernel refuses `init_quot` when the file writes `Eq`'s or `Eq.refl`'s
/// type with an `mdata` node (`check_eq_type` compares them structurally), with its messages,
/// though the reader drops the node; an export without one initializes the quotient.
/// (`data/quot-package.ndjson` with an `mdata` record wrapped around `Eq`'s type, id 6, or
/// `Eq.refl`'s, id 12.)
#[test]
fn the_quotient_refuses_an_eq_written_with_annotations() {
    let text = include_str!("data/quot-package.ndjson");
    let refused = |text: &str| {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
        slean_kernel::kcheck::quot_refused_for_mdata(&ex).map(|(_, m)| m)
    };
    assert_eq!(refused(text), None);
    let wrap = |of: u64, field: &str| {
        let mdata = format!(
            "{{\"ie\":200,\"mdata\":{{\"data\":{{\"k\":{{\"bool\":true}}}},\"expr\":{of}}}}}\n"
        );
        let decl = text.find("{\"inductive\"").expect("Eq's block");
        let mut t = format!("{}{mdata}{}", &text[..decl], &text[decl..]);
        let old = format!("{field},\"type\":{of}}}");
        assert!(t.contains(&old), "{old}");
        t = t.replacen(&old, &format!("{field},\"type\":200}}"), 1);
        t
    };
    let eq = wrap(
        6,
        "\"name\":1,\"numIndices\":1,\"numNested\":0,\"numParams\":2",
    );
    assert_eq!(
        refused(&eq).as_deref(),
        Some("failed to initialize quot module, 'Eq' has an expected type")
    );
    let refl = wrap(12, "\"name\":9,\"numFields\":0,\"numParams\":2");
    assert_eq!(
        refused(&refl).as_deref(),
        Some("failed to initialize quot module, unexpected type for 'Eq' type constructor")
    );
}

/// spec 014 FR82: a quotient constant declared without the universe parameter its type needs
/// (`Quot` with none, `Quot.lift` with one) is refused, never read past
/// (`data/quot-package.ndjson` with the records' level parameters cut).
#[test]
fn a_quotient_constant_without_its_universe_parameters_is_refused() {
    let text = include_str!("data/quot-package.ndjson");
    let check = |text: &str| {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
        let opts = CheckOptions {
            threads: 1,
            ..CheckOptions::default()
        };
        check_export_nbe(&ex.store, &ex.decls, &opts).result
    };
    assert!(check(text).is_ok());
    for (old, new) in [
        (
            "{\"quot\":{\"kind\":\"type\",\"levelParams\":[2],",
            "{\"quot\":{\"kind\":\"type\",\"levelParams\":[],",
        ),
        (
            "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[2,20],",
            "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[2],",
        ),
    ] {
        assert!(text.contains(old), "{old}");
        let r = check(&text.replacen(old, new, 1));
        assert!(
            r.as_ref()
                .is_err_and(|e| e.error.failure == slean_kernel::Failure::Reject),
            "{new}: {r:?}"
        );
    }
}
