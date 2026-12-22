//! The kernel soundness audit of Dec 14, 2026 (spec 014 FR20): exports that proved `False` in
//! slean's kernels, each rejected now by the kernel,
//! with one worker and with several (whose schedules jump back across declarations).
//!
//! The exports (tests/data/audit) are the audit's reproducers, lean4export's format (Lean
//! v4.36.0; `exploit1` and `exploit3` emitted by its generators through lean4export's
//! `dumpEnv`):
//! - `exploit1_bool_true_false` (C1): an inductive `Bool.true.{u}` with a universe parameter;
//!   the definitional-equality shortcut for `Bool.true` read the name only, which cast between
//!   universes: Russell's paradox, `False` without axioms (stock Lean v4.36.0 accepts it too);
//! - `exploit2_nbe_ind_ind_cache` (C2a): an inductive-inductive block (a type's type names
//!   another type of the block), accepted from what a worker learnt at a later declaration;
//! - `exploit3_nbe_dontcare_hijack` (C3): a definition named `dontcare`, the name of the
//!   evaluation-based kernel's placeholder, which typed its explorations' locals;
//! - `exploit4b_mutual_all_hijack` (H1): an unsafe definition whose `all` names a later safe
//!   definition with other universe parameters;
//! - `exploit4c_overlay_cache_leak` (H1): a later definition unfolded through an unsafe
//!   definition's block, its facts kept after the block was cleared.

use slean_kernel::nbe::{Buffers, ConstOrders, Worker, check_export_nbe};
use slean_kernel::{CheckError, CheckOptions, Env, EnvLoader, Loading};
use slean_term::decl::{AxiomVal, ConstantInfo, ConstantVal, ExportDecl};
use slean_term::{ExprView, Local, NameId, Store, Terms, TermsMut};
use std::sync::mpsc;
use std::time::Duration;

macro_rules! export {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!("data/audit/", $name, ".ndjson")),
        )
    };
}

const EXPLOITS: &[(&str, &str)] = &[
    export!("exploit1_bool_true_false"),
    export!("exploit2_nbe_ind_ind_cache"),
    export!("exploit3_nbe_dontcare_hijack"),
    export!("exploit4b_mutual_all_hijack"),
    export!("exploit4c_overlay_cache_leak"),
];

/// The kernel's verdict on `text`, with `threads` workers.
fn verdict(text: &'static str, threads: usize) -> Result<(), CheckError> {
    let (tx, rx) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
            let opts = CheckOptions {
                threads,
                ..CheckOptions::default()
            };
            tx.send(check_export_nbe(&ex.store, &ex.decls, &opts).result)
                .ok();
        })
        .expect("spawn");
    rx.recv_timeout(Duration::from_secs(60))
        .expect("the check terminates")
}

/// spec 014 FR20: every reproducer of the audit is rejected, with one worker and with four.
#[test]
fn the_audits_proofs_of_false_are_rejected() {
    for &(name, text) in EXPLOITS {
        for threads in [1, 4] {
            let r = verdict(text, threads);
            assert!(r.is_err(), "{name} (-j {threads}) is accepted");
        }
    }
}

/// spec 014 FR82: the counts of a recursor's record are not summed in 32 bits. In 32 bits these put
/// the major premise at 4, its true position, and more arguments before the indices than there are:
/// the theorem that computes with the recursor read past its arguments, and the check ended in a
/// panic. The export is rejected for its recursor, which is not the one Lean generates.
#[test]
fn a_recursor_s_counts_are_not_summed_in_32_bits() {
    let text = include_str!("data/eta-struct-major-and.ndjson");
    let counts = r#""numIndices":0,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":4,"#;
    let past =
        r#""numIndices":5,"numMinors":1,"numMotives":1,"numParams":4294967293,"rules":[{"ctor":4,"#;
    assert_eq!(text.matches(counts).count(), 1);
    let text = text.replace(counts, past);
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
    let opts = CheckOptions {
        threads: 1,
        keep_going: true,
        ..CheckOptions::default()
    };
    let report = check_export_nbe(&ex.store, &ex.decls, &opts);
    let failed: Vec<usize> = report.errors.iter().map(|e| e.decl).collect();
    assert_eq!(failed, [0], "{:?}", report.errors);
}

/// A partial definition whose `all` names an axiom: `all` is not the kernel's (Lean's replay
/// adds each definition alone), so its other names are not of the definition's block.
/// Mathlib's `compile_inductive` gives its partial definitions their inductive types' `all`
/// (`PSum.rec._@.Mathlib.Util.CompileInductive…`), which made `leanchecker` replay all of
/// a Mathlib closure on the reference.
const ALL_NAMES_AN_AXIOM: &str = concat!(
    "{\"meta\":{}}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"f\"}}\n",
    "{\"ie\":0,\"sort\":0}\n",
    "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
    "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n",
    "{\"def\":{\"all\":[1],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":2,\"safety\":\"partial\",\"type\":0,\"value\":1}}\n",
);

/// spec 014 FR20: an unsafe or partial definition's block is the definitions of its `all` of
/// its safety, universe parameters and `all`; a name of `all` that is not one is no member,
/// and the definition is checked alone, as Lean's replay checks it.
#[test]
fn a_name_of_all_that_is_no_definition_is_not_of_the_block() {
    for threads in [1, 4] {
        let r = verdict(ALL_NAMES_AN_AXIOM, threads);
        assert!(r.is_ok(), "-j {threads}: {r:?}");
    }
}

/// spec 014 FR20 (C2b): a literal names its type for a worker that jumps back across
/// declarations: a term holding a `Nat` literal names `Nat` (one past its order), so a
/// declaration before `Nat` does not reuse what was learnt about it after.
#[test]
fn a_literal_names_its_type_for_backward_jumps() {
    let text = include_str!("data/gruszka/good_issue5_nat_literals.ndjson");
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
    let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
    let orders = ConstOrders::new(&ex.store);
    let mut l = Local::new(&ex.store);
    let nat = l.mk_name_from_dotted("Nat");
    let nat_order = env.get(nat).expect("Nat").order;
    // A literal of the export's theorems.
    let mut lit = None;
    for d in &ex.decls {
        if let ExportDecl::Constant(c) = d
            && let Some(v) = c.value()
        {
            let mut stack = vec![v];
            while let Some(e) = stack.pop() {
                match ex.store.expr_view(e) {
                    ExprView::NatSmall(_) | ExprView::NatBig(_) => lit = Some(e),
                    ExprView::App(f, a) => stack.extend([f, a]),
                    ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([t, b]),
                    _ => {}
                }
            }
        }
    }
    let lit = lit.expect("a literal");
    assert_eq!(orders.of(&ex.store, &env, lit), nat_order + 1);
    orders.fill(&ex.store, &env);
    assert_eq!(orders.of(&ex.store, &env, lit), nat_order + 1);
}

/// spec 014 FR57: an export whose declarations name only constants declared before them is
/// found so in one pass (and its check keeps what a worker learnt across backward jumps), by the
/// reader as it reads too (`Export::names_only_earlier`), and the
/// same export with its first inductive block's line moved last, whose declarations then name
/// the block's type before it, is not: a worker jumping back to one of them drops what it
/// learnt, and the check rejects it, at one thread and at four.
#[test]
fn an_export_naming_only_earlier_constants_is_found_so() {
    let good = include_str!("data/closed-values.ndjson");
    let mut lines: Vec<&str> = good.lines().collect();
    let first_block = lines
        .iter()
        .position(|l| l.starts_with("{\"inductive\""))
        .expect("an inductive block");
    let block = lines.remove(first_block);
    lines.push(block);
    let bad = lines.join("\n") + "\n";
    let bad: &'static str = Box::leak(bad.into_boxed_str());
    for (i, (text, early)) in [(good, true), (bad, false)].into_iter().enumerate() {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
        let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
        let orders = ConstOrders::new(&ex.store);
        assert_eq!(
            orders.names_only_earlier(&ex.store, &env, &ex.decls),
            early,
            "names only earlier constants: {early}"
        );
        // The reader finds the same as it reads, also when the proofs' ids come after every
        // held one (`cold_proofs`, spec 014 FR26), where the pass over the store cannot.
        assert_eq!(ex.names_only_earlier, early, "the reader's answer");
        let dir = std::env::temp_dir().join(format!("slean-fr57-{}-{i}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        let path = dir.join("export.ndjson");
        std::fs::write(&path, text).expect("write the export");
        let opts = slean_olean::ndjson::ReadOptions {
            cold_proofs: true,
            ..Default::default()
        };
        let cold = slean_olean::ndjson::read_file_with(&path, 1, opts).expect("read the export");
        let _ = std::fs::remove_dir_all(&dir);
        assert!(cold.slab.is_some(), "proofs in a file");
        assert_eq!(
            cold.names_only_earlier, early,
            "the reader's answer, proofs in a file"
        );
        for threads in [1, 4] {
            let r = verdict(text, threads);
            assert_eq!(r.is_ok(), early, "-j {threads}: {r:?}");
        }
    }
}

/// spec 014 FR57: a check its export's reader told that the declarations name only earlier
/// constants (`CheckOptions::names_only_earlier`) keeps no table of every expression's
/// constants: the orders it walks term by term are the table's, and it accepts the export at one
/// thread and at four.
#[test]
fn a_check_told_its_declarations_name_only_earlier_constants_keeps_no_table() {
    let text = include_str!("data/closed-values.ndjson");
    let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
    let env = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
    let (table, walked) = (ConstOrders::new(&ex.store), ConstOrders::sparse(&ex.store));
    table.fill(&ex.store, &env);
    for i in 0..ex.store.expr_capacity() {
        let e = slean_term::ExprId(i);
        if ex.store.expr_table().get(e).is_hole() {
            continue;
        }
        assert_eq!(
            walked.of(&ex.store, &env, e),
            table.of(&ex.store, &env, e),
            "expression {i}"
        );
    }
    for threads in [1, 4] {
        let (tx, rx) = mpsc::channel();
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let ex =
                    slean_olean::ndjson::read_bytes(text.as_bytes(), 2).expect("read the export");
                let opts = CheckOptions {
                    threads,
                    names_only_earlier: true,
                    ..CheckOptions::default()
                };
                tx.send(check_export_nbe(&ex.store, &ex.decls, &opts).result)
                    .ok();
            })
            .expect("spawn");
        let r = rx
            .recv_timeout(Duration::from_secs(60))
            .expect("the check terminates");
        assert!(r.is_ok(), "-j {threads}: {r:?}");
    }
}

/// spec 014 FR20 (H2): a declaration of a constant its worker's loader holds is a duplicate.
#[test]
fn a_declaration_its_loader_holds_is_declared_already() {
    struct Holding {
        name: NameId,
        c: ConstantInfo,
    }
    impl EnvLoader for Holding {
        fn load(&self, name: NameId, _: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
            Ok((name == self.name).then(|| self.c.clone()))
        }
    }
    let store = Store::new();
    let (name, prop) = {
        let mut b = store.builder();
        let n = b.mk_name_from_dotted("AlreadyThere");
        (n, b.mk_sort(slean_term::LevelId::ZERO))
    };
    let frozen = store.freeze();
    let env = Env::new();
    let c = ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name,
            level_params: Vec::new(),
            ty: prop,
        },
        is_unsafe: false,
    });
    let r = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(s, || {
                let loading = Loading::new(Holding { name, c: c.clone() });
                let mut w = Worker::<true, false, Holding>::with_loader(
                    &frozen,
                    &env,
                    Buffers::small(),
                    &loading,
                );
                w.set_stack_room(64 << 20);
                w.check_decoded(false, |_| {
                    let d = ExportDecl::Constant(c.clone());
                    vec![d.clone(), d]
                })
                .map_err(|e| e.msg)
            })
            .expect("spawn")
            .join()
            .expect("the check thread")
    });
    let e = r.expect_err("a duplicate");
    assert!(e.contains("already been declared"), "{e}");
}

/// spec 014 FR20: a constant may have the anonymous name (Lean's parser recovery makes one, and
/// Lean's kernel accepts it), but the name never resolves: it is the checkers' placeholder for an
/// unused variable, which a declaration must not be able to stand for. So a declaration naming
/// that constant is rejected, and a second constant of the name is refused as Lean refuses it.
#[test]
fn the_anonymous_name_is_declared_but_never_resolves() {
    let anon = "{\"meta\":{}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":0,\"type\":0}}\n";
    let uses = format!(
        "{anon}{{\"const\":{{\"name\":0,\"us\":[]}},\"ie\":1}}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"p\"}}}}\n{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":1}}}}\n"
    );
    let twice = format!(
        "{anon}{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":0,\"type\":0}}}}\n"
    );
    for (text, ok) in [(anon.to_string(), true), (uses, false), (twice, false)] {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read");
        let opts = CheckOptions {
            threads: 1,
            ..CheckOptions::default()
        };
        let r = check_export_nbe(&ex.store, &ex.decls, &opts).result;
        assert_eq!(r.is_ok(), ok, "{text}: {r:?}");
    }
}

/// spec 014 FR20, FR83: every argument of two applications is compared: a later session's constant
/// that takes the overlay `NameId` of an earlier one's does not inherit that one's unread argument and
/// accept `BoxMk 0 = BoxMk 1 := Eq.refl (BoxMk 0)`.
#[test]
fn an_argument_of_a_reused_overlay_name_is_compared() {
    use slean_term::decl::{
        ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal, ReducibilityHints,
        TheoremVal,
    };
    use slean_term::{BinderInfo, ExprId, LOCAL_BIT, LevelId, LevelsId};

    let store = Store::new();
    let mut b = store.builder();
    let n_nat = b.mk_name_str(NameId::ANONYMOUS, "Nat");
    let n_nat_zero = b.mk_name_str(n_nat, "zero");
    let n_nat_succ = b.mk_name_str(n_nat, "succ");
    let n_eq = b.mk_name_str(NameId::ANONYMOUS, "Eq");
    let n_eq_refl = b.mk_name_str(n_eq, "refl");
    let n_box = b.mk_name_str(NameId::ANONYMOUS, "Box");
    let n_u = b.mk_name_str(NameId::ANONYMOUS, "u");
    let n_x = b.mk_name_str(NameId::ANONYMOUS, "x");
    let n_a = b.mk_name_str(NameId::ANONYMOUS, "a");
    let n_b = b.mk_name_str(NameId::ANONYMOUS, "b");
    let n_alpha = b.mk_name_str(NameId::ANONYMOUS, "α");

    let l0 = LevelId::ZERO;
    let l1 = b.mk_succ(l0);
    let lu = b.mk_param(n_u);
    let ls_empty = LevelsId::EMPTY;
    let ls_u = b.intern_levels(&[lu]);
    let ls_1 = b.intern_levels(&[l1]);
    let prop = b.mk_sort(l0);
    let type0 = b.mk_sort(l1);
    let sort_u = b.mk_sort(lu);

    let nat_c = b.mk_const(n_nat, ls_empty);
    let nat_zero_c = b.mk_const(n_nat_zero, ls_empty);
    let eq_c = b.mk_const(n_eq, ls_1);
    let eq_refl_c = b.mk_const(n_eq_refl, ls_1);
    let box_c = b.mk_const(n_box, ls_empty);

    let b0 = b.mk_bvar(0);
    let b1 = b.mk_bvar(1);
    let eq_i1 = b.mk_pi(n_b, b1, prop, BinderInfo::Default);
    let eq_i2 = b.mk_pi(n_a, b0, eq_i1, BinderInfo::Default);
    let eq_ty = b.mk_pi(n_alpha, sort_u, eq_i2, BinderInfo::Implicit);
    let eq_const_u = b.mk_const(n_eq, ls_u);
    let eq_rb = b.mk_apps(eq_const_u, &[b1, b0, b0]);
    let eq_ri = b.mk_pi(n_a, b0, eq_rb, BinderInfo::Default);
    let eq_refl_ty = b.mk_pi(n_alpha, sort_u, eq_ri, BinderInfo::Implicit);
    let nat_succ_ty = b.mk_pi(n_x, nat_c, nat_c, BinderInfo::Default);
    drop(b);

    let frozen = store.freeze();
    let mut env = Env::new();
    for info in [
        ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_nat,
                level_params: vec![],
                ty: type0,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![n_nat],
            ctors: vec![n_nat_zero, n_nat_succ],
            num_nested: 0,
            is_rec: true,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_nat_zero,
                level_params: vec![],
                ty: nat_c,
            },
            induct: n_nat,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_nat_succ,
                level_params: vec![],
                ty: nat_succ_ty,
            },
            induct: n_nat,
            cidx: 1,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        }),
        ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_eq,
                level_params: vec![n_u],
                ty: eq_ty,
            },
            num_params: 2,
            num_indices: 1,
            all: vec![n_eq],
            ctors: vec![n_eq_refl],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_eq_refl,
                level_params: vec![n_u],
                ty: eq_refl_ty,
            },
            induct: n_eq,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            is_unsafe: false,
        }),
        ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: n_box,
                level_params: vec![],
                ty: type0,
            },
            is_unsafe: false,
        }),
    ] {
        env.add(info, 0);
    }

    struct Loader {
        nat_c: ExprId,
        box_c: ExprId,
        nat_zero_c: ExprId,
        n_x: NameId,
    }
    impl EnvLoader for Loader {
        fn load(
            &self,
            name: NameId,
            local: &mut Local<'_>,
        ) -> Result<Option<ConstantInfo>, String> {
            match local.name_to_string(name).as_str() {
                "DropConst" => {
                    let ty = local.mk_pi(self.n_x, self.nat_c, self.nat_c, BinderInfo::Default);
                    let val =
                        local.mk_lam(self.n_x, self.nat_c, self.nat_zero_c, BinderInfo::Default);
                    Ok(Some(ConstantInfo::Defn(DefinitionVal {
                        cval: ConstantVal {
                            name,
                            level_params: vec![],
                            ty,
                        },
                        value: val,
                        hints: ReducibilityHints::Regular(1),
                        safety: DefinitionSafety::Safe,
                        all: vec![name],
                    })))
                }
                "BoxMk" => {
                    let ty = local.mk_pi(self.n_x, self.nat_c, self.box_c, BinderInfo::Default);
                    Ok(Some(ConstantInfo::Axiom(AxiomVal {
                        cval: ConstantVal {
                            name,
                            level_params: vec![],
                            ty,
                        },
                        is_unsafe: false,
                    })))
                }
                _ => Ok(None),
            }
        }
    }

    let loading = Loading::new(Loader {
        nat_c,
        box_c,
        nat_zero_c,
        n_x,
    });
    let mut w: Worker<'_, true, false, Loader> =
        Worker::with_loader(&frozen, &env, Buffers::small(), &loading);

    // Session 1: `DropConst 0 = DropConst 1` caches mask 0 for `DropConst`'s local `NameId`,
    // then forces enough local levels that `reset()` clears the overlay's name table.
    let mut drop_id = NameId::ANONYMOUS;
    let r1 = w.check_decoded(false, |local| {
        let n_drop = local.mk_name_str(NameId::ANONYMOUS, "DropConst");
        drop_id = n_drop;
        let n_t1 = local.mk_name_str(NameId::ANONYMOUS, "t1");
        let drop_c = local.mk_const(n_drop, ls_empty);
        let zero = local.mk_nat_small(0);
        let one = local.mk_nat_small(1);
        let d0 = local.mk_app(drop_c, zero);
        let d1 = local.mk_app(drop_c, one);
        let ty = local.mk_apps(eq_c, &[nat_c, d0, d1]);
        let val = local.mk_apps(eq_refl_c, &[nat_c, d0]);
        let mut lv = l1;
        for _ in 0..70_000 {
            lv = local.mk_succ(lv);
        }
        let _ = lv;
        let thm = ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
            cval: ConstantVal {
                name: n_t1,
                level_params: vec![],
                ty,
            },
            value: val,
            all: vec![n_t1],
        }));
        vec![thm.clone(), thm]
    });
    assert!(r1.is_ok(), "session 1 valid theorem failed: {r1:?}");
    assert_ne!(drop_id.0 & LOCAL_BIT, 0);

    w.reset();

    // Session 2: `BoxMk` reuses the exact same local `NameId`; `BoxMk 0 = BoxMk 1` must reject.
    let mut boxmk_id = NameId::ANONYMOUS;
    let r2 = w.check_decoded(false, |local| {
        let n_boxmk = local.mk_name_str(NameId::ANONYMOUS, "BoxMk");
        boxmk_id = n_boxmk;
        let n_boom = local.mk_name_str(NameId::ANONYMOUS, "boom");
        let boxmk_c = local.mk_const(n_boxmk, ls_empty);
        let zero = local.mk_nat_small(0);
        let one = local.mk_nat_small(1);
        let b0 = local.mk_app(boxmk_c, zero);
        let b1 = local.mk_app(boxmk_c, one);
        let ty = local.mk_apps(eq_c, &[box_c, b0, b1]);
        let val = local.mk_apps(eq_refl_c, &[box_c, b0]);
        let thm = ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
            cval: ConstantVal {
                name: n_boom,
                level_params: vec![],
                ty,
            },
            value: val,
            all: vec![n_boom],
        }));
        vec![thm.clone(), thm]
    });
    assert_eq!(
        drop_id, boxmk_id,
        "local NameId must be reused across st.clear()"
    );
    assert!(
        r2.is_err(),
        "an argument was not compared: accepted `BoxMk 0 = BoxMk 1`"
    );
}

/// spec 014 FR20, FR85: the buffers one worker hands the next (`Worker::into_buffers`) hold nothing
/// by an overlay (`LOCAL_BIT`) id; otherwise a later worker reusing the same overlay `LevelsId` for
/// different universe arguments (e.g. `poly.{1, 3}` reusing `poly.{0, 2}`'s local `LevelsId`)
/// receives `Sort 0 (Prop)` instead of `Sort 1 (Type 0)` and accepts
/// `∀ (P : poly.{1, 3}) (a b : P), Eq.{0} P a b := fun _ a _ => Eq.refl.{0} P a`.
#[test]
fn buffers_hold_nothing_by_an_overlay_level_list() {
    use slean_term::decl::{
        ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal, RecursorRule, RecursorVal,
        ReducibilityHints, TheoremVal,
    };
    use slean_term::{BinderInfo, LOCAL_BIT, LevelId, LevelsId};

    let store = Store::new();
    let mut b = store.builder();

    let n_nat = b.mk_name_str(NameId::ANONYMOUS, "Nat");
    let n_nat_zero = b.mk_name_str(n_nat, "zero");
    let n_nat_succ = b.mk_name_str(n_nat, "succ");
    let n_nat_rec = b.mk_name_str(n_nat, "rec");
    let n_eq = b.mk_name_str(NameId::ANONYMOUS, "Eq");
    let n_eq_refl = b.mk_name_str(n_eq, "refl");
    let n_u = b.mk_name_str(NameId::ANONYMOUS, "u");
    let n_v = b.mk_name_str(NameId::ANONYMOUS, "v");
    let n_x = b.mk_name_str(NameId::ANONYMOUS, "x");
    let n_a = b.mk_name_str(NameId::ANONYMOUS, "a");
    let n_b = b.mk_name_str(NameId::ANONYMOUS, "b");
    let n_p = b.mk_name_str(NameId::ANONYMOUS, "P");
    let n_m = b.mk_name_str(NameId::ANONYMOUS, "motive");
    let n_alpha = b.mk_name_str(NameId::ANONYMOUS, "α");
    let n_poly = b.mk_name_str(NameId::ANONYMOUS, "poly");

    let l0 = LevelId::ZERO;
    let l1 = b.mk_succ(l0);
    let lu = b.mk_param(n_u);
    let lu1 = b.mk_succ(lu);
    let lu2 = b.mk_succ(lu1);
    let ls_empty = LevelsId::EMPTY;
    let ls_u = b.intern_levels(&[lu]);
    let ls_lu2 = b.intern_levels(&[lu2]);

    let prop = b.mk_sort(l0);
    let type0 = b.mk_sort(l1);
    let sort_u = b.mk_sort(lu);
    let type_u = b.mk_sort(lu1);

    let nat_c = b.mk_const(n_nat, ls_empty);
    let nat_zero_c = b.mk_const(n_nat_zero, ls_empty);
    let nat_succ_c = b.mk_const(n_nat_succ, ls_empty);
    let eq_c_u = b.mk_const(n_eq, ls_u);
    let b0 = b.mk_bvar(0);
    let b1 = b.mk_bvar(1);
    let b2 = b.mk_bvar(2);
    let b3 = b.mk_bvar(3);
    let b4 = b.mk_bvar(4);

    let eq_i1 = b.mk_pi(n_b, b1, prop, BinderInfo::Default);
    let eq_i2 = b.mk_pi(n_a, b0, eq_i1, BinderInfo::Default);
    let eq_ty = b.mk_pi(n_alpha, sort_u, eq_i2, BinderInfo::Implicit);
    let eq_rb = b.mk_apps(eq_c_u, &[b1, b0, b0]);
    let eq_ri = b.mk_pi(n_a, b0, eq_rb, BinderInfo::Default);
    let eq_refl_ty = b.mk_pi(n_alpha, sort_u, eq_ri, BinderInfo::Implicit);
    let nat_succ_ty = b.mk_pi(n_x, nat_c, nat_c, BinderInfo::Default);

    let motive_ty = b.mk_pi(n_x, nat_c, sort_u, BinderInfo::Default);
    let m_t = b.mk_app(b3, b0);
    let pi_t = b.mk_pi(n_x, nat_c, m_t, BinderInfo::Default);
    let succ_n = b.mk_app(nat_succ_c, b1);
    let m_succ_n = b.mk_app(b4, succ_n);
    let m_n = b.mk_app(b2, b0);
    let step_inner = b.mk_pi(n_x, m_n, m_succ_n, BinderInfo::Default);
    let step_ty = b.mk_pi(n_x, nat_c, step_inner, BinderInfo::Default);
    let pi_step = b.mk_pi(n_x, step_ty, pi_t, BinderInfo::Default);
    let m_zero = b.mk_app(b0, nat_zero_c);
    let pi_zero = b.mk_pi(n_x, m_zero, pi_step, BinderInfo::Default);
    let nat_rec_ty = b.mk_pi(n_m, motive_ty, pi_zero, BinderInfo::Implicit);

    let r0_s = b.mk_lam(n_x, step_ty, b1, BinderInfo::Default);
    let r0_z = b.mk_lam(n_x, m_zero, r0_s, BinderInfo::Default);
    let r0_rhs = b.mk_lam(n_m, motive_ty, r0_z, BinderInfo::Implicit);

    let rec_self = b.mk_const(n_nat_rec, ls_u);
    let rec_call = b.mk_apps(rec_self, &[b3, b2, b1, b0]);
    let s_n_ih = b.mk_apps(b1, &[b0, rec_call]);
    let r1_n = b.mk_lam(n_x, nat_c, s_n_ih, BinderInfo::Default);
    let r1_s = b.mk_lam(n_x, step_ty, r1_n, BinderInfo::Default);
    let r1_z = b.mk_lam(n_x, m_zero, r1_s, BinderInfo::Default);
    let r1_rhs = b.mk_lam(n_m, motive_ty, r1_z, BinderInfo::Implicit);

    let motive_val = b.mk_lam(n_x, nat_c, type_u, BinderInfo::Default);
    let step_val_inner = b.mk_lam(n_x, type_u, b0, BinderInfo::Default);
    let step_val = b.mk_lam(n_x, nat_c, step_val_inner, BinderInfo::Default);
    let n5000 = b.mk_nat_small(5000);
    let rec_lu2 = b.mk_const(n_nat_rec, ls_lu2);
    let poly_val = b.mk_apps(rec_lu2, &[motive_val, sort_u, step_val, n5000]);
    drop(b);

    let frozen = store.freeze();
    let mut env = Env::new();
    for info in [
        ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_nat,
                level_params: vec![],
                ty: type0,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![n_nat],
            ctors: vec![n_nat_zero, n_nat_succ],
            num_nested: 0,
            is_rec: true,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_nat_zero,
                level_params: vec![],
                ty: nat_c,
            },
            induct: n_nat,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_nat_succ,
                level_params: vec![],
                ty: nat_succ_ty,
            },
            induct: n_nat,
            cidx: 1,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        }),
        ConstantInfo::Rec(RecursorVal {
            cval: ConstantVal {
                name: n_nat_rec,
                level_params: vec![n_u],
                ty: nat_rec_ty,
            },
            all: vec![n_nat],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            rules: vec![
                RecursorRule {
                    ctor: n_nat_zero,
                    nfields: 0,
                    rhs: r0_rhs,
                },
                RecursorRule {
                    ctor: n_nat_succ,
                    nfields: 1,
                    rhs: r1_rhs,
                },
            ],
            k: false,
            is_unsafe: false,
        }),
        ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_eq,
                level_params: vec![n_u],
                ty: eq_ty,
            },
            num_params: 2,
            num_indices: 1,
            all: vec![n_eq],
            ctors: vec![n_eq_refl],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }),
        ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_eq_refl,
                level_params: vec![n_u],
                ty: eq_refl_ty,
            },
            induct: n_eq,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            is_unsafe: false,
        }),
        ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_poly,
                level_params: vec![n_u, n_v],
                ty: type_u,
            },
            value: poly_val,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n_poly],
        }),
    ] {
        env.add(info, 0);
    }

    struct SerialLoader;
    impl EnvLoader for SerialLoader {
        fn load(&self, _: NameId, _: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
            Ok(None)
        }
        fn serial(&self, _: NameId) -> Option<u64> {
            Some(1)
        }
    }

    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn_scoped(s, || {
                let loading = Loading::new(SerialLoader);
                let bufs = Buffers::small();

                // Session 1: valid theorem over `poly.{0, 2}` (overlay `LevelsId(LOCAL_BIT | 0)`).
                let mut ls_s1 = LevelsId::EMPTY;
                let bufs = {
                    let mut w: Worker<'_, true, false, SerialLoader> =
                        Worker::with_loader(&frozen, &env, bufs, &loading);
                    w.set_stack_room(64 << 20);
                    let r1 = w.check_decoded(false, |local| {
                        let l2 = local.mk_succ(l1);
                        let ls02 = local.intern_levels(&[l0, l2]);
                        ls_s1 = ls02;
                        let ls0 = local.intern_levels(&[l0]);
                        let poly02 = local.mk_const(n_poly, ls02);
                        let eq0 = local.mk_const(n_eq, ls0);
                        let eq_refl0 = local.mk_const(n_eq_refl, ls0);
                        let eq_ab = local.mk_apps(eq0, &[b2, b1, b0]);
                        let pi_b = local.mk_pi(n_b, b1, eq_ab, BinderInfo::Default);
                        let pi_a = local.mk_pi(n_a, b0, pi_b, BinderInfo::Default);
                        let ty = local.mk_pi(n_p, poly02, pi_a, BinderInfo::Default);
                        let refl_pa = local.mk_apps(eq_refl0, &[b2, b1]);
                        let lam_b = local.mk_lam(n_b, b1, refl_pa, BinderInfo::Default);
                        let lam_a = local.mk_lam(n_a, b0, lam_b, BinderInfo::Default);
                        let val = local.mk_lam(n_p, poly02, lam_a, BinderInfo::Default);
                        let n_t1 = local.mk_name_str(NameId::ANONYMOUS, "t1");
                        let thm = ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
                            cval: ConstantVal {
                                name: n_t1,
                                level_params: vec![],
                                ty,
                            },
                            value: val,
                            all: vec![n_t1],
                        }));
                        vec![thm.clone(), thm]
                    });
                    assert!(r1.is_ok(), "session 1 valid theorem failed: {r1:?}");
                    assert_ne!(ls_s1.0 & LOCAL_BIT, 0);
                    w.into_buffers()
                };

                // Session 2: `[1, 3]` gets the same overlay `LevelsId`; invalid `all_eq` must reject.
                let mut ls_s2 = LevelsId::EMPTY;
                let r2 = {
                    let mut w: Worker<'_, true, false, SerialLoader> =
                        Worker::with_loader(&frozen, &env, bufs, &loading);
                    w.set_stack_room(64 << 20);
                    w.check_decoded(false, |local| {
                        let l2 = local.mk_succ(l1);
                        let l3 = local.mk_succ(l2);
                        let ls13 = local.intern_levels(&[l1, l3]);
                        ls_s2 = ls13;
                        let ls0 = local.intern_levels(&[l0]);
                        let poly13 = local.mk_const(n_poly, ls13);
                        let eq0 = local.mk_const(n_eq, ls0);
                        let eq_refl0 = local.mk_const(n_eq_refl, ls0);
                        let eq_ab = local.mk_apps(eq0, &[b2, b1, b0]);
                        let pi_b = local.mk_pi(n_b, b1, eq_ab, BinderInfo::Default);
                        let pi_a = local.mk_pi(n_a, b0, pi_b, BinderInfo::Default);
                        let ty = local.mk_pi(n_p, poly13, pi_a, BinderInfo::Default);
                        let refl_pa = local.mk_apps(eq_refl0, &[b2, b1]);
                        let lam_b = local.mk_lam(n_b, b1, refl_pa, BinderInfo::Default);
                        let lam_a = local.mk_lam(n_a, b0, lam_b, BinderInfo::Default);
                        let val = local.mk_lam(n_p, poly13, lam_a, BinderInfo::Default);
                        let n_boom = local.mk_name_str(NameId::ANONYMOUS, "all_eq");
                        let thm = ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
                            cval: ConstantVal {
                                name: n_boom,
                                level_params: vec![],
                                ty,
                            },
                            value: val,
                            all: vec![n_boom],
                        }));
                        vec![thm.clone(), thm]
                    })
                };
                assert_eq!(ls_s1, ls_s2, "overlay LevelsId must collide across sessions");
                assert!(
                    r2.is_err(),
                    "an entry keyed by an overlay LevelsId accepted `∀ (P : Type 0) (a b : P), a = b`"
                );
            })
            .expect("spawn")
            .join()
            .expect("join")
    });
}

/// spec 014 FR20: a malformed declaration whose type or value is `ExprId::NONE` must be rejected
/// cleanly as a `KernelError`, never panicking with an out-of-bounds store lookup.
#[test]
fn a_declaration_without_an_expression_is_rejected_without_panicking() {
    use slean_term::decl::{DefinitionSafety, DefinitionVal, OpaqueVal, ReducibilityHints};
    use slean_term::{ExprId, LevelId, LevelsId};

    let store = Store::new();
    let mut b = store.builder();
    let n_false = b.mk_name_str(NameId::ANONYMOUS, "False");
    let n_d = b.mk_name_str(NameId::ANONYMOUS, "d_none");
    let n_o = b.mk_name_str(NameId::ANONYMOUS, "o_none");
    let n_a = b.mk_name_str(NameId::ANONYMOUS, "a_none");
    let prop = b.mk_sort(LevelId::ZERO);
    let false_c = b.mk_const(n_false, LevelsId::EMPTY);
    drop(b);
    let frozen = store.freeze();

    let base_ax = ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_false,
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));

    let bad_cases = [
        ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_d,
                level_params: vec![],
                ty: false_c,
            },
            value: ExprId::NONE,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Safe,
            all: vec![n_d],
        })),
        ExportDecl::Constant(ConstantInfo::Opaque(OpaqueVal {
            cval: ConstantVal {
                name: n_o,
                level_params: vec![],
                ty: false_c,
            },
            value: ExprId::NONE,
            is_unsafe: false,
            all: vec![n_o],
        })),
        ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: n_a,
                level_params: vec![],
                ty: ExprId::NONE,
            },
            is_unsafe: false,
        })),
    ];

    for bad in bad_cases {
        let decls = vec![base_ax.clone(), bad];
        for threads in [1, 4] {
            let opts = CheckOptions {
                threads,
                ..CheckOptions::default()
            };
            let r = check_export_nbe(&frozen, &decls, &opts).result;
            let err = r.expect_err("ExprId::NONE declaration must be rejected");
            assert!(
                err.error.msg.contains("missing a required expression"),
                "expected clean rejection without panic, got: {}",
                err.error.msg
            );
        }
    }
}

/// spec 014 FR20: `type_of` on a dependent `Pi` must keep the binder's local variable open until
/// `type_of(body)` and `ensure_sort` finish; closing it early lets an inner binder of the same
/// domain reuse the same canonical `FVar`, aliasing distinct variables in `deq_memo`.
#[test]
fn pi_type_inference_keeps_binder_var_open_while_inferring_body() {
    use slean_term::decl::{
        ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal, RecursorRule, RecursorVal,
        ReducibilityHints, TheoremVal,
    };
    use slean_term::{BinderInfo, ExprId, LevelId, LevelsId};

    let store = Store::new();
    let mut b = store.builder();
    let mut decls: Vec<ConstantInfo> = Vec::new();

    let n = |b: &mut slean_term::Builder<'_>, parts: &[&str]| {
        let mut id = NameId::ANONYMOUS;
        for p in parts {
            id = b.mk_name_str(id, p);
        }
        id
    };

    let l0 = LevelId::ZERO;
    let l1 = b.mk_succ(l0);
    let l2 = b.mk_succ(l1);
    let n_u = n(&mut b, &["u"]);
    let n_v = n(&mut b, &["v"]);
    let lu = b.mk_param(n_u);
    let lv = b.mk_param(n_v);
    let prop = b.mk_sort(l0);
    let type0 = b.mk_sort(l1);
    let type1 = b.mk_sort(l2);
    let sort_u = b.mk_sort(lu);
    let sort_v = b.mk_sort(lv);
    let b0 = b.mk_bvar(0);
    let b1 = b.mk_bvar(1);
    let b2 = b.mk_bvar(2);
    let b3 = b.mk_bvar(3);
    let b4 = b.mk_bvar(4);

    let n_nat = n(&mut b, &["Nat"]);
    let n_zero = n(&mut b, &["Nat", "zero"]);
    let nat = b.mk_const(n_nat, LevelsId::EMPTY);
    let zero = b.mk_const(n_zero, LevelsId::EMPTY);
    let nat_to_nat = b.mk_pi(NameId::ANONYMOUS, nat, nat, BinderInfo::Default);
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_nat,
            level_params: vec![],
            ty: type0,
        },
        is_unsafe: false,
    }));
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_zero,
            level_params: vec![],
            ty: nat,
        },
        is_unsafe: false,
    }));

    let n_unit = n(&mut b, &["Unit"]);
    let n_unit_mk = n(&mut b, &["Unit", "unit"]);
    let unit = b.mk_const(n_unit, LevelsId::EMPTY);
    let unit_mk = b.mk_const(n_unit_mk, LevelsId::EMPTY);
    decls.push(ConstantInfo::Induct(InductiveVal {
        cval: ConstantVal {
            name: n_unit,
            level_params: vec![],
            ty: type0,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![n_unit],
        ctors: vec![n_unit_mk],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    decls.push(ConstantInfo::Ctor(ConstructorVal {
        cval: ConstantVal {
            name: n_unit_mk,
            level_params: vec![],
            ty: unit,
        },
        induct: n_unit,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));

    let n_true = n(&mut b, &["True"]);
    let n_true_mk = n(&mut b, &["True", "intro"]);
    let true_c = b.mk_const(n_true, LevelsId::EMPTY);
    let true_mk = b.mk_const(n_true_mk, LevelsId::EMPTY);
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_true,
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_true_mk,
            level_params: vec![],
            ty: true_c,
        },
        is_unsafe: false,
    }));

    // Eq.{u} + Eq.refl + Eq.rec.{v, u} (K-like)
    let n_eq = n(&mut b, &["Eq"]);
    let n_eq_refl = n(&mut b, &["Eq", "refl"]);
    let n_eq_rec = n(&mut b, &["Eq", "rec"]);
    let ls_u = b.intern_levels(&[lu]);
    let eq_u = b.mk_const(n_eq, ls_u);
    let eq_refl_u = b.mk_const(n_eq_refl, ls_u);
    let eq_ty = {
        let r = b.mk_pi(NameId::ANONYMOUS, b1, prop, BinderInfo::Default);
        let l = b.mk_pi(NameId::ANONYMOUS, b0, r, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, sort_u, l, BinderInfo::Implicit)
    };
    let eq_refl_ty = {
        let app = b.mk_apps(eq_u, &[b1, b0, b0]);
        let a = b.mk_pi(NameId::ANONYMOUS, b0, app, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, sort_u, a, BinderInfo::Implicit)
    };
    // Eq.rec.{v, u} {α : Sort u} {a : α} {motive : ∀ b, Eq a b → Sort v} (refl : motive a (Eq.refl a)) {b : α} (t : Eq a b) : motive b t
    let eq_rec_ty = {
        let mot_ty = {
            let eq_ab = b.mk_apps(eq_u, &[b2, b1, b0]);
            let p2 = b.mk_pi(NameId::ANONYMOUS, eq_ab, sort_v, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, b1, p2, BinderInfo::Default)
        };
        let refl_a = b.mk_apps(eq_refl_u, &[b2, b1]);
        let minor_ty = b.mk_apps(b0, &[b1, refl_a]);
        let eq_ab_in = b.mk_apps(eq_u, &[b4, b3, b0]);
        let ret = b.mk_apps(b3, &[b1, b0]);
        let p_t = b.mk_pi(NameId::ANONYMOUS, eq_ab_in, ret, BinderInfo::Default);
        let p_b = b.mk_pi(NameId::ANONYMOUS, b3, p_t, BinderInfo::Implicit);
        let p_m = b.mk_pi(NameId::ANONYMOUS, minor_ty, p_b, BinderInfo::Default);
        let p_mot = b.mk_pi(NameId::ANONYMOUS, mot_ty, p_m, BinderInfo::Implicit);
        let p_a = b.mk_pi(NameId::ANONYMOUS, b0, p_mot, BinderInfo::Implicit);
        b.mk_pi(NameId::ANONYMOUS, sort_u, p_a, BinderInfo::Implicit)
    };
    let eq_rec_rhs = {
        let mot_ty = {
            let eq_ab = b.mk_apps(eq_u, &[b2, b1, b0]);
            let p2 = b.mk_pi(NameId::ANONYMOUS, eq_ab, sort_v, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, b1, p2, BinderInfo::Default)
        };
        let refl_a = b.mk_apps(eq_refl_u, &[b2, b1]);
        let minor_ty = b.mk_apps(b0, &[b1, refl_a]);
        let l4 = b.mk_lam(NameId::ANONYMOUS, minor_ty, b0, BinderInfo::Default);
        let l3 = b.mk_lam(NameId::ANONYMOUS, mot_ty, l4, BinderInfo::Implicit);
        let l2 = b.mk_lam(NameId::ANONYMOUS, b0, l3, BinderInfo::Implicit);
        b.mk_lam(NameId::ANONYMOUS, sort_u, l2, BinderInfo::Implicit)
    };
    decls.push(ConstantInfo::Induct(InductiveVal {
        cval: ConstantVal {
            name: n_eq,
            level_params: vec![n_u],
            ty: eq_ty,
        },
        num_params: 2,
        num_indices: 1,
        all: vec![n_eq],
        ctors: vec![n_eq_refl],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    decls.push(ConstantInfo::Ctor(ConstructorVal {
        cval: ConstantVal {
            name: n_eq_refl,
            level_params: vec![n_u],
            ty: eq_refl_ty,
        },
        induct: n_eq,
        cidx: 0,
        num_params: 2,
        num_fields: 0,
        is_unsafe: false,
    }));
    decls.push(ConstantInfo::Rec(RecursorVal {
        cval: ConstantVal {
            name: n_eq_rec,
            level_params: vec![n_v, n_u],
            ty: eq_rec_ty,
        },
        all: vec![n_eq],
        num_params: 2,
        num_indices: 1,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: n_eq_refl,
            nfields: 0,
            rhs: eq_rec_rhs,
        }],
        k: true,
        is_unsafe: false,
    }));

    let ls0 = b.intern_levels(&[l0]);
    let ls1 = b.intern_levels(&[l1]);
    let ls11 = b.intern_levels(&[l1, l1]);
    let l3 = b.mk_succ(l2);
    let ls21 = b.intern_levels(&[l3, l1]);
    let eq0 = b.mk_const(n_eq, ls0);
    let eq1 = b.mk_const(n_eq, ls1);
    let eq_refl0 = b.mk_const(n_eq_refl, ls0);
    let eq_refl1 = b.mk_const(n_eq_refl, ls1);
    let eq_rec11 = b.mk_const(n_eq_rec, ls11);
    let eq_rec21 = b.mk_const(n_eq_rec, ls21);

    let n_id = n(&mut b, &["idFn"]);
    let id_fn = b.mk_const(n_id, LevelsId::EMPTY);
    let id_val = b.mk_lam(NameId::ANONYMOUS, nat, b0, BinderInfo::Default);
    decls.push(ConstantInfo::Defn(DefinitionVal {
        cval: ConstantVal {
            name: n_id,
            level_params: vec![],
            ty: nat_to_nat,
        },
        value: id_val,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![n_id],
    }));

    let n_const = n(&mut b, &["constFn"]);
    let const_fn = b.mk_const(n_const, LevelsId::EMPTY);
    let const_ty = b.mk_pi(NameId::ANONYMOUS, nat, nat_to_nat, BinderInfo::Default);
    let const_val = {
        let inner = b.mk_lam(NameId::ANONYMOUS, nat, b1, BinderInfo::Default);
        b.mk_lam(NameId::ANONYMOUS, nat, inner, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Defn(DefinitionVal {
        cval: ConstantVal {
            name: n_const,
            level_params: vec![],
            ty: const_ty,
        },
        value: const_val,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![n_const],
    }));

    let eq_id_const = |b: &mut slean_term::Builder<'_>, x: ExprId| {
        let cx = b.mk_app(const_fn, x);
        b.mk_apps(eq1, &[nat_to_nat, id_fn, cx])
    };

    let n_eq_unit = n(&mut b, &["eq_unit"]);
    let eq_unit_c = b.mk_const(n_eq_unit, LevelsId::EMPTY);
    let eq_unit_ty = {
        let cx_b1 = b.mk_app(const_fn, b1);
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let mot = {
            let eq_id_y = b.mk_apps(eq1, &[nat_to_nat, id_fn, b0]);
            let inner = b.mk_lam(NameId::ANONYMOUS, eq_id_y, unit, BinderInfo::Default);
            b.mk_lam(NameId::ANONYMOUS, nat_to_nat, inner, BinderInfo::Default)
        };
        let rhs = b.mk_apps(eq_rec11, &[nat_to_nat, id_fn, mot, unit_mk, cx_b1, b0]);
        let eq_u_rhs = b.mk_apps(eq1, &[unit, unit_mk, rhs]);
        let p2 = b.mk_pi(NameId::ANONYMOUS, eq_h_b0, eq_u_rhs, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, nat, p2, BinderInfo::Default)
    };
    let eq_unit_val = {
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let refl_u = b.mk_apps(eq_refl1, &[unit, unit_mk]);
        let l2 = b.mk_lam(NameId::ANONYMOUS, eq_h_b0, refl_u, BinderInfo::Default);
        b.mk_lam(NameId::ANONYMOUS, nat, l2, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Thm(TheoremVal {
        cval: ConstantVal {
            name: n_eq_unit,
            level_params: vec![],
            ty: eq_unit_ty,
        },
        value: eq_unit_val,
        all: vec![n_eq_unit],
    }));

    let n_trig = n(&mut b, &["trigger"]);
    let trig_c = b.mk_const(n_trig, LevelsId::EMPTY);
    let trig_ty = {
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let p2 = b.mk_pi(NameId::ANONYMOUS, eq_h_b0, type1, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, nat, p2, BinderInfo::Default)
    };
    let trig_val = {
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let mot = {
            let eq_u_y = b.mk_apps(eq1, &[unit, unit_mk, b0]);
            let inner = b.mk_lam(NameId::ANONYMOUS, eq_u_y, type1, BinderInfo::Default);
            b.mk_lam(NameId::ANONYMOUS, unit, inner, BinderInfo::Default)
        };
        let cx_b1 = b.mk_app(const_fn, b1);
        let u_mot = {
            let eq_id_y = b.mk_apps(eq1, &[nat_to_nat, id_fn, b0]);
            let inner = b.mk_lam(NameId::ANONYMOUS, eq_id_y, unit, BinderInfo::Default);
            b.mk_lam(NameId::ANONYMOUS, nat_to_nat, inner, BinderInfo::Default)
        };
        let u_rhs = b.mk_apps(eq_rec11, &[nat_to_nat, id_fn, u_mot, unit_mk, cx_b1, b0]);
        let pf = b.mk_apps(eq_unit_c, &[b1, b0]);
        let body = b.mk_apps(eq_rec21, &[unit, unit_mk, mot, type0, u_rhs, pf]);
        let l2 = b.mk_lam(NameId::ANONYMOUS, eq_h_b0, body, BinderInfo::Default);
        b.mk_lam(NameId::ANONYMOUS, nat, l2, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Defn(DefinitionVal {
        cval: ConstantVal {
            name: n_trig,
            level_params: vec![],
            ty: trig_ty,
        },
        value: trig_val,
        hints: ReducibilityHints::Regular(2),
        safety: DefinitionSafety::Safe,
        all: vec![n_trig],
    }));

    let n_dval = n(&mut b, &["d_val"]);
    let dval_c = b.mk_const(n_dval, LevelsId::EMPTY);
    let dval_ty = {
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let ret = b.mk_apps(trig_c, &[b1, b0]);
        let p2 = b.mk_pi(NameId::ANONYMOUS, eq_h_b0, ret, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, nat, p2, BinderInfo::Default)
    };
    let dval_val = {
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let l2 = b.mk_lam(NameId::ANONYMOUS, eq_h_b0, nat, BinderInfo::Default);
        b.mk_lam(NameId::ANONYMOUS, nat, l2, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Defn(DefinitionVal {
        cval: ConstantVal {
            name: n_dval,
            level_params: vec![],
            ty: dval_ty,
        },
        value: dval_val,
        hints: ReducibilityHints::Regular(3),
        safety: DefinitionSafety::Safe,
        all: vec![n_dval],
    }));

    let n_ftype = n(&mut b, &["f_type"]);
    let ftype_c = b.mk_const(n_ftype, LevelsId::EMPTY);
    let ftype_val = {
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let dv = b.mk_apps(dval_c, &[b1, b0]);
        let p3 = b.mk_pi(NameId::ANONYMOUS, dv, true_c, BinderInfo::Default);
        let p2 = b.mk_pi(NameId::ANONYMOUS, eq_h_b0, p3, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, nat, p2, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Defn(DefinitionVal {
        cval: ConstantVal {
            name: n_ftype,
            level_params: vec![],
            ty: prop,
        },
        value: ftype_val,
        hints: ReducibilityHints::Regular(4),
        safety: DefinitionSafety::Safe,
        all: vec![n_ftype],
    }));

    let n_f1 = n(&mut b, &["f1"]);
    let n_f2 = n(&mut b, &["f2"]);
    let f1_c = b.mk_const(n_f1, LevelsId::EMPTY);
    let f2_c = b.mk_const(n_f2, LevelsId::EMPTY);
    let f_ty = b.mk_pi(NameId::ANONYMOUS, nat, ftype_val, BinderInfo::Default);
    let f_val = {
        let eq_h_b0 = eq_id_const(&mut b, b0);
        let dv = b.mk_apps(dval_c, &[b1, b0]);
        let l4 = b.mk_lam(NameId::ANONYMOUS, dv, true_mk, BinderInfo::Default);
        let l3 = b.mk_lam(NameId::ANONYMOUS, eq_h_b0, l4, BinderInfo::Default);
        let l2 = b.mk_lam(NameId::ANONYMOUS, nat, l3, BinderInfo::Default);
        b.mk_lam(NameId::ANONYMOUS, nat, l2, BinderInfo::Default)
    };
    for nf in [n_f1, n_f2] {
        decls.push(ConstantInfo::Thm(TheoremVal {
            cval: ConstantVal {
                name: nf,
                level_params: vec![],
                ty: f_ty,
            },
            value: f_val,
            all: vec![nf],
        }));
    }

    let n_mkrfl = n(&mut b, &["mk_rfl"]);
    let mkrfl_c = b.mk_const(n_mkrfl, LevelsId::EMPTY);
    let mkrfl_ty = {
        let eq_aa = b.mk_apps(eq0, &[ftype_c, b0, b0]);
        b.mk_pi(NameId::ANONYMOUS, ftype_c, eq_aa, BinderInfo::Default)
    };
    let mkrfl_val = {
        let rf = b.mk_apps(eq_refl0, &[ftype_c, b0]);
        b.mk_lam(NameId::ANONYMOUS, ftype_c, rf, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Thm(TheoremVal {
        cval: ConstantVal {
            name: n_mkrfl,
            level_params: vec![],
            ty: mkrfl_ty,
        },
        value: mkrfl_val,
        all: vec![n_mkrfl],
    }));

    // Build `invalid_defeq`: checks `mk_rfl (f1 0) : @Eq f_type (f1 0) (f2 0)` first (triggering
    // `type_of(f_type)`), then claims `∀ (x : Nat) (g : (Nat → Nat) → Nat), idFn = constFn x → g idFn = g (constFn x) := fun _ _ _ => rfl`.
    let n_bad = n(&mut b, &["invalid_defeq"]);
    let fn_to_nat = b.mk_pi(NameId::ANONYMOUS, nat_to_nat, nat, BinderInfo::Default);
    let f1_0 = b.mk_app(f1_c, zero);
    let f2_0 = b.mk_app(f2_c, zero);
    let let_ty = b.mk_apps(eq0, &[ftype_c, f1_0, f2_0]);
    let let_val = b.mk_app(mkrfl_c, f1_0);
    let n_fin = n(&mut b, &["Fin"]);
    let fin_c = b.mk_const(n_fin, LevelsId::EMPTY);
    let fin_ty = b.mk_pi(NameId::ANONYMOUS, nat, type0, BinderInfo::Default);
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_fin,
            level_params: vec![],
            ty: fin_ty,
        },
        is_unsafe: false,
    }));
    // P1 := ∀ (x : Nat) (g : (Nat → Nat) → Nat), idFn = constFn x → Fin (g idFn) → True
    // P2 := ∀ (x : Nat) (g : (Nat → Nat) → Nat), idFn = constFn x → Fin (g (constFn x)) → True
    let mk_p = |b: &mut slean_term::Builder<'_>, use_const: bool| {
        let eq_h_b1 = eq_id_const(b, b1);
        let arg = if use_const {
            b.mk_app(const_fn, b2)
        } else {
            id_fn
        };
        let g_arg = b.mk_app(b1, arg);
        let fin_g = b.mk_app(fin_c, g_arg);
        let p4 = b.mk_pi(NameId::ANONYMOUS, fin_g, true_c, BinderInfo::Default);
        let p3 = b.mk_pi(NameId::ANONYMOUS, eq_h_b1, p4, BinderInfo::Default);
        let p2 = b.mk_pi(NameId::ANONYMOUS, fn_to_nat, p3, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, nat, p2, BinderInfo::Default)
    };
    let p1_prop = mk_p(&mut b, false);
    let p2_prop = mk_p(&mut b, true);
    // `bad_ty` checks `let _ := mk_rfl (f1 0)` at `lctx = []`, where premature `close_binder_var`
    // in `type_of(Pi)` poisons `(idFn, constFn FVar(0))` in `deq_memo`; then checking `bad_val`
    // (`Eq.refl Prop P1`) against `bad_ty` compares `P1` vs `P2` at `lctx = []` with the same `FVar(0)`.
    let eq_p = b.mk_apps(eq1, &[prop, p1_prop, p2_prop]);
    let bad_ty = b.mk_let(NameId::ANONYMOUS, let_ty, let_val, eq_p, false);
    let bad_val = b.mk_apps(eq_refl1, &[prop, p1_prop]);
    let bad_decl = ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
        cval: ConstantVal {
            name: n_bad,
            level_params: vec![],
            ty: bad_ty,
        },
        value: bad_val,
        all: vec![n_bad],
    }));
    drop(b);
    let frozen = store.freeze();

    let mut base_env = Env::new();
    let mut ordered_decls: Vec<ExportDecl> = Vec::new();
    for c in decls {
        if matches!(
            c,
            ConstantInfo::Induct(_) | ConstantInfo::Ctor(_) | ConstantInfo::Rec(_)
        ) {
            base_env.add(c, 0);
        } else {
            let ord = ordered_decls.len() as u32;
            base_env.add(c.clone(), ord);
            ordered_decls.push(ExportDecl::Constant(c));
        }
    }
    assert!(
        slean_kernel::nbe::check_nbe_with_env(
            &frozen,
            &base_env,
            &ordered_decls,
            &CheckOptions {
                threads: 1,
                ..CheckOptions::default()
            },
        )
        .result
        .is_ok(),
        "setup declarations must all be valid"
    );
    // Check `invalid_defeq` on a fresh worker so `f1 0`'s Pi type is not pre-memoized from
    // checking `f1`, matching per-declaration kernel checking in Lean.
    let mut fresh_env = Env::new();
    for entry in base_env.iter() {
        fresh_env.add(entry.info.clone(), 0);
    }
    let only_bad = [ordered_decls[0].clone(), bad_decl];
    for threads in [1, 4] {
        let opts = CheckOptions {
            threads,
            ..CheckOptions::default()
        };
        assert!(
            slean_kernel::nbe::check_nbe_with_env(&frozen, &fresh_env, &only_bad, &opts)
                .result
                .is_err(),
            "invalid_defeq via premature Pi binder close must be rejected (threads={threads})"
        );
    }
}

/// spec 014 FR20: `ctor_when_structure` must not treat an auxiliary recursor of a nested `Prop`
/// inductive (`Bad.rec_1.{u}` eliminating `S Bad : Prop` where `S` holds a non-`Prop` `Bool` field)
/// as large-eliminating merely because `Bad.rec_1` carries more universe parameters than `S`.
#[test]
fn nested_prop_auxiliary_recursor_is_not_treated_as_large_eliminating() {
    use slean_term::decl::{
        ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal, RecursorRule, RecursorVal,
        ReducibilityHints, TheoremVal,
    };
    use slean_term::{BinderInfo, LevelId, LevelsId};

    let store = Store::new();
    let mut b = store.builder();
    let mut decls: Vec<ConstantInfo> = Vec::new();

    let n = |b: &mut slean_term::Builder<'_>, parts: &[&str]| {
        let mut id = NameId::ANONYMOUS;
        for p in parts {
            id = b.mk_name_str(id, p);
        }
        id
    };

    let l0 = LevelId::ZERO;
    let l1 = b.mk_succ(l0);
    let n_u = n(&mut b, &["u"]);
    let n_v = n(&mut b, &["v"]);
    let lu = b.mk_param(n_u);
    let lv = b.mk_param(n_v);
    let prop = b.mk_sort(l0);
    let type0 = b.mk_sort(l1);
    let sort_u = b.mk_sort(lu);
    let sort_v = b.mk_sort(lv);
    let b0 = b.mk_bvar(0);
    let b1 = b.mk_bvar(1);
    let b2 = b.mk_bvar(2);
    let b3 = b.mk_bvar(3);
    let b4 = b.mk_bvar(4);

    let n_bool = n(&mut b, &["Bool"]);
    let n_bt = n(&mut b, &["Bool", "true"]);
    let bool_c = b.mk_const(n_bool, LevelsId::EMPTY);
    let bt_c = b.mk_const(n_bt, LevelsId::EMPTY);
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_bool,
            level_params: vec![],
            ty: type0,
        },
        is_unsafe: false,
    }));
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_bt,
            level_params: vec![],
            ty: bool_c,
        },
        is_unsafe: false,
    }));

    let n_true = n(&mut b, &["True"]);
    let n_true_mk = n(&mut b, &["True", "intro"]);
    let true_c = b.mk_const(n_true, LevelsId::EMPTY);
    let true_mk = b.mk_const(n_true_mk, LevelsId::EMPTY);
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_true,
            level_params: vec![],
            ty: prop,
        },
        is_unsafe: false,
    }));
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_true_mk,
            level_params: vec![],
            ty: true_c,
        },
        is_unsafe: false,
    }));

    let ls_u = b.intern_levels(&[lu]);
    let ls0 = b.intern_levels(&[l0]);
    let ls1 = b.intern_levels(&[l1]);
    let ls11 = b.intern_levels(&[l1, l1]);

    // Eq.{u} + Eq.refl
    let n_eq = n(&mut b, &["Eq"]);
    let n_eq_refl = n(&mut b, &["Eq", "refl"]);
    let eq_u = b.mk_const(n_eq, ls_u);
    let eq1 = b.mk_const(n_eq, ls1);
    let eq_refl1 = b.mk_const(n_eq_refl, ls1);
    let eq_ty = {
        let r = b.mk_pi(NameId::ANONYMOUS, b1, prop, BinderInfo::Default);
        let l = b.mk_pi(NameId::ANONYMOUS, b0, r, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, sort_u, l, BinderInfo::Implicit)
    };
    let eq_refl_ty = {
        let app = b.mk_apps(eq_u, &[b1, b0, b0]);
        let a = b.mk_pi(NameId::ANONYMOUS, b0, app, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, sort_u, a, BinderInfo::Implicit)
    };
    decls.push(ConstantInfo::Induct(InductiveVal {
        cval: ConstantVal {
            name: n_eq,
            level_params: vec![n_u],
            ty: eq_ty,
        },
        num_params: 2,
        num_indices: 1,
        all: vec![n_eq],
        ctors: vec![n_eq_refl],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    decls.push(ConstantInfo::Ctor(ConstructorVal {
        cval: ConstantVal {
            name: n_eq_refl,
            level_params: vec![n_u],
            ty: eq_refl_ty,
        },
        induct: n_eq,
        cidx: 0,
        num_params: 2,
        num_fields: 0,
        is_unsafe: false,
    }));

    // Witness: a large-eliminating single-ctor `Prop` inductive `W : Prop | W.mk : W`
    // (like `Acc` on an empty relation, whose `W.rec.{v} (m : W → Sort v) (h : m W.mk) (t : W) : m t`
    // reduces ONLY when `t` reduces to `W.mk` — since `W` is NOT a structure we want to eta-expand,
    // use a 1-arg indexed Prop `BoxW : Bool → Prop | BoxW.mk : BoxW Bool.true`!).
    let n_bw = n(&mut b, &["BoxW"]);
    let n_bw_mk = n(&mut b, &["BoxW", "mk"]);
    let n_bw_rec = n(&mut b, &["BoxW", "rec"]);
    let bw_c = b.mk_const(n_bw, LevelsId::EMPTY);
    let bw_mk = b.mk_const(n_bw_mk, LevelsId::EMPTY);
    let bw_t = b.mk_app(bw_c, bt_c);
    let bw_ty = b.mk_pi(NameId::ANONYMOUS, bool_c, prop, BinderInfo::Default);
    // BoxW.rec.{v} (motive : ∀ b, BoxW b → Sort v) (mk : motive true BoxW.mk) (b : Bool) (t : BoxW b) : motive b t
    let bw_rec_ty = {
        let mot_ty = {
            let bw_b = b.mk_app(bw_c, b0);
            let p2 = b.mk_pi(NameId::ANONYMOUS, bw_b, sort_v, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, bool_c, p2, BinderInfo::Default)
        };
        let minor_ty = b.mk_apps(b0, &[bt_c, bw_mk]);
        let bw_b_in = b.mk_app(bw_c, b0);
        let ret = b.mk_apps(b3, &[b1, b0]);
        let p_t = b.mk_pi(NameId::ANONYMOUS, bw_b_in, ret, BinderInfo::Default);
        let p_b = b.mk_pi(NameId::ANONYMOUS, bool_c, p_t, BinderInfo::Default);
        let p_m = b.mk_pi(NameId::ANONYMOUS, minor_ty, p_b, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, mot_ty, p_m, BinderInfo::Default)
    };
    let bw_rec_rhs = {
        let mot_ty = {
            let bw_b = b.mk_app(bw_c, b0);
            let p2 = b.mk_pi(NameId::ANONYMOUS, bw_b, sort_v, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, bool_c, p2, BinderInfo::Default)
        };
        let minor_ty = b.mk_apps(b0, &[bt_c, bw_mk]);
        let l2 = b.mk_lam(NameId::ANONYMOUS, minor_ty, b0, BinderInfo::Default);
        b.mk_lam(NameId::ANONYMOUS, mot_ty, l2, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Induct(InductiveVal {
        cval: ConstantVal {
            name: n_bw,
            level_params: vec![],
            ty: bw_ty,
        },
        num_params: 0,
        num_indices: 1,
        all: vec![n_bw],
        ctors: vec![n_bw_mk],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    decls.push(ConstantInfo::Ctor(ConstructorVal {
        cval: ConstantVal {
            name: n_bw_mk,
            level_params: vec![],
            ty: bw_t,
        },
        induct: n_bw,
        cidx: 0,
        num_params: 0,
        num_fields: 0,
        is_unsafe: false,
    }));
    decls.push(ConstantInfo::Rec(RecursorVal {
        cval: ConstantVal {
            name: n_bw_rec,
            level_params: vec![n_v],
            ty: bw_rec_ty,
        },
        all: vec![n_bw],
        num_params: 0,
        num_indices: 1,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: n_bw_mk,
            nfields: 0,
            rhs: bw_rec_rhs,
        }],
        k: false,
        is_unsafe: false,
    }));

    // inductive S (α : Prop) : Prop | mk : Bool → α → S α (0 universe params, non-Prop Bool field!)
    let n_s = n(&mut b, &["S"]);
    let n_s_mk = n(&mut b, &["S", "mk"]);
    let s_c = b.mk_const(n_s, LevelsId::EMPTY);
    let s_ty = b.mk_pi(NameId::ANONYMOUS, prop, prop, BinderInfo::Default);
    let s_mk_ty = {
        let s_a = b.mk_app(s_c, b2);
        let p3 = b.mk_pi(NameId::ANONYMOUS, b1, s_a, BinderInfo::Default);
        let p2 = b.mk_pi(NameId::ANONYMOUS, bool_c, p3, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, prop, p2, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Induct(InductiveVal {
        cval: ConstantVal {
            name: n_s,
            level_params: vec![],
            ty: s_ty,
        },
        num_params: 1,
        num_indices: 0,
        all: vec![n_s],
        ctors: vec![n_s_mk],
        num_nested: 0,
        is_rec: false,
        is_unsafe: false,
        is_reflexive: false,
    }));
    decls.push(ConstantInfo::Ctor(ConstructorVal {
        cval: ConstantVal {
            name: n_s_mk,
            level_params: vec![],
            ty: s_mk_ty,
        },
        induct: n_s,
        cidx: 0,
        num_params: 1,
        num_fields: 2,
        is_unsafe: false,
    }));

    // Nested inductive `Bad.{u} : Prop` with auxiliary `Prop`-only recursor `Bad.rec_1.{u}`
    // (1 universe param `u` > 0 universe params on `S`, eliminating `S Bad.{u}` into `Prop`!).
    let n_bad_ind = n(&mut b, &["Bad"]);
    let n_bad_rec1 = n(&mut b, &["Bad", "rec_1"]);
    let bad_u = b.mk_const(n_bad_ind, ls_u);
    let bad0 = b.mk_const(n_bad_ind, ls0);
    let s_bad_u = b.mk_app(s_c, bad_u);
    let s_bad0 = b.mk_app(s_c, bad0);
    decls.push(ConstantInfo::Induct(InductiveVal {
        cval: ConstantVal {
            name: n_bad_ind,
            level_params: vec![n_u],
            ty: prop,
        },
        num_params: 0,
        num_indices: 0,
        all: vec![n_bad_ind],
        ctors: vec![],
        num_nested: 1,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: false,
    }));
    // Bad.rec_1.{u} (m2 : S Bad.{u} → Prop) (h_mk : ∀ (x : Bool) (a : Bad.{u}), m2 (S.mk Bad.{u} x a)) (t : S Bad.{u}) : m2 t
    let s_mk_c = b.mk_const(n_s_mk, LevelsId::EMPTY);
    let bad_rec1_ty = {
        let m2_ty = b.mk_pi(NameId::ANONYMOUS, s_bad_u, prop, BinderInfo::Default);
        let s_mk_app = b.mk_apps(s_mk_c, &[bad_u, b1, b0]);
        let ret_minor = b.mk_app(b2, s_mk_app);
        let h_a = b.mk_pi(NameId::ANONYMOUS, bad_u, ret_minor, BinderInfo::Default);
        let h_mk = b.mk_pi(NameId::ANONYMOUS, bool_c, h_a, BinderInfo::Default);
        let ret = b.mk_app(b2, b0);
        let p_t = b.mk_pi(NameId::ANONYMOUS, s_bad_u, ret, BinderInfo::Default);
        let p_h = b.mk_pi(NameId::ANONYMOUS, h_mk, p_t, BinderInfo::Default);
        b.mk_pi(NameId::ANONYMOUS, m2_ty, p_h, BinderInfo::Default)
    };
    let bad_rec1_rhs = {
        let m2_ty = b.mk_pi(NameId::ANONYMOUS, s_bad_u, prop, BinderInfo::Default);
        let s_mk_app = b.mk_apps(s_mk_c, &[bad_u, b1, b0]);
        let ret_minor = b.mk_app(b2, s_mk_app);
        let h_a = b.mk_pi(NameId::ANONYMOUS, bad_u, ret_minor, BinderInfo::Default);
        let h_mk = b.mk_pi(NameId::ANONYMOUS, bool_c, h_a, BinderInfo::Default);
        // fun m2 h_mk x a => h_mk x a
        let body = b.mk_apps(b2, &[b1, b0]);
        let l4 = b.mk_lam(NameId::ANONYMOUS, bad_u, body, BinderInfo::Default);
        let l3 = b.mk_lam(NameId::ANONYMOUS, bool_c, l4, BinderInfo::Default);
        let l2 = b.mk_lam(NameId::ANONYMOUS, h_mk, l3, BinderInfo::Default);
        b.mk_lam(NameId::ANONYMOUS, m2_ty, l2, BinderInfo::Default)
    };
    decls.push(ConstantInfo::Rec(RecursorVal {
        cval: ConstantVal {
            name: n_bad_rec1,
            level_params: vec![n_u],
            ty: bad_rec1_ty,
        },
        all: vec![n_bad_ind],
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: n_s_mk,
            nfields: 2,
            rhs: bad_rec1_rhs,
        }],
        k: false,
        is_unsafe: false,
    }));

    // axiom t0 : S Bad.{0}
    let n_t0 = n(&mut b, &["t0"]);
    let t0_c = b.mk_const(n_t0, LevelsId::EMPTY);
    decls.push(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_t0,
            level_params: vec![],
            ty: s_bad0,
        },
        is_unsafe: false,
    }));

    // def f : BoxW Bool.true := Bad.rec_1.{0} (fun _ => BoxW Bool.true) (fun _ _ => BoxW.mk) t0
    let bad_rec1_0 = b.mk_const(n_bad_rec1, ls0);
    let n_f = n(&mut b, &["f"]);
    let f_c = b.mk_const(n_f, LevelsId::EMPTY);
    let f_val = {
        let m2 = b.mk_lam(NameId::ANONYMOUS, s_bad0, bw_t, BinderInfo::Default);
        let l2 = b.mk_lam(NameId::ANONYMOUS, bad0, bw_mk, BinderInfo::Default);
        let h_mk = b.mk_lam(NameId::ANONYMOUS, bool_c, l2, BinderInfo::Default);
        b.mk_apps(bad_rec1_0, &[m2, h_mk, t0_c])
    };
    decls.push(ConstantInfo::Defn(DefinitionVal {
        cval: ConstantVal {
            name: n_f,
            level_params: vec![],
            ty: bw_t,
        },
        value: f_val,
        hints: ReducibilityHints::Regular(1),
        safety: DefinitionSafety::Safe,
        all: vec![n_f],
    }));

    // def g : Bool := BoxW.rec.{1} (fun _ _ => Bool) Bool.true Bool.true f
    let bw_rec1 = b.mk_const(n_bw_rec, ls1);
    let n_g = n(&mut b, &["g"]);
    let g_c = b.mk_const(n_g, LevelsId::EMPTY);
    let g_val = {
        let mot = {
            let bw_b = b.mk_app(bw_c, b0);
            let inner = b.mk_lam(NameId::ANONYMOUS, bw_b, bool_c, BinderInfo::Default);
            b.mk_lam(NameId::ANONYMOUS, bool_c, inner, BinderInfo::Default)
        };
        b.mk_apps(bw_rec1, &[mot, bt_c, bt_c, f_c])
    };
    decls.push(ConstantInfo::Defn(DefinitionVal {
        cval: ConstantVal {
            name: n_g,
            level_params: vec![],
            ty: bool_c,
        },
        value: g_val,
        hints: ReducibilityHints::Regular(2),
        safety: DefinitionSafety::Safe,
        all: vec![n_g],
    }));

    let _ = (ls11, true_c, true_mk, b4);

    // theorem invalid_defeq : g = Bool.true := Eq.refl Bool.true
    // Must be REJECTED: `Bad.rec_1.{0} ... t0` must stay stuck because `S` is a non-large-elim
    // `Prop` inductive, so `BoxW.rec` on `f` must not reduce to `Bool.true`.
    let n_bad = n(&mut b, &["invalid_defeq"]);
    let bad_ty = b.mk_apps(eq1, &[bool_c, g_c, bt_c]);
    let bad_val = b.mk_apps(eq_refl1, &[bool_c, bt_c]);
    let bad_decl = ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
        cval: ConstantVal {
            name: n_bad,
            level_params: vec![],
            ty: bad_ty,
        },
        value: bad_val,
        all: vec![n_bad],
    }));
    drop(b);
    let frozen = store.freeze();

    let mut env = Env::new();
    for c in decls {
        env.add(c, 0);
    }
    let bad_decls = [
        ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: n_true,
                level_params: vec![],
                ty: prop,
            },
            is_unsafe: false,
        })),
        bad_decl,
    ];
    for threads in [1, 4] {
        let opts = CheckOptions {
            threads,
            ..CheckOptions::default()
        };
        assert!(
            slean_kernel::nbe::check_nbe_with_env(&frozen, &env, &bad_decls, &opts)
                .result
                .is_err(),
            "nested Prop aux recursor must not eta-project non-Prop fields (threads={threads})"
        );
    }
}

/// spec 014 FR20: `ctor_when_structure` checks the recursor's structural motive codomain sort
/// (`Sort(Param u)` with `u` not in `InductiveVal.level_params`) rather than a `level_params.len()`
/// count heuristic: even a `Prop` structure's own recursor (`r.all == [S]`) carrying an extra
/// universe parameter while eliminating only into `Prop` (`Sort 0`) MUST NOT eta-expand a `Prop`
/// major premise into projections of its non-`Prop` fields.
#[test]
fn prop_recursor_with_extra_level_param_is_not_treated_as_large_eliminating() {
    use slean_term::decl::{
        ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal, RecursorRule, RecursorVal,
        ReducibilityHints, TheoremVal,
    };
    use slean_term::{BinderInfo, LevelId, LevelView, LevelsId, NameView};

    let store = Store::new();
    let mut decls: Vec<ConstantInfo> = Vec::new();
    let (n_dummy, prop, bad_decl) = {
        let mut b = store.builder();
        let n = |b: &mut slean_term::Builder<'_>, parts: &[&str]| -> NameId {
            let mut cur = NameId::ANONYMOUS;
            for &p in parts {
                let s = b.intern_str(p);
                cur = b.intern_name(NameView::Str(cur, s));
            }
            cur
        };

        let l0 = LevelId::ZERO;
        let l1 = b.mk_succ(l0);
        let n_u = n(&mut b, &["u"]);
        let n_v = n(&mut b, &["v"]);
        let lv_u = b.intern_level(LevelView::Param(n_u));
        let lv_v = b.intern_level(LevelView::Param(n_v));
        let ls0 = b.intern_levels(&[l0]);
        let ls1 = b.intern_levels(&[l1]);

        let prop = b.mk_sort(l0);
        let type0 = b.mk_sort(l1);
        let sort_u = b.mk_sort(lv_u);
        let sort_v = b.mk_sort(lv_v);
        let b0 = b.mk_bvar(0);
        let b1 = b.mk_bvar(1);
        let b2 = b.mk_bvar(2);

        // Eq.{u} : {α : Sort u} → α → α → Prop
        let n_eq = n(&mut b, &["Eq"]);
        let n_eq_refl = n(&mut b, &["Eq", "refl"]);
        let eq1 = b.mk_const(n_eq, ls1);
        let eq_refl1 = b.mk_const(n_eq_refl, ls1);
        let eq_ty = {
            let p3 = b.mk_pi(NameId::ANONYMOUS, b1, prop, BinderInfo::Default);
            let p2 = b.mk_pi(NameId::ANONYMOUS, b0, p3, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, sort_u, p2, BinderInfo::Implicit)
        };
        let eq_refl_ty = {
            let ls_u = b.intern_levels(&[lv_u]);
            let eq_u = b.mk_const(n_eq, ls_u);
            let ret = b.mk_apps(eq_u, &[b1, b0, b0]);
            let p2 = b.mk_pi(NameId::ANONYMOUS, b0, ret, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, sort_u, p2, BinderInfo::Implicit)
        };
        decls.push(ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_eq,
                level_params: vec![n_u],
                ty: eq_ty,
            },
            num_params: 2,
            num_indices: 1,
            all: vec![n_eq],
            ctors: vec![n_eq_refl],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        decls.push(ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_eq_refl,
                level_params: vec![n_u],
                ty: eq_refl_ty,
            },
            induct: n_eq,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            is_unsafe: false,
        }));

        // Bool : Type | false | true
        let n_bool = n(&mut b, &["Bool"]);
        let n_bf = n(&mut b, &["Bool", "false"]);
        let n_bt = n(&mut b, &["Bool", "true"]);
        let bool_c = b.mk_const(n_bool, LevelsId::EMPTY);
        let bt_c = b.mk_const(n_bt, LevelsId::EMPTY);
        decls.push(ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_bool,
                level_params: vec![],
                ty: type0,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![n_bool],
            ctors: vec![n_bf, n_bt],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        for (cidx, cname) in [(0, n_bf), (1, n_bt)] {
            decls.push(ConstantInfo::Ctor(ConstructorVal {
                cval: ConstantVal {
                    name: cname,
                    level_params: vec![],
                    ty: bool_c,
                },
                induct: n_bool,
                cidx,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }));
        }

        // BoxW : Bool → Prop | mk : BoxW Bool.true
        let n_bw = n(&mut b, &["BoxW"]);
        let n_bw_mk = n(&mut b, &["BoxW", "mk"]);
        let n_bw_rec = n(&mut b, &["BoxW", "rec"]);
        let bw_c = b.mk_const(n_bw, LevelsId::EMPTY);
        let bw_t = b.mk_app(bw_c, bt_c);
        let bw_ty = b.mk_pi(NameId::ANONYMOUS, bool_c, prop, BinderInfo::Default);
        let bw_rec_ty = {
            let bw_b0 = b.mk_app(bw_c, b0);
            let m_inner = b.mk_pi(NameId::ANONYMOUS, bw_b0, sort_v, BinderInfo::Default);
            let m_ty = b.mk_pi(NameId::ANONYMOUS, bool_c, m_inner, BinderInfo::Default);
            let bw_mk_c = b.mk_const(n_bw_mk, LevelsId::EMPTY);
            let h_ty = b.mk_apps(b0, &[bt_c, bw_mk_c]);
            let bw_b1 = b.mk_app(bw_c, b0);
            let ret = b.mk_apps(b2, &[b1, b0]);
            let p_w = b.mk_pi(NameId::ANONYMOUS, bw_b1, ret, BinderInfo::Default);
            let p_b = b.mk_pi(NameId::ANONYMOUS, bool_c, p_w, BinderInfo::Default);
            let p_h = b.mk_pi(NameId::ANONYMOUS, h_ty, p_b, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, m_ty, p_h, BinderInfo::Default)
        };
        let bw_rec_rhs = {
            let bw_b0 = b.mk_app(bw_c, b0);
            let m_inner = b.mk_pi(NameId::ANONYMOUS, bw_b0, sort_v, BinderInfo::Default);
            let m_ty = b.mk_pi(NameId::ANONYMOUS, bool_c, m_inner, BinderInfo::Default);
            let bw_mk_c = b.mk_const(n_bw_mk, LevelsId::EMPTY);
            let h_ty = b.mk_apps(b0, &[bt_c, bw_mk_c]);
            let l2 = b.mk_lam(NameId::ANONYMOUS, h_ty, b0, BinderInfo::Default);
            b.mk_lam(NameId::ANONYMOUS, m_ty, l2, BinderInfo::Default)
        };
        decls.push(ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_bw,
                level_params: vec![],
                ty: bw_ty,
            },
            num_params: 0,
            num_indices: 1,
            all: vec![n_bw],
            ctors: vec![n_bw_mk],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        decls.push(ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_bw_mk,
                level_params: vec![],
                ty: bw_t,
            },
            induct: n_bw,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            is_unsafe: false,
        }));
        decls.push(ConstantInfo::Rec(RecursorVal {
            cval: ConstantVal {
                name: n_bw_rec,
                level_params: vec![n_v],
                ty: bw_rec_ty,
            },
            all: vec![n_bw],
            num_params: 0,
            num_indices: 1,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: n_bw_mk,
                nfields: 0,
                rhs: bw_rec_rhs,
            }],
            k: false,
            is_unsafe: false,
        }));

        // inductive S : Prop | mk : Bool → S (0 level_params, non-Prop Bool field!)
        // Own recursor `S.rec.{v}` (`all = [S]`, 1 extra unused level param `v` > 0 on `S`,
        // YET its motive is `m : S → Prop` (`Sort 0`), NOT large-eliminating!).
        let n_s = n(&mut b, &["S"]);
        let n_s_mk = n(&mut b, &["S", "mk"]);
        let n_s_rec = n(&mut b, &["S", "rec"]);
        let s_c = b.mk_const(n_s, LevelsId::EMPTY);
        let s_mk_c = b.mk_const(n_s_mk, LevelsId::EMPTY);
        let s_mk_ty = b.mk_pi(NameId::ANONYMOUS, bool_c, s_c, BinderInfo::Default);
        decls.push(ConstantInfo::Induct(InductiveVal {
            cval: ConstantVal {
                name: n_s,
                level_params: vec![],
                ty: prop,
            },
            num_params: 0,
            num_indices: 0,
            all: vec![n_s],
            ctors: vec![n_s_mk],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        }));
        decls.push(ConstantInfo::Ctor(ConstructorVal {
            cval: ConstantVal {
                name: n_s_mk,
                level_params: vec![],
                ty: s_mk_ty,
            },
            induct: n_s,
            cidx: 0,
            num_params: 0,
            num_fields: 1,
            is_unsafe: false,
        }));
        // S.rec.{v} (m : S → Prop) (h : ∀ x : Bool, m (S.mk x)) (t : S) : m t
        let s_rec_ty = {
            let m_ty = b.mk_pi(NameId::ANONYMOUS, s_c, prop, BinderInfo::Default);
            let s_mk_b0 = b.mk_app(s_mk_c, b0);
            let m_s_mk = b.mk_app(b1, s_mk_b0);
            let h_ty = b.mk_pi(NameId::ANONYMOUS, bool_c, m_s_mk, BinderInfo::Default);
            let m_t = b.mk_app(b2, b0);
            let p_t = b.mk_pi(NameId::ANONYMOUS, s_c, m_t, BinderInfo::Default);
            let p_h = b.mk_pi(NameId::ANONYMOUS, h_ty, p_t, BinderInfo::Default);
            b.mk_pi(NameId::ANONYMOUS, m_ty, p_h, BinderInfo::Default)
        };
        let s_rec_rhs = {
            let m_ty = b.mk_pi(NameId::ANONYMOUS, s_c, prop, BinderInfo::Default);
            let s_mk_b0 = b.mk_app(s_mk_c, b0);
            let m_s_mk = b.mk_app(b1, s_mk_b0);
            let h_ty = b.mk_pi(NameId::ANONYMOUS, bool_c, m_s_mk, BinderInfo::Default);
            let h_x = b.mk_app(b1, b0);
            let l3 = b.mk_lam(NameId::ANONYMOUS, bool_c, h_x, BinderInfo::Default);
            let l2 = b.mk_lam(NameId::ANONYMOUS, h_ty, l3, BinderInfo::Default);
            b.mk_lam(NameId::ANONYMOUS, m_ty, l2, BinderInfo::Default)
        };
        decls.push(ConstantInfo::Rec(RecursorVal {
            cval: ConstantVal {
                name: n_s_rec,
                level_params: vec![n_v],
                ty: s_rec_ty,
            },
            all: vec![n_s],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 1,
            rules: vec![RecursorRule {
                ctor: n_s_mk,
                nfields: 1,
                rhs: s_rec_rhs,
            }],
            k: false,
            is_unsafe: false,
        }));

        // axiom t0 : S
        let n_t0 = n(&mut b, &["t0"]);
        let t0_c = b.mk_const(n_t0, LevelsId::EMPTY);
        decls.push(ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: n_t0,
                level_params: vec![],
                ty: s_c,
            },
            is_unsafe: false,
        }));

        // def f : BoxW Bool.true := S.rec.{0} (fun _ => BoxW Bool.true) (fun _ => BoxW.mk) t0
        let n_f = n(&mut b, &["f"]);
        let f_c = b.mk_const(n_f, LevelsId::EMPTY);
        let s_rec0 = b.mk_const(n_s_rec, ls0);
        let bw_mk_c = b.mk_const(n_bw_mk, LevelsId::EMPTY);
        let f_val = {
            let m_arg = b.mk_lam(NameId::ANONYMOUS, s_c, bw_t, BinderInfo::Default);
            let h_arg = b.mk_lam(NameId::ANONYMOUS, bool_c, bw_mk_c, BinderInfo::Default);
            b.mk_apps(s_rec0, &[m_arg, h_arg, t0_c])
        };
        decls.push(ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_f,
                level_params: vec![],
                ty: bw_t,
            },
            value: f_val,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n_f],
        }));

        // def g : Bool := BoxW.rec.{1} (fun _ _ => Bool) Bool.true Bool.true f
        let bw_rec1 = b.mk_const(n_bw_rec, ls1);
        let n_g = n(&mut b, &["g"]);
        let g_c = b.mk_const(n_g, LevelsId::EMPTY);
        let g_val = {
            let mot = {
                let bw_b = b.mk_app(bw_c, b0);
                let inner = b.mk_lam(NameId::ANONYMOUS, bw_b, bool_c, BinderInfo::Default);
                b.mk_lam(NameId::ANONYMOUS, bool_c, inner, BinderInfo::Default)
            };
            b.mk_apps(bw_rec1, &[mot, bt_c, bt_c, f_c])
        };
        decls.push(ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_g,
                level_params: vec![],
                ty: bool_c,
            },
            value: g_val,
            hints: ReducibilityHints::Regular(2),
            safety: DefinitionSafety::Safe,
            all: vec![n_g],
        }));

        // theorem invalid_defeq : g = Bool.true := Eq.refl Bool.true
        // Must be REJECTED: `S.rec.{0}` eliminates only into `Prop` (`Sort 0`), so it must NOT
        // eta-expand `t0 : S` into `S.mk t0.1`.
        let n_bad = n(&mut b, &["invalid_defeq"]);
        let bad_ty = b.mk_apps(eq1, &[bool_c, g_c, bt_c]);
        let bad_val = b.mk_apps(eq_refl1, &[bool_c, bt_c]);
        let bad_decl = ExportDecl::Constant(ConstantInfo::Thm(TheoremVal {
            cval: ConstantVal {
                name: n_bad,
                level_params: vec![],
                ty: bad_ty,
            },
            value: bad_val,
            all: vec![n_bad],
        }));
        let n_dummy = n(&mut b, &["Dummy"]);
        (n_dummy, prop, bad_decl)
    };
    let frozen = store.freeze();

    let mut env = Env::new();
    for c in decls {
        env.add(c, 0);
    }
    let bad_decls = [
        ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: n_dummy,
                level_params: vec![],
                ty: prop,
            },
            is_unsafe: false,
        })),
        bad_decl,
    ];
    for threads in [1, 4] {
        let opts = CheckOptions {
            threads,
            ..CheckOptions::default()
        };
        assert!(
            slean_kernel::nbe::check_nbe_with_env(&frozen, &env, &bad_decls, &opts)
                .result
                .is_err(),
            "Prop recursor with extra level_param must not eta-project non-Prop fields (threads={threads})"
        );
    }
}

/// spec 014 FR20: a malformed constant reference whose universe-level list is shorter (or longer)
/// than the constant's `level_params` — including inside a `Proj` or `App` where `type_of` calls
/// `const_type` before `check_v` runs `const_use` — must return a clean rejection instead of
/// panicking in `subst_level` (`index out of bounds`).
#[test]
fn const_with_fewer_universe_levels_is_rejected_without_panicking() {
    use slean_term::decl::{DefinitionSafety, DefinitionVal, ReducibilityHints};
    use slean_term::{BinderInfo, LevelId, LevelsId};

    let store = Store::new();
    let mut b = store.builder();
    let n_u = b.mk_name_str(NameId::ANONYMOUS, "u");
    let n_v = b.mk_name_str(NameId::ANONYMOUS, "v");
    let n_poly = b.mk_name_str(NameId::ANONYMOUS, "Poly");
    let n_s = b.mk_name_str(NameId::ANONYMOUS, "S");
    let n_bad1 = b.mk_name_str(NameId::ANONYMOUS, "bad_proj_short");
    let n_bad2 = b.mk_name_str(NameId::ANONYMOUS, "bad_app_short");
    let n_bad3 = b.mk_name_str(NameId::ANONYMOUS, "bad_long");

    let l0 = LevelId::ZERO;
    let l1 = b.mk_succ(l0);
    let lu = b.mk_param(n_u);
    let lv = b.mk_param(n_v);
    let sort_u = b.mk_sort(lu);
    let sort_v = b.mk_sort(lv);
    let prop = b.mk_sort(l0);
    let type0 = b.mk_sort(l1);

    // axiom Poly.{u, v} : Sort u -> Sort v
    let poly_ty = b.mk_pi(NameId::ANONYMOUS, sort_u, sort_v, BinderInfo::Default);
    let poly_decl = ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
        cval: ConstantVal {
            name: n_poly,
            level_params: vec![n_u, n_v],
            ty: poly_ty,
        },
        is_unsafe: false,
    }));

    // Constant reference with only 1 level instead of 2 (`us.len() == 1 < 2 == level_params.len()`),
    // wrapped in `Proj(S, 0, Poly.{0})` so `type_of` enters `const_type` directly before `const_use`.
    let ls_one = b.intern_levels(&[l0]);
    let ls_three = b.intern_levels(&[l0, l0, l0]);
    let poly_short = b.mk_const(n_poly, ls_one);
    let poly_long = b.mk_const(n_poly, ls_three);
    let proj_short = b.mk_proj(n_s, 0, poly_short);
    let app_short = b.mk_app(poly_short, prop);

    let bad_cases = [
        ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_bad1,
                level_params: vec![],
                ty: type0,
            },
            value: proj_short,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n_bad1],
        })),
        ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_bad2,
                level_params: vec![],
                ty: type0,
            },
            value: app_short,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n_bad2],
        })),
        ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: n_bad3,
                level_params: vec![],
                ty: type0,
            },
            value: poly_long,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![n_bad3],
        })),
    ];
    drop(b);
    let frozen = store.freeze();

    for bad in bad_cases {
        let decls = vec![poly_decl.clone(), bad];
        for threads in [1, 4] {
            let opts = CheckOptions {
                threads,
                ..CheckOptions::default()
            };
            let err = check_export_nbe(&frozen, &decls, &opts)
                .result
                .expect_err("mismatched universe level arity must be rejected without panicking");
            assert!(
                err.error
                    .msg
                    .contains("incorrect number of universe levels parameters"),
                "unexpected error message: {}",
                err.error.msg
            );
        }
    }
    let _ = LevelsId::EMPTY;
}

/// spec 014 FR20, FR79: `Worker::query(Query::Check)` skips universe-parameter scope checks
/// (`self.query`), so the memo tag it writes (in `check_v_miss`) is a
/// query's, which a declaration's check never accepts: a later `Worker::check` on the same worker
/// still rejects undefined universe parameters.
#[test]
fn query_check_does_not_poison_memo_checked_for_undef_uvar() {
    use slean_kernel::loader::{Loading, NoLoader};
    use slean_kernel::nbe::{Buffers, Query, QueryTerms, Worker};
    use slean_term::decl::{DefinitionSafety, DefinitionVal, ReducibilityHints};
    use slean_term::{BinderInfo, LevelId};

    let store = Store::new();
    let (decl_bad_ax, decl_bad_lam, sort_u_expr, lam_u_expr) = {
        let mut b = store.builder();
        let u_name = b.mk_name_str(NameId::ANONYMOUS, "u");
        let u_lvl = b.mk_param(u_name);
        let sort_u = b.mk_sort(u_lvl);
        let prop = b.mk_sort(LevelId::ZERO);
        let l1 = b.mk_succ(LevelId::ZERO);
        let type0 = b.mk_sort(l1);
        let lam_u = b.mk_lam(NameId::ANONYMOUS, sort_u, prop, BinderInfo::Default);
        let pi_u = b.mk_pi(NameId::ANONYMOUS, sort_u, type0, BinderInfo::Default);

        let ax_name = b.mk_name_str(NameId::ANONYMOUS, "bad_undef_u");
        let def_name = b.mk_name_str(NameId::ANONYMOUS, "bad_undef_u_lam");
        let decl_ax = ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name: ax_name,
                level_params: vec![],
                ty: sort_u,
            },
            is_unsafe: false,
        }));
        let decl_lam = ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
            cval: ConstantVal {
                name: def_name,
                level_params: vec![],
                ty: pi_u,
            },
            value: lam_u,
            hints: ReducibilityHints::Regular(1),
            safety: DefinitionSafety::Safe,
            all: vec![def_name],
        }));
        (decl_ax, decl_lam, sort_u, lam_u)
    };
    let frozen = store.freeze();
    let env = Env::new();
    let loading = Loading::new(NoLoader);
    let decls_ax = [decl_bad_ax.clone(), decl_bad_ax];
    let decls_lam = [decl_bad_lam.clone(), decl_bad_lam];

    // Control: fresh worker rejects undefined universe parameter 'u'.
    let mut w_ctrl: Worker<'_, false, false, NoLoader> =
        Worker::with_loader(&frozen, &env, Buffers::small(), &loading);
    assert!(w_ctrl.check(&decls_ax, 1).is_err());

    // After Query::Check on `Sort u` and `fun (_ : Sort u) => Prop`, the same Worker must still
    // reject declarations referencing undefined universe parameter 'u'.
    let mut w_atk: Worker<'_, false, false, NoLoader> =
        Worker::with_loader(&frozen, &env, Buffers::small(), &loading);
    assert!(
        w_atk
            .query(Query::Check, |_| QueryTerms {
                locals: vec![],
                args: vec![sort_u_expr],
                ..Default::default()
            })
            .is_ok()
    );
    assert!(
        w_atk
            .query(Query::Check, |_| QueryTerms {
                locals: vec![],
                args: vec![lam_u_expr],
                ..Default::default()
            })
            .is_ok()
    );
    assert!(
        w_atk.check(&decls_ax, 1).is_err(),
        "Query::Check must not poison Memo::checked for Sort u"
    );
    assert!(
        w_atk.check(&decls_lam, 1).is_err(),
        "Query::Check must not poison Memo::checked for lambda with Sort u domain"
    );
}

/// spec 014 FR29, FR79: a kernel query's check answers from its memo for a subterm it met
/// before, as a declaration's check does, under a tag of its own that a declaration's check never
/// accepts (`query_check_does_not_poison_memo_checked_for_undef_uvar`). `t₀ := Prop` and
/// `tₖ₊₁ := (fun (a b : Type) => a) tₖ tₖ`: the tree of `t₄₀` has 2^40 leaves and its DAG 41
/// nodes, so `Kernel.check` of it is done within a few thousand steps. Without the memo every
/// path was checked again (tests/elab_bench/cbv_decide.lean's proof: 1.3 s became a timeout).
#[test]
fn a_query_checks_each_shared_subterm_once() {
    use slean_kernel::loader::{Loading, NoLoader};
    use slean_kernel::nbe::{Buffers, Query, QueryTerms, Worker};
    use slean_term::{BinderInfo, LevelId};

    let store = Store::new();
    let t40 = {
        let mut b = store.builder();
        let prop = b.mk_sort(LevelId::ZERO);
        let l1 = b.mk_succ(LevelId::ZERO);
        let type0 = b.mk_sort(l1);
        let a = b.mk_bvar(1);
        let inner = b.mk_lam(NameId::ANONYMOUS, type0, a, BinderInfo::Default);
        let k = b.mk_lam(NameId::ANONYMOUS, type0, inner, BinderInfo::Default);
        let mut t = prop;
        for _ in 0..40 {
            let f = b.mk_app(k, t);
            t = b.mk_app(f, t);
        }
        t
    };
    let frozen = store.freeze();
    let env = Env::new();
    let loading = Loading::new(NoLoader);
    let mut w: Worker<'_, false, false, NoLoader> =
        Worker::with_loader(&frozen, &env, Buffers::small(), &loading);
    w.set_limits(slean_kernel::nbe::Limits {
        steps: Some(100_000),
        ..Default::default()
    });
    let r = w.query(Query::Check, |_| QueryTerms {
        locals: vec![],
        args: vec![t40],
        ..Default::default()
    });
    assert!(r.is_ok(), "Kernel.check of a 41-node DAG: {r:?}");
}

/// spec 014 FR20: an inductive type or constructor whose type contains a loose bound variable
/// must be rejected cleanly by `check_no_mvar_no_fvar`, matching stock Lean's kernel.
#[test]
fn inductive_with_loose_bvar_is_rejected() {
    use slean_kernel::loader::{Loading, NoLoader};
    use slean_kernel::nbe::inductive::{IndCtor, IndDecl, IndType};
    use slean_kernel::nbe::{Buffers, Worker};
    use slean_term::{BinderInfo, LevelId};

    let store = Store::new();
    let (n_bad, n_mk, bad_ty, good_ty, bad_ctor_ty) = {
        let mut b = store.builder();
        let n_bad = b.mk_name_str(NameId::ANONYMOUS, "BadLoose");
        let n_mk = b.mk_name_str(n_bad, "mk");
        let prop = b.mk_sort(LevelId::ZERO);
        let bv0 = b.mk_bvar(0);
        let bad_ty = b.mk_pi(NameId::ANONYMOUS, bv0, prop, BinderInfo::Default);
        let bad_ctor_ty = b.mk_pi(NameId::ANONYMOUS, bv0, bv0, BinderInfo::Default);
        (n_bad, n_mk, bad_ty, prop, bad_ctor_ty)
    };
    let frozen = store.freeze();
    let env = Env::new();
    let loading = Loading::new(NoLoader);

    let cases = [
        IndDecl {
            lparams: vec![],
            nparams: 0,
            types: vec![IndType {
                name: n_bad,
                ty: bad_ty,
                ctors: vec![],
            }],
            is_unsafe: false,
        },
        IndDecl {
            lparams: vec![],
            nparams: 0,
            types: vec![IndType {
                name: n_bad,
                ty: good_ty,
                ctors: vec![IndCtor {
                    name: n_mk,
                    ty: bad_ctor_ty,
                }],
            }],
            is_unsafe: false,
        },
    ];
    for decl in cases {
        let mut w: Worker<'_, true, false, NoLoader> =
            Worker::with_loader(&frozen, &env, Buffers::small(), &loading);
        let err = w
            .add_inductive_decoded(|_| decl)
            .expect_err("loose bvar in inductive declaration must be rejected");
        assert!(
            err.msg.contains("loose bound variable"),
            "unexpected error: {}",
            err.msg
        );
    }
}

/// spec 014 FR82: a kernel question carries as many terms as it asks of (`whnf` and `check` one,
/// `isDefEq` two); any other count is refused, never read past.
#[test]
fn a_kernel_question_with_the_wrong_number_of_terms_is_refused() {
    use slean_kernel::Failure;
    use slean_kernel::loader::{Loading, NoLoader};
    use slean_kernel::nbe::{Buffers, Query, QueryTerms, Worker};
    use slean_term::{ExprId, LevelId};

    let store = Store::new();
    let prop = store.builder().mk_sort(LevelId::ZERO);
    let frozen = store.freeze();
    let env = Env::new();
    let loading = Loading::new(NoLoader);
    let mut w: Worker<'_, false, false, NoLoader> =
        Worker::with_loader(&frozen, &env, Buffers::small(), &loading);
    let mut ask = |q: Query, args: Vec<ExprId>| {
        w.query(q, |_| QueryTerms {
            locals: vec![],
            args,
            ..Default::default()
        })
    };
    for (q, args) in [
        (Query::Whnf, vec![]),
        (Query::Whnf, vec![prop, prop]),
        (Query::Check, vec![]),
        (Query::IsDefEq, vec![prop]),
        (Query::IsDefEq, vec![prop, prop, prop]),
    ] {
        let n = args.len();
        let r = ask(q, args);
        assert!(
            r.as_ref().is_err_and(|e| e.failure == Failure::Reject),
            "{n} terms: {r:?}"
        );
    }
    assert!(ask(Query::Whnf, vec![prop]).is_ok());
    assert!(ask(Query::Check, vec![prop]).is_ok());
    assert!(ask(Query::IsDefEq, vec![prop, prop]).is_ok());
}

/// spec 002 FR38: `slean-kcheck --only NAME` picks the declaration of that name as Lean writes it: a name of one
/// component that holds a `.` is another constant than that of its parts, and a private declaration's name has
/// a number.
#[test]
fn a_declaration_is_found_by_the_name_lean_writes() {
    use slean_term::LevelId;
    let store = Store::new();
    let mut b = store.builder();
    let prop = b.mk_sort(LevelId::ZERO);
    let root = NameId::ANONYMOUS;
    let nat = b.mk_name_str(root, "Nat");
    let private = b.mk_name_str(root, "_private");
    let module = b.mk_name_str(private, "M");
    let zero = b.mk_name_num(module, 0);
    let names = [
        b.mk_name_str(root, "Nat.add"),
        b.mk_name_str(nat, "add"),
        b.mk_name_str(zero, "f"),
    ];
    let decls = names.map(|name| {
        ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
            cval: ConstantVal {
                name,
                level_params: vec![],
                ty: prop,
            },
            is_unsafe: false,
        }))
    });
    let frozen = store.freeze();
    let find = |name: &str| slean_kernel::find_decl(&frozen, &decls, name);
    assert_eq!(find("«Nat.add»"), Some(0));
    assert_eq!(find("Nat.add"), Some(1));
    assert_eq!(find("_private.M.0.f"), Some(2));
    for other in ["add", "f", "Nat", "M.0.f", "x.Nat.add", ""] {
        assert_eq!(find(other), None, "{other}");
    }
}
