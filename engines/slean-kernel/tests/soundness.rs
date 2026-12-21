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

/// A partial definition whose `all` names an axiom: `all` is not the kernel's (Lean's replay
/// adds each definition alone), so its other names are not of the definition's block.
/// Mathlib's `compile_inductive` gives its partial definitions their inductive types' `all`
/// (`PSum.rec._@.Mathlib.Util.CompileInductive…`), which made `leanchecker` replay all of
/// a Mathlib closure on the reference.
const ALL_NAMES_AN_AXIOM: &str = concat!(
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
                w.check_decoded(|_| {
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
    let anon = "{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":0,\"type\":0}}\n";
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

/// spec 014 FR17, FR20: argument-relevance masks for overlay (`LOCAL_BIT`) constants must not
/// survive a session reset that clears the overlay's names; otherwise a later session's constant
/// reusing the same local `NameId` inherits an irrelevant-argument mask (0) and accepts
/// `BoxMk 0 = BoxMk 1 := Eq.refl (BoxMk 0)`.
#[test]
fn overlay_arg_masks_do_not_survive_a_session_reset() {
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
            is_impredicative: false,
            is_k: false,
            has_projections: false,
            has_eta: false,
            has_large_elim: true,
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
            is_impredicative: true,
            is_k: true,
            has_projections: false,
            has_eta: false,
            has_large_elim: true,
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
    let r1 = w.check_decoded(|local| {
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
        // Force enough local levels (`>= LEVEL_KEEP`) so `reset()` clears the overlay's name table.
        let mut lv = l1;
        for _ in 0..((1 << 20) + 1) {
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
    let r2 = w.check_decoded(|local| {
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
        "stale arg_mask leaked across session reset and accepted `BoxMk 0 = BoxMk 1`"
    );
}

/// spec 014 FR20, FR23: kept values of closed constants (`Buffers::keep_closed_values`) must not
/// key on overlay (`LOCAL_BIT`) `NameId`s or `LevelsId`s; otherwise a later worker reusing the
/// same overlay `LevelsId` for different universe arguments (e.g. `poly.{1, 3}` reusing
/// `poly.{0, 2}`'s local `LevelsId`) receives `Sort 0 (Prop)` instead of `Sort 1 (Type 0)` and
/// accepts `∀ (P : poly.{1, 3}) (a b : P), Eq.{0} P a b := fun _ a _ => Eq.refl.{0} P a`.
#[test]
fn closed_values_do_not_cache_overlay_levels() {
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
            is_impredicative: false,
            is_k: false,
            has_projections: false,
            has_eta: false,
            has_large_elim: true,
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
            is_impredicative: true,
            is_k: true,
            has_projections: false,
            has_eta: false,
            has_large_elim: true,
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
                let mut bufs = Buffers::small();
                bufs.keep_closed_values();

                // Session 1: valid theorem over `poly.{0, 2}` (overlay `LevelsId(LOCAL_BIT | 0)`).
                let mut ls_s1 = LevelsId::EMPTY;
                let bufs = {
                    let mut w: Worker<'_, true, false, SerialLoader> =
                        Worker::with_loader(&frozen, &env, bufs, &loading);
                    w.set_stack_room(64 << 20);
                    let r1 = w.check_decoded(|local| {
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
                    w.check_decoded(|local| {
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
                    "stale ClosedValues entry keyed by overlay LevelsId accepted `∀ (P : Type 0) (a b : P), a = b`"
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
