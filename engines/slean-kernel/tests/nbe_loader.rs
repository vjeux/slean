//! The evaluation-based kernel with constants loaded on demand (spec 014 FR15): a worker
//! whose environment holds only the declaration it checks gets every other constant from
//! its loader, the way the kernel on `addDecl` decodes from Lean's environment only what a
//! check touches.
//!
//! The exports are `eta_struct_major.rs`'s: theorems about `And.rec`, its projections and
//! constructor, proved by `Eq.refl`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use slean_kernel::nbe::{Buffers, Worker};
use slean_kernel::{Env, EnvLoader, Failure, Loading};
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprId, ExprView, Local, NameId, Terms, TermsMut};

const AND: &str = include_str!("data/eta-struct-major-and.ndjson");
const AND_NO_WHNF: &str = include_str!("data/eta-struct-major-and-no-whnf.ndjson");

/// Serves the constants of `env`, their terms copied into the worker's overlay (as the kernel
/// on `addDecl` decodes Lean's), and records the names it was asked for. `refuse` has no
/// constant; loading `fail` fails. With `lazy`, definitions, theorems and opaque constants come
/// without their values, which it serves when asked (recording the names in `values`).
struct Copying<'e> {
    env: &'e Env,
    asked: RefCell<Vec<NameId>>,
    refuse: Option<NameId>,
    fail: Option<NameId>,
    lazy: bool,
    values: RefCell<Vec<NameId>>,
}

/// A copy of `e` in the overlay `l` (its leaves shared with the store).
fn copy(l: &mut Local<'_>, e: ExprId, memo: &mut HashMap<ExprId, ExprId>) -> ExprId {
    if e == ExprId::NONE {
        return e;
    }
    if let Some(&r) = memo.get(&e) {
        return r;
    }
    let r = match l.expr_view(e) {
        ExprView::App(f, a) => {
            let (f, a) = (copy(l, f, memo), copy(l, a, memo));
            l.mk_app(f, a)
        }
        ExprView::Lam(n, t, b, bi) => {
            let (t, b) = (copy(l, t, memo), copy(l, b, memo));
            l.mk_lam(n, t, b, bi)
        }
        ExprView::Pi(n, t, b, bi) => {
            let (t, b) = (copy(l, t, memo), copy(l, b, memo));
            l.mk_pi(n, t, b, bi)
        }
        ExprView::Let(n, t, v, b, nd) => {
            let (t, v, b) = (copy(l, t, memo), copy(l, v, memo), copy(l, b, memo));
            l.mk_let(n, t, v, b, nd)
        }
        ExprView::MData(m, x) => {
            let x = copy(l, x, memo);
            l.mk_mdata(m, x)
        }
        ExprView::Proj(s, i, x) => {
            let x = copy(l, x, memo);
            l.mk_proj(s, i, x)
        }
        _ => e,
    };
    memo.insert(e, r);
    r
}

impl EnvLoader for Copying<'_> {
    fn load(&self, name: NameId, local: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
        self.asked.borrow_mut().push(name);
        if self.fail == Some(name) {
            return Err("refused by the test".into());
        }
        if self.refuse == Some(name) {
            return Ok(None);
        }
        let Some(e) = self.env.get(name) else {
            return Ok(None);
        };
        let mut c = e.info.clone();
        let mut memo = HashMap::new();
        let mut m = |t: &mut ExprId| *t = copy(local, *t, &mut memo);
        match &mut c {
            ConstantInfo::Axiom(v) => m(&mut v.cval.ty),
            ConstantInfo::Defn(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Thm(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Opaque(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Quot(v) => m(&mut v.cval.ty),
            ConstantInfo::Induct(v) => m(&mut v.cval.ty),
            ConstantInfo::Ctor(v) => m(&mut v.cval.ty),
            ConstantInfo::Rec(v) => {
                m(&mut v.cval.ty);
                for r in &mut v.rules {
                    m(&mut r.rhs);
                }
            }
        }
        if self.lazy {
            match &mut c {
                ConstantInfo::Defn(v) => v.value = ExprId::NONE,
                ConstantInfo::Thm(v) => v.value = ExprId::NONE,
                ConstantInfo::Opaque(v) => v.value = ExprId::NONE,
                _ => {}
            }
        }
        Ok(Some(c))
    }

    fn value(&self, name: NameId, local: &mut Local<'_>) -> Result<ExprId, String> {
        self.values.borrow_mut().push(name);
        let v = self
            .env
            .get(name)
            .and_then(|e| e.info.value())
            .ok_or("no value")?;
        Ok(copy(local, v, &mut HashMap::new()))
    }
}

type Verdict = Result<(), (Failure, String)>;

/// The verdicts on the export's declarations (with `blocks`, its inductive blocks and quotient
/// package too, which its block checker checks): with every constant in the environment, and
/// with only the declaration's own there and the others from a loader (`refuse` and `fail` as
/// for [`Copying`]); and the names each loader was asked for.
fn verdicts(
    text: &'static str,
    refuse: Option<&'static str>,
    fail: Option<&'static str>,
    blocks: bool,
    lazy: bool,
) -> Vec<(Verdict, Verdict, Vec<NameId>, Vec<NameId>)> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let named = |s: Option<&str>| {
                s.map(|s| {
                    full.iter()
                        .map(|e| e.info.name())
                        .find(|&n| ex.store.name_to_string(n) == s)
                        .expect("a constant of the export")
                })
            };
            let (refuse, fail) = (named(refuse), named(fail));
            let mut out = Vec::new();
            for (k, d) in ex.decls.iter().enumerate() {
                let own = match d {
                    ExportDecl::Constant(ConstantInfo::Quot(_)) if !blocks => continue,
                    ExportDecl::Constant(c) => vec![c.clone()],
                    ExportDecl::Inductive { .. } if !blocks => continue,
                    ExportDecl::Inductive { types, ctors, recs } => {
                        let mut own: Vec<ConstantInfo> =
                            types.iter().cloned().map(ConstantInfo::Induct).collect();
                        own.extend(ctors.iter().cloned().map(ConstantInfo::Ctor));
                        own.extend(recs.iter().cloned().map(ConstantInfo::Rec));
                        own
                    }
                };
                let holding = Loading::new(slean_kernel::NoLoader);
                let mut w = Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
                w.set_stack_room(64 << 20);
                let want = w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg));
                let mut env = Env::new();
                for c in own {
                    env.add(c, k as u32);
                }
                let loading = Loading::new(Copying {
                    env: &full,
                    asked: RefCell::new(Vec::new()),
                    refuse,
                    fail,
                    lazy,
                    values: RefCell::new(Vec::new()),
                });
                let mut w = Worker::<true, false, Copying>::with_loader(
                    &ex.store,
                    &env,
                    Buffers::new(),
                    &loading,
                );
                w.set_stack_room(64 << 20);
                let got = w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg));
                let asked = loading.loader().asked.borrow().clone();
                let values = loading.loader().values.borrow().clone();
                out.push((want, got, asked, values));
            }
            out
        })
        .expect("spawn")
        .join()
        .expect("the check thread")
}

/// spec 014 FR15: a worker whose environment holds only the declaration it checks gets the
/// constants that declaration names from its loader, each asked for once, and gives the
/// verdicts of a worker whose environment holds them all: on its constants, and through its
/// block checker (which loads from the same loader) on its inductive blocks and quotient
/// package.
#[test]
fn a_loader_serves_the_constants_the_environment_lacks() {
    for text in [AND, AND_NO_WHNF] {
        let vs = verdicts(text, None, None, true, false);
        assert!(vs.iter().any(|(_, _, asked, _)| asked.len() > 4));
        for (want, got, asked, _) in vs {
            assert_eq!(want, Ok(()));
            assert_eq!(got, want);
            let distinct: HashSet<NameId> = asked.iter().copied().collect();
            assert_eq!(distinct.len(), asked.len(), "each name asked for once");
        }
    }
}

/// spec 014 FR15: a constant the loader does not have is unknown to the check, which rejects
/// the declaration as the environment's own lookup would; a constant the loader cannot load
/// leaves the check without a verdict (a decline).
#[test]
fn a_constant_the_loader_lacks_is_unknown_and_one_it_cannot_load_declines() {
    for (want, got, _, _) in verdicts(AND, Some("And"), None, false, false) {
        assert_eq!(want, Ok(()));
        let (failure, msg) = got.expect_err("And is unknown");
        assert_eq!(failure, Failure::Reject, "{msg}");
        assert!(msg.contains("unknown constant"), "{msg}");
    }
    for (want, got, _, _) in verdicts(AND, None, Some("And"), false, false) {
        assert_eq!(want, Ok(()));
        let (failure, msg) = got.expect_err("And cannot be loaded");
        assert_eq!(failure, Failure::Decline, "{msg}");
        assert!(msg.contains("could not be loaded"), "{msg}");
    }
}

/// spec 014 FR15: with a loader, an unsafe definition is checked loading what it names from the
/// loader, with the verdict of a full environment.
#[test]
fn an_unsafe_declaration_is_checked_with_a_loader() {
    for lazy in [false, true] {
        let (want, got, _) = unsafe_check(lazy);
        assert_eq!(want, Ok(()), "accepted with every constant");
        assert_eq!(got, want);
    }
}

/// The verdicts on `andConst` made unsafe: with every constant in the environment, and with the
/// others from a loader (`lazy` as for [`Copying`]); and the number of values asked for.
fn unsafe_check(lazy: bool) -> (Verdict, Verdict, usize) {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let mut ex = slean_olean::ndjson::read_bytes(AND_NO_WHNF.as_bytes(), 1)
                .expect("read the export");
            // `andConst`, which names `And`, made unsafe.
            let k = ex
                .decls
                .iter()
                .position(|d| {
                    matches!(d, ExportDecl::Constant(ConstantInfo::Defn(v))
                        if ex.store.name_to_string(v.cval.name) == "andConst")
                })
                .expect("andConst");
            let ExportDecl::Constant(ConstantInfo::Defn(v)) = &mut ex.decls[k] else {
                unreachable!()
            };
            v.safety = slean_term::decl::DefinitionSafety::Unsafe;
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let holding = Loading::new(slean_kernel::NoLoader);
            let mut w = Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
            w.set_stack_room(64 << 20);
            let want = w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg));
            let ExportDecl::Constant(c) = &ex.decls[k] else {
                unreachable!()
            };
            let mut env = Env::new();
            env.add(c.clone(), k as u32);
            let loading = Loading::new(Copying {
                env: &full,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy,
                values: RefCell::new(Vec::new()),
            });
            let mut w = Worker::<true, false, Copying>::with_loader(
                &ex.store,
                &env,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(64 << 20);
            let got = w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg));
            (want, got, loading.loader().values.borrow().len())
        })
        .expect("spawn")
        .join()
        .expect("the check thread")
}

/// spec 014 FR15: a constant the environment holds brings, from the loader, the constants its
/// record names that the environment lacks (a loader may have stored the record alone): with
/// `Eq` held without `Eq.refl`, the quotient package's check of `Eq` finds its constructor.
#[test]
fn a_held_inductive_brings_its_constructors_from_the_loader() {
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex = slean_olean::ndjson::read_bytes(AND.as_bytes(), 1).expect("read the export");
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let eq = full
                .iter()
                .find(|e| ex.store.name_to_string(e.info.name()) == "Eq")
                .expect("Eq")
                .info
                .clone();
            let holding = Loading::new(slean_kernel::NoLoader);
            let mut w = Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
            w.set_stack_room(64 << 20);
            let want = w.add_quot().map(|_| ()).map_err(|e| (e.failure, e.msg));
            let mut env = Env::new();
            env.add(eq, 0);
            let loading = Loading::new(Copying {
                env: &full,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: false,
                values: RefCell::new(Vec::new()),
            });
            let mut w = Worker::<true, false, Copying>::with_loader(
                &ex.store,
                &env,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(64 << 20);
            let got = w.add_quot().map(|_| ()).map_err(|e| (e.failure, e.msg));
            (want, got)
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
    let (want, got) = r;
    assert_eq!(want, Ok(()));
    assert_eq!(got, want);
}

/// `d` with its terms copied into the overlay `l`.
fn copy_decl(l: &mut Local<'_>, d: &ExportDecl) -> ExportDecl {
    let mut memo = HashMap::new();
    let mut m = |t: &mut ExprId| *t = copy(l, *t, &mut memo);
    let mut d = d.clone();
    match &mut d {
        ExportDecl::Constant(c) => match c {
            ConstantInfo::Axiom(v) => m(&mut v.cval.ty),
            ConstantInfo::Defn(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Thm(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Opaque(v) => {
                m(&mut v.cval.ty);
                m(&mut v.value);
            }
            ConstantInfo::Quot(v) => m(&mut v.cval.ty),
            ConstantInfo::Induct(v) => m(&mut v.cval.ty),
            ConstantInfo::Ctor(v) => m(&mut v.cval.ty),
            ConstantInfo::Rec(v) => {
                m(&mut v.cval.ty);
                for r in &mut v.rules {
                    m(&mut r.rhs);
                }
            }
        },
        ExportDecl::Inductive { types, ctors, recs } => {
            for t in types {
                m(&mut t.cval.ty);
            }
            for c in ctors {
                m(&mut c.cval.ty);
            }
            for r in recs {
                m(&mut r.cval.ty);
                for x in &mut r.rules {
                    m(&mut x.rhs);
                }
            }
        }
    }
    d
}

/// The verdict of `check_decoded` on every declaration of `text` (each at its order, entry 0
/// a copy of the first, never checked), decoded into the worker's overlay with nothing in
/// its environment and a loader that has nothing; and the number of times it decoded. The
/// first decoding leaves out the value of theorem `hole`, which the evaluation-based checker
/// then declines.
fn decoded_verdict(text: Vec<u8>, hole: Option<&'static str>) -> (Verdict, usize) {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || {
            let ex = slean_olean::ndjson::read_bytes(&text, 1).expect("read the export");
            let empty = Env::new();
            let loading = Loading::new(Copying {
                env: &empty,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: false,
                values: RefCell::new(Vec::new()),
            });
            let mut w = Worker::<true, false, Copying>::with_loader(
                &ex.store,
                &empty,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(512 << 20);
            let mut calls = 0;
            let r = w
                .check_decoded(|l| {
                    calls += 1;
                    let mut out = vec![copy_decl(l, &ex.decls[0])];
                    out.extend(ex.decls.iter().map(|d| copy_decl(l, d)));
                    if calls == 1 {
                        for d in &mut out {
                            if let ExportDecl::Constant(ConstantInfo::Thm(t)) = d
                                && Some(ex.store.name_to_string(t.cval.name).as_str()) == hole
                            {
                                t.value = ExprId::NONE;
                            }
                        }
                    }
                    out
                })
                .map_err(|e| (e.failure, e.msg));
            (r, calls)
        })
        .expect("spawn")
        .join()
        .expect("the check thread")
}

/// spec 014 FR15: a worker checks declarations decoded into its overlay for the check (the
/// kernel on `addDecl` keeps no declaration resident): each at its order, seen by the later
/// ones (own constants before the environment and the loader), inductive blocks by its block
/// checker from that checker's own decoded copy, with a full environment's verdicts.
#[test]
fn a_worker_checks_declarations_decoded_into_its_overlay() {
    for text in [AND, AND_NO_WHNF] {
        let (r, calls) = decoded_verdict(text.as_bytes().to_vec(), None);
        assert_eq!(r, Ok(()));
        // Once for the evaluation-based checker, once for its block checker (the inductive blocks).
        assert_eq!(calls, 2);
    }
}

/// spec 014 FR15: a declaration the evaluation-based checker declines (a theorem decoded without
/// its value) stops the check without a verdict: no second checker takes it (vjeux, Dec 17,
/// 2026), and nothing is decoded again for it.
#[test]
fn a_declined_declaration_stops_the_check_without_a_verdict() {
    let (r, calls) = decoded_verdict(AND.as_bytes().to_vec(), Some("And.left"));
    assert!(matches!(&r, Err((Failure::Decline, _))), "{r:?}");
    // The evaluation-based checker's copy and its block checker's (`And`'s block), none after the
    // decline.
    assert_eq!(calls, 2);
}

/// spec 014 FR15: a loader may return definitions, theorems and opaque constants without
/// their values; the worker (and its block checker) asks for a value only when a check
/// unfolds the constant, once a session, and gives the verdicts of a full environment. A
/// check that only needs a constant's type never asks for its value.
#[test]
fn a_loader_serves_definition_values_when_a_check_unfolds_them() {
    let (mut loaded_defs, mut asked_values) = (0, 0);
    for text in [AND, AND_NO_WHNF] {
        let ex = slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
        let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
        let has_value = |n: &NameId| full.get(*n).is_some_and(|e| e.info.value().is_some());
        for (want, got, asked, values) in verdicts(text, None, None, true, true) {
            assert_eq!(want, Ok(()));
            assert_eq!(got, want);
            let distinct: HashSet<NameId> = values.iter().copied().collect();
            assert_eq!(distinct.len(), values.len(), "each value asked for once");
            assert!(
                values.iter().all(|n| asked.contains(n)),
                "values of loaded constants"
            );
            loaded_defs += asked.iter().filter(|n| has_value(n)).count();
            asked_values += values.len();
        }
    }
    assert!(asked_values > 0, "some check unfolds a loaded definition");
    assert!(
        asked_values < loaded_defs,
        "some loaded definition is never unfolded ({asked_values} of {loaded_defs})"
    );
}

/// spec 014 FR15: a value the loader cannot serve leaves the check without a verdict.
#[test]
fn a_value_the_loader_cannot_serve_declines() {
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex = slean_olean::ndjson::read_bytes(AND_NO_WHNF.as_bytes(), 1)
                .expect("read the export");
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let (k, c) = ex
                .decls
                .iter()
                .enumerate()
                .find_map(|(k, d)| match d {
                    ExportDecl::Constant(c @ ConstantInfo::Thm(t))
                        if ex.store.name_to_string(t.cval.name) == "andMajorNoWhnf" =>
                    {
                        Some((k, c.clone()))
                    }
                    _ => None,
                })
                .expect("andMajorNoWhnf");
            let mut env = Env::new();
            env.add(c, k as u32);
            // Values are left out and the loader has none to give.
            struct NoValues<'e>(Copying<'e>);
            impl EnvLoader for NoValues<'_> {
                fn load(
                    &self,
                    name: NameId,
                    local: &mut Local<'_>,
                ) -> Result<Option<ConstantInfo>, String> {
                    self.0.load(name, local)
                }
            }
            let loading = Loading::new(NoValues(Copying {
                env: &full,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: true,
                values: RefCell::new(Vec::new()),
            }));
            let mut w = Worker::<true, false, NoValues>::with_loader(
                &ex.store,
                &env,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(64 << 20);
            w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg))
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
    let (failure, msg) =
        r.expect_err("andMajorNoWhnf unfolds definitions whose values are missing");
    assert_eq!(failure, Failure::Decline, "{msg}");
}

/// spec 014 FR15: a worker with a loader that leaves values out asks for a value when it unfolds
/// the constant (here every constant declaration of both exports), with the verdicts of a full
/// environment.
#[test]
fn a_worker_loads_values_when_it_unfolds() {
    let mut asked_values = 0;
    for text in [AND, AND_NO_WHNF] {
        let (verdicts, values) = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let ex =
                    slean_olean::ndjson::read_bytes(text.as_bytes(), 1).expect("read the export");
                let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
                let mut out = Vec::new();
                let mut values = 0;
                for (k, d) in ex.decls.iter().enumerate() {
                    let ExportDecl::Constant(c) = d else {
                        continue;
                    };
                    if matches!(c, ConstantInfo::Quot(_)) {
                        continue;
                    }
                    let holding = Loading::new(slean_kernel::NoLoader);
                    let mut w =
                        Worker::<true>::with_loader(&ex.store, &full, Buffers::new(), &holding);
                    w.set_stack_room(64 << 20);
                    let want = w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg));
                    let mut env = Env::new();
                    env.add(c.clone(), k as u32);
                    let loading = Loading::new(Copying {
                        env: &full,
                        asked: RefCell::new(Vec::new()),
                        refuse: None,
                        fail: None,
                        lazy: true,
                        values: RefCell::new(Vec::new()),
                    });
                    let mut w = Worker::<true, false, Copying>::with_loader(
                        &ex.store,
                        &env,
                        Buffers::new(),
                        &loading,
                    );
                    w.set_stack_room(64 << 20);
                    let got = w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg));
                    values += loading.loader().values.borrow().len();
                    out.push((want, got));
                }
                (out, values)
            })
            .expect("spawn")
            .join()
            .expect("the check thread");
        for (want, got) in verdicts {
            assert_eq!(want, Ok(()));
            assert_eq!(got, want);
        }
        asked_values += values;
    }
    assert!(asked_values > 0, "a check unfolds some loaded definition");
}

/// `And`'s block of the `AND` export as Lean's elaborator gives it to the kernel (an
/// `inductive_decl`), its terms copied into the overlay `l`; with `break_ctor`, its constructor's
/// type ill-typed (`And a b` applied to one more argument).
fn and_block(
    l: &mut Local<'_>,
    ex: &slean_olean::ndjson::Export,
    k: usize,
    break_ctor: bool,
) -> slean_kernel::nbe::inductive::IndDecl {
    use slean_kernel::nbe::inductive::{IndCtor, IndDecl, IndType};
    let ExportDecl::Inductive {
        types: ind_types,
        ctors,
        ..
    } = &ex.decls[k]
    else {
        unreachable!()
    };
    let mut memo = HashMap::new();
    let types = ind_types
        .iter()
        .map(|t| IndType {
            name: t.cval.name,
            ty: copy(l, t.cval.ty, &mut memo),
            is_impredicative: t.is_impredicative,
            is_k: t.is_k,
            has_projections: t.has_projections,
            has_eta: t.has_eta,
            has_large_elim: t.has_large_elim,
            ctors: t
                .ctors
                .iter()
                .map(|&cn| {
                    let c = ctors
                        .iter()
                        .find(|c| c.cval.name == cn)
                        .expect("a constructor");
                    let mut ty = copy(l, c.cval.ty, &mut memo);
                    if break_ctor {
                        // The innermost result, applied to one more argument.
                        let mut binders = Vec::new();
                        while let ExprView::Pi(n, d, b, bi) = l.expr_view(ty) {
                            binders.push((n, d, bi));
                            ty = b;
                        }
                        let extra = l.mk_bvar(0);
                        ty = l.mk_app(ty, extra);
                        for (n, d, bi) in binders.into_iter().rev() {
                            ty = l.mk_pi(n, d, ty, bi);
                        }
                    }
                    IndCtor { name: cn, ty }
                })
                .collect(),
        })
        .collect();
    let first = &ind_types[0];
    IndDecl {
        lparams: first.cval.level_params.clone(),
        nparams: first.num_params,
        types,
        is_unsafe: false,
    }
}

/// spec 014 FR9: Lean's `add_inductive` on a worker with a loader (the kernel on `addDecl`): the
/// block is decoded into the overlay of the worker's block checker, which builds what it generates
/// on the evaluation-based kernel. `And`'s block, out of the environment: the export's constants
/// generated; its constructor made ill-typed, rejected with Lean's exception.
#[test]
fn a_worker_adds_an_inductive_block_its_evaluation_based_checker_decides() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex = slean_olean::ndjson::read_bytes(AND.as_bytes(), 1).expect("read the export");
            let k = ex
                .decls
                .iter()
                .position(|d| {
                    matches!(d, ExportDecl::Inductive { types, .. }
                        if ex.store.name_to_string(types[0].cval.name) == "And")
                })
                .expect("And's block");
            let others: Vec<ExportDecl> = ex
                .decls
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != k)
                .map(|(_, d)| d.clone())
                .collect();
            let env = slean_kernel::build_env(&ex.store, &others).expect("the environment");
            let loader = || Copying {
                env: &env,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
                lazy: false,
                values: RefCell::new(Vec::new()),
            };
            let empty = Env::new();
            for break_ctor in [false, true] {
                let loading = Loading::new(loader());
                let mut w = Worker::<true, false, Copying>::with_loader(
                    &ex.store,
                    &empty,
                    Buffers::new(),
                    &loading,
                );
                w.set_stack_room(64 << 20);
                let got = w.add_inductive_decoded(|l| and_block(l, &ex, k, break_ctor));
                if break_ctor {
                    let got = got.expect_err("rejected");
                    assert_eq!(got.failure, Failure::Reject);
                    assert!(got.detail.is_some(), "Lean's exception: {}", got.msg);
                } else {
                    let got = got.expect("accepted");
                    let st = w.block_terms();
                    let names: Vec<String> =
                        got.iter().map(|c| st.name_to_string(c.name())).collect();
                    assert_eq!(names, vec!["And", "And.intro", "And.rec"]);
                }
            }
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
}
