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
/// constant; loading `fail` fails.
struct Copying<'e> {
    env: &'e Env,
    asked: RefCell<Vec<NameId>>,
    refuse: Option<NameId>,
    fail: Option<NameId>,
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
        Ok(Some(c))
    }
}

type Verdict = Result<(), (Failure, String)>;

/// The verdicts on the export's declarations (with `blocks`, its inductive blocks and quotient
/// package too, which the reference port checks): with every constant in the environment, and
/// with only the declaration's own there and the others from a loader (`refuse` and `fail` as
/// for [`Copying`]); and the names each loader was asked for.
fn verdicts(
    text: &'static str,
    refuse: Option<&'static str>,
    fail: Option<&'static str>,
    blocks: bool,
) -> Vec<(Verdict, Verdict, Vec<NameId>)> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let ex = slean_export::read_bytes(text.as_bytes(), 1).expect("read the export");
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
                let mut w = Worker::<true>::new(&ex.store, &full);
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
                out.push((want, got, asked));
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
/// reference port (which loads from the same loader) on its inductive blocks and quotient
/// package.
#[test]
fn a_loader_serves_the_constants_the_environment_lacks() {
    for text in [AND, AND_NO_WHNF] {
        let vs = verdicts(text, None, None, true);
        assert!(vs.iter().any(|(_, _, asked)| asked.len() > 4));
        for (want, got, asked) in vs {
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
    for (want, got, _) in verdicts(AND, Some("And"), None, false) {
        assert_eq!(want, Ok(()));
        let (failure, msg) = got.expect_err("And is unknown");
        assert_eq!(failure, Failure::Reject, "{msg}");
        assert!(msg.contains("unknown constant"), "{msg}");
    }
    for (want, got, _) in verdicts(AND, None, Some("And"), false) {
        assert_eq!(want, Ok(()));
        let (failure, msg) = got.expect_err("And cannot be loaded");
        assert_eq!(failure, Failure::Decline, "{msg}");
        assert!(msg.contains("could not be loaded"), "{msg}");
    }
}

/// spec 014 FR15: with a loader, a declaration the evaluation-based checker leaves to the
/// reference port (here an unsafe definition) is checked by the port, which loads what it
/// names from the same loader, with the verdict of a full environment.
#[test]
fn a_declaration_for_the_reference_port_is_checked_with_a_loader() {
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let mut ex =
                slean_export::read_bytes(AND_NO_WHNF.as_bytes(), 1).expect("read the export");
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
            let mut w = Worker::<true>::new(&ex.store, &full);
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
            });
            let mut w = Worker::<true, false, Copying>::with_loader(
                &ex.store,
                &env,
                Buffers::new(),
                &loading,
            );
            w.set_stack_room(64 << 20);
            let got = w.check(&ex.decls, k).map_err(|e| (e.failure, e.msg));
            (want, got)
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
    let (want, got) = r;
    assert_eq!(
        want,
        Ok(()),
        "the reference port accepts it with every constant"
    );
    assert_eq!(got, want);
}

/// spec 014 FR15: a constant the environment holds brings, from the loader, the constants its
/// record names that the environment lacks (a loader may have stored the record alone): with
/// `Eq` held without `Eq.refl`, the quotient package's check of `Eq` finds its constructor.
#[test]
fn a_held_inductive_brings_its_constructors_from_the_loader() {
    let r = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let ex = slean_export::read_bytes(AND.as_bytes(), 1).expect("read the export");
            let full = slean_kernel::build_env(&ex.store, &ex.decls).expect("the environment");
            let eq = full
                .iter()
                .find(|e| ex.store.name_to_string(e.info.name()) == "Eq")
                .expect("Eq")
                .info
                .clone();
            let mut tc = slean_kernel::Checker::new(&ex.store, &full);
            tc.set_stack_room(64 << 20);
            let want = tc.add_quot().map(|_| ()).map_err(|e| (e.failure, e.msg));
            let mut env = Env::new();
            env.add(eq, 0);
            let loading = Loading::new(Copying {
                env: &full,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
            });
            let mut tc = slean_kernel::Checker::with_loader(&ex.store, &env, &loading);
            tc.set_stack_room(64 << 20);
            let got = tc.add_quot().map(|_| ()).map_err(|e| (e.failure, e.msg));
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
            let ex = slean_export::read_bytes(&text, 1).expect("read the export");
            let empty = Env::new();
            let loading = Loading::new(Copying {
                env: &empty,
                asked: RefCell::new(Vec::new()),
                refuse: None,
                fail: None,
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
/// ones (own constants before the environment and the loader), inductive blocks and unsafe
/// definitions by its reference port from that port's own decoded copy, with a full
/// environment's verdicts.
#[test]
fn a_worker_checks_declarations_decoded_into_its_overlay() {
    for text in [AND, AND_NO_WHNF] {
        let (r, calls) = decoded_verdict(text.as_bytes().to_vec(), None);
        assert_eq!(r, Ok(()));
        // Once for the evaluation-based checker, once for the port (the inductive blocks).
        assert_eq!(calls, 2);
    }
}

/// spec 014 FR15: a declaration the evaluation-based checker declines ends its session, and the
/// decoded terms with it: the reference port checks it from its own copy, and the worker
/// decodes again before checking the next declaration, which names the earlier ones.
#[test]
fn a_worker_decodes_again_after_a_declined_declaration() {
    let (r, calls) = decoded_verdict(AND.as_bytes().to_vec(), Some("And.left"));
    assert_eq!(r, Ok(()));
    // The evaluation-based checker's copy, the port's (`And.left` with its value), and the
    // evaluation-based checker's again after the session `And.left` ended.
    assert_eq!(calls, 3);
}
