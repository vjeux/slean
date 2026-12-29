//! A check of many declarations on any number of threads (spec 014 FR4): its verdict is the file's
//! first wrong declaration, whichever thread finds what first, and it waits for no check of a later
//! one. Each file is over the axioms `T : Type`, `t : T`, `f : T → T → T`, `g h : T → T`, `Q : T → T →
//! Prop` and `q : (x y : T) → Q x y`.

use std::sync::{Arc, mpsc};
use std::time::Duration;

use slean_kernel::error::Detail;
use slean_kernel::nbe::check_export_nbe;
use slean_kernel::{CheckOptions, CheckReport, Failure, TheoremSource, TheoremValues};
use slean_term::decl::{
    AxiomVal, ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ExportDecl,
    ReducibilityHints, TheoremVal,
};
use slean_term::{
    BinderInfo, ExprId, Frozen, LevelId, LevelsId, Local, NameId, Store, Terms as _, TermsMut,
};

/// The threads each file is checked on.
const THREADS: [usize; 5] = [1, 2, 4, 16, 64];

/// A check of `2^60` comparisons, which nobody sees the end of.
const ENDLESS: usize = 60;

/// A file being written.
struct File {
    store: Store,
    decls: Vec<ExportDecl>,
}

impl File {
    /// The axioms, and the definitions `a_i x := f (a_(i-1) (g x)) (a_(i-1) (h x))` with `a_0 x := x`,
    /// and the same as `b_i`, for `i <= depth`: to find `a_i t` and `b_i t` equal takes `2^i`
    /// comparisons.
    fn new(depth: usize) -> File {
        let mut s = File {
            store: Store::new(),
            decls: Vec::new(),
        };
        let one = s.store.builder().mk_succ(LevelId::ZERO);
        let ty = s.store.builder().mk_sort(one);
        let prop = s.store.builder().mk_sort(LevelId::ZERO);
        s.axiom("T", ty);
        let t = s.app("T", &[]);
        let unary = s.arrow(t, t);
        s.axiom("t", t);
        s.axiom("f", s.arrow(t, unary));
        s.axiom("g", unary);
        s.axiom("h", unary);
        s.axiom("Q", s.arrow(t, s.arrow(t, prop)));
        let holds = s.app("Q", &[s.bvar(1), s.bvar(0)]);
        s.axiom("q", s.arrow(t, s.arrow(t, holds)));
        for k in ["a", "b"] {
            for i in 0..=depth {
                let x = s.bvar(0);
                let body = if i == 0 {
                    x
                } else {
                    let below = format!("{k}_{}", i - 1);
                    let l = s.app(&below, &[s.app("g", &[x])]);
                    let r = s.app(&below, &[s.app("h", &[x])]);
                    s.app("f", &[l, r])
                };
                let value = (s.store.builder()).mk_lam(s.name("x"), t, body, BinderInfo::Default);
                let cval = s.cval(&format!("{k}_{i}"), unary);
                s.add(ConstantInfo::Defn(DefinitionVal {
                    all: vec![cval.name],
                    cval,
                    value,
                    hints: ReducibilityHints::Regular(i as u32 + 1),
                    safety: DefinitionSafety::Safe,
                }));
            }
        }
        s
    }

    fn name(&self, n: &str) -> NameId {
        (self.store.builder()).mk_name_str(NameId::ANONYMOUS, n)
    }

    fn bvar(&self, i: u32) -> ExprId {
        self.store.builder().mk_bvar(i)
    }

    /// The constant `n` applied to `args`.
    fn app(&self, n: &str, args: &[ExprId]) -> ExprId {
        let name = self.name(n);
        let mut b = self.store.builder();
        let c = b.mk_const(name, LevelsId::EMPTY);
        args.iter().fold(c, |f, &a| b.mk_app(f, a))
    }

    fn arrow(&self, a: ExprId, b: ExprId) -> ExprId {
        let x = self.name("x");
        (self.store.builder()).mk_pi(x, a, b, BinderInfo::Default)
    }

    fn cval(&self, n: &str, ty: ExprId) -> ConstantVal {
        ConstantVal {
            name: self.name(n),
            level_params: Vec::new(),
            ty,
        }
    }

    /// Its place in the file.
    fn add(&mut self, c: ConstantInfo) -> usize {
        self.decls.push(ExportDecl::Constant(c));
        self.decls.len() - 1
    }

    fn axiom(&mut self, n: &str, ty: ExprId) {
        let cval = self.cval(n, ty);
        self.add(ConstantInfo::Axiom(AxiomVal {
            cval,
            is_unsafe: false,
        }));
    }

    /// `theorem n : Q x y := value`.
    fn theorem(&mut self, n: &str, [x, y]: [ExprId; 2], value: ExprId) -> usize {
        let cval = self.cval(n, self.app("Q", &[x, y]));
        self.add(ConstantInfo::Thm(TheoremVal {
            all: vec![cval.name],
            cval,
            value,
        }))
    }

    /// A theorem whose check compares the statement's `a_depth t` with the proof's `b_depth t`, and
    /// then its `t` with the proof's: `t` when it is `right`, else `g t`.
    fn compare(&mut self, n: &str, depth: usize, right: bool) -> usize {
        let t = self.app("t", &[]);
        let a = self.app(&format!("a_{depth}"), &[t]);
        let b = self.app(&format!("b_{depth}"), &[t]);
        let first = if right { t } else { self.app("g", &[t]) };
        self.theorem(n, [t, a], self.app("q", &[first, b]))
    }

    fn done(self) -> Arc<(Frozen, Vec<ExportDecl>)> {
        Arc::new((self.store.freeze(), self.decls))
    }
}

/// The check of `file` with `opts`, which must end.
fn check(file: &Arc<(Frozen, Vec<ExportDecl>)>, opts: CheckOptions) -> CheckReport {
    let (tx, rx) = mpsc::channel();
    let (file, threads) = (file.clone(), opts.threads);
    std::thread::spawn(move || tx.send(check_export_nbe(&file.0, &file.1, &opts)).ok());
    rx.recv_timeout(Duration::from_secs(120))
        .unwrap_or_else(|_| panic!("{threads} threads: the check does not end"))
}

fn on(threads: usize) -> CheckOptions {
    CheckOptions {
        threads,
        ..CheckOptions::default()
    }
}

/// The places of the declarations a check refused, its verdict's last.
fn refused(r: &CheckReport) -> Vec<usize> {
    if let Err(e) = &r.result {
        assert_eq!(e.error.failure(), Failure::Reject, "{e:?}");
        assert_eq!(Some(e.decl), r.errors.last().map(|e| e.decl), "{r:?}");
    }
    r.errors.iter().map(|e| e.decl).collect()
}

/// spec 014 FR4: of several wrong declarations the first of the file is the verdict, and the only one
/// reported, though its check takes long and other threads find later ones at once. A theorem that
/// uses a wrong one, right by itself, changes nothing.
#[test]
fn the_first_wrong_declaration_of_the_file_is_the_verdict() {
    for first_is_wrong in [true, false] {
        let mut s = File::new(12);
        let mut wrong = Vec::new();
        for i in 0..300 {
            match i {
                40 => {
                    let k = s.compare("slow", 12, !first_is_wrong);
                    wrong.extend(first_is_wrong.then_some(k));
                }
                41 | 90 | 290 => wrong.push(s.compare(&format!("quick{i}"), 0, false)),
                42 => {
                    let t = s.app("t", &[]);
                    s.theorem("uses", [t, s.app("a_0", &[t])], s.app("quick41", &[]));
                }
                _ => {
                    s.compare(&format!("right{i}"), i % 4, true);
                }
            }
        }
        let file = s.done();
        for threads in THREADS {
            for _ in 0..4 {
                let r = check(&file, on(threads));
                assert_eq!(refused(&r), wrong[..1], "{threads} threads");
            }
        }
        // Every one, when asked to go on.
        let all = check(
            &file,
            CheckOptions {
                keep_going: true,
                ..on(4)
            },
        );
        let found: Vec<usize> = all.errors.iter().map(|e| e.decl).collect();
        assert_eq!(found, wrong);
    }
}

/// spec 014 FR4: no check of a declaration after a wrong one is waited for, not even when it would
/// never end, wherever the wrong one is and also when an earlier declaration still keeps a thread
/// busy.
#[test]
fn a_wrong_declaration_ends_the_checks_after_it() {
    for before in [0, 20] {
        let mut s = File::new(ENDLESS);
        for i in 0..before {
            s.compare(&format!("before{i}"), 9, true);
        }
        s.compare("busy", 13, true);
        let wrong = s.compare("wrong", 8, false);
        for i in 0..80 {
            s.compare(&format!("endless{i}"), ENDLESS, true);
        }
        let file = s.done();
        for threads in THREADS {
            let r = check(&file, on(threads));
            assert_eq!(refused(&r), [wrong], "{before} before, {threads} threads");
        }
    }
}

/// spec 014 FR4: a run that's to report every failure goes on after a wrong declaration, but not with what rests on it, which might never end:
/// neither with what names it, nor with what names that, nor with what a proof alone names; also when it's found wrong only after 2^13 comparisons,
/// while others that rest on it are under way or were refused already. A wrong one that has nothing to do with it is reported. But nothing is said of
/// any declaration after a constant that the kernel asks for by itself, if that one rests on a wrong one. The report names each of which nothing is said.
#[test]
fn what_rests_on_a_wrong_declaration_is_not_checked() {
    for (by_another, takes) in [("by_another", 0), ("by_another", 12), ("Nat.add", 0)] {
        let mut s = File::new(12);
        let t = s.app("t", &[]);
        let gt = s.app("g", &[t]);
        let of_t = s.app("T", &[]);
        let let_ = |s: &File, ty: ExprId, value: ExprId, body: ExprId| {
            let x = s.name("x");
            s.store.builder().mk_let(x, ty, value, body, false)
        };
        // let x : Q t (a_i t) := q (g t) (b_i t); (fun x : T => x x) (fun x : T => x x)
        let value = {
            let x = s.bvar(0);
            let xx = s.store.builder().mk_app(x, x);
            let name = s.name("x");
            let twice = (s.store.builder()).mk_lam(name, of_t, xx, BinderInfo::Default);
            let endless = s.store.builder().mk_app(twice, twice);
            let [a, b] = ["a", "b"].map(|k| s.app(&format!("{k}_{takes}"), &[t]));
            let_(&s, s.app("Q", &[t, a]), s.app("q", &[gt, b]), endless)
        };
        let def = |s: &mut File, n: &str, value: ExprId| {
            let name = s.store.builder().mk_name_from_dotted(n);
            let k = s.add(ConstantInfo::Defn(DefinitionVal {
                cval: ConstantVal {
                    name,
                    level_params: Vec::new(),
                    ty: of_t,
                },
                value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![name],
            }));
            (k, s.store.builder().mk_const(name, LevelsId::EMPTY))
        };
        let (first, wrong) = def(&mut s, "wrong", value);
        let (_, another) = def(&mut s, by_another, wrong);
        let rfl = s.app("q", &[t, t]);
        let mut rest = vec![first + 1];
        for i in 0..40 {
            let on = if i % 2 == 0 { wrong } else { another };
            // (to compare it with `t` it's unfolded)
            rest.push(s.theorem(&format!("rests{i}"), [t, on], rfl));
            let by_proof = let_(&s, s.app("Q", &[t, on]), rfl, rfl);
            rest.push(s.theorem(&format!("rests_by_its_proof{i}"), [t, t], by_proof));
            // (refused without a look at it)
            let refused = let_(&s, s.app("Q", &[gt, on]), s.app("q", &[t, on]), rfl);
            rest.push(s.theorem(&format!("rests_and_is_wrong{i}"), [t, t], refused));
            s.compare(&format!("right{i}"), i % 4, true);
        }
        let other = s.compare("other", 0, false);
        if by_another == "Nat.add" {
            rest = (first + 1..=other).collect();
        }
        let file = s.done();
        // One that an earlier run didn't accept isn't looked at, and neither is what rests on it.
        let after: Vec<usize> = (first + 1..=other).collect();
        for (only, not_accepted, mut all) in [
            (None, vec![], vec![first]),
            (Some(after), vec![first], vec![]),
        ] {
            if by_another != "Nat.add" {
                all.push(other);
            } else if all.is_empty() {
                // (a run that didn't look at all of them doesn't accept)
                all.push(0);
            }
            for threads in THREADS {
                let opts = CheckOptions {
                    keep_going: true,
                    only: only.clone(),
                    not_accepted: not_accepted.clone(),
                    ..on(threads)
                };
                let r = check(&file, opts);
                let found: Vec<usize> = r.errors.iter().map(|e| e.decl).collect();
                assert_eq!(
                    found, all,
                    "{by_another} {takes}, {threads}: {:?}",
                    r.errors
                );
                assert_eq!(r.left_out, rest, "{by_another} {takes}, {threads}");
            }
        }
    }
}

/// spec 014 FR4: a declaration knows only the constants before it: one that names a later one is
/// refused on any number of threads, also when other threads have checked the later one.
#[test]
fn a_later_constant_is_unknown_on_any_number_of_threads() {
    let mut s = File::new(0);
    let t = s.app("t", &[]);
    let late = s.app("late", &[]);
    for i in 0..300 {
        s.compare(&format!("before{i}"), 0, true);
    }
    let early = s.theorem("early", [t, t], late);
    s.theorem("late", [t, t], s.app("q", &[t, t]));
    for i in 0..300 {
        s.compare(&format!("after{i}"), 0, true);
    }
    let file = s.done();
    for threads in THREADS {
        for _ in 0..4 {
            let r = check(&file, on(threads));
            assert_eq!(refused(&r), [early], "{threads} threads");
            let held = r.errors[0].error.held().map(|x| x.detail);
            let Some(Detail::UnknownConstant(n)) = held else {
                panic!("{:?}", r.errors[0]);
            };
            assert_eq!(file.0.name_to_string(n), "late");
        }
    }
}

/// spec 014 FR4: every right file is accepted, on any number of threads.
#[test]
fn a_right_file_is_accepted_on_any_number_of_threads() {
    let mut s = File::new(10);
    for i in 0..400 {
        s.compare(&format!("right{i}"), i % 11, true);
    }
    let file = s.done();
    for threads in THREADS {
        let r = check(&file, on(threads));
        assert!(r.result.is_ok(), "{threads} threads: {:?}", r.result);
    }
}

/// spec 014 FR4: a check that panics gives no verdict, under its declaration's name, and the run
/// ends: no thread waits for it.
#[test]
fn a_check_that_panics_decides_nothing() {
    struct Panics(NameId);
    impl TheoremValues for Panics {
        fn value(&self, n: NameId, _: &mut Local<'_>) -> Result<ExprId, String> {
            assert_ne!(n, self.0, "this theorem's proof cannot be read");
            Err("no other is left out".into())
        }
    }
    let mut s = File::new(0);
    for i in 0..100 {
        s.compare(&format!("before{i}"), 0, true);
    }
    let t = s.app("t", &[]);
    let k = s.theorem("panics", [t, t], ExprId::NONE);
    for i in 0..100 {
        s.compare(&format!("after{i}"), 0, true);
    }
    let values = TheoremSource(Arc::new(Panics(s.name("panics"))));
    let file = s.done();
    for threads in [2, 16] {
        let r = check(
            &file,
            CheckOptions {
                theorem_values: Some(values.clone()),
                ..on(threads)
            },
        );
        let e = r.result.expect_err("no verdict");
        assert_eq!((e.decl, e.name.as_str()), (k, "panics"), "{e:?}");
        assert_eq!(e.error.failure(), Failure::Decline, "{e:?}");
    }
}

/// spec 014 FR48: a check of few declarations that its first worker finishes in its head start
/// runs on that worker alone, at any number of threads; one that takes longer has the others too;
/// a check of many starts every worker at once.
#[test]
fn a_check_of_few_declarations_starts_its_other_workers_only_if_it_takes_time() {
    let few = File::new(0).done();
    let after = |head_start| CheckOptions {
        head_start,
        ..on(4)
    };
    // As long as the check takes, on a machine however busy.
    let hour = std::time::Duration::from_secs(3600);
    assert_eq!(check(&few, after(hour)).workers, 1);
    let workers = check(&few, after(std::time::Duration::ZERO)).workers;
    assert!((1..=4).contains(&workers), "{workers}");
    let mut s = File::new(0);
    for i in 0..400 {
        s.compare(&format!("right{i}"), 0, true);
    }
    assert_eq!(check(&s.done(), after(hour)).workers, 4);
}
