//! Closed constants' values carried from one check to the next (spec 014 FR23).
//!
//! The export (`data/closed-values.ndjson`) is slean's `leanexport` output (Lean v4.36.0) for
//! a `prelude` file: unary naturals `N` with `pred`, `add`, `mul` and `sub` by recursion,
//! `ge := 40 * 40 - (40 * 40 - 1)` (one, after thousands of steps), and two theorems by
//! `Eq'.refl` that need it: `t1 : Eq' (N.pred ge) N.z`, `t2 : Eq' (N.pred (N.pred ge)) N.z`.
//! Each theorem is checked by a worker of its own, decoded into its overlay, the way the kernel
//! on `addDecl` checks; the workers hand their buffers on.

use std::cell::Cell;

use slean_kernel::nbe::{Buffers, Worker};
use slean_kernel::{Env, EnvLoader, Loading};
use slean_term::decl::{ConstantInfo, ExportDecl};
use slean_term::{ExprView, Local, NameId, Terms, TermsMut};

const EXPORT: &str = include_str!("data/closed-values.ndjson");

/// Serves the environment's constants as they are (their terms in the store every overlay
/// shares), each vouched for by `serial`, as the kernel's loader vouches for an imported
/// constant.
struct Serving<'e> {
    env: &'e Env<'e>,
    serial: Cell<u64>,
}

impl EnvLoader for Serving<'_> {
    fn load(&self, name: NameId, _local: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
        Ok(self.env.get(name).map(|e| e.info.clone()))
    }

    fn serial(&self, name: NameId) -> Option<u64> {
        self.env.get(name).map(|_| self.serial.get())
    }

    /// The environment's constants are all imported ones: none of the file's.
    fn loaded_locals(&self) -> Option<Vec<(NameId, u64)>> {
        Some(Vec::new())
    }
}

/// What a check did: its verdict, and the buffers' kept values and the unfoldings they
/// answered so far.
#[derive(Debug, PartialEq)]
struct Outcome {
    ok: bool,
    kept: usize,
    hits: u64,
}

/// Checks theorems one after another, each by a worker of its own handed the last one's
/// buffers (keeping closed values when `keep`). A theorem is `(name, wrong)`: with `wrong`,
/// its statement's right side becomes `N.s N.z`, which is false. Before each check, the loader's
/// serial becomes the one given.
fn run(keep: bool, checks: &'static [(&'static str, bool, u64)]) -> Vec<Outcome> {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let ex =
                slean_olean::ndjson::read_bytes(EXPORT.as_bytes(), 1).expect("read the export");
            let name = |d: &ExportDecl| match d {
                ExportDecl::Constant(c) => ex.store.name_to_string(c.name()),
                _ => String::new(),
            };
            let (theorems, rest): (Vec<_>, Vec<_>) = ex
                .decls
                .iter()
                .cloned()
                .partition(|d| matches!(name(d).as_str(), "t1" | "t2"));
            let theorems: Vec<(String, ExportDecl)> =
                theorems.into_iter().map(|d| (name(&d), d)).collect();
            // Imported: before every check (order 0), as the kernel's known environment.
            let built = slean_kernel::build_env(&ex.store, &rest).expect("the environment");
            let mut env = Env::new();
            for e in built.iter() {
                env.add(e.info.clone(), 0);
            }
            let loading = Loading::new(Serving {
                env: &env,
                serial: Cell::new(0),
            });
            let mut buffers = Buffers::small();
            if keep {
                buffers.keep_closed_values();
            }
            let mut out = Vec::new();
            for &(thm, wrong, serial) in checks {
                loading.loader().serial.set(serial);
                let d = &theorems.iter().find(|(n, _)| n == thm).expect("theorem").1;
                let mut w =
                    Worker::<true, false, Serving>::with_loader(&ex.store, &env, buffers, &loading);
                w.set_stack_room(256 << 20);
                let r = w.check_decoded(|l| {
                    let mut d = d.clone();
                    if wrong
                        && let ExportDecl::Constant(ConstantInfo::Thm(t)) = &mut d
                        && let ExprView::App(f, _) = l.expr_view(t.cval.ty)
                    {
                        let z = l.mk_name_from_dotted("N.z");
                        let s = l.mk_name_from_dotted("N.s");
                        let (z, s) = (
                            l.mk_const(z, slean_term::LevelsId::EMPTY),
                            l.mk_const(s, slean_term::LevelsId::EMPTY),
                        );
                        let one = l.mk_app(s, z);
                        t.cval.ty = l.mk_app(f, one);
                    }
                    vec![d.clone(), d]
                });
                buffers = w.into_buffers();
                let (kept, hits) = buffers.closed_values();
                out.push(Outcome {
                    ok: r.is_ok(),
                    kept,
                    hits,
                });
            }
            out
        })
        .expect("spawn")
        .join()
        .expect("the check thread")
}

/// spec 014 FR23: a check that computes a closed constant's value at length keeps it with its
/// buffers, and the next check evaluates the kept value instead of computing it again; without
/// keeping turned on, nothing is kept.
#[test]
fn a_closed_constants_value_is_computed_once_for_later_checks() {
    let r = run(true, &[("t1", false, 0), ("t2", false, 0)]);
    assert_eq!(
        r,
        [
            Outcome {
                ok: true,
                kept: 1,
                hits: 0
            },
            Outcome {
                ok: true,
                kept: 1,
                hits: 1
            },
        ]
    );
    let r = run(false, &[("t1", false, 0), ("t2", false, 0)]);
    assert!(
        r.iter().all(|o| o.ok && o.kept == 0 && o.hits == 0),
        "{r:?}"
    );
}

/// spec 014 FR23: a kept value is a reduct of the constant this kernel found, so a false
/// statement about it is rejected as without it (the kept value used), and a true one after it
/// accepted.
#[test]
fn a_kept_value_decides_what_the_constant_did() {
    let r = run(true, &[("t1", false, 0), ("t1", true, 0), ("t2", false, 0)]);
    assert_eq!(
        r.iter().map(|o| o.ok).collect::<Vec<_>>(),
        [true, false, true]
    );
    assert!(r[1].hits >= 1 && r[2].hits > r[1].hits, "{r:?}");
}

/// spec 014 FR23: a value is used only while its constant is the one it was kept for (the
/// loader's serial): a constant elaborated again is computed again, and kept for its new serial.
#[test]
fn a_kept_value_follows_its_constants_serial() {
    let r = run(
        true,
        &[("t1", false, 0), ("t2", false, 1), ("t2", false, 1)],
    );
    assert_eq!(
        r,
        [
            Outcome {
                ok: true,
                kept: 1,
                hits: 0
            },
            Outcome {
                ok: true,
                kept: 1,
                hits: 0
            },
            Outcome {
                ok: true,
                kept: 1,
                hits: 1
            },
        ]
    );
}

/// spec 014 FR23: disabling recording via `Buffers::set_keep_closed_values(false)` (used by
/// speculative checks on unchecked environments) prevents new values from entering `ClosedValues`
/// while preserving hits on already-kept entries.
#[test]
fn set_keep_closed_values_gates_recording() {
    let mut buffers = Buffers::small();
    buffers.set_keep_closed_values(false);
    assert_eq!(buffers.closed_values(), (0, 0));
    buffers.set_keep_closed_values(true);
    assert_eq!(buffers.closed_values(), (0, 0));
}

/// Two environments of the same imports that hold `N.sub` differently, `ge` (whose value takes
/// `N.sub`) being the same object in both: `ge`'s serial is the same in both, `N.sub`'s is not.
/// The loader vouches for both as the file's constants, as the kernel's loader does for
/// constants an environment of the file holds.
struct TwoEnvs {
    /// The environment of the current check (0 or 1).
    env: Cell<usize>,
    /// The file's constants, with their serials in each environment.
    locals: Vec<(NameId, [u64; 2])>,
}

impl EnvLoader for TwoEnvs {
    fn load(&self, _: NameId, _: &mut Local<'_>) -> Result<Option<ConstantInfo>, String> {
        Ok(None)
    }

    fn serial(&self, name: NameId) -> Option<u64> {
        let local = self.locals.iter().find(|(n, _)| *n == name);
        Some(local.map_or(0, |(_, s)| s[self.env.get()]))
    }

    fn loaded_locals(&self) -> Option<Vec<(NameId, u64)>> {
        Some(
            self.locals
                .iter()
                .map(|&(n, s)| (n, s[self.env.get()]))
                .collect(),
        )
    }

    fn holds(&self, name: NameId, serial: u64, _: &Local<'_>) -> bool {
        self.serial(name) == Some(serial)
    }
}

/// spec 014 FR77: a kept value is used only while every constant of the file it may have been
/// computed from is still the one it was, not only its own constant. Environment B holds `N.sub`
/// as `N.add`, so `ge` is 3201 there and `t1 : Eq' (N.pred ge) N.z` is false, while `ge` itself is
/// the same object in both environments. The value environment A kept for `ge` (1) is not used
/// in B: B rejects `t1`, and A, checked after, computes `ge` again and uses its value from then.
#[test]
fn a_kept_value_follows_the_constants_it_was_computed_from() {
    let r = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let ex =
                slean_olean::ndjson::read_bytes(EXPORT.as_bytes(), 1).expect("read the export");
            let name = |n: NameId| ex.store.name_to_string(n);
            let decl_name = |d: &ExportDecl| match d {
                ExportDecl::Constant(c) => name(c.name()),
                _ => String::new(),
            };
            let (theorems, rest): (Vec<_>, Vec<_>) = ex
                .decls
                .iter()
                .cloned()
                .partition(|d| matches!(decl_name(d).as_str(), "t1" | "t2"));
            let built = slean_kernel::build_env(&ex.store, &rest).expect("the environment");
            let defn = |n: &str| {
                built.iter().find_map(|e| match &e.info {
                    ConstantInfo::Defn(d) if name(d.cval.name) == n => Some(d.clone()),
                    _ => None,
                })
            };
            let add = defn("N.add").expect("N.add");
            let (sub, ge) = (defn("N.sub").expect("N.sub"), defn("ge").expect("ge"));
            let mut envs = [Env::new(), Env::new()];
            for e in built.iter() {
                envs[0].add(e.info.clone(), 0);
                let mut info = e.info.clone();
                if let ConstantInfo::Defn(d) = &mut info
                    && d.cval.name == sub.cval.name
                {
                    d.value = add.value;
                }
                envs[1].add(info, 0);
            }
            let loading = Loading::new(TwoEnvs {
                env: Cell::new(0),
                locals: vec![(ge.cval.name, [5, 5]), (sub.cval.name, [1, 2])],
            });
            let mut buffers = Buffers::small();
            buffers.keep_closed_values();
            let mut out = Vec::new();
            for (at, thm) in [(0, "t1"), (1, "t1"), (0, "t2"), (0, "t1")] {
                loading.loader().env.set(at);
                let d = theorems
                    .iter()
                    .find(|d| decl_name(d) == thm)
                    .expect("theorem");
                let mut w = Worker::<true, false, TwoEnvs>::with_loader(
                    &ex.store, &envs[at], buffers, &loading,
                );
                w.set_stack_room(256 << 20);
                let r = w.check_decoded(|_| vec![d.clone(), d.clone()]);
                buffers = w.into_buffers();
                let (kept, hits) = buffers.closed_values();
                out.push(Outcome {
                    ok: r.is_ok(),
                    kept,
                    hits,
                });
            }
            out
        })
        .expect("spawn")
        .join()
        .expect("the check thread");
    assert_eq!(
        r,
        [
            Outcome {
                ok: true,
                kept: 1,
                hits: 0
            },
            Outcome {
                ok: false,
                kept: 0,
                hits: 0
            },
            Outcome {
                ok: true,
                kept: 1,
                hits: 0
            },
            Outcome {
                ok: true,
                kept: 1,
                hits: 1
            },
        ]
    );
}
