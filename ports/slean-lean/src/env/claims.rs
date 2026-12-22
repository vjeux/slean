//! spec 033 FR12: what a checked file or a REPL command claims, judged when it ends.
//!
//! A verdict read from the last environment alone misses what that environment does not hold: an
//! `example` (Lean elaborates it and puts the environment before it back), a theorem declared
//! inside `withoutModifyingEnv`, one that a later command took out with `setEnv`. So while a
//! [`Recording`] is open, each declaration is noted as it is added ([`note`]), with the kernel's
//! environment that holds it, and [`judge`] answers for all of them: the axioms they rest on, whether
//! one rests on `sorry`, and the kernel's verdict on adding them again.
//!
//! A declaration only a tactic's search made, in a branch it gave up, is no claim: its name is an
//! auxiliary one (a component starts with `_`), and no command declared it. An axiom left behind
//! alone is none either (what rests on it is). A derived fact (`realizeConst`'s) counts where a
//! claim uses it, as part of the environment that holds the claim.

use crate::data::vocab::declaration::get_top_level_names;
use crate::env::environment::{is_imported_const, realizing_stack, to_kernel_env};
use crate::env::replay::QName;
use crate::sync::Mutex;
use lean_obj::{Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, Declaration, DeclarationView};
use lean_types::lean::environment::{
    KernelEnvironment, KernelEnvironmentApi as _, LeanEnvironment, LeanEnvironmentApi as _,
    RealizationContextApi as _,
};
use lean_types::prelude::*;
use slean_rt::containers::const_map::ConstMapExt as _;
use slean_rt::containers::phash_map::PersistentHashMapExt as _;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

/// Lean's standard axioms, where they are imported: a `prelude` file can declare others of these names.
const STANDARD: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// A declaration made while a [`Recording`] was open: its names, and the kernel's environment right
/// after it was added.
pub struct Claim {
    names: Vec<Shared<Name>>,
    env: Shared<KernelEnvironment>,
}

/// Whose declarations a [`Record`] holds.
#[derive(Clone, Copy, PartialEq)]
enum Scope {
    /// Those made in environments with this table of derived facts ([`table_of`]).
    Table(Option<usize>),
    /// Every one of this session of the process ([`slean_rt::session`]; 0: no session).
    Session(u64),
}

struct Record {
    id: u64,
    scope: Scope,
    /// Whether anything is noted: what runs without being asked about has a record too, so that its
    /// declarations are not taken for another's.
    kept: bool,
    /// The names commands declared (`theorem`, `example`, …), whatever they look like.
    declared: Vec<Shared<Name>>,
    claims: Vec<Claim>,
}

static RECORDS: Mutex<Vec<Record>> = Mutex::new(Vec::new());
/// How many [`Recording`]s are open: with none, [`note`] is one load.
static OPEN: AtomicUsize = AtomicUsize::new(0);

/// The imports' table of derived facts of `env`: a REPL command's own
/// ([`crate::env::environment::own_realizations`]), so what tells one command's environments from another's
/// that runs beside it.
fn table_of(env: &LeanEnvironment) -> Option<usize> {
    let ctx = env.import_realization_ctx_q().get()?;
    Some(ctx.realize_map_ref().as_obj().addr())
}

/// The declarations made from its start to [`Recording::finish`].
pub struct Recording(u64);

impl Recording {
    fn open(scope: Scope, kept: bool) -> Recording {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        RECORDS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(Record {
                id,
                scope,
                kept,
                declared: Vec::new(),
                claims: Vec::new(),
            });
        OPEN.fetch_add(1, Ordering::Release);
        Recording(id)
    }

    /// Of everything the calling thread's session elaborates.
    pub fn of_session() -> Recording {
        Recording::open(Scope::Session(slean_rt::session::bound_session_id()), true)
    }

    /// Of what is elaborated on `env`, whose table of derived facts is its own; with `kept` false,
    /// nothing: only that it is no other recording's.
    pub fn of(env: &LeanEnvironment, kept: bool) -> Recording {
        Recording::open(Scope::Table(table_of(env)), kept)
    }

    /// The claims noted, in the order they were made.
    pub fn finish(self) -> Vec<Claim> {
        let mut records = RECORDS.lock().unwrap_or_else(|e| e.into_inner());
        records
            .iter_mut()
            .find(|r| r.id == self.0)
            .map(|r| std::mem::take(&mut r.claims))
            .unwrap_or_default()
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        let mut records = RECORDS.lock().unwrap_or_else(|e| e.into_inner());
        let gone = records
            .iter()
            .position(|r| r.id == self.0)
            .map(|k| records.remove(k));
        drop(records);
        drop(gone); // released outside the lock
        OPEN.fetch_sub(1, Ordering::Release);
    }
}

/// `f` on the records that what happens in `env` belongs to: the session's, and the one with its table of
/// derived facts, or every such one when none has it (an environment a metaprogram imported itself).
fn with_records(env: &LeanEnvironment, mut f: impl FnMut(&mut Record)) {
    let table = Scope::Table(table_of(env));
    // (0: a thread of no session, whose work is anyone's)
    let session = slean_rt::session::bound_session_id();
    let mut records = RECORDS.lock().unwrap_or_else(|e| e.into_inner());
    let known = records.iter().any(|r| r.scope == table);
    for r in records.iter_mut() {
        let its = match r.scope {
            Scope::Table(_) => !known || r.scope == table,
            Scope::Session(s) => s == session || session == 0,
        };
        if r.kept && its {
            f(r);
        }
    }
}

/// A command declares `names` in `env` (`Term.elabMutualDef`): claims, once added, also when they look like
/// auxiliary ones (`_example`).
pub(crate) fn declared<'a>(env: &LeanEnvironment, names: impl Iterator<Item = &'a Name>) {
    if OPEN.load(Ordering::Acquire) == 0 {
        return;
    }
    let names: Vec<Name> = names.cloned().collect();
    with_records(env, |r| {
        r.declared.extend(names.iter().cloned().map(Shared::new));
    });
}

/// `decl` was added, checked or not, and `env` is the environment with it.
pub(crate) fn note(env: &LeanEnvironment, decl: &Declaration) {
    if OPEN.load(Ordering::Acquire) == 0 || matches!(decl.view(), DeclarationView::AxiomDecl { .. })
    {
        return;
    }
    // (in a derivation, only what a command run there declares)
    let derived = realizing_stack(env).iter().next().is_some();
    let names: Vec<Name> = get_top_level_names(decl.clone()).iter().cloned().collect();
    let kenv = to_kernel_env(env.clone()); // (before the records' lock: it can wait for a task)
    with_records(env, |r| {
        let claimed: Vec<Shared<Name>> = names
            .iter()
            .filter(|n| {
                let user = crate::core::private_name::private_to_user_name((*n).clone());
                !derived && !crate::data::data::name::is_internal(&user)
                    || r.declared.iter().any(|d| d.get() == *n)
            })
            .cloned()
            .map(Shared::new)
            .collect();
        if !claimed.is_empty() {
            r.claims.push(Claim {
                names: claimed,
                env: Shared::new(kenv.clone()),
            });
        }
    });
}

/// What [`judge`] found.
pub struct Judgement {
    /// The names of what was declared, the claims the last environment lacks included.
    pub declarations: Vec<Name>,
    /// The axioms it rests on beyond Lean's standard ones, `sorryAx` apart.
    pub axioms: Vec<String>,
    /// Whether any of it rests on `sorryAx`.
    pub sorry: bool,
    /// The kernel's error on adding it again, when asked and there is one.
    pub kernel: Option<String>,
}

/// The constants of the current module.
type Locals = BTreeMap<QName, ConstantInfo>;

fn locals(k: &KernelEnvironment) -> Locals {
    slean_rt::containers::phash_map::raw::foldl(
        k.constants_unrecorded().local().as_obj(),
        Locals::new(),
        |mut m, n, c| {
            m.insert(
                QName(Name::cast_ref(n).clone()),
                ConstantInfo::cast_ref(c).clone(),
            );
            m
        },
    )
}

/// `a` without what `b` holds too: the same constant, not only one of the same name.
fn without(a: &Locals, b: &Locals) -> Locals {
    a.iter()
        .filter(|(n, c)| !b.get(*n).is_some_and(|d| d.as_obj().ptr_eq(c.as_obj())))
        .map(|(n, c)| (n.clone(), c.clone()))
        .collect()
}

/// How what a claim says and rests on stands to the last environment ([`reach`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// All of it is there: the same constants, not others of their names.
    Same,
    /// Some of it is in the claim's own environment only.
    More,
    /// One of its names is another constant's there.
    Other,
}

/// [`Reach`] of the claims `roots` made in `k`: of every constant of the module that their types and values
/// reach, the last environment's being `kept`. (A theorem that is still there says something else once
/// the definition its statement names was replaced.) `uses` keeps what each constant uses, by its
/// address.
fn reach(
    k: &KernelEnvironment,
    roots: &[Name],
    kept: &Locals,
    uses: &mut HashMap<usize, Vec<QName>>,
) -> Reach {
    let here = k.constants_unrecorded().local();
    let mut out = Reach::Same;
    let mut seen = BTreeSet::new();
    let mut todo: Vec<QName> = roots.iter().cloned().map(QName).collect();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let c = match (here.find(&n.0), kept.get(&n)) {
            (Some(c), Some(d)) if c.as_obj().ptr_eq(d.as_obj()) => c,
            (Some(c), None) => {
                out = Reach::More;
                c
            }
            // an imported one, or one neither knows
            (None, None) => continue,
            _ => return Reach::Other,
        };
        let used = uses
            .entry(c.as_obj().addr())
            .or_insert_with(|| crate::env::replay::used_constants(c).into_iter().collect());
        todo.extend(used.iter().filter(|u| !seen.contains(*u)).cloned());
    }
    out
}

/// The kernel's verdict on adding `constants` to `env`, whose module's constants are `held`.
fn replayed(
    constants: &Locals,
    held: &Locals,
    env: KernelEnvironment,
) -> Result<KernelEnvironment, String> {
    use slean_rt::containers::HashMapExt as _;
    if let Some(n) = constants.keys().find(|n| held.contains_key(n)) {
        return Err(format!(
            "`{}` was declared again in place of the declaration it had, which the kernel cannot check",
            name_string(&n.0)
        ));
    }
    let map = constants.iter().fold(
        lean_types::lean_std::data::hash_map::basic::HashMap::<Name, ConstantInfo>::empty(),
        |m, (n, c)| m.insert(n.0.clone(), c.clone()),
    );
    crate::env::replay::kernel_replay(&map, env).map_err(|e| {
        slean_init::system::init::system::io_error::to_string(e)
            .as_str()
            .to_string()
    })
}

/// Whether `n` is the definition an `#eval` or `run_cmd` made to run its term: judged, but nothing the
/// command declares.
fn is_evaluated(n: &Name) -> bool {
    let user = crate::core::private_name::private_to_user_name(n.clone());
    name_string(&user) == "_eval"
}

fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// spec 033 FR8 to FR12: what turned `before` into `after`, and the claims made on the way, judged
/// from `before` alone: the axioms every declaration rests on (an imported one's as `before` has
/// them), and, with `replay`, the kernel's verdict on adding every one of them to `before` again. The
/// constants of `after` are replayed first. A claim that `after` lacks, or that reaches a constant it
/// lacks, is then replayed on those with whatever else its own environment has; one that reaches
/// another constant than `after` has of that name, in its own environment alone, from `before`. A claim
/// made on other imports than `before`'s has no verdict, which is an error.
pub fn judge(
    before: &LeanEnvironment,
    after: &LeanEnvironment,
    claims: &[Claim],
    replay: bool,
) -> Judgement {
    let kbefore = to_kernel_env(before.clone());
    let kafter = to_kernel_env(after.clone());
    let (held, kept) = (locals(&kbefore), locals(&kafter));
    let new = without(&kept, &held);
    let mut names: BTreeSet<QName> = new.keys().cloned().collect();
    let mut axioms: BTreeSet<QName> = BTreeSet::new();
    let mut rests_on = |k: &KernelEnvironment, roots: &[Name]| {
        axioms.extend(
            crate::env::collect_axioms::axioms_of(before, k, roots)
                .into_iter()
                .map(QName),
        );
    };
    let roots: Vec<Name> = new.keys().map(|n| n.0.clone()).collect();
    rests_on(&kafter, &roots);
    let base = replay.then(|| replayed(&new, &held, kbefore.clone()));
    let mut kernel = match &base {
        Some(Err(e)) => Some(e.clone()),
        _ => None,
    };
    let imports = |k: &KernelEnvironment| k.constants_unrecorded().imported_obj().addr();
    let own = imports(&kbefore);
    let foreign = imports(&kafter) != own || claims.iter().any(|c| imports(c.env.get()) != own);
    if replay && foreign && kernel.is_none() {
        kernel = Some("a declaration was made on other imports than the file's".into());
    }
    let mut uses = HashMap::new();
    for c in claims {
        let k = c.env.get();
        let claimed: Vec<Name> = c.names.iter().map(|n| n.get().clone()).collect();
        let reach = reach(k, &claimed, &kept, &mut uses);
        if reach == Reach::Same {
            continue;
        }
        rests_on(k, &claimed);
        names.extend(claimed.into_iter().map(QName));
        if kernel.is_none()
            && let Some(Ok(base)) = &base
        {
            let here = locals(k);
            let left = without(&without(&here, &held), &kept);
            let r = if reach == Reach::Other || left.keys().any(|n| kept.contains_key(n)) {
                replayed(&without(&here, &held), &held, kbefore.clone())
            } else {
                replayed(&left, &held, base.clone())
            };
            kernel = r.err();
        }
    }
    let mut out = Judgement {
        declarations: names
            .into_iter()
            .map(|n| n.0)
            .filter(|n| !is_evaluated(n))
            .collect(),
        axioms: Vec::new(),
        sorry: false,
        kernel,
    };
    for a in axioms {
        let s = name_string(&a.0);
        if s == "sorryAx" {
            out.sorry = true;
        } else if !STANDARD.contains(&s.as_str()) || !is_imported_const(before, &a.0) {
            out.axioms.push(s);
        }
    }
    out.axioms.sort();
    out
}
