//! spec 027 FR75: what a step ([`slean_base::step`]) asks of the environment, in order, with the answers as objects. A later step that
//! begins the same is told the same if each question has the same answer there, asked in this order: up to the first other answer it
//! would ask these questions itself, so asking them waits for nothing that the step wouldn't.
//!
//! Every read of a constant of the file, of an extension's state, of a constant's realization context and of the instances that were
//! found before comes by here; what a file's imports hold is the same for the whole file, and isn't listed. The answers are those of the
//! environment that the step began with: a step that asks another one isn't used again.

use super::environment as at;
use crate::meta::synth_instance::cache;
use lean_obj::{Obj, Value as _};
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{
    AsyncBranch, AsyncMode, AsyncModeView, EnvExtension, EnvExtensionApi as _, LeanEnvironment,
    LeanEnvironmentApi as _,
};
use lean_types::lean::meta::basic::SynthInstanceCacheKey;
use slean_base::hash::table::FxHashSet;
use slean_base::session_cache::Fresh as _;
use slean_base::step;
use std::cell::RefCell;

/// A question. (The objects are kept, so that their addresses stay theirs.)
enum Question {
    Constant(Name),
    State(EnvExtension<Obj>, AsyncMode, Name),
    Realizations(Name),
    Instance(SynthInstanceCacheKey, Options),
    Reducibility(Name),
}

/// The objects that say what a question's answer is.
type Answer = Vec<Option<Obj>>;

/// What one step asked, in order, each question once.
#[derive(Default)]
pub(crate) struct Asked(Vec<(Question, Answer)>);

struct List {
    /// The step it's of, and the environment that it began with.
    step: u64,
    env: LeanEnvironment,
    asked: Asked,
    seen: FxHashSet<(u8, usize, usize)>,
}

slean_base::session_cache! {
    /// The list of the step that this thread makes.
    static LIST: RefCell<Option<List>> = const { RefCell::new(None) };
}

/// How many questions a list has at most.
const MOST: usize = 20_000;

/// The step that this thread makes begins with `env`.
pub(crate) fn begins(env: &LeanEnvironment) {
    let list = List {
        step: step::now(),
        env: env.clone(),
        asked: Asked::default(),
        seen: FxHashSet::default(),
    };
    LIST.with_fresh(|l| drop(l.replace(Some(list))));
}

fn note(
    env: &LeanEnvironment,
    key: (u8, usize, usize),
    entry: impl FnOnce() -> Option<(Question, Answer)>,
) {
    let new = LIST.with_fresh(|l| {
        let mut l = l.borrow_mut();
        let l = l.as_mut().filter(|l| l.step == step::now())?;
        same_answers(&l.env, env).then(|| l.seen.insert(key))
    });
    match new {
        Some(true) => {}
        Some(false) => return,
        None => return step::spoils("a question about another environment"),
    }
    // (outside of the borrow: the answer is looked up)
    match entry() {
        Some(entry) => LIST.with_fresh(|l| match &mut *l.borrow_mut() {
            Some(l) if l.asked.0.len() < MOST => l.asked.0.push(entry),
            _ => step::spoils("too many questions"),
        }),
        None => step::spoils("an answer that isn't there yet"),
    }
}

/// Whether two environments give every question the same answer: with whatever counts of constants.
fn same_answers(a: &LeanEnvironment, b: &LeanEnvironment) -> bool {
    a.as_obj().ptr_eq(b.as_obj())
        || (a.is_exporting() == b.is_exporting()
            && a.base().as_obj().ptr_eq(b.base().as_obj())
            && a.checked().as_obj().ptr_eq(b.checked().as_obj())
            && a.async_consts_map()
                .as_obj()
                .ptr_eq(b.async_consts_map().as_obj())
            && a.all_realizations()
                .as_obj()
                .ptr_eq(b.all_realizations().as_obj())
            && a.local_realization_ctx_map()
                .as_obj()
                .ptr_eq(b.local_realization_ctx_map().as_obj())
            && a.synth_cache_raw_q()
                .as_obj()
                .ptr_eq(b.synth_cache_raw_q().as_obj()))
}

/// The step asks for the constant `n` in `env`.
#[inline(always)]
pub(crate) fn constant(env: &LeanEnvironment, n: &Name) {
    #[cold]
    fn in_a_step(env: &LeanEnvironment, n: &Name) {
        if !at::imported(env, n) {
            note(env, (0, n.as_obj().addr(), 0), || {
                Some((Question::Constant(n.clone()), at::constant_here(env, n)?))
            });
        }
    }
    if step::now() != 0 {
        in_a_step(env, n);
    }
}

/// The step was given `state` as the state of `ext` in `env`.
#[inline(always)]
pub(crate) fn state(
    env: &LeanEnvironment,
    ext: &EnvExtension<Obj>,
    mode: &AsyncMode,
    decl: &Name,
    state: Option<&Obj>,
) {
    #[cold]
    fn in_a_step(
        env: &LeanEnvironment,
        ext: &EnvExtension<Obj>,
        mode: &AsyncMode,
        decl: &Name,
        state: Option<&Obj>,
    ) {
        let of = match at::is_local(mode) {
            true => 0,
            false => decl.as_obj().addr(),
        };
        let by = match mode.view() {
            AsyncModeView::Sync => 0,
            AsyncModeView::Local => 1,
            AsyncModeView::MainOnly => 2,
            AsyncModeView::Async { branch } => 3 + u8::from(branch == AsyncBranch::MainEnv),
        };
        // (an extension's number is a small one, whose object is the number)
        note(env, (0x10 | by, ext.idx().as_obj().addr(), of), || {
            let q = Question::State(ext.clone(), mode.clone(), decl.clone());
            Some((q, vec![state.cloned()]))
        });
    }
    if step::now() != 0 {
        in_a_step(env, ext, mode, decl, state);
    }
}

/// The step was given `ctx` as what `env` keeps for realizing something for `c`.
#[inline(always)]
pub(crate) fn realizations(env: &LeanEnvironment, c: &Name, ctx: Option<&Obj>) {
    #[cold]
    fn in_a_step(env: &LeanEnvironment, c: &Name, ctx: Option<&Obj>) {
        note(env, (2, c.as_obj().addr(), 0), || {
            Some((Question::Realizations(c.clone()), vec![ctx.cloned()]))
        });
    }
    if step::now() != 0 {
        in_a_step(env, c, ctx);
    }
}

/// A step asks how far the constant `n` of `env` may be unfolded. (Its state is a map of all constants of the file, to which each
/// thread adds the ones that it makes.)
#[cold]
pub(crate) fn reducibility(env: &LeanEnvironment, n: &Name) {
    note(env, (4, n.as_obj().addr(), 0), || {
        Some((
            Question::Reducibility(n.clone()),
            vec![Some(status(env, n))],
        ))
    });
}

fn status(env: &LeanEnvironment, n: &Name) -> Obj {
    let status = step::beside(|| super::reducibility_attrs::get_reducibility_status_core(env, n));
    Obj::boxed(status as usize)
}

/// The step was given `found` as what's in `env` for the search `key` under `opts`.
#[inline(always)]
pub(crate) fn instance(
    env: &LeanEnvironment,
    key: &SynthInstanceCacheKey,
    opts: &Options,
    found: Option<&Obj>,
) {
    #[cold]
    fn in_a_step(
        env: &LeanEnvironment,
        key: &SynthInstanceCacheKey,
        opts: &Options,
        found: Option<&Obj>,
    ) {
        note(env, (3, key.as_obj().addr(), opts.as_obj().addr()), || {
            let q = Question::Instance(key.clone(), opts.clone());
            Some((q, vec![found.cloned()]))
        });
    }
    if step::now() != 0 {
        in_a_step(env, key, opts, found);
    }
}

/// What the step that this thread just made ([`step::make`], whose number was `step`) asked.
pub(crate) fn taken(step: u64) -> Asked {
    let list = LIST.with_fresh(|l| l.take().filter(|l| l.step == step));
    list.map(|l| l.asked).unwrap_or_default()
}

impl Asked {
    /// The answers that can have a variable's name, for who looks through all of each: a state has every module's part of its table (spec 043
    /// FR34). (A constant has no variable in it, and what's realized for one is a constant.)
    pub(crate) fn with_names(&self) -> impl Iterator<Item = &Obj> {
        let can = |q: &Question| match q {
            Question::State(ext, ..) => {
                at::given_whole(ext);
                true
            }
            Question::Instance(..) => true,
            Question::Constant(_) | Question::Realizations(_) | Question::Reducibility(_) => false,
        };
        let all = self.0.iter().filter(move |(q, _)| can(q));
        all.flat_map(|(_, answer)| answer.iter().flatten())
    }

    /// The first question that has another answer in `env`, or none.
    pub(crate) fn differs_in(&self, env: &LeanEnvironment) -> Option<String> {
        let differs = |(q, was): &&(Question, Answer)| {
            let now = match q {
                Question::Constant(n) => match at::constant_here(env, n) {
                    Some(now) => now,
                    None => return true,
                },
                Question::State(ext, mode, decl) => {
                    vec![at::get_state_port(ext, env, mode, decl, true)]
                }
                Question::Realizations(c) => vec![at::realizations_here(env, c)],
                Question::Reducibility(n) => vec![Some(status(env, n))],
                Question::Instance(key, opts) => {
                    let found = cache::find_persistent(env, opts, key);
                    vec![found.map(|e| e.into_obj())]
                }
            };
            let same = |(a, b): (&Option<Obj>, &Option<Obj>)| match (a, b) {
                (None, None) => true,
                (Some(a), Some(b)) => a.ptr_eq(b),
                _ => false,
            };
            now.len() != was.len() || !now.iter().zip(was).all(same)
        };
        let (q, _) = self.0.iter().find(differs)?;
        Some(match q {
            Question::Constant(n) => format!("the constant {}", name(n)),
            Question::State(ext, _, decl) => {
                format!("the state {} for {}", ext.idx(), name(decl))
            }
            Question::Realizations(c) => format!("what is realized for {}", name(c)),
            Question::Instance(..) => "an instance that was found before".into(),
            Question::Reducibility(n) => format!("how far {} may be unfolded", name(n)),
        })
    }
}

fn name(n: &Name) -> String {
    let s = slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true);
    s.as_str().to_string()
}
