//! spec 015 FR128: the code that an import evaluates, found and read by whoever has nothing else to do.
//!
//! At its end an import evaluates what the entries of `syntax`, `macro` and `elab` declarations name, and runs what `initialize` declarations name: some 50,000 functions and constants for Mathlib, one
//! after the other, on its own thread. Nearly all of that time went into finding each one's code and reading it. Neither needs the import: what's found by a name is the same whoever looks, and is kept
//! for all that ask these imports ([`LeanEnv::found`]), and so is a body with its code. So it's done ahead here, from the same names, through what each body names in turn. **Nothing is evaluated here**,
//! and nobody waits for it: the import does itself what nobody has come to. (proofs/CodesOfAModule.lean)

use super::*;
use lean_types::Prod;
use lean_types::lean::attributes::ParametricAttributeApi as _;
use lean_types::lean::environment::PersistentEnvExtension;
use lean_types::lean::scoped_env_extension::{Entry, EntryView};
use slean_base::desks::{Kind, each_with, later};
use slean_base::shares::Shares;
use slean_ir::code::Body;
use slean_ir::native;
use slean_lean::env::environment::{
    imported_ir_entries, imported_olean_entries, looks_for_type_ahead,
};
use slean_lean::env::pack_read::build_each;
use slean_lean::env::parallel_import::{Evaluated, GoesBy, goes_by};
use slean_rt::second_stack::tries;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// What's done with a function or a constant.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Use {
    /// Its code is asked for, and not its body: a closure over it is made, or it's given a value.
    Named,
    /// It's evaluated: a constant is computed, and of a function that's a closure over it.
    Evaluated,
    /// It runs.
    Runs,
}

/// How many names are one piece. With fewer it's through no sooner, and takes more of the processors' time where there are many threads: what names lead to is much the same, and
/// whoever comes to it later finds it there.
const PIECE: usize = 128;

type Ext = PersistentEnvExtension<LObj, LObj, LObj>;

/// What evaluates an extension's entries, and the entries that each module has for it.
type Evaluates = (Evaluated, Shared<LArray<LArray<LObj>>>);

/// Whether nobody has gone through `its`, a module's entries, ahead of an import of this process before. From now on somebody has. (In a build nearly all of an import's modules were in one before it. Their
/// code is read by then, and most of what their entries name is evaluated once for all files: to go through all of them again at each import took 2 to 3% of the processors' time that Mathlib takes. It goes by
/// the array's address. A counted one can go at any time and isn't noted; a region's goes with the region, and where another one lies then the import finds that code itself.)
fn is_new(its: &LArray<LObj>) -> bool {
    static GONE_THROUGH: Shares<usize, ()> = Shares::new();
    let at = its.as_obj().addr();
    let is_noted = || GONE_THROUGH.get(&at).is_some() || GONE_THROUGH.insert(at, ()).is_some();
    !its.is_empty() && (!is_persistent(its.as_obj()) || !is_noted())
}

/// What the import of `env` is about to evaluate, by the entries of `initialize` declarations and those of the extensions `of`, of modules that are [new](is_new).
fn evaluated(env: &LeanEnvironment, of: &[Evaluates]) -> Vec<(Shared<LName>, Use)> {
    use slean_lean::lean_globals::lean::compiler::init_attr;
    let mut names = Vec::new();
    let mut add = |n: &LName, how| names.push((Shared::new(n.clone()), how));
    let init: &Ext = Value::cast_ref(init_attr::REGULAR_INIT_ATTR.get().ext().as_obj());
    for all in [imported_olean_entries, imported_ir_entries] {
        let all = all(init, env);
        build_each(all.iter());
        for e in all.iter().filter(|its| is_new(its)).flat_map(LArray::iter) {
            let e = Prod::<LName, LName>::cast_ref(e);
            match e.snd().as_obj().is_scalar() {
                true => add(e.fst(), Use::Runs),
                false => {
                    add(e.fst(), Use::Named);
                    add(e.snd(), Use::Runs);
                }
            }
        }
    }
    for (evaluated, all) in of {
        build_each(all.get().iter());
        let all = all.get().iter().filter(|its| is_new(its));
        for e in all.flat_map(LArray::iter) {
            let (EntryView::Global { a0: e } | EntryView::Scoped { a1: e, .. }) =
                Entry::<LObj>::cast_ref(e).view();
            if let Some(n) = evaluated(e) {
                add(n, Use::Evaluated);
            }
        }
    }
    names
}

/// What's worked at ahead of an import's evaluations.
struct Ahead {
    env: LeanEnv<SharedObjs>,
    is_over: AtomicBool,
    /// Which functions somebody has come to here, or to their boxed versions, and for which use.
    met: Shares<(FnId, bool, Use), ()>,
}

impl Ahead {
    /// Finds the code that the use of each of `names` needs, reads the bodies among it that run, and goes on with what these name. `env` is the thread's own.
    fn finds(&self, env: &LeanEnv<SharedObjs>, names: &[(Shared<LName>, Use)]) {
        let mut todo: Vec<(FnId, bool, Use)> = Vec::new();
        for (n, how) in names.iter().rev() {
            todo.push((name_id(n.get().as_obj()), false, *how));
        }
        // (the import asks for the type of each constant before it evaluates it)
        for (n, _) in names.iter().filter(|(_, how)| *how == Use::Evaluated) {
            looks_for_type_ahead(env.env(), n.get());
        }
        let mut found = Vec::new();
        while let Some((f, boxed, how)) = todo.pop() {
            if self.is_over.load(Relaxed) {
                return;
            }
            if self.met.insert((f, boxed, how), ()).is_some() {
                continue;
            }
            let its = env.known(f, boxed).unwrap_or_else(|| {
                let its = env.finds(f, boxed);
                found.push((f, boxed, its.clone()));
                its
            });
            if let Found::Imported(Some(code)) = its {
                self.goes_on(env, (f, boxed, how), &code, &mut todo);
            } else if !boxed && name_of(f).last_str() == Some("_boxed") {
                // (as the interpreter looks for one: `interp::code_of`)
                todo.push((intern(&name_of(f).prefix()), true, how));
            }
        }
        env.note_found(found);
    }

    /// What the interpreter asks for next, as it uses the function `f`, whose code is `code`, so.
    fn goes_on(
        &self,
        env: &LeanEnv<SharedObjs>,
        (f, boxed, how): (FnId, bool, Use),
        code: &Code,
        todo: &mut Vec<(FnId, bool, Use)>,
    ) {
        if code.is_extern {
            return;
        }
        // (a constant that's named by whose it is has one value with the one that its name alone gives, if that's it: `Interp::first_load`)
        let is_constant = code.params.is_empty();
        if is_constant && code.id != f {
            return todo.push((code.id, false, how));
        }
        // (Whether a program's own has native code is the import's to ask, when it comes there: an initializer may load a library first.)
        if native::is_sleans(env, code) || how == Use::Named {
            return;
        }
        if !is_constant && !boxed {
            todo.push((f, true, how));
        }
        if !is_constant && how != Use::Runs {
            return;
        }
        match code.body() {
            Ok(body) => {
                let how = |runs| if runs { Use::Runs } else { Use::Named };
                let its = body.map(Body::names).unwrap_or_default().into_iter();
                todo.extend(its.map(|(f, runs)| (f, false, how(runs))));
            }
            Err(_) => is_left(),
        }
    }
}

/// Something that can't be read is left to who needs it.
fn is_left() {
    slean_base::logln!("env-loader", "code isn't read ahead: it's left");
}

/// The code of what the import of `env` evaluates is found ahead of it from now on, until the function that this gives is called: nobody reads any of it once that's back. `extensions`: those
/// that the import begins with. (With one thread nobody comes to it, and what's done here costs nothing that shows.)
pub(crate) fn begin(env: &LeanEnvironment, extensions: &LArray<Ext>) -> Box<dyn Fn()> {
    init();
    let all = Arc::new(Ahead {
        // (nothing that's asked here goes by the options)
        env: LeanEnv::of(SharedObjs::of(
            env,
            &slean_lean::data::data::options::empty(),
        )),
        is_over: AtomicBool::new(false),
        met: Shares::new(),
    });
    let evaluates = |ext: &Ext| match goes_by(ext) {
        Some(GoesBy::More(_, Some(evaluated))) => {
            Some((evaluated, Shared::new(imported_olean_entries(ext, env))))
        }
        _ => None,
    };
    let of: Vec<Evaluates> = extensions.iter().filter_map(evaluates).collect();
    let its = all.clone();
    let begun = later(Kind::default().ahead(), move || {
        // (Each step is only tried: a file that can't be read is said by whoever needs it. And what a run asks its imports is noted as the import evaluates it: spec 043 FR34.)
        let names = tries(|| {
            let names = evaluated(its.env.env(), &of);
            // (once for all of them)
            (!names.is_empty()).then(|| its.env.imports());
            names
        });
        let names = names.unwrap_or_default();
        let pieces: Vec<_> = names.chunks(PIECE).collect();
        // (each thread has one of its own: it remembers the last function that it was asked for, behind a lock)
        let own = || its.env.shared_copy();
        each_with(pieces.len(), own, |env, i| {
            let is_over = its.is_over.load(Relaxed);
            if !is_over && tries(|| asked::by_code(|| its.finds(env, pieces[i]))).is_none() {
                is_left();
            }
        });
    });
    Box::new(move || {
        all.is_over.store(true, Relaxed);
        begun.gives_up();
    })
}
