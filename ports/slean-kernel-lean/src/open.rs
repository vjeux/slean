//! Constants that got in without a check, and what was built on them (spec 014 FR103).
//!
//! `addDeclWithoutChecking`, `debug.skipKernelTC` and `Kernel.Environment.add` put a constant into an environment that the
//! kernel has only read. Lean does so with what it realizes, and has it checked when it's carried over; a program can do so
//! with anything. Such a constant is *open*: its [`Record`] keeps the declaration that it came from, and the constants of the
//! environment that it got into. So is one that the kernel did check and that names an open one: it keeps which, as they were.
//! Whoever has to rely on an environment asks for its open constants ([`said`]), and the kernel checks then what it hadn't.
//! Nobody asks for those that are gone by then and that nothing rests on.
//!
//! Where the user asks for constants without a check ([`asks`]), nobody checks them, and `#print axioms` names them.

use crate::environment::{Environment, Imports};
use crate::exception::{NOT_DECIDED, R};
use crate::interrupt::{Scopes, set_ticks, ticks};
use crate::name::name_to_string;
use crate::records::{self, Record, Records};
use crate::stack::enough_for;
use lean_obj::session::SessionLocal;
use lean_obj::{Obj, Shared, Value as _};
use lean_types::init::prelude::{Except, ExceptView, Name};
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, Declaration};
use lean_types::lean::environment::{Exception, ExceptionView, KernelEnvironment};
use slean_base::hash::table::FxHashSet;
use slean_base::lean_text::{Kind, tokens};
use slean_base::scoped::{IfLeft, if_left};
use slean_base::sync::{Mutex, OnceLock};
use slean_kernel::fingerprint::Fingerprint;
use std::cell::RefCell;
use std::sync::Arc;

/// Whether the text `s` of a file asks for constants without a check: it says `set_option debug.skipKernelTC true`, as a command, or
/// with `in` before a command, a term or a tactic. What stands in a comment or in a string isn't said, and what a macro or a program
/// sets for itself isn't in the text.
pub fn asks(s: &str) -> bool {
    // (few texts have the word)
    s.contains("skipKernelTC") && {
        let words = tokens(s).filter(|t| t.kind != Kind::Doc);
        let words: Vec<_> = words.map(|t| t.text).collect();
        let name = |w: &str| w.replace(['«', '»'], "") == "debug.skipKernelTC";
        let sets = |w: &[&str]| matches!(w, ["set_option", n, "true"] if name(n));
        words.windows(3).any(sets)
    }
}

/// What is elaborated in a session, and for how much of it the user asks for constants without a check.
#[derive(Default)]
struct Texts {
    at_work: usize,
    ask: usize,
    /// Whether the text in the editor does, which is at work as long as the editor has it, or the command line and the setup of
    /// the process that elaborates it.
    edited: bool,
    given: bool,
}

static TEXTS: SessionLocal<Mutex<Texts>> = SessionLocal::new();

fn texts<T>(f: impl FnOnce(&mut Texts) -> T) -> T {
    TEXTS.with(|t| f(&mut t.lock().unwrap_or_else(|e| e.into_inner())))
}

/// A text that is elaborated in the session, until this is dropped, or left for good with the evaluation that it's elaborated in
/// (spec 015 FR90).
#[must_use = "the text is at work until this is dropped"]
pub struct AtWork {
    asks: bool,
    _if_left: IfLeft,
}

impl AtWork {
    /// A file, whose text or command line may ask for constants without a check. `None` while another text is at work: this one is
    /// what a program in that one elaborates, and nothing that the user says.
    pub fn file(asks: impl FnOnce() -> bool) -> Option<AtWork> {
        let asks = asks();
        texts(|t| (t.at_work == 0).then(|| t.begin(asks))).map(|()| AtWork::begun(asks))
    }

    /// A command that came by itself (the REPL's), beside others maybe.
    pub fn command(asks: bool) -> AtWork {
        texts(|t| t.begin(asks));
        AtWork::begun(asks)
    }

    fn begun(asks: bool) -> AtWork {
        AtWork {
            asks,
            _if_left: if_left(move || texts(|t| t.end(asks))),
        }
    }

    /// Whether it asks for constants without a check.
    pub fn asks(&self) -> bool {
        self.asks
    }
}

impl Texts {
    fn begin(&mut self, asks: bool) {
        self.at_work += 1;
        self.ask += usize::from(asks);
    }

    fn end(&mut self, asks: bool) {
        self.at_work = self.at_work.saturating_sub(1);
        self.ask = self.ask.saturating_sub(usize::from(asks));
    }
}

impl Drop for AtWork {
    fn drop(&mut self) {
        texts(|t| t.end(self.asks));
    }
}

/// The text that the editor has now is the session's: whether it asks for constants without a check.
pub fn edited(asks: bool) {
    texts(|t| t.edited = asks);
}

/// Whether the command line or the setup asks for them, for all of the texts that the editor has one after the other.
pub fn given(asks: bool) {
    texts(|t| t.given = asks);
}

/// Whether the user asks for constants without a check, in what is elaborated in this session now.
pub fn asked_for() -> bool {
    texts(|t| t.edited || t.given || t.ask > 0)
}

/// What is to be found right yet before a constant is as good as one that the kernel checked.
pub(crate) struct Open {
    /// That it is right itself, where the kernel hasn't checked it.
    unchecked: Option<Unchecked>,
    /// And that these are, the open constants that it names, as they were when it got in. Of one without a check, its check says
    /// which they are, and whether it's right itself.
    names: OnceLock<Result<Vec<Arc<Record>>, Arc<Wrong>>>,
    /// What came out, for it and all that it rests on.
    found: OnceLock<Result<(), Arc<Wrong>>>,
}

/// A constant that got in without a check.
struct Unchecked {
    name: Shared<Name>,
    /// What it said.
    read: Fingerprint,
    /// Its declaration; `None` where it's a part of one that has others.
    decl: Option<Shared<Declaration>>,
    /// The constants of the environment that it got into, as Lean has them, and those of its own as they had got in.
    constants: Shared<Obj>,
    own: Records,
}

/// A constant that got in without a check and isn't right, or of which nobody can say whether it is.
pub(crate) struct Wrong {
    name: String,
    read: Fingerprint,
    why: Why,
}

enum Why {
    /// The kernel's exception.
    Refused(Shared<Exception>),
    /// The one that ended the check without a verdict: a limit, or something that the kernel can't read.
    NoVerdict(Shared<Exception>),
    /// It's a part of a declaration.
    Part,
    /// It says another thing by now.
    Changed,
}

impl Open {
    /// Of a constant that was checked and names `open` ones: `None` where there are none.
    pub(crate) fn by_name(open: Vec<Arc<Record>>) -> Option<Arc<Open>> {
        let mut seen = FxHashSet::default();
        let each = open.into_iter();
        let names: Vec<_> = each
            .filter(|r| seen.insert(Arc::as_ptr(r) as usize))
            .collect();
        (!names.is_empty()).then(|| {
            Arc::new(Open {
                unchecked: None,
                names: OnceLock::from(Ok(names)),
                found: OnceLock::new(),
            })
        })
    }

    /// Of the constant `c`, which says `read` and gets into `env` without a check.
    pub(crate) fn unchecked(env: &Environment, c: &ConstantInfo, read: Fingerprint) -> Arc<Open> {
        use ConstantInfoView as V;
        let is_whole = matches!(
            c.view(),
            V::AxiomInfo { .. } | V::DefnInfo { .. } | V::ThmInfo { .. } | V::OpaqueInfo { .. }
        );
        // (a declaration of one constant is that constant's information: [`crate::environment::constants_of`])
        let decl = is_whole.then(|| lean_obj::retype_ref::<_, Declaration>(c).clone());
        Arc::new(Open {
            unchecked: Some(Unchecked {
                name: Shared::new(records::name_of(c).clone()),
                read,
                decl: decl.map(Shared::new),
                constants: Shared::new(env.constants()),
                own: env.own().clone(),
            }),
            names: OnceLock::new(),
            found: OnceLock::new(),
        })
    }

    /// The open constants that it names, where it's right itself: the kernel checks it now if it hasn't, in `asker` with the constants
    /// that it got in among. A check that came to no verdict is made again the next time.
    fn names(&self, asker: &Imports) -> Result<Vec<Arc<Record>>, Arc<Wrong>> {
        if let Some(names) = self.names.get() {
            return names.clone();
        }
        let unchecked = self.unchecked.as_ref().expect("nobody checked it");
        let names = unchecked.check(asker).map_err(Arc::new);
        if !matches!(&names, Err(w) if matches!(w.why, Why::NoVerdict(_))) {
            drop(self.names.set(names.clone()));
        }
        names
    }
}

impl Unchecked {
    /// The kernel's check: the open constants that it names. Without a limit, as there was none when it got in: one that is right
    /// isn't wrong for taking long.
    fn check(&self, asker: &Imports) -> Result<Vec<Arc<Record>>, Wrong> {
        let wrong = |why| Wrong {
            name: name_to_string(self.name.get()),
            read: self.read,
            why,
        };
        let decl = self.decl.as_ref().ok_or_else(|| wrong(Why::Part))?;
        let env = asker.with_constants(self.constants.get().clone());
        let add = |of: &[&Obj]| -> R<Obj> {
            let env = Environment::of_records(Imports::from_obj(of[0].clone()), self.own.clone());
            crate::nbe_bridge::add_checked(&env, Declaration::cast_ref(of[1]))
                .map(Environment::into_obj)
        };
        let (scopes, counted) = (Scopes::new(0, 0, None), ticks());
        let said = enough_for(&[env.obj(), decl.get().as_obj()], add);
        set_ticks(counted);
        drop(scopes);
        let env = match Except::<Exception, Obj>::cast_ref(&said).view() {
            ExceptView::Ok { a0 } => Environment::of(a0.clone()),
            ExceptView::Error { a0 } => {
                let e = Shared::new(a0.clone());
                return Err(wrong(match has_no_verdict(a0) {
                    true => Why::NoVerdict(e),
                    false => Why::Refused(e),
                }));
            }
        };
        // (what the check read of it now has to be what got in)
        let now = env
            .ok()
            .and_then(|env| env.own().get(&self.read.name).cloned());
        let now = now.filter(|r| r.fingerprint == self.read);
        let now = now.ok_or_else(|| wrong(Why::Changed))?;
        let names = now.open.as_ref().and_then(|o| o.names.get().cloned());
        names.map_or(Ok(Vec::new()), |names| {
            names.map_err(|_| wrong(Why::Changed))
        })
    }
}

/// Whether the kernel's exception `e` leaves it open whether the declaration is right.
fn has_no_verdict(e: &Exception) -> bool {
    use ExceptionView as E;
    match e.view() {
        E::DeterministicTimeout | E::ExcessiveMemory | E::DeepRecursion | E::Interrupted => true,
        E::Other { msg } => msg.as_str().starts_with(NOT_DECIDED),
        _ => false,
    }
}

/// An error unless `r`, a constant that `asker` or an environment before it has, is right, and all that it rests on.
fn settle(r: &Record, asker: &Imports) -> Result<(), Arc<Wrong>> {
    settle_by(r, &|open| open.names(asker))
}

/// Has the kernel check the constant `n` of `env`'s own, if it got in without a check and nobody has yet: whoever has to rely on it finds then what came out. (The
/// constants of a file that was built before are checked beside one another like this, spec 043 FR41.)
pub fn check_now(env: &KernelEnvironment, n: &Name) {
    crate::initialize();
    let Ok(env) = Environment::of(env.obj().clone()) else {
        return;
    };
    let got_in = crate::nbe_bridge::got_in(&env, n);
    if let Some(open) = got_in.as_ref().and_then(|r| r.open.as_ref()) {
        // (what came out is kept with it)
        let _ = open.names(&env);
    }
}

/// The open constants that one names, if it's right itself ([`Open::names`]).
type Names<'a> = &'a dyn Fn(&Open) -> Result<Vec<Arc<Record>>, Arc<Wrong>>;

fn settle_by(r: &Record, names: Names<'_>) -> Result<(), Arc<Wrong>> {
    // One can name another that names another, thousands of times: the way there is kept here, and not on the stack.
    let mut way: Vec<(Arc<Open>, Vec<Arc<Record>>)> = Vec::new();
    let mut at = r.open.clone();
    loop {
        let found = match at.take() {
            None => Ok(()),
            Some(open) => match open.found.get() {
                Some(found) => found.clone(),
                None => {
                    let names = names(&open);
                    let found = names.as_ref().map(|_| ()).map_err(Arc::clone);
                    way.push((open, names.unwrap_or_default()));
                    found
                }
            },
        };
        if let Err(wrong) = found {
            // (everything on the way rests on it)
            if !matches!(wrong.why, Why::NoVerdict(_)) {
                let all = way.iter();
                all.for_each(|(open, _)| drop(open.found.set(Err(wrong.clone()))));
            }
            return Err(wrong);
        }
        at = loop {
            let Some((open, names)) = way.last_mut() else {
                return Ok(());
            };
            if let Some(next) = names.pop() {
                break next.open.clone();
            }
            drop(open.found.set(Ok(())));
            way.pop();
        };
    }
}

/// Whether the constant `r` of `env`'s own is an axiom of its own (spec 014 FR99, FR103): it's wrong, or nobody checked it, as the user
/// asked for; or it rests on such a one that isn't there any more as it was, so that nobody comes by it who goes through what `r` is
/// made of.
pub(crate) fn is_an_axiom(r: &Record, env: &Environment) -> bool {
    let Some(open) = &r.open else { return false };
    let unasked = asked_for();
    if unasked && open.names.get().is_none() {
        return true;
    }
    let Ok(names) = open.names(env) else {
        return true;
    };
    let is_there = |n: &Record| {
        let now = env.own().get(&n.fingerprint.name);
        now.is_some_and(|now| now.fingerprint == n.fingerprint)
    };
    let is_right = |n: &Record| match (unasked, &n.open) {
        (_, None) => true,
        (true, Some(open)) => matches!(open.found.get(), Some(Ok(()))),
        (false, _) => settle(n, env).is_ok(),
    };
    names.iter().any(|n| !is_there(n) && !is_right(n))
}

/// What the kernel has to say of the constants of `env`'s own that got in without a check (spec 014 FR103): a text for each that
/// isn't right, with `words` for an exception. Of one that rests on it nothing is said, unless that one isn't there any more as it
/// was.
pub(crate) fn said(env: &Environment, words: &dyn Fn(&Exception) -> String) -> Vec<String> {
    if !env.own().any_open() {
        return Vec::new();
    }
    let mut wrong: Vec<(Arc<Record>, Arc<Wrong>)> = Vec::new();
    env.own().each(&mut |r| {
        if let Err(w) = settle(r, env) {
            wrong.push((r.clone(), w));
        }
    });
    let itself = wrong.iter().filter(|(r, w)| w.is(r));
    let itself: FxHashSet<_> = itself.map(|(_, w)| w.read.name).collect();
    let says = |(r, w): &(Arc<Record>, Arc<Wrong>)| {
        (w.is(r) || !itself.contains(&w.read.name)).then(|| w.of(r, words))
    };
    wrong.iter().filter_map(says).collect()
}

/// Whether all constants of `env`'s own that got in without a check are right.
pub(crate) fn is_right(env: &Environment) -> bool {
    let mut is_right = true;
    if env.own().any_open() {
        env.own()
            .each(&mut |r| is_right = is_right && settle(r, env).is_ok());
    }
    is_right
}

/// What the kernel has to say of the constant `r`, or of the one among those that it rests on that isn't right.
pub(crate) fn said_of(
    r: &Record,
    env: &Environment,
    words: &dyn Fn(&Exception) -> String,
) -> Result<(), String> {
    settle(r, env).map_err(|w| w.words(words))
}

impl Wrong {
    /// Whether it's `r` itself that is wrong, and not one that it rests on.
    fn is(&self, r: &Record) -> bool {
        self.read == r.fingerprint
    }

    /// What to say of `r`, which is wrong or rests on it.
    fn of(&self, r: &Record, words: &dyn Fn(&Exception) -> String) -> String {
        let why = self.words(words);
        if self.is(r) {
            return why;
        }
        let n = name_to_string(records::name_of(r.info()));
        let on = &self.name;
        format!("'{n}' rests on what '{on}' said when it was added: {why}")
    }

    fn words(&self, of: &dyn Fn(&Exception) -> String) -> String {
        let n = &self.name;
        let of = |e: &Shared<Exception>| of(e.get());
        match &self.why {
            Why::Refused(e) => {
                format!(
                    "'{n}' was added without a check, and the kernel refuses it: {}",
                    of(e)
                )
            }
            Why::NoVerdict(e) => format!(
                "'{n}' was added without a check, and the kernel can't say whether it is right: {}\n(A file that wants no check \
                 says so: set_option debug.skipKernelTC true)",
                of(e)
            ),
            Why::Part => format!(
                "'{n}' was added without a check and without the rest of its declaration, with which alone the kernel can check it"
            ),
            Why::Changed => records::changed_name(n),
        }
    }
}

/// What an [`Open`] had: the constants that it names, and those of the environment that it got into.
type Had = (Vec<Arc<Record>>, Option<Records>);

thread_local! {
    /// What the ones had that are going now, on this thread.
    static GOING: RefCell<Option<Vec<Had>>> = const { RefCell::new(None) };
}

impl Drop for Open {
    /// One names another that names another, and got into an environment that has them: thousands of them go one after the other
    /// here, and not each inside the one before.
    fn drop(&mut self) {
        let names = self.names.take().and_then(Result::ok);
        let own = self.unchecked.as_mut();
        let had: Had = (
            names.unwrap_or_default(),
            own.map(|u| std::mem::take(&mut u.own)),
        );
        let is_first = GOING.try_with(|going| match &mut *going.borrow_mut() {
            Some(all) => {
                all.push(had);
                false
            }
            none => {
                *none = Some(vec![had]);
                true
            }
        });
        if is_first == Ok(true) {
            let next = || GOING.with(|going| going.borrow_mut().as_mut().and_then(Vec::pop));
            while let Some(had) = next() {
                drop(had);
            }
            GOING.with(|going| going.replace(None));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::records::tests::{a_record, an_open_record};

    /// spec 014 FR103: the user asks for constants without a check in the text of the file, wherever Lean's syntax has it, and not
    /// in a comment, in a string, or by what a program or a macro sets.
    #[test]
    fn a_file_asks_for_constants_without_a_check_in_its_text() {
        for asking in [
            "set_option debug.skipKernelTC true",
            "import Lean\nset_option  debug.skipKernelTC\n  true in\ntheorem t : 1 = 1 := rfl",
            "theorem t : 1 = 1 := by set_option «debug».skipKernelTC true in rfl",
            "example := set_option debug.skipKernelTC /- so -/ true in 1",
        ] {
            assert!(asks(asking), "{asking}");
        }
        for not_asking in [
            "",
            "theorem t : 1 = 1 := rfl",
            "set_option debug.skipKernelTC false",
            "-- set_option debug.skipKernelTC true\ntheorem t : 1 = 1 := rfl",
            "/- set_option debug.skipKernelTC true -/",
            "/-- set_option debug.skipKernelTC true -/ theorem t : 1 = 1 := rfl",
            "/-! set_option debug.skipKernelTC true -/",
            "#eval \"set_option debug.skipKernelTC true\"",
            "#eval r#\"set_option \"debug.skipKernelTC true\"#",
            "run_meta withOptions (debug.skipKernelTC.set · true) do addDecl d",
            "run_meta withOptions (·.setBool `debug.skipKernelTC true) do addDecl d",
            "set_option my.debug.skipKernelTC true",
        ] {
            assert!(!asks(not_asking), "{not_asking}");
        }
    }

    /// spec 014 FR103: what a program elaborates inside a file doesn't ask for the file; one command of the REPL's doesn't ask for
    /// another after it.
    #[test]
    fn a_text_asks_while_it_is_at_work() {
        let session = lean_obj::session::Session::new();
        let run = || {
            assert!(!asked_for());
            let file = AtWork::file(|| false);
            assert!(file.is_some() && AtWork::file(|| true).is_none());
            assert!(!asked_for());
            drop(file);
            let (one, other) = (AtWork::command(true), AtWork::command(false));
            assert!(asked_for() && one.asks() && !other.asks());
            drop(one);
            assert!(!asked_for() && AtWork::file(|| true).is_none());
            drop(other);
            let file = AtWork::file(|| true);
            assert!(asked_for());
            drop(file);
            edited(true);
            assert!(asked_for());
            edited(false);
            assert!(!asked_for());
        };
        assert!(session.run(run).is_ok());
    }

    /// spec 014 FR103: a constant that names an open one that names an open one, a hundred thousand times, is asked and goes in no more
    /// stack than one.
    #[test]
    fn a_long_chain_of_open_constants_takes_no_stack() {
        let run = || {
            let names = |open: &Open| open.names.get().expect("which it names").clone();
            let one = a_record(0, 0);
            let mut last = one.clone();
            for i in 1..100_000 {
                last = an_open_record(i, Open::by_name(vec![last]).expect("one"));
            }
            assert!(settle_by(&last, &names).is_ok());
            assert!(last.open.as_ref().is_some_and(|o| o.found.get().is_some()));
            drop(last);
            assert_eq!(Arc::strong_count(&one), 1);
        };
        let thread = slean_base::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(run);
        thread.expect("a thread").join().expect("no overflow");
    }
}
