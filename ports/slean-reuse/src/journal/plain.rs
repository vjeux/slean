//! spec 043 FR41: a command's steps as plain data, in which nothing has an address and nothing is code. That's what the module's own file keeps.
//!
//! What a step holds is plain data already, but for three things, which are said by name instead ([`Said`]): a function of slean's own ([`By`]), one of a program's,
//! by its name and what it's given; and an object that belongs to a registered extension, by the extension's place among all of its kind and its name. Whatever else can't
//! be said, a task or a reference or a structure that slean has in memory only, makes the whole command one that isn't kept.

use super::Done;
use lean_obj::closure::Closure;
use lean_obj::graph::{Node, node};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::environment::{EnvExtension, LeanEnvironment};
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap as HashMap, FxHashSet as HashSet};
use slean_lean::compiler_ir::compiler::ir::compiler_m::is_the_files_code;
use slean_lean::env::environment as env;
use slean_lean::env::journal::{By, Event, Kind, Steps, between, nothing_yet, taken_apart};
use std::cell::RefCell;
use std::rc::Rc;

/// The tag of a constructor's object that says what isn't plain: the highest there is. (Data of Lean's with an object of this tag isn't kept.)
const SAID: u8 = slean_rt::lean::LeanMaxCtorTag;

/// What such an object says, its first field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(usize)]
enum Said {
    /// One of [`By`]: which, and what it holds.
    Own,
    /// A program's function: its name, and what it holds.
    Program,
    /// An object of an extension's: of which registry, its place there, its name, and which field (0: itself).
    Extension,
    /// Data with one of these somewhere in it.
    Inside,
    /// An entry of `parserExtension`, whose parser is made of a constant: that entry as Lean writes it into a module's file.
    Parser,
    /// An attribute's implementation, which its builder makes: the entry of `attributeExtension` that Lean writes.
    Attribute,
}

fn said(what: Said, more: Vec<Obj>) -> Obj {
    let all: Vec<Obj> = [Obj::boxed(what as usize)]
        .into_iter()
        .chain(more)
        .collect();
    Obj::new_ctor_from(SAID, all, &[])
}

/// Where extensions are registered: those of an environment, the persistent ones and the scoped ones.
fn registries() -> [Vec<Obj>; 3] {
    let globals = [
        slean_lean::lean_globals::lean::environment::PERSISTENT_ENV_EXTENSIONS_REF
            .get()
            .clone()
            .into_obj(),
        slean_lean::lean_globals::lean::scoped_env_extension::SCOPED_ENV_EXTENSIONS_REF
            .get()
            .clone()
            .into_obj(),
    ];
    let [persistent, scoped] = globals.map(|r| {
        let all = lean_obj::monad::LeanRef::<LArray<Obj>>::new(r).expect("a reference");
        all.get().iter().cloned().collect()
    });
    let all = env::env_extensions();
    [
        all.iter().map(|e| e.as_obj().clone()).collect(),
        persistent,
        scoped,
    ]
}

/// The name of an extension of the registry `of`.
fn name_of(of: usize, ext: &Obj) -> Name {
    use lean_types::lean::environment::{
        EnvExtension, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    match of {
        0 => lean_types::compat::env_ext_name(EnvExtension::<Obj>::cast_ref(ext)),
        1 => PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
            .name()
            .clone(),
        _ => {
            let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(ext);
            PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext.ext().as_obj())
                .name()
                .clone()
        }
    }
}

/// The registered extensions, as a thread knows them.
struct Registered {
    all: [Vec<Obj>; 3],
    /// What belongs to one, by its address: what stands for it.
    known: HashMap<usize, Obj>,
}

impl Registered {
    /// Those that there are by now.
    fn now() -> Rc<Registered> {
        slean_base::session_cache! {
            static LAST: RefCell<Option<Rc<Registered>>> = const { RefCell::new(None) };
        }
        use slean_base::session_cache::Fresh as _;
        LAST.with_fresh(|last| {
            let mut last = last.borrow_mut();
            // (none is taken out)
            let count = env::env_extensions().len();
            match &*last {
                Some(is) if is.all[0].len() == count => is.clone(),
                _ => last.insert(Rc::new(Registered::new())).clone(),
            }
        })
    }

    fn new() -> Registered {
        let all = registries();
        let mut known = HashMap::default();
        for (of, all) in all.iter().enumerate() {
            for (at, ext) in all.iter().enumerate() {
                let name = name_of(of, ext).into_obj();
                let is = |field: usize| {
                    said(
                        Said::Extension,
                        vec![
                            Obj::boxed(of),
                            Obj::boxed(at),
                            name.clone(),
                            Obj::boxed(field),
                        ],
                    )
                };
                let fields = ext.ctor().map_or(&[][..], |c| c.fields());
                for (i, field) in fields.iter().enumerate() {
                    if matches!(node(field), Node::Closure { .. } | Node::Ctor { .. }) {
                        known.entry(field.addr()).or_insert_with(|| is(i + 1));
                    }
                }
                // (itself, also where it's another's field)
                known.insert(ext.addr(), is(0));
            }
        }
        Registered { all, known }
    }
}

/// Makes plain data of steps.
pub(crate) struct Plain {
    registered: Rc<Registered>,
    /// What an entry of Lean's own tables is made of, by its address ([`Plain::know_entry`]).
    known: HashMap<usize, Obj>,
    /// What was gone through, by its address: what stands for it, if it isn't plain itself.
    done: HashMap<usize, Option<Obj>>,
    /// Those that this made meanwhile, so that no other gets their addresses.
    made: Vec<Obj>,
    /// Why the kernel can't tell by itself that the constants of the steps so far are right, if it can't. (What's worked out for a constant is looked at once somebody takes it
    /// over.)
    pub(crate) believed: Option<&'static str>,
    /// Whether the steps are those of what's worked out.
    is_aside: bool,
    /// Proofs still run ([`Plain::so_far`]).
    is_so_far: bool,
}

impl Plain {
    pub(crate) fn new() -> Plain {
        Plain {
            registered: Registered::now(),
            known: HashMap::default(),
            done: HashMap::default(),
            made: Vec::new(),
            believed: None,
            is_aside: false,
            is_so_far: false,
        }
    }

    /// One for whoever asks while proofs still run: of a branch it says what's promised to others alone ([`outlined`]).
    pub(crate) fn so_far() -> Plain {
        Plain {
            is_so_far: true,
            ..Plain::new()
        }
    }

    /// The steps from the list `was` to the list `now`, as plain data.
    pub(crate) fn steps(&mut self, was: &Obj, now: &Obj) -> Done<Obj> {
        let steps = between(was, now).ok_or("the environment came another way")?;
        self.all(was, &steps)
    }

    fn all(&mut self, from: &Obj, steps: &Steps) -> Done<Obj> {
        // (where another environment branches off, for who names one: how many of these steps came before)
        let own: HashMap<usize, usize> = std::iter::once((from.addr(), 0))
            .chain(
                steps
                    .0
                    .iter()
                    .enumerate()
                    .map(|(i, (_, list))| (list.addr(), i + 1)),
            )
            .collect();
        let all = steps.0.iter().map(|(step, _)| self.step(step, &own));
        Ok(LArray::from_vec(all.collect::<Done<Vec<Obj>>>()?).into_obj())
    }

    fn step(&mut self, step: &LArray<Obj>, own: &HashMap<usize, usize>) -> Done<Obj> {
        let (first, given) = step
            .as_slice()
            .split_first()
            .ok_or("a step without a word")?;
        let kind = Kind::numbered(first).ok_or("a step of no kind")?;
        let mut out = vec![first.clone()];
        match kind {
            Kind::Async | Kind::Checked => {
                let (events, given) = given.split_last().ok_or("a branch without its events")?;
                for word in given {
                    out.push(self.data(word)?);
                }
                out.push(self.events(events)?);
            }
            Kind::Realize => {
                let (did, given) = given.split_last().ok_or("a realization without a word")?;
                for word in given {
                    out.push(self.data(word)?);
                }
                let did = LOption::<Obj>::cast_ref(did).get();
                let did = did.ok_or("something was worked out, and nobody wrote down how")?;
                if did.is_array() {
                    out.push(did.clone());
                    return Ok(LArray::from_vec(out).into_obj());
                }
                let did = Prod::<Obj, Obj>::cast_ref(did);
                if !crate::answers::says_nothing(did.snd()) {
                    return Err("something was said where it was worked out".into());
                }
                let was = std::mem::replace(&mut self.is_aside, true);
                let steps = self.steps(&nothing_yet(), did.fst());
                self.is_aside = was;
                out.push(steps?);
            }
            Kind::TakeOver => {
                let [exporting, old, new, skips] = given else {
                    return Err("constants taken over without a word".into());
                };
                out.push(exporting.clone());
                for list in [old, new] {
                    let list = LOption::<Obj>::cast_ref(list).get();
                    let list = list.ok_or("an environment without a journal")?;
                    let mut at = list.clone();
                    let place = loop {
                        if let Some(place) = own.get(&at.addr()) {
                            break *place;
                        }
                        at = taken_apart(&at)
                            .ok_or("an environment of another journal")?
                            .1;
                    };
                    let steps = between(&at, list).ok_or("a list that ends elsewhere")?;
                    out.push(Obj::boxed(place));
                    out.push(self.all(&at, &steps)?);
                }
                out.push(skips.clone());
            }
            Kind::Declare => {
                use lean_types::lean::declaration::{Declaration, DeclarationView};
                let [_, decl, _, _, checked, _] = given else {
                    return Err("a declaration without a word".into());
                };
                let is_axiom = matches!(
                    Declaration::cast_ref(decl).view(),
                    DeclarationView::AxiomDecl { .. }
                );
                if !self.is_aside {
                    self.believed = self.believed.or(match checked.unbox() {
                        _ if is_axiom => Some("it adds an axiom"),
                        Some(1) => None,
                        _ => Some("it adds a constant that the kernel didn't check"),
                    });
                }
                for word in given {
                    out.push(self.data(word)?);
                }
            }
            Kind::Branch => {}
            Kind::Otherwise => {
                let by = given.last().filter(|by| by.is_string());
                let by = by.map_or("", |by| LString::cast_ref(by).as_str());
                return Err(format!("it changed the environment by `{by}`"));
            }
            Kind::Write => {
                let ext =
                    EnvExtension::<Obj>::cast_ref(given.get(1).ok_or("a table without a name")?);
                self.know_entry(ext, given.get(2).ok_or("a write without its function")?)?;
                for word in given {
                    let word = self.data(word);
                    out.push(word.map_err(|why| {
                        format!(
                            "{why}, in the table {}",
                            lean_types::compat::env_ext_name(ext)
                        )
                    })?);
                }
            }
            _ => {
                for word in given {
                    out.push(self.data(word)?);
                }
            }
        }
        Ok(LArray::from_vec(out).into_obj())
    }

    /// Two of Lean's own tables have entries with functions that slean makes, a parser out of a constant and an attribute out of its builder's arguments:
    /// what `f` puts into the table `ext` is said by what that's made of. And a state that's put there whole isn't said: it's all that the table has.
    fn know_entry(&mut self, ext: &EnvExtension<Obj>, f: &Obj) -> Done<()> {
        use lean_types::lean::environment::{
            PersistentEnvExtension, PersistentEnvExtensionApi as _,
        };
        use lean_types::lean::parser::extension::{Entry, EntryView};
        use lean_types::lean::scoped_env_extension as scoped;
        use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
        use slean_lean::lean_globals::lean::attributes::ATTRIBUTE_EXTENSION;
        use slean_lean::lean_globals::lean::parser::extension::PARSER_EXTENSION;
        let entry = match By::of(f) {
            Some((By::AddEntry | By::LocalEntry, [_, entry])) => entry,
            Some((By::ModifyState | By::SimpleModifyState | By::OnBuiltEntries, [f])) => {
                return self.know_entry(ext, f);
            }
            Some((By::SetState | By::SetAll | By::SimpleSetState, _)) => {
                return Err("a state that was put there whole".into());
            }
            _ => return Ok(()),
        };
        let is = |table: &PersistentEnvExtension<Obj, Obj, Obj>| {
            table.to_env_extension().as_obj().ptr_eq(ext.as_obj())
        };
        if is(PersistentEnvExtension::cast_ref(
            ATTRIBUTE_EXTENSION.get().as_obj(),
        )) {
            let both = Prod::<Obj, Obj>::cast_ref(entry);
            let of = said(Said::Attribute, vec![both.fst().clone()]);
            self.made.push(both.snd().clone());
            self.known.insert(both.snd().addr(), of);
        }
        if is(PersistentEnvExtension::cast_ref(
            PARSER_EXTENSION.get().ext().as_obj(),
        )) {
            let entry = match By::of(f) {
                Some((By::AddEntry, _)) => match scoped::Entry::<Obj>::cast_ref(entry).view() {
                    scoped::EntryView::Global { a0 } => a0.clone(),
                    scoped::EntryView::Scoped { a1, .. } => a1.clone(),
                },
                _ => entry.clone(),
            };
            if let EntryView::Parser { .. } = Entry::cast_ref(&entry).view() {
                let of = slean_lean::parser::safe::extension::entry_to_olean_entry(
                    Entry::cast_ref(&entry),
                );
                self.known
                    .insert(entry.addr(), said(Said::Parser, vec![of.into_obj()]));
                self.made.push(entry);
            }
        }
        Ok(())
    }

    /// The events of a branch: each with what was given, whether its steps begin at the branch's start again, and these.
    fn events(&mut self, events: &Obj) -> Done<Obj> {
        let events = lean_obj::monad::LeanRef::<LArray<Obj>>::new(events.clone());
        let events = events.ok_or("a branch without its events")?.get();
        if events.is_empty() && !self.is_so_far {
            return Err("a branch that nobody ended".into());
        }
        let mut out = Vec::new();
        let mut at = nothing_yet();
        for event in events.iter() {
            let event = LArray::<Obj>::cast_ref(event);
            let (first, given) = event
                .as_slice()
                .split_first()
                .ok_or("an event without a word")?;
            let mut words = vec![first.clone()];
            if Event::numbered(first) == Some(Event::Signature) {
                for word in given {
                    words.push(self.data(word)?);
                }
                out.push(LArray::from_vec(words).into_obj());
                continue;
            }
            if self.is_so_far {
                continue;
            }
            let (list, given) = given.split_last().ok_or("an event without its list")?;
            for word in given {
                words.push(self.data(word)?);
            }
            let list = LOption::<Obj>::cast_ref(list).get();
            let list = list.ok_or("a branch that's no more in its journal")?;
            // (it can have gone back behind what the last event had)
            let (anew, from, steps) = match between(&at, list) {
                Some(steps) => (false, at.clone(), steps),
                None => {
                    let all = between(&nothing_yet(), list).ok_or("a branch of another journal")?;
                    (true, nothing_yet(), all)
                }
            };
            words.push(Obj::boxed(anew.into()));
            words.push(self.all(&from, &steps)?);
            out.push(LArray::from_vec(words).into_obj());
            at = list.clone();
        }
        Ok(LArray::from_vec(out).into_obj())
    }

    /// `o`, or what stands for it.
    pub(crate) fn data(&mut self, o: &Obj) -> Done<Obj> {
        Ok(match self.gone_through(o)? {
            None => o.clone(),
            Some(o) if o.tag() == Some(SAID) => o,
            Some(o) => said(Said::Inside, vec![o]),
        })
    }

    /// Whether `o` is data alone, with no function and nothing else that something has to stand for.
    pub(crate) fn is_data(&mut self, o: &Obj) -> bool {
        matches!(self.gone_through(o), Ok(None))
    }

    /// What stands for `o`; `None` where it's plain itself.
    fn gone_through(&mut self, o: &Obj) -> Done<Option<Obj>> {
        enum Job {
            Look(Obj),
            /// Its parts are done.
            Make(Obj),
        }
        let mut jobs = vec![Job::Look(o.clone())];
        while let Some(job) = jobs.pop() {
            match job {
                Job::Look(o) => {
                    if o.is_scalar() || self.done.contains_key(&o.addr()) {
                        continue;
                    }
                    let known = self.known.get(&o.addr());
                    if let Some(is) = known.or_else(|| self.registered.known.get(&o.addr())) {
                        self.done.insert(o.addr(), Some(is.clone()));
                        continue;
                    }
                    if env::is_env(&o) || env::is_kernel_env(&o) {
                        return Err("an environment that it keeps".into());
                    }
                    let parts: Vec<Obj> = match node(&o) {
                        Node::Ctor { tag: SAID, .. } => {
                            return Err("an object with a constructor's highest number".into());
                        }
                        Node::Ctor { fields, .. } | Node::Array(fields) => fields.to_vec(),
                        Node::Closure { .. } => function(&o)?.1,
                        Node::Thunk(Some(value)) => vec![value.clone()],
                        Node::Thunk(None) => {
                            return Err("something that isn't worked out yet".into());
                        }
                        Node::Ref(_) => return Err("a reference".into()),
                        Node::Opaque(tag) if tag != slean_rt::lean::LeanMPZ => {
                            return Err(format!("an object of the runtime's (tag {tag})"));
                        }
                        _ => Vec::new(),
                    };
                    // (it stays where it is while its parts are gone through)
                    self.made.push(o.clone());
                    jobs.push(Job::Make(o));
                    jobs.extend(parts.into_iter().filter(|p| !p.is_scalar()).map(Job::Look));
                }
                Job::Make(o) => {
                    if self.done.contains_key(&o.addr()) {
                        continue;
                    }
                    let made = self.made_of(&o)?;
                    self.done.insert(o.addr(), made);
                }
            }
        }
        Ok(self.done.get(&o.addr()).cloned().flatten())
    }

    /// What stands for a part that's done.
    fn part(&self, o: &Obj) -> Option<&Obj> {
        self.done.get(&o.addr())?.as_ref()
    }

    /// What stands for `o`, whose parts are done.
    fn made_of(&self, o: &Obj) -> Done<Option<Obj>> {
        let is_plain = |parts: &[Obj]| {
            parts
                .iter()
                .all(|p| p.is_scalar() || self.part(p).is_none())
        };
        let now = |p: &Obj| match p.is_scalar() {
            true => p.clone(),
            false => self.part(p).unwrap_or(p).clone(),
        };
        Ok(match node(o) {
            Node::Closure { .. } => {
                let ((what, name), held) = function(o)?;
                // (what it holds is known to be data by itself: whoever reads it looks inside where that's said)
                let held = held.iter().map(|p| match p.is_scalar() {
                    true => p.clone(),
                    false => match self.part(p) {
                        None => p.clone(),
                        Some(o) if o.tag() == Some(SAID) => o.clone(),
                        Some(o) => said(Said::Inside, vec![o.clone()]),
                    },
                });
                Some(said(what, std::iter::once(name).chain(held).collect()))
            }
            Node::Ctor {
                tag,
                fields,
                scalars,
            } if !is_plain(fields) => Some(Obj::new_ctor_from(
                tag,
                fields.iter().map(now).collect::<Vec<_>>(),
                scalars,
            )),
            Node::Array(all) if !is_plain(all) => {
                Some(LArray::from_vec(all.iter().map(now).collect()).into_obj())
            }
            Node::Thunk(Some(value)) if !is_plain(std::slice::from_ref(value)) => {
                return Err("a function in something that was worked out late".into());
            }
            _ => None,
        })
    }
}

/// The function `f`: how it's said and by which name, and what it holds.
#[allow(clippy::type_complexity)]
fn function(f: &Obj) -> Done<((Said, Obj), Vec<Obj>)> {
    if let Some((by, held)) = By::of(f) {
        return Ok(((Said::Own, Obj::boxed(by as usize)), held.to_vec()));
    }
    // (one that was compiled just in time stands for the interpreter's own)
    let f = lean_obj::states::stands_for(f.addr()).unwrap_or_else(|| f.clone());
    let Node::Closure { fun, fixed, .. } = node(&f) else {
        return Err("a function that's none".into());
    };
    let held = lean_obj::states::received(fun, fixed);
    // (the declaration is the last of what's the interpreter's own)
    let its_own = fixed.len() - held.len();
    let decl = its_own.checked_sub(1).and_then(|i| fixed.get(i));
    let name = decl.and_then(|d| match d.ctor()?.fields() {
        // (one of Lean's, which runs as slean has it: its name alone)
        [_, _] => Some(d.clone()),
        [name, _, _, ..] => Some(name.clone()),
        _ => None,
    });
    let name = name.ok_or_else(|| {
        let at = lean_obj::graph::unboxed_entry_offset(fun, fixed);
        format!(
            "a function of slean's that has no name here ({:x} {} fixed)",
            at.unwrap_or(fun as _),
            fixed.len()
        )
    })?;
    Ok(((Said::Program, name), held.to_vec()))
}

/// Whether somebody has to run code of the file's own to know what the plain data `o` stands for in `env`, or once he knows: a function of its commands', or a parser that's made of a constant of theirs.
/// (That of the imports is what it was, and so are the builders of attributes, which only imports register.)
pub(crate) fn has_own_code(o: &Obj, env: &LeanEnvironment) -> bool {
    use lean_types::lean::parser::extension::{OLeanEntry, OLeanEntryView};
    let is_own = |name: &Name| is_the_files_code(env, name);
    let (mut seen, mut todo) = (HashSet::default(), vec![(o.clone(), false)]);
    while let Some((o, inside)) = todo.pop() {
        if o.is_scalar() || !seen.insert((o.addr(), inside)) {
            continue;
        }
        match node(&o) {
            Node::Ctor {
                tag: SAID, fields, ..
            } => {
                let is = |what: Said| fields.first().and_then(|w| w.unbox()) == Some(what as usize);
                let of = |what: Said| fields.get(1).filter(|_| is(what));
                let made_of = |entry: &Obj| match OLeanEntry::cast_ref(entry).view() {
                    OLeanEntryView::Parser { decl_name, .. } => is_own(decl_name),
                    _ => false,
                };
                if of(Said::Program).is_some_and(|name| is_own(Name::cast_ref(name)))
                    || of(Said::Parser).is_some_and(made_of)
                {
                    return true;
                }
                todo.extend(fields.iter().map(|x| (x.clone(), is(Said::Inside))));
            }
            // (nothing of the kind is in data, but where that's said)
            Node::Ctor { fields, .. } | Node::Array(fields) if inside => {
                todo.extend(fields.iter().map(|x| (x.clone(), true)));
            }
            _ => {}
        }
    }
    false
}

/// What the plain data `o` stands for in `env`.
pub(crate) fn whole(o: &Obj, env: &LeanEnvironment) -> Done<Obj> {
    Whole::new().of(o, env)
}

/// What plain data stands for, in the environment that a step begins with.
pub(crate) struct Whole {
    registered: Rc<Registered>,
}

impl Whole {
    pub(crate) fn new() -> Whole {
        Whole {
            registered: Registered::now(),
        }
    }

    /// What `o` stands for. `on`: where a program's functions are looked up. (A list of functions is as deep as it's long: what's in something is read before that.)
    pub(crate) fn of(&self, o: &Obj, on: &LeanEnvironment) -> Done<Obj> {
        let is_said = |o: &Obj| o.tag() == Some(SAID);
        if !is_said(o) {
            return Ok(o.clone());
        }
        let mut done: HashMap<usize, Obj> = HashMap::default();
        let mut jobs = vec![(o.clone(), false)];
        while let Some((o, are_read)) = jobs.pop() {
            if o.is_scalar() || done.contains_key(&o.addr()) {
                continue;
            }
            if !are_read {
                let first = read_before(&o);
                jobs.push((o, true));
                jobs.extend(first.into_iter().map(|part| (part, false)));
                continue;
            }
            let now = |p: &Obj| match p.is_scalar() {
                true => p.clone(),
                false => done.get(&p.addr()).unwrap_or(p).clone(),
            };
            let as_it_is = |parts: &[Obj]| parts.iter().all(|p| now(p).ptr_eq(p));
            let made = match node(&o) {
                Node::Ctor {
                    tag: SAID, fields, ..
                } => {
                    let held = fields.iter().skip(2);
                    let held = held.map(|h| if is_said(h) { now(h) } else { h.clone() });
                    self.one(&o, fields.get(1).map(now), held.collect(), on)?
                }
                Node::Ctor {
                    tag,
                    fields,
                    scalars,
                } if !as_it_is(fields) => {
                    Obj::new_ctor_from(tag, fields.iter().map(now).collect::<Vec<_>>(), scalars)
                }
                Node::Array(parts) if !as_it_is(parts) => {
                    LArray::from_vec(parts.iter().map(now).collect()).into_obj()
                }
                _ => o.clone(),
            };
            done.insert(o.addr(), made);
        }
        done.remove(&o.addr()).ok_or_else(|| "nothing".into())
    }

    /// What `o` says, whose second word stands for `first`, and those behind it for `held`.
    fn one(&self, o: &Obj, first: Option<Obj>, held: Vec<Obj>, on: &LeanEnvironment) -> Done<Obj> {
        let c = o.ctor().ok_or("an object without fields")?;
        let field = |i: usize| {
            c.fields()
                .get(i)
                .ok_or("something that's said in too few words")
        };
        let is = |what: Said| c.fields().first().and_then(|w| w.unbox()) == Some(what as usize);
        if is(Said::Own) {
            let by = By::numbered(field(1)?).ok_or("a function of slean's that there isn't")?;
            return Ok(by.with(held));
        }
        if is(Said::Program) {
            let name = Name::from_obj(field(1)?.clone());
            return program(&name, held, on);
        }
        if is(Said::Extension) {
            let number = |i: usize| -> Done<usize> { Ok(field(i)?.unbox().ok_or("no number")?) };
            let (of, at, which) = (number(1)?, number(2)?, number(4)?);
            let ext = self.registered.all.get(of).and_then(|all| all.get(at));
            let ext = ext.filter(|ext| name_of(of, ext) == *Name::cast_ref(field(3).unwrap_or(o)));
            let ext = ext.ok_or("an extension that isn't registered here")?;
            return Ok(match which.checked_sub(1) {
                None => ext.clone(),
                Some(i) => {
                    let its = ext.ctor().and_then(|c| c.fields().get(i).cloned());
                    its.ok_or("an extension without that field")?
                }
            });
        }
        if is(Said::Parser) {
            let entry = lean_types::lean::parser::extension::OLeanEntry::cast_ref(field(1)?);
            return parser(entry, on);
        }
        if is(Said::Attribute) {
            let entry =
                lean_types::lean::attributes::AttributeExtensionOLeanEntry::cast_ref(field(1)?);
            let made = slean_lean::env::attributes::mk_attribute_impl_of_entry(entry.clone());
            return made.map(Value::into_obj).map_err(super::as_said);
        }
        let inside = first.filter(|_| is(Said::Inside));
        inside.ok_or_else(|| "something that nobody can read".into())
    }
}

/// What's in `o` that has to be read before it: all of data in which something's said, and what a function holds where that's no plain data.
fn read_before(o: &Obj) -> Vec<Obj> {
    match node(o) {
        Node::Ctor {
            tag: SAID, fields, ..
        } => {
            let is = |what: Said| fields.first().and_then(|w| w.unbox()) == Some(what as usize);
            if is(Said::Inside) {
                return fields.get(1).into_iter().cloned().collect();
            }
            let held = fields.iter().skip(2);
            let held = held.filter(|h| h.tag() == Some(SAID));
            match is(Said::Own) || is(Said::Program) {
                true => held.cloned().collect(),
                false => Vec::new(),
            }
        }
        Node::Ctor { fields, .. } | Node::Array(fields) => fields.to_vec(),
        _ => Vec::new(),
    }
}

/// The entry of `parserExtension` that Lean writes as `entry`: with the parser made of its constant at once, as the command that declared it had it. (An import has it made when somebody first parses
/// with it.)
fn parser(
    entry: &lean_types::lean::parser::extension::OLeanEntry,
    on: &LeanEnvironment,
) -> Done<Obj> {
    use lean_types::lean::parser::extension::{
        Entry, EntryApi as _, OLeanEntryView, StateApi as _,
    };
    use slean_lean::parser::safe::extension::{ext_state, mk_parser_of_constant};
    let OLeanEntryView::Parser {
        cat_name,
        decl_name,
        prio,
        ..
    } = entry.view()
    else {
        return Err("an entry without a parser".into());
    };
    let opts = slean_lean::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    let ctx = lean_types::lean::environment::Context::mk(on.clone(), opts);
    let made = mk_parser_of_constant(ext_state(on).categories(), decl_name, &ctx);
    let (leading, p) = made.map_err(super::as_said)?;
    let (cat_name, decl_name) = (cat_name.clone(), decl_name.clone());
    Ok(Entry::parser(cat_name, decl_name, leading, p, prio.clone()).into_obj())
}

/// The function `name` of a program's, holding `held`.
fn program(name: &Name, held: Vec<Obj>, on: &LeanEnvironment) -> Done<Obj> {
    use lean_types::init::prelude::ExceptView;
    let opts = slean_lean::lean_globals::lean::data::options::EMPTY.get();
    let f = lean_types::externs::lean::environment::eval_const_core::<Obj>(on, opts, name);
    match f.view() {
        ExceptView::Ok { a0 } if held.is_empty() => Ok(a0.clone()),
        ExceptView::Ok { a0 } => Ok(Closure::from_obj(a0.clone()).into_apply(held)),
        ExceptView::Error { a0 } => {
            let why = LString::cast_ref(a0.as_obj()).as_str().to_string();
            Err(format!("a program's function isn't there: {why}"))
        }
    }
}

/// `steps`, plain data that says what a command did, `by` lines further down: where its declarations stand, and its modules' documentation. An error where one of these
/// stands anywhere but on the lines `own`, counted from 0, which are the command's.
pub(crate) fn moved(steps: &Obj, own: std::ops::RangeInclusive<u64>, by: i64) -> Done<Obj> {
    let all = LArray::<Obj>::cast_ref(steps).iter();
    let all = all
        .map(|step| moved_step(step, &own, by))
        .collect::<Done<Vec<_>>>()?;
    Ok(LArray::from_vec(all).into_obj())
}

fn moved_step(step: &Obj, own: &std::ops::RangeInclusive<u64>, by: i64) -> Done<Obj> {
    let step = LArray::<Obj>::cast_ref(step);
    let kind = step
        .get(0)
        .and_then(Kind::numbered)
        .ok_or("a step of no kind")?;
    let mut words: Vec<Obj> = step.iter().cloned().collect();
    let steps = |word: Option<&mut Obj>| -> Done<()> {
        let word = word.ok_or("a step that lacks a word")?;
        *word = moved(word, own.clone(), by)?;
        Ok(())
    };
    match kind {
        Kind::Async | Kind::Checked => {
            let events = words.last_mut().ok_or("a branch without its events")?;
            let all = LArray::<Obj>::cast_ref(events).iter().map(|event| {
                let event = LArray::<Obj>::cast_ref(event);
                let mut words: Vec<Obj> = event.iter().cloned().collect();
                if words.first().and_then(Event::numbered) != Some(Event::Signature) {
                    steps(words.last_mut())?;
                }
                Ok(LArray::from_vec(words).into_obj())
            });
            *events = LArray::from_vec(all.collect::<Done<Vec<Obj>>>()?).into_obj();
        }
        Kind::Realize => steps(words.last_mut())?,
        Kind::TakeOver => {
            steps(words.get_mut(3))?;
            steps(words.get_mut(5))?;
        }
        Kind::Write => {
            let f = moved_write(&words, own, by)?;
            if let (Some(f), Some(word)) = (f, words.get_mut(3)) {
                *word = f;
            }
        }
        _ => {}
    }
    Ok(LArray::from_vec(words).into_obj())
}

/// The function of a write into one of the two tables that say where something stands; `None` for any other.
fn moved_write(words: &[Obj], own: &std::ops::RangeInclusive<u64>, by: i64) -> Done<Option<Obj>> {
    use lean_types::lean::data::declaration_range::{DeclarationRange, DeclarationRanges};
    use slean_lean::reuse::kept::{MODULE_DOCS, RANGES};
    let [_, _, ext, f, ..] = words else {
        return Err("a write that lacks a word".into());
    };
    let name = ext.ctor().filter(|_| ext.tag() == Some(SAID));
    let name = name
        .and_then(|c| c.fields().get(3).cloned())
        .ok_or("a table without a name")?;
    let is = |table| lean_types::names::is(Name::cast_ref(&name), table);
    if !is(RANGES) && !is(MODULE_DOCS) {
        return Ok(None);
    }
    let its = f
        .ctor()
        .filter(|_| f.tag() == Some(SAID))
        .map(|c| c.fields());
    let [what, by_what, add, entry] = its.unwrap_or_default() else {
        return Err("a place that isn't written as an entry".into());
    };
    if what.unbox() != Some(Said::Own as usize) || By::numbered(by_what) != Some(By::AddEntry) {
        return Err("a place that isn't written as an entry".into());
    }
    let position = |p: &lean_types::lean::data::position::Position| -> Done<_> {
        let line = p.line().to_u64().and_then(|line| line.checked_sub(1));
        let line = line
            .filter(|line| own.contains(line))
            .ok_or("a place that isn't its own")?;
        let line = line
            .checked_add_signed(by)
            .ok_or("a place above the file")?;
        Ok(p.clone().with_line(lean_obj::Nat::from_u64(line + 1)))
    };
    let range = |r: &DeclarationRange| -> Done<DeclarationRange> {
        let (pos, end) = (position(r.pos())?, position(r.end_pos())?);
        Ok(r.clone().with_pos(pos).with_end_pos(end))
    };
    let entry = Prod::<Obj, Obj>::cast_ref(entry);
    let place = match is(RANGES) {
        true => {
            let its = DeclarationRanges::cast_ref(entry.snd());
            let (whole, selected) = (range(its.range())?, range(its.selection_range())?);
            its.clone()
                .with_range(whole)
                .with_selection_range(selected)
                .into_obj()
        }
        // (a `ModuleDoc`: its text, then its range)
        false => range(DeclarationRange::cast_ref(entry.snd()))?.into_obj(),
    };
    let entry = Prod::<Obj, Obj>::new(entry.fst().clone(), place).into_obj();
    Ok(Some(said(
        Said::Own,
        vec![by_what.clone(), add.clone(), entry],
    )))
}
