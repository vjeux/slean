//! spec 043 FR39: what a module's own file keeps of its commands: what each did to the environment ([`crate::journal`]), and what it read. The next build of
//! the module, whose text is another by then, gives back those that would do the same again ([`crate::given`]).
//!
//! It's kept in the form that a module's file has: as the entries of a module that nobody imports, behind the module's own ([`slean_pack::made_of`]).

use lean_obj::{LArray, LByteArray, LString, Nat, Obj, Shared, Value};
use lean_types::init::meta_types::NameGenerator;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::DeclNameGenerator;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::elab::command::scope::{Scope, ScopeView};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_base::hash::{Digest, digest};
use slean_base::names;
use slean_lean::reuse::kept::{COMPARED, same};
use slean_lean::server::server::references::kept::Refs;
use slean_record::{Fp, Recording};
use std::collections::HashMap;
use std::sync::Arc;

/// A module's commands.
pub(crate) struct Commands {
    /// What its run was given beside the text ([`crate::given::over`]).
    pub over: Digest,
    /// What stands before the first one.
    pub header: Extent,
    pub all: Vec<Command>,
    /// What the last one left.
    pub last: Stand,
    /// How often what ran has asked again for what nobody had changed ([`slean_record::cells::asked_in_vain`]), in this run or any that it was given something of, but for one in which somebody waited.
    pub in_vain: usize,
}

/// How long a piece of the text is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Extent {
    pub bytes: usize,
    /// Its line breaks.
    pub breaks: usize,
}

impl Extent {
    pub(crate) fn of(text: &str) -> Extent {
        Extent {
            bytes: text.len(),
            breaks: text.bytes().filter(|&b| b == b'\n').count(),
        }
    }
}

/// A command, from where the parser was before it to where it was behind it.
#[derive(Clone)]
pub(crate) struct Command {
    /// The digest of its text, and of what the parser made of that ([`parsed_as`]).
    pub text: Digest,
    pub syntax: Digest,
    pub extent: Extent,
    /// How many blanks stand before it on its line; `None` where anything else does.
    pub column: Option<usize>,
    /// What it found beside the environment.
    pub found: Stand,
    /// The quotation contexts that it took.
    pub contexts: Shared<LArray<Name>>,
    /// Why it runs each time.
    pub runs: Option<String>,
    /// Why it's elaborated each time for what it says, beside the commands below it.
    pub says: Option<String>,
    /// What it read itself, but for reference cells.
    pub read: Arc<Recording>,
    /// The cells that it used ([`crate::cells`]). (One that had been written by then is among them, and the command runs each time.)
    pub cells: Vec<Fp>,
    /// What its linters read of the environment together, as the list of them is; what one of them read is with that one.
    pub lint: Arc<Recording>,
    pub linters: Vec<Linter>,
    /// What each did with cells, one after the other.
    pub uses: Vec<Use>,
    /// What it refers to, for the module's `.ilean`.
    pub refs: Refs,
    /// Its steps, as plain data; none where some of them can't be said (`is_told`).
    pub steps: Shared<Obj>,
    pub is_told: bool,
    /// How many tasks of code quality entries it adds to the state.
    pub adds: usize,
}

/// A linter of a command's that read something, so that it may say something else where the command does the same again.
#[derive(Clone, Debug)]
pub(crate) struct Linter {
    pub name: names::Name,
    /// What it read of the environment.
    pub lint: Arc<Recording>,
    pub read: Beyond,
    pub cells: Vec<Fp>,
}

/// What a linter did with a reference cell ([`crate::cells`]). (Two of one name have one each, in the order in which they run.)
#[derive(Clone)]
pub(crate) struct Use {
    pub linter: names::Name,
    pub cell: Fp,
    /// What it found there as it used it first, if nobody else wrote it from then until the linter's end.
    pub found: Content,
    /// What it left there, if it wrote it.
    pub left: Option<Content>,
}

/// What a cell held, as plain data, for a file.
#[derive(Clone)]
pub(crate) enum Content {
    /// Nobody can say it.
    Untold,
    /// What the initializers had left there.
    First,
    Is(Shared<Obj>),
}

impl Content {
    fn to_obj(&self) -> [Obj; 2] {
        match self {
            Content::Untold => [0, 0].map(Obj::boxed),
            Content::First => [1, 0].map(Obj::boxed),
            Content::Is(its) => [Obj::boxed(2), its.get().clone()],
        }
    }

    fn from_words(its: &mut Words) -> Option<Content> {
        let (is, content) = (its.object()?.unbox()?, its.object()?);
        Some(match is {
            0 => Content::Untold,
            1 => Content::First,
            _ => Content::Is(Shared::new(content)),
        })
    }

    /// Whether both are known, and one is what the other is.
    pub(crate) fn is(&self, other: &Content) -> bool {
        match (self, other) {
            (Content::First, Content::First) => true,
            (Content::Is(a), Content::Is(b)) => same(a.get(), b.get()),
            _ => false,
        }
    }
}

impl Use {
    fn to_obj(&self) -> Obj {
        let [is_found, found] = self.found.to_obj();
        let [is_left, left] = self.left.as_ref().unwrap_or(&Content::Untold).to_obj();
        list([
            lean_types::names::object(&self.linter).into_obj(),
            fps(&[self.cell]),
            is_found,
            found,
            Obj::boxed(self.left.is_some().into()),
            is_left,
            left,
        ])
    }

    fn from_obj(o: &Obj) -> Option<Use> {
        let mut its = Words::of(o)?;
        Some(Use {
            linter: lean_types::names::kept(&Name::from_obj(its.object()?)),
            cell: *its.fps()?.first()?,
            found: Content::from_words(&mut its)?,
            left: {
                let has_written = its.object()?.unbox() == Some(1);
                Some(Content::from_words(&mut its)?).filter(|_| has_written)
            },
        })
    }
}

/// What a linter read beside the environment.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Beyond {
    /// What nobody can tell: the file's text, a cell that a command has written; or it wrote one itself.
    pub any: bool,
    /// At which bytes the command stands, on which lines, and which numbers its names have.
    pub bytes: bool,
    pub lines: bool,
    pub numbers: bool,
    /// What the command says of its terms and tactics: only where the command itself runs is that there.
    pub trees: bool,
    /// What the stateful linters of the command above handed on.
    pub handed: bool,
}

impl Beyond {
    fn parts(&mut self) -> [&mut bool; 6] {
        [
            &mut self.any,
            &mut self.bytes,
            &mut self.lines,
            &mut self.numbers,
            &mut self.trees,
            &mut self.handed,
        ]
    }
}

/// What a command's state has beside the environment, for the next one.
#[derive(Clone)]
pub(crate) struct Stand {
    /// The generators of fresh names, of macro scopes and of auxiliary declarations' names.
    pub fresh: Shared<NameGenerator>,
    pub scope: Shared<Nat>,
    pub aux: Shared<DeclNameGenerator>,
    pub scopes: Scoped,
    /// What the stateful linters of the commands above hand on, where that's data alone; `First` where none has left anything. (Known once they've ended: [`crate::given`].)
    pub states: Content,
}

/// A state's scopes, told by digests: of what they are, with how deep a command may go and whether its info trees are kept, and of the bytes and the lines at which the syntax in them stands (`variable` binders, `attribute` instances), which
/// commands further up had.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Scoped {
    pub are: Digest,
    pub bytes: Digest,
    pub lines: Digest,
}

impl Stand {
    /// What `state` has. `breaks`: where the lines of the text end.
    pub(crate) fn of(state: &CmdState, breaks: &[usize]) -> Stand {
        Stand {
            fresh: Shared::new(state.ngen().clone()),
            scope: Shared::new(state.next_macro_scope().clone()),
            aux: Shared::new(state.aux_decl_n_gen().clone()),
            scopes: {
                // (what else the state hands on to the next command: `crate::left::handed`)
                let its = scopes(state.scopes(), breaks);
                let depth = format!("{}", state.max_rec_depth());
                let env = state.env();
                let flags = [state.info_state().enabled(), env.is_exporting()];
                let told = flags.map(u8::from);
                let are = digest(&[&its.are[..], depth.as_bytes(), &told].concat());
                Scoped { are, ..its }
            },
            states: Content::Untold,
        }
    }

    /// Whether names are made here as they were in `was`, but for their numbers.
    pub(crate) fn goes_on_as(&self, was: &Stand) -> bool {
        let parts = |s: &Stand| {
            let (fresh, aux) = (s.fresh.get(), s.aux.get());
            [
                fresh.name_prefix().as_obj().clone(),
                aux.name_prefix().as_obj().clone(),
                aux.parent_idxs().as_obj().clone(),
            ]
        };
        let [now, was] = [parts(self), parts(was)];
        now.iter().zip(&was).all(|(a, b)| same(a, b))
    }

    /// Where the generators are behind a command that's done here, which found `found` and left `left`. `None`: it has set one back.
    pub(crate) fn behind(&self, found: &Stand, left: &Stand) -> Option<Stand> {
        let on =
            |now: &Nat, found: &Nat, left: &Nat| (left >= found).then(|| left.sub(found).add(now));
        let (fresh, aux) = (self.fresh.get(), self.aux.get());
        let fresh_at = on(fresh.idx(), found.fresh.get().idx(), left.fresh.get().idx())?;
        let aux_at = on(aux.idx(), found.aux.get().idx(), left.aux.get().idx())?;
        Some(Stand {
            fresh: Shared::new(NameGenerator::mk(fresh.name_prefix().clone(), fresh_at)),
            scope: Shared::new(on(self.scope.get(), found.scope.get(), left.scope.get())?),
            aux: Shared::new(aux.clone().with_idx(aux_at)),
            scopes: self.scopes,
            states: Content::Untold,
        })
    }

    fn to_obj(&self, known: &mut Known) -> Obj {
        let Scoped { are, bytes, lines } = self.scopes;
        let [is_known, states] = self.states.to_obj();
        list([
            self.fresh.get().clone().into_obj(),
            self.scope.get().clone().into_obj(),
            self.aux.get().clone().into_obj(),
            known.digest(are),
            known.digest(bytes),
            known.digest(lines),
            is_known,
            states,
        ])
    }

    fn from_obj(o: &Obj) -> Option<Stand> {
        let mut its = Words::of(o)?;
        Some(Stand {
            fresh: Shared::new(NameGenerator::from_obj(its.object()?)),
            scope: Shared::new(Nat::from_obj(its.object()?)),
            aux: Shared::new(DeclNameGenerator::from_obj(its.object()?)),
            scopes: Scoped {
                are: its.digest()?,
                bytes: its.digest()?,
                lines: its.digest()?,
            },
            states: Content::from_words(&mut its)?,
        })
    }
}

/// What's in the file already, by its digest: most commands stand in the scopes that the one before them did, and most linters read the same of each.
#[derive(Default)]
struct Known(HashMap<Digest, Obj>);

impl Known {
    fn digest(&mut self, its: Digest) -> Obj {
        self.0.entry(its).or_insert_with(|| bytes(&its)).clone()
    }

    fn recording(&mut self, its: &Recording) -> Obj {
        let mut out = Vec::new();
        its.encode(&mut out);
        self.0
            .entry(digest(&out))
            .or_insert_with(|| bytes(&out))
            .clone()
    }
}

/// The recordings that were read from the file already, by their objects' addresses.
#[derive(Default)]
struct Recordings(HashMap<usize, Arc<Recording>>);

fn list<const N: usize>(all: [Obj; N]) -> Obj {
    LArray::from_vec(all.into()).into_obj()
}

fn bytes(b: &[u8]) -> Obj {
    LByteArray::from_slice(b).into_obj()
}

fn number(n: usize) -> Obj {
    Nat::from_u64(n as u64).into_obj()
}

/// The objects of a list, one after the other.
struct Words {
    all: LArray<Obj>,
    at: usize,
}

impl Words {
    fn of(o: &Obj) -> Option<Words> {
        let all = o.is_array().then(|| LArray::<Obj>::from_obj(o.clone()))?;
        Some(Words { all, at: 0 })
    }

    fn object(&mut self) -> Option<Obj> {
        self.at += 1;
        self.all.get(self.at - 1).cloned()
    }

    fn number(&mut self) -> Option<usize> {
        Nat::from_obj(self.object()?).to_small()
    }

    fn bytes(&mut self) -> Option<Vec<u8>> {
        let o = self.object()?;
        let is = o.tag() == Some(slean_rt::lean::LeanScalarArray as u8);
        is.then(|| LByteArray::cast_ref(&o).as_slice().to_vec())
    }

    fn fps(&mut self) -> Option<Vec<Fp>> {
        let all = self.bytes()?;
        let (all, rest) = all.as_chunks::<16>();
        rest.is_empty()
            .then(|| all.iter().map(|fp| Fp::from_le_bytes(*fp)).collect())
    }

    fn recording(&mut self, known: &mut Recordings) -> Option<Arc<Recording>> {
        let at = self.all.get(self.at)?.addr();
        let its = self.bytes()?;
        if let Some(its) = known.0.get(&at) {
            return Some(its.clone());
        }
        let its = Arc::new(Recording::decode(&mut &its[..])?);
        known.0.insert(at, its.clone());
        Some(its)
    }

    fn why(&mut self) -> Option<Option<String>> {
        Some(Some(self.text()?).filter(|why| !why.is_empty()))
    }

    fn digest(&mut self) -> Option<Digest> {
        self.bytes()?.try_into().ok()
    }

    fn text(&mut self) -> Option<String> {
        let o = self.object()?;
        o.is_string()
            .then(|| LString::cast_ref(&o).as_str().to_string())
    }
}

fn fps(all: &[Fp]) -> Obj {
    let all: Vec<u8> = all.iter().flat_map(|fp| fp.to_le_bytes()).collect();
    bytes(&all)
}

impl Linter {
    fn to_obj(&self, known: &mut Known) -> Obj {
        let mut read = self.read;
        let read = (0..)
            .zip(read.parts())
            .fold(0, |all, (i, is)| all | usize::from(*is) << i);
        list([
            lean_types::names::object(&self.name).into_obj(),
            known.recording(&self.lint),
            number(read),
            fps(&self.cells),
        ])
    }

    fn from_obj(o: &Obj, known: &mut Recordings) -> Option<Linter> {
        let mut its = Words::of(o)?;
        let name = lean_types::names::kept(&Name::from_obj(its.object()?));
        let lint = its.recording(known)?;
        let (parts, mut read) = (its.number()?, Beyond::default());
        for (i, is) in (0..).zip(read.parts()) {
            *is = parts >> i & 1 != 0;
        }
        let cells = its.fps()?;
        Some(Linter {
            name,
            lint,
            read,
            cells,
        })
    }
}

impl Extent {
    fn to_obj(self) -> Obj {
        list([number(self.bytes), number(self.breaks)])
    }

    fn from_obj(o: &Obj) -> Option<Extent> {
        let mut its = Words::of(o)?;
        Some(Extent {
            bytes: its.number()?,
            breaks: its.number()?,
        })
    }
}

impl Command {
    fn to_obj(&self, known: &mut Known) -> Obj {
        let why = |why: &Option<String>| LString::new(why.as_deref().unwrap_or("")).into_obj();
        let linters = self.linters.iter().map(|l| l.to_obj(known)).collect();
        let [names_referred, numbers_referred] = self.refs.parts();
        let uses = self.uses.iter().map(Use::to_obj).collect();
        list([
            bytes(&self.text),
            bytes(&self.syntax),
            self.extent.to_obj(),
            number(self.column.map_or(0, |column| column + 1)),
            self.found.to_obj(known),
            self.contexts.get().clone().into_obj(),
            why(&self.runs),
            why(&self.says),
            known.recording(&self.read),
            fps(&self.cells),
            known.recording(&self.lint),
            LArray::<Obj>::from_vec(linters).into_obj(),
            LArray::<Obj>::from_vec(uses).into_obj(),
            LArray::<Obj>::from_vec(self.refs.others.iter().map(|of| number(*of)).collect())
                .into_obj(),
            names_referred,
            numbers_referred,
            self.steps.get().clone(),
            Obj::boxed(self.is_told.into()),
            number(self.adds),
        ])
    }

    fn from_obj(o: &Obj, known: &mut Recordings) -> Option<Command> {
        let mut its = Words::of(o)?;
        Some(Command {
            text: its.digest()?,
            syntax: its.digest()?,
            extent: Extent::from_obj(&its.object()?)?,
            column: its.number()?.checked_sub(1),
            found: Stand::from_obj(&its.object()?)?,
            contexts: Shared::new(LArray::from_obj(its.object().filter(Obj::is_array)?)),
            runs: its.why()?,
            says: its.why()?,
            read: its.recording(known)?,
            cells: its.fps()?,
            lint: its.recording(known)?,
            linters: {
                let all = LArray::<Obj>::from_obj(its.object().filter(Obj::is_array)?);
                let of = |o: &Obj| Linter::from_obj(o, known);
                all.iter().map(of).collect::<Option<_>>()?
            },
            uses: {
                let all = LArray::<Obj>::from_obj(its.object().filter(Obj::is_array)?);
                all.iter().map(Use::from_obj).collect::<Option<_>>()?
            },
            refs: {
                let mut others = Words::of(&its.object()?)?;
                let others = std::iter::from_fn(|| others.number()).collect();
                let names = its.object().filter(Obj::is_array)?;
                Refs::of_parts(others, LArray::from_obj(names), its.bytes()?)
            },
            steps: Shared::new(its.object().filter(Obj::is_array)?),
            is_told: its.object()?.unbox() == Some(1),
            adds: its.number()?,
        })
    }
}

impl Commands {
    /// The commands as a module's file has them, of the module `module`. `None` where something in them can't be in one.
    pub(crate) fn to_bytes(&self, module: &Name) -> Option<Vec<u8>> {
        let mut known = Known::default();
        let all = self.all.iter().map(|c| c.to_obj(&mut known)).collect();
        let entries = LArray::from_vec(vec![Prod::new(
            entry(),
            LArray::from_vec(vec![
                bytes(&self.over),
                self.header.to_obj(),
                LArray::<Obj>::from_vec(all).into_obj(),
                self.last.to_obj(&mut known),
                number(self.in_vain),
            ]),
        )]);
        let data = lean_types::compat::module_data_mk(
            false,
            LArray::new(),
            LArray::new(),
            LArray::new(),
            LArray::new(),
            entries,
        );
        let kept = lean_types::names::kept(module);
        let made = slean_olean_abi::externs::beside_a_module(&kept, module.as_obj(), data.as_obj());
        made.ok().flatten()
    }

    /// What [`Commands::to_bytes`] gave. `None` for anything else.
    pub(crate) fn from_bytes(bytes: Vec<u8>) -> Option<Commands> {
        use lean_types::lean::environment::ModuleDataApi as _;
        let pack = slean_pack::made_of::Commands::opened(bytes).ok()?;
        let data = slean_lean::env::pack_read::beside_a_module(pack).ok()?;
        let entries = data.entries().get(0)?.clone();
        if *entries.fst() != entry() {
            return None;
        }
        let mut its = Words::of(entries.snd().as_obj())?;
        let (over, header) = (its.digest()?, Extent::from_obj(&its.object()?)?);
        let all = LArray::<Obj>::from_obj(its.object().filter(Obj::is_array)?);
        Some(Commands {
            over,
            header,
            all: {
                let mut known = Recordings::default();
                let of = |o: &Obj| Command::from_obj(o, &mut known);
                all.iter().map(of).collect::<Option<_>>()?
            },
            last: Stand::from_obj(&its.object()?)?,
            in_vain: its.number()?,
        })
    }

    /// What the command `k` left: what the next one found.
    pub(crate) fn left(&self, k: usize) -> &Stand {
        self.all.get(k + 1).map_or(&self.last, |next| &next.found)
    }
}

/// The name of the entries that a module's commands are, which no extension has.
fn entry() -> Name {
    Name::str(Name::anonymous(), LString::new("commands"))
}

/// The digest of what the parser made of a command, without where that stands.
pub(crate) fn parsed_as(stx: &Syntax) -> Digest {
    let mut out = Vec::new();
    put(stx, &mut out, &mut Vec::new());
    digest(&out)
}

/// Puts into `out` what tells the syntax `stx`, and into `places` where in the text it stands.
fn put(stx: &Syntax, out: &mut Vec<u8>, places: &mut Vec<Nat>) {
    use lean_types::init::prelude::{SourceInfoView, SyntaxView};
    if let SyntaxView::Node { info, .. }
    | SyntaxView::Atom { info, .. }
    | SyntaxView::Ident { info, .. } = stx.view()
        && let SourceInfoView::Original { pos, end_pos, .. }
        | SourceInfoView::Synthetic { pos, end_pos, .. } = info.view()
    {
        places.extend([pos, end_pos].map(|at| at.byte_idx().clone()));
    }
    let text = |s: &str, out: &mut Vec<u8>| {
        out.extend((s.len() as u64).to_le_bytes());
        out.extend(s.as_bytes());
    };
    let name = |n: &Name, out: &mut Vec<u8>| text(&n.to_string(), out);
    match stx.view() {
        SyntaxView::Missing => out.push(0),
        SyntaxView::Node { kind, args, .. } => {
            out.push(1);
            name(kind, out);
            out.extend((args.len() as u64).to_le_bytes());
            args.iter().for_each(|arg| put(arg, out, places));
        }
        SyntaxView::Atom { val, .. } => {
            out.push(2);
            text(val.as_str(), out);
        }
        SyntaxView::Ident {
            val, preresolved, ..
        } => {
            out.push(3);
            name(val, out);
            // (nothing is resolved in what the parser makes)
            out.push(u8::from(preresolved.iter().next().is_some()));
        }
    }
}

/// What the scopes `all` are, and where, in a text whose lines end at `breaks`.
fn scopes(all: &List<Scope>, breaks: &[usize]) -> Scoped {
    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        /// The last ones, which most commands leave as they were.
        static LAST: std::cell::RefCell<Option<(Shared<List<Scope>>, Scoped)>> =
            const { std::cell::RefCell::new(None) };
    }
    let known = LAST.with_fresh(|last| {
        let last = last.borrow();
        let (of, its) = last.as_ref()?;
        of.get().as_obj().ptr_eq(all.as_obj()).then_some(*its)
    });
    if let Some(known) = known {
        return known;
    }
    let (mut out, mut places) = (Vec::new(), Vec::new());
    for scope in all.iter() {
        use lean_types::init::prelude::TSyntaxApi as _;
        let ScopeView {
            header,
            opts,
            curr_namespace,
            open_decls,
            level_names,
            var_decls,
            var_u_ids,
            included_vars,
            omitted_vars,
            is_noncomputable,
            is_public,
            is_meta,
            attrs,
            _p: _,
        } = scope.view();
        for part in [
            header.as_obj(),
            opts.as_obj(),
            curr_namespace.as_obj(),
            open_decls.as_obj(),
            level_names.as_obj(),
            var_u_ids.as_obj(),
            included_vars.as_obj(),
            omitted_vars.as_obj(),
        ] {
            let mut walk = lean_obj::graph::Walk::new(COMPARED).closures().thunks();
            // (one that has no digest is no other's)
            match walk.fingerprint(part) {
                Some(is) => out.extend(is.to_le_bytes()),
                None => out.extend((part.addr() as u64).to_le_bytes()),
            }
        }
        out.extend([is_noncomputable, is_public, is_meta].map(u8::from));
        out.extend((var_decls.len() as u64).to_le_bytes());
        for stx in var_decls.iter().chain(attrs.iter()) {
            put(stx.raw(), &mut out, &mut places);
        }
        out.push(b'.');
    }
    let line = |at: &Nat| breaks.partition_point(|end| at.cut() > *end);
    let of_all = |of: &dyn Fn(&Nat) -> String| {
        let all: String = places.iter().map(of).collect();
        digest(all.as_bytes())
    };
    let its = Scoped {
        are: digest(&out),
        bytes: of_all(&|at| format!("{at} ")),
        lines: of_all(&|at| format!("{} ", line(at))),
    };
    LAST.with_fresh(|last| *last.borrow_mut() = Some((Shared::new(all.clone()), its)));
    its
}
