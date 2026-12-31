//! spec 043 FR39: which of a module's commands a build gives back, out of what the module's file has kept since it was made ([`crate::file`]).
//!
//! **Which ones.** A command is known again by its text and by what the parser makes of that now. What ran in the place of others, or is gone, is told by what it
//! left otherwise ([`rl::changes`]); and a command that has read nothing of that, by its recording ([`fast`]), would do again what it did. All others run. One that
//! ran and did what it had done changes nothing for those below it. But what it read by then, and what it said, is what counts of it from now on.
//!
//! **What it says.** Only a command that said nothing has nothing to say again. One that did is elaborated again beside the commands below it, whose state is there
//! already; and so is one whose linters may say something else by now ([`Beside`]). Where these look at nothing but the environment and the text, they run alone.
//!
//! **How.** Its steps are done again on the environment as it is now, each constant of them by the kernel ([`crate::journal`]). Nothing that the file says is believed
//! for more than what a command had read.
//!
//! **The order of the linters.** They run as tasks, in whatever order. In a run that keeps its commands, those that all run, or that use a reference cell ([`crate::cells`]),
//! run in the commands' order: so each command's file says what was in the cell when its linters began, and what they left there.

use crate::answers::answers_changed;
use crate::cells::{Cells, has_no_name};
use crate::fast::{self, Changed};
use crate::file::{Beyond, Command, Commands, Extent, Linter, Stand, Wrote, parsed_as};
use crate::journal::{self, Kernel, Plain};
use crate::lean as rl;
use lean_obj::closure::Closure;
use lean_obj::session::SessionLocal;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::Task;
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::lean::types::HeaderParsedSnapshot;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_base::hash::{Digest, digest};
use slean_base::names;
use slean_base::session_cache::Fresh as _;
use slean_base::sync::Mutex;
use slean_lean::data::data::lsp_utf16::Positions;
use slean_lean::env::extra_mod_uses::noted_between;
use slean_lean::env::journal::{kept_list, nothing_yet, without};
use slean_lean::reuse::batch;
use slean_lean::reuse::beside::GivenBack;
use slean_lean::reuse::commands::{Beside, Given, Keeps};
use slean_lean::reuse::kept::{MOD_USES, is_told_by_name, same};
use slean_lean::reuse::lints::Lints;
use slean_lean::reuse::shift::Moved;
use slean_lean::server::server::references::found::Found;
use slean_lean::server::server::references::kept::{Refs, given_in};
use slean_pack::made_of::Commands as KeptCommands;
use slean_record::{Fp, Noted, Read, Recording};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{TreeSetExt as _, asked};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// What a run keeps of its commands, for the module's file. The thread that goes through the file has it, and waits for tasks with it.
struct Run {
    was: Option<Was>,
    done: Vec<Done>,
    cells: Arc<Cells>,
    /// The last of the tasks that run in the commands' order.
    last: Option<Shared<Task<Obj>>>,
    /// Where the text's lines end.
    breaks: Vec<usize>,
}

static RUN: SessionLocal<Mutex<Option<Run>>> = SessionLocal::new();

/// Whether there is one, for whoever mustn't wait for it.
static IS_KEPT: SessionLocal<AtomicBool> = SessionLocal::new();

/// [`gives_any`].
static GIVES_ANY: SessionLocal<AtomicBool> = SessionLocal::new();

slean_base::session_cache! {
    /// The address of the syntax of the command that this thread goes through the file with. (Its run holds that: nothing else is there.)
    state static AT: std::cell::Cell<usize> = std::cell::Cell::new(0);
}

/// Whether this thread goes through the file, and is at the command `stx`. (Another one may elaborate that for a program, and mustn't wait for the first.)
fn is_at(stx: &Syntax) -> bool {
    AT.with_fresh(std::cell::Cell::get) == stx.as_obj().addr()
}

/// This thread goes through the file from the command `stx` on, which another one has asked for ([`given`]).
pub(crate) fn goes_on_here(stx: &Syntax) {
    AT.with_fresh(|at| at.set(stx.as_obj().addr()));
}

/// What the run's tasks say. (They never wait for a [`Run`].)
#[derive(Default)]
struct Told {
    cells: Option<Arc<Cells>>,
    /// What each linter has put into a cell, by its command's syntax.
    wrote: Vec<(usize, Wrote)>,
    /// The syntax of the commands of which some linters ran again alone and said something, so that all did.
    speak: HashSet<usize>,
}

static TOLD: SessionLocal<Mutex<Told>> = SessionLocal::new();

/// A command of this run.
struct Done {
    /// Its first byte, and the one behind it; and the line of the first one, from 0.
    place: [usize; 2],
    line: usize,
    stx: Shared<Syntax>,
    /// What it found.
    stand: Stand,
    contexts: Shared<TreeSet<Name>>,
    /// Its environment's journal.
    list: Option<Shared<Obj>>,
    /// Where it was given back: which one it was, how many lines further down it stands now, and what was done again for what it says.
    is: Option<(usize, i64, Again)>,
}

/// What's done again of a command that does what it did, for what it says.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Again {
    /// Nothing: it says nothing.
    Nothing,
    /// These linters.
    Linters(Vec<names::Name>),
    /// All of it.
    All,
}

/// The commands that the module's file has, and what became of them so far.
struct Was {
    of: Commands,
    /// Where each stands in the old text: its first byte, and the line of that, from 0.
    places: Vec<Extent>,
    /// All of the old text.
    whole: Extent,
    /// Which command of the run each is, of those that did what they had done.
    now: Vec<Option<usize>>,
    /// The first of them that the run hasn't come to yet.
    at: usize,
    /// One that runs now, and may do what it did: which, how many lines further down, and the state before it.
    runs: Option<(usize, i64, Shared<CmdState>)>,
    /// Whether any of those that the run has come to stands elsewhere than it did: whoever reads where something above stands may be told another place, also where it hasn't moved itself.
    moved: Moved,
    /// What ran since the last one that did what it had done.
    open: Option<Open>,
    /// What's otherwise by now.
    changed: Changed,
    /// The modules whose use only one of the two runs noted, each time with the state of that table as it was then. `None`: nobody can say which.
    uses: Vec<(Option<HashSet<Fp>>, Shared<Obj>)>,
    /// The quotation contexts that the commands before `at` had taken.
    contexts: HashSet<rl::QuotContext>,
    /// What the linters of those had put into the cells, as plain data; and what lay there before the file's first command.
    held: HashMap<Fp, Option<Shared<Obj>>>,
    first: HashMap<Fp, Shared<Obj>>,
    /// The cells in which something else lies now.
    cells: HashSet<Fp>,
    /// Whether the run was given the same beside the text.
    is_over: Option<bool>,
    /// Why no other is given back.
    lost: Option<String>,
}

/// Commands that ran, one after the other.
struct Open {
    before: Shared<CmdState>,
    /// The first of the old ones in whose place they are.
    from: usize,
    /// Whether each did what the old one with its text had done, and none of these is gone.
    same: bool,
}

/// A run begins, and an earlier one in this process is forgotten: it keeps its commands if it's told of a file for that.
pub(crate) fn begins() -> Option<Box<dyn Keeps>> {
    reset();
    Some(Box::new(Kept::begin()?))
}

fn reset() {
    *RUN.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    IS_KEPT.with(|is| is.store(false, Relaxed));
    GIVES_ANY.with(|any| any.store(false, Relaxed));
    drop(journal::refused());
    told(|told| *told = Told::default());
}

/// The run keeps its commands, and gives back those of `was` ([`Commands::to_bytes`]) that would do the same again.
fn begin(was: Option<Vec<u8>>) {
    let run = Run {
        was: was.and_then(Commands::from_bytes).map(Was::new),
        done: Vec::new(),
        cells: Arc::new(Cells::none()),
        last: None,
        breaks: Vec::new(),
    };
    *RUN.get().lock().unwrap_or_else(|e| e.into_inner()) = Some(run);
    IS_KEPT.with(|is| is.store(true, Relaxed));
}

/// Whether this run has given any of them back.
pub(crate) fn gives_any() -> bool {
    GIVES_ANY.with(|any| any.load(Relaxed))
}

/// The file whose commands this run has and gives back, and which gets its own if the run fails: the module's own as it was built last (`SLEAN_INTERNAL_COMMANDS`). One named
/// `*.commands` has nothing else, and gets them in any case: `cargo xtask commands-check`'s.
struct Kept {
    file: std::path::PathBuf,
    /// What the runs asked their imports that these commands had.
    asked: slean_base::record::Record,
}

impl Kept {
    /// The run's, if it's told of any: it keeps its commands then ([`begin`]).
    fn begin() -> Option<Kept> {
        let file = std::path::PathBuf::from(slean_base::env::SLEAN_INTERNAL_COMMANDS.get()?);
        let was = match has_nothing_else(&file) {
            true => std::fs::read(&file)
                .ok()
                .and_then(|all| KeptCommands::from_bytes(&all)),
            false => KeptCommands::of_pack(&file),
        };
        let (asked, all) = match was {
            Some(was) => (was.asked, Some(was.all)),
            None => Default::default(),
        };
        begin(all);
        Some(Kept { file, asked })
    }

    /// (A file without them is as good, and the module's next build from nothing.)
    fn wrote(&self, done: std::io::Result<()>) {
        if let Err(e) = done {
            log(&format!("not kept: {}: {e}", self.file.display()));
        }
    }

    /// The run is over, and `all` are its commands ([`Commands::to_bytes`]): what's to be kept of it, with what it `asked`.
    fn with(&self, all: Vec<u8>, asked: &slean_base::record::Record) -> KeptCommands {
        KeptCommands {
            // (who asked for something outside Lean runs each time)
            asked: slean_base::record::Record {
                outside: Default::default(),
                ..asked.clone()
            },
            all,
        }
    }
}

impl Keeps for Kept {
    fn commands(
        &self,
        module: &Name,
        (snap, last): (&HeaderParsedSnapshot, &CmdState),
        text: (&str, &FileMap),
        found: &Found,
    ) -> Option<Vec<u8>> {
        let begun = std::time::Instant::now();
        let _ = (
            last.env().checked().get(),
            last.env().all_realizations().get(),
        );
        let all = commands(snap, last, text, found)?;
        let gathered = begun.elapsed();
        let bytes = all.to_bytes(module)?;
        let ms = [gathered, begun.elapsed() - gathered].map(|t| t.as_secs_f64() * 1000.0);
        let n = all.all.len();
        batch::log(&format!(
            "commands: {n} in {} bytes, {:.1} ms and {:.1} ms",
            bytes.len(),
            ms[0],
            ms[1]
        ));
        Some(bytes)
    }

    fn asked(&self, run: asked::Run) -> slean_base::record::Record {
        if gives_any() {
            asked::also(&self.asked);
        }
        run.takes()
    }

    fn of_the_module(
        &self,
        all: Vec<u8>,
        asked: &slean_base::record::Record,
    ) -> Option<KeptCommands> {
        let its = self.with(all, asked);
        if !has_nothing_else(&self.file) {
            return Some(its);
        }
        self.wrote(std::fs::write(&self.file, its.to_bytes()));
        None
    }

    fn of_a_failure(&self, all: Vec<u8>, run: asked::Run) {
        let its = self.with(all, &self.asked(run));
        self.wrote(match has_nothing_else(&self.file) {
            true => std::fs::write(&self.file, its.to_bytes()),
            false => its.put_into(&self.file),
        });
    }
}

fn has_nothing_else(file: &std::path::Path) -> bool {
    file.extension().is_some_and(|its| its == "commands")
}

/// Whether this run keeps its commands.
pub(crate) fn is_kept() -> bool {
    IS_KEPT.with(|is| is.load(Relaxed))
}

fn told<T>(f: impl FnOnce(&mut Told) -> T) -> T {
    TOLD.with(|told| f(&mut told.lock().unwrap_or_else(|e| e.into_inner())))
}

fn log(what: &str) {
    slean_base::logln!("incr", "slean commands: {what}");
}

/// The command `stx`, which stands in `text` from the byte `from` to the byte `to`, is to be elaborated on `state`: what it leaves, if it's given back. (`said`: what
/// the parser said of it.)
pub(crate) fn given(
    stx: &Syntax,
    [from, to]: [usize; 2],
    said: bool,
    state: &CmdState,
    (file, text): (&str, &str),
) -> Option<Given> {
    let run = RUN.get();
    let mut run = run.lock().unwrap_or_else(|e| e.into_inner());
    let run = run.as_mut()?;
    goes_on_here(stx);
    if run.done.is_empty() {
        slean_record::cells::begin_file();
        run.cells = Arc::new(Cells::now());
        let breaks = text.bytes().enumerate().filter(|(_, b)| *b == b'\n');
        run.breaks = breaks.map(|(at, _)| at).collect();
        told(|told| told.cells = Some(run.cells.clone()));
        if let Some(was) = &mut run.was {
            was.first = run.cells.contents();
            if slean_lean::reuse::lints::hand_something_on(state.env()) {
                was.lose("its linters hand something on from command to command");
            }
        }
    }
    let is_last = slean_lean::parser::safe::module::is_terminal_command(stx);
    let line = run.breaks.partition_point(|end| *end < from);
    let stand = Stand::of(state, &run.breaks);
    let place = Place {
        bytes: [from, to],
        line,
        stand: &stand,
    };
    let mut its = None;
    let mut is = None;
    if let Some(was) = run.was.as_mut().filter(|_| !is_last) {
        match was.given(
            stx,
            &place,
            said,
            state,
            (file, text),
            &run.cells,
            &mut run.last,
        ) {
            Ok((k, by, state)) => {
                was.now[k] = Some(run.done.len());
                let again = was.runs_again(k, &run.cells);
                let lines = was.lines_of(k, line, &run.done);
                let refs = was.of.all[k]
                    .refs
                    .tree(lines, stand.fresh.get(), state.env());
                its = Some(was.beside(k, &again, (state, refs), &run.cells, &mut run.last));
                is = Some((k, by, again));
                GIVES_ANY.with(|any| any.store(true, Relaxed));
            }
            Err(why) => log(&format!("{from} runs: {why}")),
        }
    }
    run.done.push(Done {
        place: [from, to],
        line,
        stx: Shared::new(stx.clone()),
        stand,
        contexts: Shared::new(state.used_quot_ctxts().clone()),
        list: kept_list(state.env()).map(Shared::new),
        is,
    });
    its
}

/// The command `stx` runs, and has left `state` but for what its linters do: which of them run.
pub(crate) fn lints(stx: &Syntax, state: &CmdState) -> Lints {
    if !is_at(stx) {
        return Lints::default();
    }
    let run = RUN.get();
    let mut run = run.lock().unwrap_or_else(|e| e.into_inner());
    let Some(run) = run.as_mut() else {
        return Lints::default();
    };
    let is = |done: &&Done| done.is.is_none() && done.stx.get().as_obj().ptr_eq(stx.as_obj());
    let number = run.done.len().saturating_sub(1);
    let Some(done) = run.done.last().filter(is) else {
        // (one that another elaborates, whose linters are a part of that)
        return Lints::default();
    };
    if let Some(was) = run.was.as_mut()
        && let Some(k) = was.did_what_it_had_done(done, state, &run.breaks)
    {
        was.now[k] = Some(number);
    }
    // (what it says of its terms and tactics may be otherwise though it did the same)
    Lints {
        only: None,
        alone: false,
        in_order: true,
        after: run.last.as_ref().map(|last| last.get().clone()),
    }
}

/// The linters of the command `stx`, which run in the commands' order ([`Lints::in_order`]), are the task `its`.
pub(crate) fn runs_behind(stx: &Syntax, its: Task<Obj>, env: &LeanEnvironment) {
    if !is_at(stx) {
        return;
    }
    let run = RUN.get();
    let mut run = run.lock().unwrap_or_else(|e| e.into_inner());
    let Some(run) = run.as_mut() else { return };
    let is = |done: &&Done| done.stx.get().as_obj().ptr_eq(stx.as_obj());
    let Some(done) = run.done.last().filter(is) else {
        return;
    };
    run.last = Some(Shared::new(its));
    if let (Some(was), Some((k, _, again))) = (&mut run.was, &done.is) {
        was.cells_go_on(*k, again, env, &run.cells, &mut run.last);
    }
}

/// The linter `linter` of the command `stx` has ended, which wrote the reference cells at the addresses `cells`.
pub(crate) fn wrote_cells(stx: &Syntax, linter: &names::Name, cells: &[u64]) {
    if cells.is_empty() {
        return;
    }
    let Some(known) = told(|told| told.cells.clone()) else {
        return;
    };
    for cell in cells.iter().map(|at| known.name(*at)) {
        if let Some(content) = known.content(cell) {
            let wrote = Wrote {
                linter: linter.clone(),
                cell,
                content: Some(Shared::new(content)),
            };
            told(|told| told.wrote.push((stx.as_obj().addr(), wrote)));
        }
    }
}

/// Some of the linters of the command `stx` ran again alone, and have said something: all of them run again.
pub(crate) fn speaks(stx: &Syntax) {
    told(|told| told.speak.insert(stx.as_obj().addr()));
}

/// What a run is given beside the text of its commands: which slean it is, and where; the variables that it goes by; what its file is called; its imports, as its header says
/// them, and the modules that these are, each by its file's content. (Its options are the first command's scopes.)
fn over(env: &LeanEnvironment, file: &str) -> Digest {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    use lean_types::lean::setup::ImportApi as _;
    let mut all = Vec::new();
    let mut with = |text: &[u8]| {
        all.extend((text.len() as u64).to_le_bytes());
        all.extend(text);
    };
    let program = slean_olean_abi::libs::library_identity("");
    with(program.unwrap_or_default().as_bytes());
    let place = std::env::current_exe().unwrap_or_default();
    with(place.as_os_str().as_encoded_bytes());
    for of in slean_base::env::LEANS_OWN {
        let value = of.get();
        with(&[u8::from(value.is_some())]);
        with(value.unwrap_or_default().as_encoded_bytes());
    }
    with(file.as_bytes());
    let header = slean_lean::env::environment::header_ref(env);
    with(&header.trust_level().to_le_bytes());
    with(&[u8::from(header.is_module())]);
    with(header.main_module().to_string().as_bytes());
    for import in header.imports().iter() {
        with(import.module().to_string().as_bytes());
        with(&[import.import_all(), import.is_exported(), import.is_meta()].map(u8::from));
    }
    for (path, root, pack) in slean_lean::elab::import::regions_of(env) {
        use slean_olean_abi::reader;
        let pack = pack.or_else(|| reader::pack_of(root));
        match pack {
            Some(pack) => all.extend(pack.content_id()),
            None => all.extend(reader::file_of(&path, root).map_or([0; 32], |id| {
                slean_pack::made_of::file(path.as_ref(), &id).1
            })),
        }
    }
    digest(&all)
}

/// `then`, once the last of the tasks in the commands' order has ended: now, if it has.
fn in_order(last: &mut Option<Shared<Task<Obj>>>, then: Closure) {
    let is_over = last
        .as_ref()
        .is_none_or(|last| last.get().try_get().is_some());
    if is_over {
        then.into_apply1(Obj::boxed(0));
        return;
    }
    if let Some(before) = last {
        let next = Closure::from_fn_with(vec![then.into_obj()], 2, |held, _| {
            Closure::from_obj(held[0].take()).into_apply1(Obj::boxed(0))
        });
        let its = lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
            next.into_obj(),
            before.get().clone(),
            Nat::small(0),
            false,
        );
        *before = Shared::new(its);
    }
}

/// Where a command stands in the run's text.
struct Place<'a> {
    bytes: [usize; 2],
    line: usize,
    stand: &'a Stand,
}

impl Was {
    fn new(of: Commands) -> Was {
        let mut at = of.header;
        let mut places = Vec::new();
        for c in &of.all {
            places.push(at);
            at = Extent {
                bytes: at.bytes + c.extent.bytes,
                breaks: at.breaks + c.extent.breaks,
            };
        }
        Was {
            places,
            whole: at,
            now: vec![None; of.all.len()],
            of,
            at: 0,
            runs: None,
            moved: Moved::default(),
            open: None,
            changed: Changed {
                loaded: true,
                given_back: true,
                ..Changed::default()
            },
            uses: Vec::new(),
            contexts: HashSet::new(),
            held: HashMap::new(),
            first: HashMap::new(),
            cells: HashSet::new(),
            is_over: None,
            lost: None,
        }
    }

    /// What the command leaves on `state` if it's given back: which one it was, how many lines further down it stands, and that.
    #[allow(clippy::too_many_arguments)]
    fn given(
        &mut self,
        stx: &Syntax,
        place: &Place<'_>,
        said: bool,
        state: &CmdState,
        (file, text): (&str, &str),
        cells: &Cells,
        last: &mut Option<Shared<Task<Obj>>>,
    ) -> Result<(usize, i64, CmdState), String> {
        // (the one before never came as far as to its linters)
        if let Some((k, _, before)) = self.runs.take() {
            self.ran(before, k + 1, false);
        }
        if let Some(why) = &self.lost {
            return Err(why.clone());
        }
        let is_over = *self
            .is_over
            .get_or_insert_with(|| over(state.env(), file) == self.of.over);
        if !is_over {
            return Err(self.lose("the module is given something else"));
        }
        // (what that does no recording tells: neither what a command read nor what another did)
        if slean_base::natives::foreign_code() {
            return Err(self.lose("a library's native code runs here"));
        }
        let Place {
            bytes: [from, to],
            line,
            stand,
        } = *place;
        let letters = text.get(from..to).ok_or("a command that's no text")?;
        let here = || Shared::new(state.clone());
        let Some(k) = self.find(letters, stx, from, text.len()) else {
            self.ran(here(), self.at, false);
            return Err("it's none that was there".into());
        };
        let was = self.places[k];
        let by = line as i64 - was.breaks as i64;
        // (the syntax in its scopes is other commands', which may have moved by themselves)
        let (scopes, were) = (stand.scopes, self.of.all[k].found.scopes);
        self.changed.moved = Moved {
            lines: self.moved.lines || by != 0 || scopes.lines != were.lines,
            bytes: self.moved.bytes || from != was.bytes || scopes.bytes != were.bytes,
        };
        self.moved.lines |= by != 0;
        self.moved.bytes |= from != was.bytes;
        let column = column(text, from);
        if column.is_none() || column != self.of.all[k].column {
            self.ran(here(), k + 1, false);
            return Err("something stands before it on its line".into());
        }
        // (nobody notes that a program asked where a command begins that begins at byte 0: `slean_lean::env::raw_fields`)
        if was.bytes == 0 && from != 0 {
            self.ran(here(), k + 1, false);
            return Err("it was the first thing in the file".into());
        }
        if said {
            self.ran(here(), k + 1, false);
            return Err("the parser said something".into());
        }
        let mut why = self.why_not(k, state, stand, cells);
        if why.is_none() {
            if let Err(why) = self.settle(k, state, cells, last) {
                return Err(self.lose(&why));
            }
            why = self.why_not(k, state, stand, cells);
        }
        let done = match why {
            None => self.again(k, state, stand, by),
            Some(why) => Err(why),
        };
        match done {
            Ok(state) => {
                self.pass(k + 1);
                Ok((k, by, state))
            }
            Err(why) => {
                // (what others left meanwhile is compared with what it leaves: [`Was::settle`])
                match self.at == k {
                    true => self.runs = Some((k, by, here())),
                    false => self.ran(here(), k + 1, false),
                }
                Err(why)
            }
        }
    }

    fn lose(&mut self, why: &str) -> String {
        self.lost = Some(format!("no other is given back: {why}"));
        why.into()
    }

    /// The command that `letters` were, which the parser takes for `stx` now, and which begin at the byte `from` of a text of `len` bytes: one that stands as far from the
    /// beginning or from the end as it did, or the only one with that text.
    fn find(&self, letters: &str, stx: &Syntax, from: usize, len: usize) -> Option<usize> {
        let (text, syntax) = (digest(letters.as_bytes()), parsed_as(stx));
        let is = |k: &usize| {
            let c = &self.of.all[*k];
            c.text == text && c.syntax == syntax
        };
        let all: Vec<usize> = (self.at..self.of.all.len()).filter(is).collect();
        let stays = |k: &&usize| {
            let was = self.places[**k].bytes;
            was == from || self.whole.bytes.checked_sub(was) == len.checked_sub(from)
        };
        let there = all.iter().find(stays);
        let only = (all.len() == 1).then(|| &all[0]);
        there.or(only).copied()
    }

    /// The commands up to `to` are done with.
    fn pass(&mut self, to: usize) {
        for c in &self.of.all[self.at..to] {
            let taken = c.contexts.get().iter().filter_map(rl::quot_context);
            self.contexts.extend(taken);
            let wrote = c.wrote.iter().map(|w| (w.cell, w.content.clone()));
            self.held.extend(wrote);
        }
        self.at = to;
    }

    /// A command ran on `before`, in the place of all up to `to`: whether it did the `same`.
    fn ran(&mut self, before: Shared<CmdState>, to: usize, same: bool) {
        let from = self.at;
        let open = self.open.get_or_insert_with(|| Open {
            before,
            from,
            same: true,
        });
        open.same &= same;
        self.pass(to);
    }

    /// The tables that are otherwise now, by one name or more, and that the old command `c` had read whole. What it did to one of these can have gone by what was there (a program's function may have
    /// changed it): done again now that may be something else.
    fn otherwise_for(&self, c: &Command) -> Vec<Fp> {
        let its = c.read.reads.iter().filter_map(|(read, _)| match *read {
            Read::Ext { ext } | Read::OwnExt { ext } => Some(ext),
            _ => None,
        });
        its.filter(|ext| is_told_by_name(*ext) && self.changed.exts.contains_key(ext))
            .collect()
    }

    /// Whether the steps of the old command `c`, taken once more by one that runs, do what they did, in a file whose constants are in `env`. They don't where a table was otherwise before one that goes by all that's
    /// in it, or where one runs code of the file's own, and something that the command had asked for is otherwise: that code, maybe, or what it calls.
    fn would_do_the_same(&self, c: &Command, env: &LeanEnvironment) -> bool {
        let asked_for_no_other =
            || fast::conflict_of_part(&c.read, &self.changed, |_| false).is_none();
        c.is_told
            && self.otherwise_for(c).is_empty()
            && (journal::run_own_code(c.steps.get(), env) == Ok(false) || asked_for_no_other())
    }

    /// Whether the command that runs, which is `done` but for its linters and has left `state`, did what it had done: which one it was then.
    fn did_what_it_had_done(
        &mut self,
        done: &Done,
        state: &CmdState,
        breaks: &[usize],
    ) -> Option<usize> {
        let (k, by, before) = self.runs.take()?;
        let c = &self.of.all[k];
        let is_so = || {
            // (what's left to do is to take the name that stands for what the linters say of terms, which counts for the kernel as whatever runs in Lean's core does)
            let env = slean_lean::env::environment::kernel_reset_diag_env(state.env().clone());
            let now = kept_list(&env)?;
            let nothing = Shared::new(nothing_yet());
            let was = done.list.as_ref().unwrap_or(&nothing);
            // not a Lean exception: why nobody can say what it did
            let steps = Plain::new().steps(was.get(), &now).ok()?;
            // not a Lean exception: the same
            let old = self.steps(k, by).ok()?;
            let same = self.would_do_the_same(c, &env)
                && Stand::of(state, breaks).scopes.are == self.of.left(k).scopes.are
                && same(&steps, &old);
            same.then_some(())
        };
        let same = is_so().is_some();
        self.ran(before, k + 1, same);
        same.then_some(k)
    }

    /// Why the command `k` would do something else on `state`, as far as that's known.
    fn why_not(
        &mut self,
        k: usize,
        state: &CmdState,
        now: &Stand,
        cells: &Cells,
    ) -> Option<String> {
        let c = &self.of.all[k];
        if let Some(why) = &c.runs {
            return Some(why.clone());
        }
        if now.scopes.are != c.found.scopes.are {
            return Some("it stands in other scopes".into());
        }
        if !now.goes_on_as(&c.found) {
            return Some("names are made otherwise".into());
        }
        let moved = |was: &lean_obj::Nat, now: &lean_obj::Nat| was != now;
        self.changed.numbers = fast::Numbers {
            fresh: moved(c.found.fresh.get().idx(), now.fresh.get().idx()),
            aux: moved(c.found.aux.get().idx(), now.aux.get().idx()),
        };
        if !self.takes_its_contexts(c, state) {
            return Some("it takes another quotation context".into());
        }
        let uses = slean_record::keyed::ext_fp(&lean_types::names::of(MOD_USES));
        let is_noted = |read: &Read| match *read {
            Read::ExtKey { ext, key } | Read::OwnExtKey { ext, key } if ext == uses => {
                let here = state_of(state.env(), MOD_USES);
                here.is_some_and(|here| {
                    let of = |(changed, then): &(Option<HashSet<Fp>>, Shared<Obj>)| {
                        changed.as_ref().is_some_and(|its| !its.contains(&key))
                            || changed.is_some() && noted_between(then.get(), &here, key, changed)
                    };
                    self.uses.iter().all(of)
                })
            }
            _ => false,
        };
        if c.cells.iter().any(|cell| cells.is_written(*cell)) {
            return Some("it read a reference that's written now".into());
        }
        fast::conflict_of_part(&c.read, &self.changed, is_noted)
    }

    /// Whether the command `c` takes the quotation contexts on `state` that it took: each is the first from some number on that nobody has taken, and only those right
    /// below one that it took can have been passed over for it.
    fn takes_its_contexts(&self, c: &Command, state: &CmdState) -> bool {
        let taken_now = |(module, i): &rl::QuotContext| {
            let name = rl::quot_context_name(module, *i);
            state.used_quot_ctxts().contains(quick_cmp, &name)
        };
        let its: HashSet<_> = (c.contexts.get().iter())
            .filter_map(rl::quot_context)
            .collect();
        its.iter().all(|one| {
            let mut below = one.clone();
            let mut same = !taken_now(one);
            while same && let Some(i) = below.1.checked_sub(1) {
                below.1 = i;
                if its.contains(&below) {
                    continue;
                }
                if !self.contexts.contains(&below) {
                    break;
                }
                same = taken_now(&below);
            }
            same
        })
    }

    /// Whether what linters read of the environment, `lint`, is otherwise now.
    fn sees_otherwise(&self, lint: &Recording) -> bool {
        fast::conflict_of_part(lint, &self.changed, |_| false).is_some()
    }

    /// Whether something that the linter saw may be otherwise now.
    fn sees_something_else(&self, l: &Linter, cells: &Cells) -> bool {
        let Changed { moved, numbers, .. } = &self.changed;
        let cell = |cell: &Fp| match *cell {
            cell if has_no_name(cell) => cells.is_written(cell),
            cell => self.cells.contains(&cell),
        };
        l.read.any
            || l.read.bytes && moved.bytes
            || l.read.lines && moved.lines
            || l.read.numbers && (numbers.fresh || numbers.aux)
            || l.cells.iter().any(cell)
            || self.sees_otherwise(&l.lint)
    }

    /// The linters of `c` that may see something else now.
    fn others(&self, c: &Command, cells: &Cells) -> Vec<names::Name> {
        let otherwise = |l: &&Linter| self.sees_something_else(l, cells);
        c.linters
            .iter()
            .filter(otherwise)
            .map(|l| l.name.clone())
            .collect()
    }

    /// What has to run again of the command `k`, which does what it did, for what it says.
    fn runs_again(&self, k: usize, cells: &Cells) -> Again {
        let c = &self.of.all[k];
        // (where it refers to another command's text, that has to be there)
        let is_there = |k: &usize| self.now[*k].is_some();
        if c.says.is_some() || self.sees_otherwise(&c.lint) || !c.refs.others.iter().all(is_there) {
            return Again::All;
        }
        let all = self.others(c, cells);
        match all.is_empty() {
            true => Again::Nothing,
            false => Again::Linters(all),
        }
    }

    /// The lines on which the command `k` begins, which is `line`, and those in whose text it has references. (0 for one that isn't there: then it runs.)
    fn lines_of(&self, k: usize, line: usize, done: &[Done]) -> Vec<usize> {
        let there = |of: &usize| self.now[*of].map_or(0, |now| done[now].line);
        let others = self.of.all[k].refs.others.iter().map(there);
        std::iter::once(line).chain(others).collect()
    }

    /// Whether one of the linters of `c` that run `again` uses a cell.
    fn uses_cells(c: &Command, again: &Again) -> bool {
        match again {
            Again::Nothing => false,
            Again::All => true,
            Again::Linters(names) => {
                let runs = |name: &names::Name| names.contains(name);
                c.linters
                    .iter()
                    .any(|l| runs(&l.name) && !l.cells.is_empty())
                    || c.wrote.iter().any(|w| runs(&w.linter))
            }
        }
    }

    /// Which linters of the command `k` run `again`, and when.
    fn lints(
        &mut self,
        k: usize,
        again: &Again,
        env: &LeanEnvironment,
        cells: &Arc<Cells>,
        last: &mut Option<Shared<Task<Obj>>>,
    ) -> Lints {
        let in_order = Was::uses_cells(&self.of.all[k], again);
        if !in_order {
            self.cells_go_on(k, again, env, cells, last);
        }
        let only = match again {
            Again::Nothing => Some(LArray::new()),
            Again::Linters(names) => {
                let names = names.iter().map(lean_types::names::object).collect();
                Some(LArray::from_vec(names))
            }
            Again::All => None,
        };
        let after = last.as_ref().filter(|_| in_order);
        Lints {
            only,
            alone: false,
            in_order,
            after: after.map(|last| last.get().clone()),
        }
    }

    /// What's put into the cells by the linters of the command `k` that don't run `again`; what the others leave there, nobody knows.
    fn cells_go_on(
        &mut self,
        k: usize,
        again: &Again,
        env: &LeanEnvironment,
        cells: &Arc<Cells>,
        last: &mut Option<Shared<Task<Obj>>>,
    ) {
        let c = &self.of.all[k];
        // (one that sees what it saw leaves what it left, also where it runs for what others say)
        let all_see_otherwise = self.sees_otherwise(&c.lint);
        let mut others = self.others(c, cells);
        if let Again::Linters(names) = again {
            others.extend(names.iter().cloned());
        }
        for wrote in &c.wrote {
            let is_so = !all_see_otherwise && !others.contains(&wrote.linter);
            let content = wrote.content.as_ref().filter(|_| is_so);
            let content = content.and_then(|content| journal::whole(content.get(), env).ok());
            let Some(content) = content else {
                self.cells.insert(wrote.cell);
                continue;
            };
            if !self.cells.contains(&wrote.cell)
                && let Some(cell) = cells.object(wrote.cell)
            {
                in_order(last, Cells::puts(cell, content));
            }
        }
    }

    /// The command `k`, which leaves `state`, is given back, and runs `again` for what it says.
    fn beside(
        &mut self,
        k: usize,
        again: &Again,
        (state, refs): (CmdState, InfoTree),
        cells: &Arc<Cells>,
        last: &mut Option<Shared<Task<Obj>>>,
    ) -> Given {
        let lints = self.lints(k, again, state.env(), cells, last);
        let c = &self.of.all[k];
        let needs_trees = match again {
            Again::Linters(names) => {
                let mut its = c.linters.iter();
                its.any(|l| l.read.trees && names.contains(&l.name))
            }
            _ => true,
        };
        let beside = match again {
            Again::Nothing => Beside::Nothing,
            Again::Linters(_) if !needs_trees => Beside::Linters(
                linted(&state),
                Lints {
                    alone: true,
                    ..lints
                },
            ),
            _ => Beside::All(lints),
        };
        Given {
            state,
            beside,
            refs,
        }
    }

    /// Notes what's otherwise since the last command that did what it had done: what ran since has left `now`, and the commands up to `to` would have been done in its place.
    fn settle(
        &mut self,
        to: usize,
        now: &CmdState,
        cells: &Cells,
        last: &mut Option<Shared<Task<Obj>>>,
    ) -> Result<(), String> {
        let open = self.open.take().or_else(|| {
            (self.at < to).then(|| Open {
                before: Shared::new(now.clone()),
                from: self.at,
                same: false,
            })
        });
        let Some(open) = open else {
            return Ok(());
        };
        let began = std::time::Instant::now();
        let did = open.same && self.at == to || self.did_the_same(&open, to, now);
        if !did {
            self.compare(&open, to, now)?;
        }
        self.pass(to);
        // (what their linters have left in the cells)
        if let Some(last) = last.take() {
            last.get().get();
        }
        for cell in self.held.keys().copied().chain(cells.written()) {
            let was = match self.held.get(&cell) {
                Some(held) => held.as_ref(),
                None => self.first.get(&cell),
            };
            let was = was.and_then(|was| journal::whole(was.get(), now.env()).ok());
            let is_so = was
                .zip(cells.content(cell))
                .is_some_and(|(was, now)| same(&was, &now));
            match is_so {
                true => self.cells.remove(&cell),
                false => self.cells.insert(cell),
            };
        }
        log(&format!(
            "compared what the commands {}..{to} left, in {:.1} ms",
            open.from,
            began.elapsed().as_secs_f64() * 1000.0
        ));
        Ok(())
    }

    /// Notes what's otherwise in the environment: `now` is what ran since `open` has left, and the commands up to `to` had been done in its place.
    fn compare(&mut self, open: &Open, to: usize, now: &CmdState) -> Result<(), String> {
        let before = open.before.get();
        let _ = (
            now.env().checked().get(),
            now.env().all_realizations().get(),
        );
        let mut env = without(before.env().clone());
        let (mut others, mut whole) = (Vec::new(), Vec::new());
        for c in &self.of.all[open.from..to] {
            if !c.is_told {
                return Err("nobody can say what a command did".into());
            }
            let (now, its) = journal::replay_and_tell(env, c.steps.get())?;
            env = now;
            others.extend(its.constants);
            whole.extend(its.tables);
            whole.extend(self.otherwise_for(c));
        }
        // (all else that they left is compared for each command that's to be given back)
        let env = slean_lean::env::environment::set_exporting(env, now.env().is_exporting());
        let was = now.clone().with_env(env);
        let mut effects = rl::changes(before, &was, now, Moved::default())?;
        // (who has to be the first to note a use, notes it)
        let uses = slean_record::keyed::ext_fp(&lean_types::names::of(MOD_USES));
        if let Some(keys) = effects.changed.own_exts.get_mut(&uses) {
            keys.clone_from(&effects.uses);
        }
        let of_uses = effects.changed.exts.contains_key(&uses);
        if (of_uses || whole.contains(&uses))
            && let Some(then) = state_of(now.env(), MOD_USES)
        {
            let known = effects.uses.clone().filter(|_| !whole.contains(&uses));
            self.uses.push((known, Shared::new(then)));
        }
        self.changed.add(effects.changed);
        // (what the old ones had left there isn't what they leave there now: these are others in any case)
        for name in &others {
            let fp = slean_record::keyed::name_fp(name);
            self.changed.names.insert(fp, lean_types::names::kept(name));
            self.changed.constant(fp, slean_record::ConstPart::Kind);
        }
        for ext in whole {
            self.changed.extension(ext, None);
            self.changed.own_exts.insert(ext, None);
        }
        let answers = answers_changed([was.env(), now.env()]);
        self.changed.answers.extend(answers);
        Ok(())
    }

    /// Whether what ran since `open` did just what the commands up to `to` did, as far as it's done.
    fn did_the_same(&self, open: &Open, to: usize, now: &CmdState) -> bool {
        let env = now.env();
        let lists = [open.before.get().env(), env].map(kept_list);
        let [before, Some(now)] = lists else {
            return false;
        };
        let before = before.unwrap_or_else(nothing_yet);
        // not a Lean exception: why nobody can say what they did
        let Ok(steps) = Plain::new().steps(&before, &now) else {
            return false;
        };
        let was = &self.of.all[open.from..to];
        if !was.iter().all(|c| self.would_do_the_same(c, env)) {
            return false;
        }
        let was: Vec<Obj> = (was.iter())
            .flat_map(|c| LArray::<Obj>::cast_ref(c.steps.get()).iter().cloned())
            .collect();
        let steps = LArray::<Obj>::from_obj(steps);
        steps.len() == was.len() && steps.iter().zip(&was).all(|(a, b)| same(a, b))
    }

    /// What the command `k` leaves of `state`, `by` lines further down.
    fn again(
        &self,
        k: usize,
        state: &CmdState,
        stand: &Stand,
        by: i64,
    ) -> Result<CmdState, String> {
        let c = &self.of.all[k];
        let steps = self.steps(k, by)?;
        let env = without(state.env().clone());
        let env = journal::replay(env, &steps, Kernel::ChecksBeside, Some(Noted::of(&c.read)))?;
        let env = slean_lean::env::environment::set_exporting(env, state.env().is_exporting());
        let left = stand.behind(&c.found, self.of.left(k));
        let left = left.ok_or("it has set a generator of names back")?;
        let contexts = c.contexts.get().iter();
        let contexts = contexts.fold(state.used_quot_ctxts().clone(), |all, name| {
            all.insert(quick_cmp, name.clone())
        });
        Ok(state
            .clone()
            .with_env(env)
            .with_messages(slean_lean::lean_globals::lean::message::EMPTY.get().clone())
            .with_ngen(left.fresh.get().clone())
            .with_next_macro_scope(left.scope.get().clone())
            .with_aux_decl_n_gen(left.aux.get().clone())
            .with_used_quot_ctxts(contexts))
    }

    /// The steps of the command `k` where it stands `by` lines further down.
    fn steps(&self, k: usize, by: i64) -> Result<Obj, String> {
        let c = &self.of.all[k];
        if by == 0 {
            return Ok(c.steps.get().clone());
        }
        let first = self.places[k].breaks as u64;
        let own = first..=first + c.extent.breaks as u64;
        journal::moved(c.steps.get(), own, by)
    }
}

/// How many blanks stand before the byte `at` of `text` on its line. `None` where anything else does.
fn column(text: &str, at: usize) -> Option<usize> {
    let before = &text.as_bytes()[..at];
    let blanks = before.iter().rev().take_while(|b| **b == b' ').count();
    let begins = at == blanks || before[at - blanks - 1] == b'\n';
    begins.then_some(blanks)
}

/// The state that the environment's checked side has of Lean's own extension `name`.
fn state_of(env: &LeanEnvironment, name: slean_base::names::NameLit) -> Option<Obj> {
    let exts = slean_lean::env::environment::env_extensions();
    let is = |e: &&_| lean_types::names::is(&lean_types::compat::env_ext_name(*e), name);
    let at = exts.iter().find(is)?.idx().to_small()?;
    env.checked().get().extensions().get(at).cloned()
}

/// The state `left` of a command that's given back, as its linters get it. (They take their fresh names from where the command itself had taken its last one: the one behind
/// that stands for what they say of terms.)
fn linted(left: &CmdState) -> GivenBack {
    use lean_types::lean::elab::info_tree::types::InfoState;
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let fresh = left.ngen();
    let at = fresh.idx().to_u64().and_then(|at| at.checked_sub(1));
    let fresh = match at {
        Some(at) => fresh.clone().with_idx(Nat::from_u64(at)),
        None => fresh.clone(),
    };
    let trees = InfoState::mk(
        left.info_state().enabled(),
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
    );
    GivenBack {
        left: left.clone().with_info_state(trees).with_ngen(fresh),
        rec: Arc::default(),
        state: left.clone(),
    }
}

/// The run's commands, for the module's file: `snap` is all that they left, `last` the state in the end; `found`: what they refer to.
fn commands(
    snap: &HeaderParsedSnapshot,
    last: &CmdState,
    (file, text): (&str, &FileMap),
    found: &Found,
) -> Option<Commands> {
    let run = RUN.get().lock().unwrap_or_else(|e| e.into_inner()).take()?;
    IS_KEPT.with(|is| is.store(false, Relaxed));
    let all = rl::commands(snap)?;
    if all.cmds.len() != run.done.len() {
        log("not kept: the run has commands that nobody noted");
        return None;
    }
    if slean_base::natives::foreign_code() {
        log("not kept: a library's native code ran");
        return None;
    }
    if slean_lean::reuse::lints::hand_something_on(last.env()) {
        log("not kept: its linters hand something on from command to command");
        return None;
    }
    let begins: Option<Vec<[usize; 2]>> = {
        let mut positions = Positions::of(text);
        let bytes = run
            .done
            .iter()
            .map(|done| Nat::from_u64(done.place[0] as u64));
        let place = |at: Nat| {
            let [line, character, ..] =
                positions.both([&PosRaw::mk(at), &PosRaw::mk(Nat::small(0))]);
            Some([line.to_small()?, character.to_small()?])
        };
        bytes.map(place).collect()
    };
    let begins = begins?;
    let text = text.source().as_str();
    // (which command of the run each of the file's was)
    let counterparts = run.was.as_ref().map_or(&[][..], |was| &was.now);
    let told = told(std::mem::take);
    let mut recorded = batch::with_stash(|stash| Stash::of(stash, &run.cells));
    for done in &run.done {
        let is = done.is.as_ref().zip(run.was.as_ref());
        if let Some(((k, _, again), was)) = is
            && !Was::uses_cells(&was.of.all[*k], again)
        {
            // (a linter that didn't use to write one, and ran in no order)
            let stx = done.stx.get().as_obj().addr();
            let its = told.wrote.iter().filter(|(at, _)| *at == stx);
            recorded.in_no_order.extend(its.map(|(_, w)| w.cell));
        }
    }
    let mut plain = Plain::new();
    let mut out = Vec::new();
    // (the last one is the end of the file)
    for (i, done) in run.done.iter().enumerate().take(run.done.len() - 1) {
        let next = &run.done[i + 1];
        let letters = text.get(done.place[0]..done.place[1])?;
        let stx = done.stx.get().as_obj();
        let trees = trees_of(&all.cmds[i]);
        let refs = || {
            let at: Vec<usize> = trees.iter().map(|t| t.as_obj().addr()).collect();
            Refs::of(found, &at, (i, &begins), done.stand.fresh.get(), last.env())
        };
        let is_given = trees.iter().any(|t| given_in(t).is_some());
        let of_was = done.is.as_ref().and_then(|(k, by, again)| {
            let was = run.was.as_ref()?;
            let again = match told.speak.contains(&stx.addr()) {
                true => &Again::All,
                false => again,
            };
            // not a Lean exception: why nobody can say what it did
            let steps = was.steps(*k, *by).ok()?;
            Some((&was.of.all[*k], steps, again))
        });
        let wrote = |plain: &mut Plain| {
            let its = told.wrote.iter().filter(|(at, _)| *at == stx.addr());
            // (the last that each linter has left there)
            let mut all: Vec<Wrote> = Vec::new();
            for (_, now) in its {
                all.retain(|w| w.linter != now.linter || w.cell != now.cell);
                all.push(now.clone());
            }
            for w in &mut all {
                let content = w.content.as_ref().map(|content| plain.data(content.get()));
                w.content = content.and_then(Result::ok).map(Shared::new);
            }
            all
        };
        let mut kept = match of_was {
            Some((was, steps, again)) => {
                let mut kept = Command {
                    found: done.stand.clone(),
                    steps: Shared::new(steps),
                    ..was.clone()
                };
                let others = was.refs.others.iter().map(|of| counterparts[*of]);
                kept.refs.others = others.collect::<Option<_>>().unwrap_or_default();
                let now = || recorded.linters(stx);
                match again {
                    Again::Nothing => {}
                    Again::Linters(names) => kept.linted_again(names, now(), wrote(&mut plain)),
                    Again::All => {
                        let now = now();
                        (kept.lint, kept.linters, kept.wrote) =
                            (now.lint, now.linters, wrote(&mut plain));
                        kept.says = now.says.or_else(|| why_it_speaks(&all.cmds[i]));
                    }
                }
                kept
            }
            None => {
                let (read, cells, runs) = recorded.own(stx);
                // (it may have made its environment by itself)
                let is_whole = read.reads.iter().any(|(read, _)| *read == Read::Whole);
                let its = recorded.linters(stx);
                let steps = match &next.list {
                    Some(now) => {
                        let nothing = Shared::new(nothing_yet());
                        let before = done.list.as_ref().unwrap_or(&nothing);
                        plain.steps(before.get(), now.get())
                    }
                    None => Err("its steps weren't written down".into()),
                };
                let changes = done.stand.scopes.are != next.stand.scopes.are;
                let changes = changes.then(|| "it changes the scopes".to_string());
                let believed = plain.believed.take().map(str::to_string);
                let (steps, untold) = match steps {
                    Ok(steps) => (Some(steps), None),
                    Err(why) => (None, Some(why)), // not a Lean exception: why nobody can say what it did
                };
                let runs = runs.or(changes).or(believed).or(untold);
                let nothing = || LArray::<Obj>::new().into_obj();
                let contexts = next.contexts.get().foldl(Vec::new(), |mut all, name| {
                    if !done.contexts.get().contains(quick_cmp, name) {
                        all.push(name.clone());
                    }
                    all
                });
                Command {
                    text: digest(letters.as_bytes()),
                    syntax: parsed_as(done.stx.get()),
                    extent: Extent::of(letters),
                    column: column(text, done.place[0]),
                    found: done.stand.clone(),
                    contexts: Shared::new(LArray::from_vec(contexts)),
                    says: its.says.or_else(|| why_it_speaks(&all.cmds[i])),
                    read,
                    cells,
                    lint: its.lint,
                    linters: its.linters,
                    wrote: wrote(&mut plain),
                    refs: Refs::none(),
                    is_told: steps.is_some() && !is_whole,
                    steps: Shared::new(steps.unwrap_or_else(nothing)),
                    runs,
                }
            }
        };
        if !is_given {
            match refs() {
                Ok(its) => kept.refs = its,
                Err(why) => kept.says = kept.says.or(Some(why)),
            }
        }
        out.push(kept);
    }
    let header = text.get(..run.done.first()?.place[0])?;
    Some(Commands {
        over: over(last.env(), file),
        header: Extent::of(header),
        all: out,
        last: run.done.last()?.stand.clone(),
    })
}

/// The info trees of a command, as they're reported.
fn trees_of(cmd: &lean_types::lean::language::lean::types::CommandParsedSnapshot) -> Vec<InfoTree> {
    let alone = cmd.clone().with_next_cmd_snap_q(lean_types::Option::none());
    let all = slean_lean::elab::language::basic::get_all(rl::command_tree(&alone));
    let trees = all.iter().filter_map(|s| s.info_tree_q().get().cloned());
    trees.collect()
}

impl Command {
    /// The linters `names` ran again, of which `now` is known, and that they `wrote` this.
    fn linted_again(&mut self, names: &[names::Name], now: Linted, wrote: Vec<Wrote>) {
        self.linters.retain(|l| !names.contains(&l.name));
        self.linters.extend(now.linters);
        self.wrote.retain(|w| !names.contains(&w.linter));
        self.wrote.extend(wrote);
        let reads = self.lint.reads.iter().chain(&now.lint.reads);
        self.lint = Arc::new(asked(reads.map(|(read, _)| *read), false));
        self.says = now.says;
    }
}

/// Why the command `cmd` has to be elaborated for what it says.
fn why_it_speaks(
    cmd: &lean_types::lean::language::lean::types::CommandParsedSnapshot,
) -> Option<String> {
    let alone = cmd.clone().with_next_cmd_snap_q(lean_types::Option::none());
    if !slean_lean::reuse::beside::is_silent(&rl::command_tree(&alone)) {
        return Some("it said something".into());
    }
    let result = cmd.elab_snap().result_snap().task().get();
    let mut entries = result.code_quality_entry_tasks().iter();
    let any = entries.any(|t| !t.get().is_empty());
    any.then(|| "it has something of code quality".into())
}

/// The recordings of the run's commands, by their syntax. A command that was elaborated and linted apart has two.
struct Stash {
    all: HashMap<usize, Vec<Arc<Recording>>>,
    cells: Arc<Cells>,
    /// The cells that commands themselves wrote, in whatever order.
    in_no_order: HashSet<Fp>,
}

/// What a command's linters read.
#[derive(Default)]
struct Linted {
    says: Option<String>,
    lint: Arc<Recording>,
    linters: Vec<Linter>,
}

impl Stash {
    fn of(stash: &[slean_record::CollectedCommand], cells: &Arc<Cells>) -> Stash {
        let mut its = Stash {
            all: HashMap::new(),
            cells: cells.clone(),
            in_no_order: HashSet::new(),
        };
        for c in stash {
            let (Some(stx), rec) = (c.syntax_at(), c.recording()) else {
                continue;
            };
            for w in rec.global_writes() {
                if let Read::Global { ref_id } = w {
                    its.in_no_order.insert(cells.name(ref_id));
                }
            }
            its.all.entry(stx).or_default().push(rec);
        }
        its
    }

    /// What the command `stx` read itself, the cells that it read as the initializers left them, and why it runs each time.
    fn own(&self, stx: &Obj) -> (Arc<Recording>, Vec<Fp>, Option<String>) {
        let Some(rec) = self.all.get(&stx.addr()).and_then(|all| all.first()) else {
            let why = "nobody knows what it read";
            return (Arc::default(), Vec::new(), Some(why.into()));
        };
        let mut its = self.beyond(rec);
        let mut cells = Vec::new();
        for (cell, times) in std::mem::take(&mut its.cells) {
            match times {
                0 => cells.push(cell),
                _ => its.read.any = true,
            }
        }
        its.read.any |= rec.wrote_a_cell();
        let runs = its.read.any.then(|| "it reads what can't be told".into());
        // (at which bytes and lines it stands, and its names' numbers, are asked with the rest)
        let read = asked(rec.reads.iter().map(|(read, _)| *read), true);
        (Arc::new(read), cells, runs)
    }

    fn linters(&self, stx: &Obj) -> Linted {
        let rec = self.all.get(&stx.addr()).and_then(|all| all.last());
        let Some(rec) = rec else {
            return Linted {
                says: Some("nobody knows what its linters read".into()),
                ..Linted::default()
            };
        };
        let Some(linted) = &rec.linters else {
            return Linted::default();
        };
        let mut linters = Vec::new();
        for (name, rec) in &linted.each {
            let mut its = self.beyond(rec);
            // (what lay in a cell when the linter began is what those of the commands before it had left, if only linters write it)
            let in_order = |(cell, times): &(Fp, u64)| match *cell {
                cell if has_no_name(cell) => *times == 0,
                cell => !self.in_no_order.contains(&cell),
            };
            its.read.any |= !its.cells.iter().all(in_order);
            let cells = its.cells.into_iter().map(|(cell, _)| cell).collect();
            linters.push(Linter {
                name: name.clone(),
                lint: Arc::new(asked(rec.reads.iter().map(|(read, _)| *read), false)),
                read: its.read,
                cells,
            });
        }
        linters.retain(|l| {
            let trees = l.read.trees;
            let beyond = l.read
                != Beyond {
                    trees,
                    ..Beyond::default()
                };
            beyond || !l.cells.is_empty() || !l.lint.reads.is_empty()
        });
        // (what's read of all linters together, as the list of them is)
        let by_one: HashSet<Read> = (linted.each.iter())
            .flat_map(|(_, rec)| rec.reads.iter().map(|(read, _)| *read))
            .collect();
        let of_all = linted
            .rec
            .reads
            .iter()
            .filter(|(read, _)| !by_one.contains(read));
        let of_all: Vec<_> = of_all.copied().collect();
        let lint = Arc::new(asked(of_all.iter().map(|(read, _)| *read), false));
        let of_all = self.beyond(&Recording {
            reads: of_all.into_iter().collect(),
            ..Recording::default()
        });
        let is_told = of_all.read == Beyond::default() && of_all.cells.is_empty();
        let says =
            (linted.in_its_cells || !is_told).then(|| "its linters read what can't be told".into());
        Linted {
            says,
            lint,
            linters,
        }
    }

    /// What the recording says of what's read beside the environment.
    fn beyond(&self, rec: &Recording) -> Its {
        let mut its = Its::default();
        for w in rec.global_writes() {
            if let Read::Global { ref_id } = w {
                its.read.any |= has_no_name(self.cells.name(ref_id));
            }
        }
        for (what, fp) in &rec.reads {
            match *what {
                Read::Volatile | Read::Source | Read::IoFile { .. } | Read::IoEnv { .. } => {
                    its.read.any = true;
                }
                Read::Byte => its.read.bytes = true,
                Read::Position | Read::Label => its.read.lines = true,
                Read::FreshIdBase | Read::AuxNames => its.read.numbers = true,
                Read::InfoTrees => its.read.trees = true,
                Read::Global { ref_id } => {
                    let times = slean_record::cells::times_since(ref_id, *fp);
                    its.cells.push((self.cells.name(ref_id), times));
                }
                _ => {}
            }
        }
        its.cells.sort_unstable();
        its.cells.dedup();
        its
    }
}

/// What somebody read beside the environment, and the cells, each with how often it had been written.
#[derive(Default)]
struct Its {
    read: Beyond,
    cells: Vec<(Fp, u64)>,
}

/// The reads that an edit may answer otherwise, each once: those of the environment, and with `all` where the command stands and which numbers its names have.
fn asked(reads: impl Iterator<Item = Read>, all: bool) -> Recording {
    let mut known = HashSet::new();
    let of_the_environment = |read: &Read| match read {
        Read::Volatile | Read::Source | Read::IoFile { .. } | Read::IoEnv { .. } => false,
        Read::Global { .. } | Read::InfoTrees => false,
        Read::Byte | Read::Position | Read::Label | Read::FreshIdBase | Read::AuxNames => all,
        // (compared by themselves)
        Read::Option { .. } => false,
        _ => true,
    };
    let reads = reads.filter(|read| of_the_environment(read) && known.insert(*read));
    Recording {
        reads: reads.map(|read| (read, 0)).collect(),
        ..Recording::default()
    }
}
