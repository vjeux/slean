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
//! **The order of the linters.** They run as tasks, in whatever order. But one can keep something in a reference cell for those of the commands below ([`crate::cells`]). So in a run that may give commands
//! back they have the commands' order, and whoever goes through the file waits for none of them. One that needn't run, but had used a cell, has its turn there as well: it's asked whether the cells hold what
//! it had found. If so, what it had left is put there ([`Asks::finds_the_same`]); else its command is elaborated after all. Where nobody goes on, somebody may wait for a linter that waits itself: then that one
//! has its turn at once ([`nobody_goes_on`]). Where one came too early by that, or one of those that run at once uses a cell that any writes, the run ends, and the module's is made once more ([`ends_now`],
//! [`begins_anew`]).

use crate::cells::{Cells, has_no_name};
use crate::fast::{self, Changed};
use crate::file::{Beyond, Command, Commands, Content, Extent, Linter, Stand, Use, parsed_as};
use crate::journal::{self, Kernel, Plain};
use crate::lean as rl;
use lean_obj::closure::Closure;
use lean_obj::session::SessionLocal;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::Task;
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::init::system::promise::Promise;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::lean::types::HeaderParsedSnapshot;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_base::hash::{Digest, digest};
use slean_base::imported::GoesBy;
use slean_base::names;
use slean_base::session_cache::Fresh as _;
use slean_base::sync::Mutex;
use slean_lean::data::data::lsp_utf16::Positions;
use slean_lean::env::journal::{kept_list, nothing_yet, without};
use slean_lean::reuse::batch;
use slean_lean::reuse::beside::{GivenBack, Turn};
use slean_lean::reuse::commands::{Beside, Given, Keeps};
use slean_lean::reuse::kept::{MOD_USES, is_told_by_name, same};
use slean_lean::reuse::lints::Lints;
use slean_lean::reuse::shift::Moved;
use slean_lean::server::server::references::found::Found;
use slean_lean::server::server::references::kept::{Refs, given_in};
use slean_pack::made_of::Commands as KeptCommands;
use slean_record::cells::Times;
use slean_record::{Fp, Noted, Read, Recording};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{TreeSetExt as _, asked};
use std::collections::{HashMap, HashSet, VecDeque};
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
    /// What each linter has done with cells each time that it ran, by its command's syntax and by its frame's number.
    uses: Vec<(usize, u64, Vec<Use>)>,
    /// What the linters at work have found in cells, by their frames' numbers, with how often a write of the cell had begun.
    met: HashMap<u64, Vec<(u64, u64, Content)>>,
    /// The turns of linters that needn't run: of which command of the run, the cells that they had used, and when that was.
    turns: Vec<(usize, Fp, Times)>,
    /// The syntax of the commands of which some linters ran again alone and said something, so that all did.
    speak: HashSet<usize>,
    /// Those of which a linter has looked at the info trees.
    looked: HashSet<usize>,
    /// The run may give some back, and whoever has started it knows that ([`may_give`]). Its linters run in the commands' order.
    gives: bool,
    /// Something of it has slept, waited for something outside Lean, or asked the clock or whether a task has ended ([`looks`]).
    looks: bool,
    /// One of those below had its turn since nobody went on ([`nobody_goes_on`]).
    lets_go: bool,
    /// What the linters of each command wait for that run in the commands' order ([`behind`]).
    links: Vec<Shared<Promise<Obj>>>,
    /// It has changed something outside Lean.
    acts: bool,
    /// All that it had to do is done ([`is_through`]).
    is_through: bool,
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
    /// What the stateful linters of the commands above hand on.
    handed: Shared<States>,
    /// Its environment's journal.
    list: Option<Shared<Obj>>,
    /// Where it was given back: which one it was, how many lines further down it stands now, and what was done again for what it says.
    is: Option<(usize, i64, Again)>,
}

/// What's done again of a command that does what it did, for what it says.
enum Again {
    /// These linters, at once; and all of it if they say something, or if another one finds something else in a cell by its turn (`has_turn`: one had used any).
    Linters {
        names: Vec<names::Name>,
        has_turn: bool,
    },
    /// All of it. Its linters run in the commands' order where one of them uses a cell that a linter writes.
    All { in_order: bool },
}

/// What linters that needn't run had used reference cells for, to be asked in their turn.
struct Asks {
    /// Each cell with what they had found there, and what they had left there if they wrote it, as plain data.
    all: Vec<(Fp, Content, Option<Content>)>,
    cells: Arc<Cells>,
    /// What the command leaves.
    env: Shared<LeanEnvironment>,
    /// Which of the run's it is.
    number: usize,
}

impl Asks {
    /// Whether the cells hold what these linters had found there, in their turn. Then they needn't run, and what they had left there is there from here on. (All of it in one moment: others may be at work, where the turn came before those
    /// above were through.)
    fn finds_the_same(&self) -> bool {
        // (nobody can say what's in one without a name, or which state a lock is in, but whether it's as the initializers left it)
        let (named, others): (Vec<_>, Vec<_>) = self
            .all
            .iter()
            .partition(|(name, ..)| self.cells.is_told(*name));
        let is_first =
            |its: &&(Fp, Content, Option<Content>)| matches!(its, (_, Content::First, None));
        if !others.iter().all(is_first) {
            return false;
        }
        // not a Lean exception: why nobody can say what was there
        let whole = |its: &Shared<Obj>| journal::whole(its.get(), self.env.get()).ok();
        let of = |(name, found, left): &(Fp, Content, Option<Content>)| {
            let cell = self.cells.object(*name)?;
            let found = match found {
                Content::Untold => return None,
                Content::First => None,
                Content::Is(its) => Some(whole(its)?),
            };
            let left = match left {
                None => None,
                Some(Content::Is(its)) => Some(whole(its)?),
                Some(_) => return None,
            };
            Some((cell, left, (*name, found)))
        };
        let Some(mut all) = named.into_iter().map(of).collect::<Option<Vec<_>>>() else {
            return false;
        };
        // order: in which they're taken out of their cells; no answer depends on it, and none is there twice
        all.sort_by_key(|(cell, ..)| cell.addr());
        let (cells, found): (Vec<_>, Vec<_>) = all
            .into_iter()
            .map(|(cell, left, found)| ((cell, left), found))
            .unzip();
        let holds = &mut |at: usize, holds: &Obj| match &found[at] {
            (name, None) => !self.cells.is_written(*name),
            (_, Some(was)) => same(was, holds),
        };
        let at = std::cell::Cell::new([0; 2]);
        let too = || {
            at.set([slean_record::cells::now(), slean_record::cells::now()]);
            others
                .iter()
                .all(|(name, ..)| !self.cells.is_written(*name))
        };
        let is_so = Cells::exchange(&cells, holds, &too);
        if is_so {
            let uses = at.get();
            let of = |(name, _, left): &(Fp, Content, Option<Content>)| {
                let writes = left.as_ref().map(|_| uses);
                (self.number, *name, Times { uses, writes })
            };
            let its: Vec<_> = self.all.iter().map(of).collect();
            told(|told| told.turns.extend(its));
        }
        is_so
    }
}

/// What the stateful linters of the command above have left, as a command's state holds it.
type States = lean_types::Option<Task<LArray<Obj>>>;

/// What the stateful linters of a command that's given back hand on.
enum Hands {
    /// What they did, or there are none.
    AsBefore,
    /// Something else, maybe: all of the command runs, and they say it here.
    Otherwise(Shared<Promise<LArray<Obj>>>),
    /// Nobody knows it yet, since those above still run, or others of the command's linters.
    Later(Handed),
}

/// What stateful linters were handed and left, to be asked once it's known what they'd be handed now.
struct Handed {
    /// Both or none: whether the linters of a command above have left anything.
    now: Option<(Shared<Task<LArray<Obj>>>, Shared<Obj>)>,
    left: Shared<LArray<Obj>>,
    env: Shared<LeanEnvironment>,
    to: Shared<Promise<LArray<Obj>>>,
}

impl Handed {
    fn is_the_same(&self) -> bool {
        let is = |(now, was): &(Shared<Task<LArray<Obj>>>, Shared<Obj>)| {
            // (not there where it's asked since nobody goes on)
            let now = now.get().try_get();
            now.is_some_and(|now| is_handed(self.env.get(), now, was.get()))
        };
        self.now.as_ref().is_none_or(is)
    }

    /// The next command has what they left.
    fn goes_on(&self) {
        lean_types::externs::init::system::promise::resolve(self.left.get().clone(), self.to.get());
    }
}

/// Whether the linters of a command on `env` that are handed `now` are handed what they `were`.
fn is_handed(env: &LeanEnvironment, now: &LArray<Obj>, were: &Obj) -> bool {
    slean_lean::reuse::lints::handed_in(env, now).is_some_and(|now| same(&now, were))
}

/// What `states`, whose linters have ended, hand to a command on `env`, as a file has it.
fn handed_to(states: &States, env: &LeanEnvironment, plain: &mut Plain) -> Content {
    let Some(its) = states.get() else {
        return Content::First;
    };
    let its = slean_lean::reuse::lints::handed_in(env, its.get());
    let its = its.filter(|its| plain.is_data(its));
    its.map_or(Content::Untold, |its| Content::Is(Shared::new(its)))
}

/// The commands that the module's file has, and what became of them so far.
struct Was {
    of: Commands,
    /// Which of them have a text, by its digest, in their order.
    by_text: HashMap<Digest, Vec<usize>>,
    /// Where each stands in the old text: its first byte, and the line of that, from 0.
    places: Vec<Extent>,
    /// All of the old text.
    whole: Extent,
    /// Which command of the run each is, of those that did what they had done.
    now: Vec<Option<usize>>,
    /// The first of them that the run hasn't come to yet.
    at: usize,
    /// Whether any of those that the run has come to stands elsewhere than it did: whoever reads where something above stands may be told another place, also where it hasn't moved itself.
    moved: Moved,
    /// What ran since all was known that's otherwise.
    ran: VecDeque<Ran>,
    /// What's otherwise by then.
    changed: Changed,
    /// The modules whose use only one of the two runs noted, each time that they were compared. `None`: nobody can say which.
    uses: Vec<Option<HashSet<Fp>>>,
    /// The quotation contexts that the commands before `at` had taken.
    contexts: HashSet<rl::QuotContext>,
    /// The cells that any linter had written.
    used: HashSet<Fp>,
    /// From which one on they stand in the text just as they did, to its end.
    stay_from: usize,
    /// The one behind the last of them that's known to do something else now, or to do something that others can wait for; none while nobody has looked.
    last_to_run: Option<usize>,
    /// Why no other is given back.
    lost: Option<String>,
}

/// Why a command runs each time that only changes the scopes.
const CHANGES_SCOPES: &str = "it changes the scopes";

/// The same of one behind which names are made otherwise, whatever their numbers ([`Stand::goes_on_as`]).
const NAMES_OTHERWISE: &str = "it has names made otherwise from there on";

/// A command that ran, in the place of the old one with its text; or a new one; or old ones that are gone.
struct Ran {
    before: Shared<CmdState>,
    /// The scopes that it began with.
    scopes: Digest,
    /// The old ones in whose place it is.
    from: usize,
    to: usize,
    /// Of the first kind: which one of the run's it is, and how many lines further down it stands.
    is: Option<(usize, i64)>,
    /// Where it stands beside where it did, and which numbers its names have.
    stands: (Moved, fast::Numbers),
    /// Whether it ran only since nobody knew yet what's otherwise above it.
    is_early: bool,
    /// Whether it did what had been done in its place as far as that's known while proofs still run, once somebody has asked; of several that are one edit, the first one has it.
    is_so_far: Option<bool>,
}

/// How it's asked whether a command did what it had done.
#[derive(Clone, Copy, PartialEq)]
enum How {
    /// It's through, and so are its proofs.
    Through,
    /// The same, if it has none.
    IfItsThrough,
    /// As far as that's known while its proofs still run, and in outline ([`journal::outlined`]).
    SoFar,
}

/// Whether nobody waits who asks for the environment of `state` as the kernel has it: no proof above it runs any more.
fn is_checked(state: &CmdState) -> bool {
    let env = state.env();
    env.checked().try_get().is_some() && env.all_realizations().try_get().is_some()
}

/// Waits until that's so.
fn waits_for(state: &CmdState) {
    let env = state.env();
    let _ = (env.checked().get(), env.all_realizations().get());
}

/// The same, for as long as anything of the run goes on: whether it's so.
fn waits_while_somebody_goes_on(state: &CmdState) -> bool {
    let env = state.env();
    env.checked().ends_if_nobody_goes_on() && env.all_realizations().ends_if_nobody_goes_on()
}

/// Where a command stands of which nobody knows whether it had asked that, and which numbers its names have.
const ANYWHERE: (Moved, fast::Numbers) = {
    let (lines, bytes, fresh, aux) = (true, true, true, true);
    (Moved { lines, bytes }, fast::Numbers { fresh, aux })
};

/// A run begins, and an earlier one in this process is forgotten: it keeps its commands if it's told of a file for that.
pub(crate) fn begins() -> Option<Box<dyn Keeps>> {
    reset();
    Some(Box::new(Kept::begin()?))
}

fn reset() {
    *RUN.get().lock().unwrap_or_else(|e| e.into_inner()) = None;
    IS_KEPT.with(|is| is.store(false, Relaxed));
    OUTSIDE.with(|its| *its.lock().unwrap_or_else(|e| e.into_inner()) = None);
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
fn gives_any() -> bool {
    told(|told| told.gives)
}

/// All that the run had to do is done: each constant is checked, and the module's files are there, or an error is said that a command has. (One that ends otherwise counts for nothing, too: what's
/// wrong then may be wrong with what it was given.)
pub(crate) fn is_through() {
    if gives_any() {
        told(|told| told.is_through = true);
        slean_rt::runs::goes_by(GoesBy::Nothing);
    }
}

/// Something that the run was given was refused.
pub(crate) fn is_refused() {
    if gives_any() {
        slean_rt::runs::goes_by(GoesBy::Refused);
    }
}

/// A thread of the run is about to change something outside Lean ([`slean_rt::runs::effect`]). A run that has given a command back may still be found to be one that counts for nothing, and it's made
/// once more then: so it ends here, and that one changes it. A run that hasn't gives none back from here on, and keeps none.
pub(crate) fn before_an_effect() {
    let is_given = told(|told| {
        told.acts |= !told.gives;
        told.gives && !told.is_through
    });
    if is_given {
        ends_now("something outside Lean is about to be changed");
    }
}

/// The run has given a command back and can't go by that: it ends here, and is made once more. (It has a process of its own, and whoever has started it knows that it isn't through: [`may_give`].)
fn ends_now(why: &str) -> ! {
    log(&format!("begins anew: {why}"));
    slean_rt::ending::force_exit(1)
}

/// Whether one may be given back, which is about to be. From here on the run counts only once it's through: whatever ends its process before, a program of the module's among them, does so while
/// commands further up may still be at work for what they say. So whoever has started it is told, or none is given back.
fn may_give() -> bool {
    told(|told| {
        let may = !told.acts;
        told.gives = told.gives || may && slean_rt::runs::goes_by(GoesBy::Them);
        told.gives
    })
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
        slean_rt::observe::set_looks_hook(looks);
        slean_rt::observe::set_again_hook(says_it_again);
        // (what it's there to write is nothing outside: Lake's `lean` knows that already)
        slean_rt::runs::writes_outputs_of(&std::env::args().collect::<Vec<_>>());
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

/// The file has `its` from here on. (One without them is as good, and the module's next build from nothing.)
fn keeps(file: &std::path::Path, its: &KeptCommands) {
    let done = match has_nothing_else(file) {
        true => std::fs::write(file, its.to_bytes()),
        false => its.put_into(file),
    };
    if let Err(e) = done {
        log(&format!("not kept: {}: {e}", file.display()));
    }
}

impl Keeps for Kept {
    fn commands(
        &self,
        module: &Name,
        (snap, last): (&HeaderParsedSnapshot, &CmdState),
        text: (&str, &FileMap),
        found: &Found,
    ) -> Result<Option<Vec<u8>>, String> {
        let begun = std::time::Instant::now();
        let _ = (
            last.env().checked().get(),
            last.env().all_realizations().get(),
        );
        if gives_any()
            && let Some(why) = begins_anew()
        {
            ends_now(why);
        }
        let all = commands(snap, last, text, found);
        let gathered = begun.elapsed();
        let Some(all) = all else {
            return Ok(None);
        };
        let Some(bytes) = all.to_bytes(module) else {
            return Ok(None);
        };
        let ms = [gathered, begun.elapsed() - gathered].map(|t| t.as_secs_f64() * 1000.0);
        let n = all.all.len();
        batch::log(&format!(
            "commands: {n} in {} bytes, {:.1} ms and {:.1} ms",
            bytes.len(),
            ms[0],
            ms[1]
        ));
        Ok(Some(bytes))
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
        keeps(&self.file, &its);
        None
    }

    fn of_a_failure(&self, all: Vec<u8>, run: asked::Run) {
        keeps(&self.file, &self.with(all, &self.asked(run)));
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
    // (what the command before asked in vain is nothing to this one)
    slean_rt::task::has_an_answer();
    if run.done.is_empty() {
        slean_record::cells::begin_file();
        slean_record::cells::meets(meets);
        run.cells = Arc::new(Cells::now());
        let breaks = text.bytes().enumerate().filter(|(_, b)| *b == b'\n');
        run.breaks = breaks.map(|(at, _)| at).collect();
        told(|told| told.cells = Some(run.cells.clone()));
        let outside = outside();
        if let Some(was) = &mut run.was {
            let why_none = if let Err(why) = outside {
                Some(why)
            } else if over(state.env(), file) != was.of.over {
                Some("the module is given something else")
            } else {
                // (from here on the linters run in the commands' order, which may turn out to be the wrong one: so it has to be a run that may begin anew)
                (!may_give()).then_some("such a run couldn't begin anew")
            };
            match why_none {
                Some(why) => drop(was.lose(why)),
                None => was.is_watched(&run.cells),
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
        match was.given(stx, &place, said, state, text, &run.cells, run.done.len()) {
            Ok((k, by, state)) => {
                was.now[k] = Some(run.done.len());
                let (mut again, mut asks) =
                    was.runs_again(k, &run.cells, state.env(), run.done.len());
                let (state, hands) = was.hands_on(k, state, &again);
                if matches!(hands, Hands::Otherwise(_)) && !matches!(again, Again::All { .. }) {
                    (again, asks) = (was.all_of(k, &run.cells), None);
                }
                was.pass(k + 1);
                let lines = was.lines_of(k, line, &run.done);
                let refs = was.of.all[k]
                    .refs
                    .tree(lines, stand.fresh.get(), state.env());
                its = Some(beside(
                    k,
                    &again,
                    (asks, hands),
                    (state, refs),
                    run.last.as_ref(),
                ));
                is = Some((k, by, again));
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
        handed: Shared::new(state.prev_linter_states().clone()),
        list: kept_list(state.env()).map(Shared::new),
        is,
    });
    its
}

/// The command `stx` runs, and has left all but what its linters do: which of them run.
pub(crate) fn lints(stx: &Syntax) -> Lints {
    if !is_at(stx) {
        return Lints::default();
    }
    let run = RUN.get();
    let mut run = run.lock().unwrap_or_else(|e| e.into_inner());
    let Some(run) = run.as_mut() else {
        return Lints::default();
    };
    let is = |done: &&Done| done.is.is_none() && done.stx.get().as_obj().ptr_eq(stx.as_obj());
    if run.done.last().filter(is).is_none() {
        // (one that another elaborates, whose linters are a part of that)
        return Lints::default();
    }
    // (what it says of its terms and tactics may be otherwise though it did the same)
    Lints {
        only: None,
        in_order: gives_any(),
        after: run.last.as_ref().and_then(behind),
    }
}

/// The linters of the command `stx`, which run in the commands' order ([`Lints::in_order`]), are the task `its`.
pub(crate) fn runs_behind(stx: &Syntax, its: Task<Obj>) {
    if !is_at(stx) {
        return;
    }
    let run = RUN.get();
    let mut run = run.lock().unwrap_or_else(|e| e.into_inner());
    let Some(run) = run.as_mut() else { return };
    let is = |done: &&Done| done.stx.get().as_obj().ptr_eq(stx.as_obj());
    if run.done.last().is_some_and(|done| is(&done)) {
        run.last = Some(Shared::new(its));
    }
}

/// The linter at work, whose frame has the number `frame`, is about to use the cell at the address `cell` for the first time.
fn meets(frame: u64, cell: u64) {
    use slean_record::cells::{is_as_it_was, writes_of};
    let Some(known) = told(|told| told.cells.clone()) else {
        return;
    };
    let [begun, ended] = writes_of(cell);
    let found = match known.content(known.name(cell)) {
        // (somebody writes it right now)
        _ if begun != ended || writes_of(cell)[0] != begun => Content::Untold,
        _ if is_as_it_was(cell, begun) => Content::First,
        // (nobody can say what's in one without a name)
        None => Content::Untold,
        Some(its) => Content::Is(Shared::new(its)),
    };
    told(|told| {
        told.met
            .entry(frame)
            .or_default()
            .push((cell, begun, found))
    });
}

/// The linter `linter` of the command `stx` has ended, whose frame had the number `frame`.
pub(crate) fn used_cells(stx: &Syntax, linter: &names::Name, frame: u64) {
    use slean_record::cells::{has_only_held, linter_ends, own_writes, writes_of};
    linter_ends(frame);
    let (Some(known), met) = told(|told| (told.cells.clone(), told.met.remove(&frame))) else {
        return;
    };
    let of = |(cell, had_begun, found): (u64, u64, Content)| {
        let (own, name) = (own_writes(frame, cell), known.name(cell));
        let linter = linter.clone();
        // (a lock that it took was free then, for it has waited for that, and it's free again)
        if has_only_held(frame, cell) {
            return Use {
                linter,
                cell: name,
                found: Content::First,
                left: None,
            };
        }
        let content = known.content(name);
        let is_alone = writes_of(cell) == [had_begun + own; 2];
        let left = match content {
            Some(content) if is_alone => Content::Is(Shared::new(content)),
            _ => Content::Untold,
        };
        Use {
            linter,
            cell: name,
            found: if is_alone { found } else { Content::Untold },
            left: (own != 0).then_some(left),
        }
    };
    let its = met.into_iter().flatten().map(of).collect();
    told(|told| {
        told.uses.push((stx.as_obj().addr(), frame, its));
    });
}

/// The command `stx` was given back, and is elaborated after all: some of its linters, which ran alone, have said something, or another one finds something else in a cell.
pub(crate) fn speaks(stx: &Syntax) {
    told(|told| told.speak.insert(stx.as_obj().addr()));
    log(
        "a command runs after all: a linter of it says something, looks at its terms, or finds something else in a reference or from above",
    );
}

/// A linter of the command `stx` has looked at its info trees.
pub(crate) fn looks_at_trees(stx: &Syntax) {
    told(|told| told.looked.insert(stx.as_obj().addr()));
}

/// Whether any has.
pub(crate) fn has_looked_at_trees(stx: &Syntax) -> bool {
    told(|told| told.looked.contains(&stx.as_obj().addr()))
}

static OUTSIDE: SessionLocal<Mutex<Option<Result<Vec<u8>, &'static str>>>> = SessionLocal::new();

/// What the initializers of the file's imports asked outside Lean, each question with what stands for the answer; asked before the file's first command runs. An error where nobody can say it: of the
/// clock, a process, a file that they wrote, or where this process doesn't write down what's asked.
fn outside() -> Result<Vec<u8>, &'static str> {
    let ask = || {
        if !asked::on() {
            return Err("nobody writes down what the initializers ask");
        }
        let its = asked::so_far_outside().ok_or("nobody can say what the initializers did")?;
        let mut all = Vec::new();
        for ((what, of), answer) in its {
            all.extend((what as u64).to_le_bytes());
            all.extend((of.len() as u64).to_le_bytes());
            all.extend(of);
            all.extend(answer);
        }
        Ok(all)
    };
    OUTSIDE.with(|its| {
        let mut its = its.lock().unwrap_or_else(|e| e.into_inner());
        its.get_or_insert_with(ask).clone()
    })
}

/// What a run is given beside the text of its commands: which slean it is, and where; the variables that it goes by; what the initializers of its imports asked outside Lean; what its file is called;
/// its imports, as its header says them, and the modules that these are, each by its file's content. (Its options are the first command's scopes.)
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
    with(&outside().unwrap_or_default());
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

/// The command `k`, which leaves `state`, is given back, and runs `again` for what it says; `asks`: what some of its linters had used cells for. `last`: the last of the tasks that run in the commands' order.
fn beside(
    k: usize,
    again: &Again,
    (asks, hands): (Option<Asks>, Hands),
    (state, refs): (CmdState, InfoTree),
    last: Option<&Shared<Task<Obj>>>,
) -> Given {
    let (handed, hands_on) = match hands {
        Hands::AsBefore => (None, None),
        Hands::Otherwise(to) => (None, Some(to)),
        Hands::Later(handed) => {
            let to = handed.to.clone();
            (Some(handed), Some(to))
        }
    };
    let (beside, runs) = match again {
        Again::All { in_order } => {
            let lints = Lints {
                only: None,
                in_order: *in_order,
                after: last.filter(|_| *in_order).and_then(behind),
            };
            let how = format!("all of it runs, in order: {in_order}");
            (Beside::All(lints), how)
        }
        Again::Linters { names, .. } if names.is_empty() && asks.is_none() && handed.is_none() => {
            (Beside::Nothing, "nothing runs".to_string())
        }
        Again::Linters { names, has_turn } => {
            let lints = Lints {
                only: Some(names.iter().map(lean_types::names::object).collect()),
                ..Lints::default()
            };
            let in_order = asks.is_some();
            let has_any = in_order || handed.is_some();
            let turn = has_any.then(|| {
                let now = handed.as_ref().and_then(|its| its.now.as_ref());
                let states = now.map(|(now, _)| lean_obj::retype(now.get().clone()));
                let order = last.filter(|_| in_order).map(|last| last.get().clone());
                let after = match (order, states) {
                    (Some(order), Some(states)) => {
                        Some(slean_lean::reuse::lints::behind(order, states))
                    }
                    (order, states) => order.or(states),
                };
                // (somebody further up may wait for what one of its linters had left in a cell, and the linters that hand something on for him)
                let after = match in_order {
                    true => after.and_then(|after| behind(&Shared::new(after))),
                    false => after,
                };
                Turn {
                    in_order,
                    after: after.map(Shared::new),
                    stays: Box::new(move || {
                        let is_so = handed.as_ref().is_none_or(Handed::is_the_same)
                            && asks.as_ref().is_none_or(Asks::finds_the_same);
                        if is_so && let Some(handed) = &handed {
                            handed.goes_on();
                        }
                        is_so
                    }),
                }
            });
            let how = format!("{names:?} run, and others have a turn: {has_turn}");
            (Beside::Linters(linted(&state), lints, turn), how)
        }
    };
    log(&format!("{k} is given back; for what it says {runs}"));
    Given {
        state,
        beside,
        refs,
        hands_on,
    }
}

/// A task that ends once `last` has, or once the run gives up the commands' order. None if it has.
fn behind(last: &Shared<Task<Obj>>) -> Option<Task<Obj>> {
    use lean_types::externs::init::system::{io, promise};
    let link: Shared<Promise<Obj>> = Shared::new(promise::new());
    let has_order = told(|told| {
        if told.gives {
            told.links.push(link.clone());
        }
        told.gives
    });
    if !has_order {
        return None;
    }
    let its = promise::result_q(link.get());
    let ends = Closure::from_fn_with(vec![link.get().clone().into_obj()], 2, |held, _| {
        promise::resolve(Obj::boxed(0), Promise::<Obj>::cast_ref(&held[0]));
        Obj::boxed(0)
    });
    let _ =
        io::base_io_map_task::<Obj, Obj>(ends.into_obj(), last.get().clone(), Nat::small(0), true);
    Some(lean_obj::retype(its))
}

/// Nothing of the run goes on by itself, says the thread that reports what it has to say. A proof may wait for what a linter of a command below does, which has its turn behind those above it here, and these
/// behind the proof: in a run from nothing they'd go on. So the first one that waits has its turn now: whether there was one.
pub(crate) fn nobody_goes_on() -> bool {
    let is_open = |link: &Shared<Promise<Obj>>| {
        let its = lean_types::externs::init::system::promise::result_q(link.get());
        its.try_get().is_none()
    };
    let first = told(|told| {
        told.links.retain(is_open);
        told.lets_go |= !told.links.is_empty();
        (!told.links.is_empty()).then(|| told.links.remove(0))
    });
    let Some(first) = first else {
        return false;
    };
    log("nobody goes on: the first linter that waits has its turn");
    lean_types::externs::init::system::promise::resolve(Obj::boxed(0), first.get());
    true
}

/// The code that's at work on this thread is about to sleep, to wait for something outside Lean, or to ask the clock or whether a task has ended ([`slean_rt::observe`]). Only so can it tell that a linter of a
/// command below has done something meanwhile, but by looking again and again. In the commands' order that one may wait for those above it, and so for this: the run ends, and is made once more without an order. One
/// that has none keeps no commands.
fn looks() {
    if !is_kept() || !slean_record::active() {
        return;
    }
    let has_order = told(|told| {
        told.looks = true;
        told.gives && !told.is_through
    });
    if has_order {
        ends_now("something of it takes its time, and may go by what a linter further down does");
    }
}

/// What an old command did is being done again, in its place or beside the file, and is about to say something, or to reach something outside Lean ([`slean_rt::observe::makes_again`]). Where that command said it, it runs each time: so it's
/// something else that says it now, a thunk that nobody has asked before, or a table's function that finds what the edit has put there. Nobody knows whose word that would be in a build from nothing: so the run ends, and is made once more.
fn says_it_again() {
    if told(|told| told.gives && !told.is_through) {
        ends_now("what a command did says something, done again");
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
        let mut by_text: HashMap<Digest, Vec<usize>> = HashMap::new();
        for (k, c) in of.all.iter().enumerate() {
            by_text.entry(c.text).or_default().push(k);
        }
        Was {
            by_text,
            places,
            whole: at,
            now: vec![None; of.all.len()],
            used: of
                .all
                .iter()
                .flat_map(|c| &c.uses)
                .filter(|its| its.left.is_some())
                .map(|its| its.cell)
                .collect(),
            of,
            at: 0,
            moved: Moved::default(),
            ran: VecDeque::new(),
            changed: Changed {
                loaded: true,
                given_back: true,
                ..Changed::default()
            },
            uses: Vec::new(),
            contexts: HashSet::new(),
            stay_from: usize::MAX,
            last_to_run: None,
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
        text: &str,
        cells: &Cells,
        number: usize,
    ) -> Result<(usize, i64, CmdState), String> {
        if let Some(why) = &self.lost {
            return Err(why.clone());
        }
        if self.stay_from == usize::MAX {
            self.stay_from = self.stays_as_it_was(text);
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
            self.ran(here(), stand, self.at, None);
            return Err("it's none that was there".into());
        };
        if self.at < k {
            self.ran(here(), stand, k, None);
        }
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
            self.ran(here(), stand, k + 1, None);
            return Err("something stands before it on its line".into());
        }
        // (nobody notes that a program asked where a command begins that begins at byte 0: `slean_lean::env::raw_fields`)
        if was.bytes == 0 && from != 0 {
            self.ran(here(), stand, k + 1, None);
            return Err("it was the first thing in the file".into());
        }
        if said {
            self.ran(here(), stand, k + 1, None);
            return Err("the parser said something".into());
        }
        let mut why = self.why_not(k, state, stand, cells);
        let mut is_early = false;
        if why.is_none() {
            let stands = (self.changed.moved, self.changed.numbers);
            let is_known = self.catches_up(state, stand, stands);
            (self.changed.moved, self.changed.numbers) = stands;
            match is_known {
                Err(why) => return Err(self.lose(&why)),
                Ok(true) => why = self.why_not(k, state, stand, cells),
                Ok(false) => {
                    is_early = true;
                    why = Some("nobody knows yet what those above it left".into());
                }
            }
        }
        // (from here on something of the old ones is done again, and may be refused: the run has to be one that may begin anew)
        if why.is_none() && !may_give() {
            return Err(self.lose("such a run couldn't begin anew"));
        }
        let done = match why {
            None => self.again(k, state, stand, by),
            Some(why) => Err(why),
        };
        match done {
            Ok(left) => Ok((k, by, left)),
            Err(why) => {
                // (what others left meanwhile is compared with what it leaves: [`Was::catches_up`])
                self.ran(here(), stand, k + 1, Some((number, by)));
                if let Some(ran) = self.ran.back_mut() {
                    ran.is_early = is_early;
                }
                Err(why)
            }
        }
    }

    /// The run has its linters in the commands' order from here on: a command that uses what one of them leaves may not find that, and has it begin anew ([`slean_record::cells::watch`]).
    fn is_watched(&self, cells: &Cells) {
        let at = |cell: &Fp| cells.object(*cell).map(|cell| cell.addr() as u64);
        let of_linters = self.used.iter().filter_map(at).collect();
        slean_record::cells::watch(of_linters, self.of.in_vain as u64, || {
            if told(|told| told.gives && !told.is_through) {
                ends_now("a command uses a reference that linters write");
            }
        });
    }

    fn lose(&mut self, why: &str) -> String {
        self.lost = Some(format!("no other is given back: {why}"));
        why.into()
    }

    /// The command that `letters` were, which the parser takes for `stx` now, and which begin at the byte `from` of a text of `len` bytes: one that stands as far from the
    /// beginning or from the end as it did, or the only one with that text.
    fn find(&self, letters: &str, stx: &Syntax, from: usize, len: usize) -> Option<usize> {
        let (text, syntax) = (digest(letters.as_bytes()), parsed_as(stx));
        let with_it = self.by_text.get(&text).map_or(&[][..], |all| all);
        let left = &with_it[with_it.partition_point(|k| *k < self.at)..];
        let is = |k: &usize| self.of.all[*k].syntax == syntax;
        let all: Vec<usize> = left.iter().copied().filter(is).collect();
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
        }
        self.at = to;
    }

    /// A command runs on `before`, in the place of all old ones up to `to`; or these are gone.
    fn ran(
        &mut self,
        before: Shared<CmdState>,
        stand: &Stand,
        to: usize,
        is: Option<(usize, i64)>,
    ) {
        self.ran.push_back(Ran {
            before,
            scopes: stand.scopes.are,
            from: self.at,
            to,
            is,
            stands: (self.changed.moved, self.changed.numbers),
            is_early: false,
            is_so_far: None,
        });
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

    /// Whether the old command `c` noted a change of a constant that the edits above have put elsewhere, in a file whose constants are in `env`. That spoils the type class answers which are younger than the
    /// constant, and which ones those were nobody can say by what's there now.
    fn spoils_others(&self, c: &Command, env: &LeanEnvironment) -> bool {
        let is_elsewhere = |name: &Name| {
            let first = self.changed.consts.get(&slean_record::keyed::name_fp(name));
            first == Some(&slean_record::ConstPart::Exists)
        };
        journal::note_a_change(c.steps.get(), env, &is_elsewhere) != Ok(false)
    }

    /// Whether the steps of the old command `c`, taken once more by one that runs, do what they did, in a file whose constants are in `env`. They don't where a table was otherwise before one that goes by all that's
    /// in it, or where one runs code of the file's own, and something that the command had asked for is otherwise: that code, maybe, or what it calls; or where they spoil other answers ([`Was::spoils_others`]).
    fn would_do_the_same(&self, c: &Command, env: &LeanEnvironment) -> bool {
        let asked_for_no_other =
            || fast::conflict_of_part(&c.read, &self.changed, |_| false).is_none();
        c.is_told
            && self.otherwise_for(c).is_empty()
            && !self.spoils_others(c, env)
            && (journal::run_own_code(c.steps.get(), env) == Ok(false) || asked_for_no_other())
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
        if c.cells.iter().any(|cell| cells.is_written(*cell)) {
            return Some("it read a reference that's written now".into());
        }
        fast::conflict_of_part(&c.read, &self.changed, |read| self.is_noted(read))
    }

    /// Whether `read` asks for a module's use that's no other now.
    fn is_noted(&self, read: &Read) -> bool {
        let uses = slean_record::keyed::ext_fp(&lean_types::names::of(MOD_USES));
        match *read {
            Read::ExtKey { ext, key } | Read::OwnExtKey { ext, key } if ext == uses => {
                let is_no_other = |changed: &Option<HashSet<Fp>>| {
                    changed.as_ref().is_some_and(|its| !its.contains(&key))
                };
                self.uses.iter().all(is_no_other)
            }
            _ => false,
        }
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

    /// Whether something that the linter saw may be otherwise now, but for what's in a cell.
    fn sees_something_else(&self, l: &Linter) -> bool {
        let Changed { moved, numbers, .. } = &self.changed;
        l.read.any
            || l.read.bytes && moved.bytes
            || l.read.lines && moved.lines
            || l.read.numbers && (numbers.fresh || numbers.aux)
            || self.sees_otherwise(&l.lint)
    }

    /// What has to run again of the command `k`, which does what it did, for what it says; and what's asked for its other linters in their turn. (The run hasn't passed it yet.)
    fn runs_again(
        &self,
        k: usize,
        cells: &Arc<Cells>,
        env: &LeanEnvironment,
        number: usize,
    ) -> (Again, Option<Asks>) {
        let c = &self.of.all[k];
        // (where it refers to another command's text, that has to be there)
        let is_there = |k: &usize| self.now[*k].is_some();
        let is_used = |cell: Fp| self.used.contains(&cell) || cells.is_written(cell);
        let uses = |name: &names::Name| cells_of(c, name).any(is_used);
        let whole = (self.all_of(k, cells), None);
        if c.says.is_some() || self.sees_otherwise(&c.lint) || !c.refs.others.iter().all(is_there) {
            return whole;
        }
        let run: Vec<&Linter> = (c.linters.iter())
            .filter(|l| self.sees_something_else(l))
            .collect();
        // (one that looks at what the command says of its terms needs the command, and one that uses a cell which others write has to wait for these)
        // (and the stateful ones never run alone: another command's are handed what they leave)
        let needs_it = |l: &Linter| l.read.trees || l.read.handed;
        if run.iter().any(|l| needs_it(l) || uses(&l.name)) {
            return whole;
        }
        let names: Vec<names::Name> = run.into_iter().map(|l| l.name.clone()).collect();
        let stays = |name: &&names::Name| !names.contains(name);
        // (a function can give several linters one name)
        let is_told = |l: &Linter| {
            l.cells.iter().all(|cell| {
                let has = |its: &&Linter| its.name == l.name && its.cells.contains(cell);
                let of = |its: &&Use| its.linter == l.name && its.cell == *cell;
                c.linters.iter().filter(has).count() <= c.uses.iter().filter(of).count()
            })
        };
        if !(c.linters.iter().filter(|l| stays(&&l.name))).all(is_told) {
            return whole;
        }
        // (what the first of them had found in a cell, and what the last one had left there; what one found that others of them had left is no question)
        let mut all: Vec<(Fp, Content, Option<Content>)> = Vec::new();
        for its in c.uses.iter().filter(|its| stays(&&its.linter)) {
            if matches!(its.found, Content::Untold) || matches!(its.left, Some(Content::Untold)) {
                return whole;
            }
            match all.iter_mut().find(|(cell, ..)| *cell == its.cell) {
                None => all.push((its.cell, its.found.clone(), its.left.clone())),
                Some((_, found, left)) => {
                    if !left.as_ref().unwrap_or(found).is(&its.found) {
                        return whole;
                    }
                    *left = its.left.clone().or(left.take());
                }
            }
        }
        let has_turn = !all.is_empty();
        let asks = has_turn.then(|| Asks {
            all,
            cells: cells.clone(),
            env: Shared::new(env.clone()),
            number,
        });
        (Again::Linters { names, has_turn }, asks)
    }

    /// All of the command `k`, for what it says.
    fn all_of(&self, k: usize, cells: &Cells) -> Again {
        let c = &self.of.all[k];
        let is_used = |cell: Fp| self.used.contains(&cell) || cells.is_written(cell);
        let uses = |name: &names::Name| cells_of(c, name).any(is_used);
        let in_order = c.linted().any(uses);
        Again::All { in_order }
    }

    /// The state that the command `k` leaves, with what its stateful linters hand on, where `again` is what runs again of it. (`state` has what those of the command above do.)
    ///
    /// They hand on what they did if they're handed what they were, and nothing else that they read is otherwise. They look at what the command and its other linters have said, too, which
    /// no recording tells: so none of these may say anything else, either.
    fn hands_on(&self, k: usize, state: CmdState, again: &Again) -> (CmdState, Hands) {
        use slean_lean::reuse::lints::{handed_later, to_be_handed};
        let c = &self.of.all[k];
        let (was, left) = (&c.found.states, &self.of.left(k).states);
        let now = state.prev_linter_states().get().cloned();
        if let (None, Content::First, Content::First) = (&now, was, left) {
            return (state, Hands::AsBefore);
        }
        let env = state.env().clone();
        let left = match left {
            Content::Is(its) => to_be_handed(&env, its.get()),
            _ => None,
        };
        let on =
            |state: CmdState, task| state.with_prev_linter_states(lean_types::Option::some(task));
        let is = match (&now, was) {
            (None, Content::First) => Some(true),
            (Some(now), Content::Is(was)) => {
                now.try_get().map(|now| is_handed(&env, now, was.get()))
            }
            _ => Some(false),
        };
        let (say_the_same, may_wait) = match again {
            Again::All { in_order } => {
                let none_sees = || !c.linters.iter().any(|l| self.sees_something_else(l));
                let is_so = !in_order && !self.sees_otherwise(&c.lint) && none_sees();
                (is_so, false)
            }
            Again::Linters { names, has_turn } => (names.is_empty() && !has_turn, true),
        };
        if let (Some(true), Some(left)) = (is, left.as_ref().filter(|_| say_the_same)) {
            return (on(state, Task::pure(left.clone())), Hands::AsBefore);
        }
        let (to, task) = handed_later();
        let (state, to) = (on(state, task), Shared::new(to));
        let hands = match left.filter(|_| may_wait && is != Some(false)) {
            Some(left) => Hands::Later(Handed {
                now: match (now, was) {
                    (Some(now), Content::Is(was)) => Some((Shared::new(now), was.clone())),
                    _ => None,
                },
                left: Shared::new(left),
                env: Shared::new(env),
                to,
            }),
            None => Hands::Otherwise(to),
        };
        (state, hands)
    }

    /// The lines on which the command `k` begins, which is `line`, and those in whose text it has references. (0 for one that isn't there: then it runs.)
    fn lines_of(&self, k: usize, line: usize, done: &[Done]) -> Vec<usize> {
        let there = |of: &usize| self.now[*of].map_or(0, |now| done[now].line);
        let others = self.of.all[k].refs.others.iter().map(there);
        std::iter::once(line).chain(others).collect()
    }

    /// Notes what's otherwise behind all that ran, the last of which has left `now`, for the next command, which stands there as `stand` and `stands` say. False where nobody knows it yet, since a proof still
    /// runs: the next one runs as well then, as it does in a run from nothing, where the proofs of a file run side by side. But if none below has anything to do as far as that's known, and nothing but
    /// proofs may be others in what ran, then those are waited for: this holds up nobody, and what needn't run doesn't.
    fn catches_up(
        &mut self,
        now: &CmdState,
        stand: &Stand,
        stands: (Moved, fast::Numbers),
    ) -> Result<bool, String> {
        while !self.is_known(now, stand)? {
            (self.changed.moved, self.changed.numbers) = stands;
            // (one of these proofs may wait for what a linter further down does: then nothing goes on, and nobody knows it yet)
            if !self.holds_up_nobody() || !self.is_so_far_as_it_was(now) || !may_give() {
                return Ok(false);
            }
            let mut all = self.ran.iter().skip(1).map(|next| next.before.get());
            if !all.all(waits_while_somebody_goes_on) || !waits_while_somebody_goes_on(now) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The same as far as nobody has to wait for it: whether that's all.
    ///
    /// They're gone through in their order, each asked behind itself: so the proofs of those that ran early hold up nothing once the edit's own are through. One that ran early and would be given back now has
    /// done what it had done. And one that made the calls that it had made has, too, for which nobody has to look at the tables.
    fn is_known(&mut self, now: &CmdState, stand: &Stand) -> Result<bool, String> {
        while let Some(first) = self.ran.front() {
            let behind = |n: usize| self.ran.get(n).map_or(now, |next| next.before.get());
            if let Some((number, _)) = first.is.filter(|_| first.is_early) {
                (self.changed.moved, self.changed.numbers) = first.stands;
                let k = first.from;
                if self.would_be_given(&self.of.all[k], behind(1).env()) {
                    self.now[k] = Some(number);
                    self.ran.pop_front();
                    continue;
                }
            }
            let mut n = self.edit(0);
            let to = self.ran[n - 1].to;
            (self.changed.moved, self.changed.numbers) = ANYWHERE;
            let mut did = self.did_the_same(first, to, behind(n), How::IfItsThrough);
            if did != Some(true) && !is_checked(behind(n)) {
                return Ok(false);
            }
            did = did.or_else(|| self.did_the_same(first, to, behind(n), How::Through));
            if did == Some(true) {
                let left = self.ran.get(n).map_or(stand.scopes.are, |next| next.scopes);
                let is_there = |k: usize| left == self.of.left(k).scopes.are;
                if let Some((number, _)) = first.is.filter(|_| is_there(first.from)) {
                    // (who refers to its text finds it there)
                    self.now[first.from] = Some(number);
                }
                self.ran.drain(..n);
                continue;
            }
            // (those behind it that have left something else, too, are compared with it: that's one look at all tables)
            while let Some(next) = self.ran.get(n)
                && !next.is_early
                && is_checked(behind(n + 1))
                && self.did_the_same(next, next.to, behind(n + 1), How::Through) != Some(true)
            {
                n += 1;
            }
            let began = std::time::Instant::now();
            let after = Shared::new(behind(n).clone());
            let block: Vec<Ran> = self.ran.drain(..n).collect();
            let (first, to) = (&block[0], block[n - 1].to);
            self.compare(first, to, after.get())?;
            self.last_to_run = None;
            log(&format!(
                "compared what the commands {}..{to} left, in {:.1} ms",
                first.from,
                began.elapsed().as_secs_f64() * 1000.0
            ));
        }
        Ok(true)
    }

    /// The one behind those that ran from `n` on as one edit: new ones, and the old ones that are gone then; or one that was there.
    fn edit(&self, n: usize) -> usize {
        let others = self.ran.iter().skip(n + 1).take_while(|r| r.is.is_none());
        n + 1 + self.ran[n].is.map_or_else(|| others.count(), |_| 0)
    }

    /// Whether all that ran, the last of which has left `now`, did what had been done in its place, as far as that's known while proofs still run.
    fn is_so_far_as_it_was(&mut self, now: &CmdState) -> bool {
        let stands = (self.changed.moved, self.changed.numbers);
        (self.changed.moved, self.changed.numbers) = ANYWHERE;
        let (mut at, mut is_so) = (0, true);
        while is_so && at < self.ran.len() {
            let (first, next) = (&self.ran[at], self.edit(at));
            is_so = first.is_so_far.unwrap_or_else(|| {
                let now = self.ran.get(next).map_or(now, |next| next.before.get());
                self.did_the_same(first, self.ran[next - 1].to, now, How::SoFar) == Some(true)
            });
            self.ran[at].is_so_far = Some(is_so);
            at = next;
        }
        (self.changed.moved, self.changed.numbers) = stands;
        is_so
    }

    /// The first of the old commands that stand in `text` as they did, each as far from its end, with all those behind it.
    fn stays_as_it_was(&self, text: &str) -> usize {
        let stays = |k: &usize| {
            let (c, was) = (&self.of.all[*k], self.places[*k]);
            let from = text.len().checked_sub(self.whole.bytes - was.bytes);
            let its = from.and_then(|from| text.get(from..from + c.extent.bytes));
            its.is_some_and(|its| digest(its.as_bytes()) == c.text)
        };
        let all = self.of.all.len();
        all - (0..all).rev().take_while(stays).count()
    }

    /// The old command behind the last one from here on that has something to do now, as far as that's known: it says something, or something that it asked for is otherwise; or it does each time what nobody
    /// can tell, for which others may wait (a proof can wait for a promise that a command below it keeps). One that only changes the scopes, as most of those do that run each time, doesn't.
    fn last_to_run(&mut self) -> usize {
        if let Some(known) = self.last_to_run {
            return known;
        }
        let has_to_do = |c: &Command| {
            let of_the_state =
                |why: &String| [CHANGES_SCOPES, NAMES_OTHERWISE].contains(&why.as_str());
            let runs = c.runs.as_ref().is_some_and(|why| !of_the_state(why));
            let is_noted = |read: &Read| self.is_noted(read);
            runs || c.says.is_some()
                || fast::conflict_of_part(&c.read, &self.changed, is_noted).is_some()
        };
        let mut all = self.of.all.iter().enumerate().skip(self.at).rev();
        let last = all.find(|(_, c)| has_to_do(c));
        let last = last.map_or(0, |(k, _)| k + 1);
        self.last_to_run = Some(last);
        last
    }

    /// Whether no command from here on has anything to do, as far as that's known: whoever waits now holds up nobody.
    fn holds_up_nobody(&mut self) -> bool {
        self.at >= self.stay_from && self.at >= self.last_to_run()
    }

    /// Whether the old command `c`, which ran before anybody knew what's otherwise above it, would be given back now that it's known: then it did what it had done, by all that lets one be given
    /// back. (One that read a reference may have found there what a command below had written; and where the kernel had to say what comes of a declaration, or a program was the first to work
    /// something out, what it left is compared.) `env` has the constants of the file.
    fn would_be_given(&self, c: &Command, env: &LeanEnvironment) -> bool {
        c.cells.is_empty()
            && fast::conflict_of_part(&c.read, &self.changed, |read| self.is_noted(read)).is_none()
            && journal::goes_by_the_kernel(c.steps.get()) == Ok(false)
            && journal::a_program_was_first(c.steps.get(), env) == Ok(false)
    }

    /// Notes what's otherwise in the environment: `now` is what ran from `first` on has left, and the commands up to `to` had been done in its place.
    fn compare(&mut self, first: &Ran, to: usize, now: &CmdState) -> Result<(), String> {
        let before = first.before.get();
        waits_for(now);
        // (something is worked out of a constant once, by whoever asks first: here the old ones ask, and what the run has got meanwhile is nothing to them)
        let mut env = slean_lean::env::environment::own_realizations(without(before.env().clone()));
        let (mut others, mut whole) = (Vec::new(), Vec::new());
        let mut spoils_others = false;
        for c in &self.of.all[first.from..to] {
            if !c.is_told {
                return Err("nobody can say what a command did".into());
            }
            let (now, its) = journal::replay_and_tell(env, c.steps.get())?;
            env = now;
            others.extend(its.constants);
            whole.extend(its.tables);
            whole.extend(self.otherwise_for(c));
            spoils_others |= self.spoils_others(c, &env);
        }
        // (all else that they left is compared for each command that's to be given back)
        let env = slean_lean::env::environment::set_exporting(env, now.env().is_exporting());
        let table = now.env().import_realization_ctx_q().clone();
        let was = now
            .clone()
            .with_env(env.with_import_realization_ctx_q(table));
        let mut effects = rl::changes(before, &was, now, Moved::default())?;
        // (who has to be the first to note a use, notes it)
        let uses = slean_record::keyed::ext_fp(&lean_types::names::of(MOD_USES));
        if let Some(keys) = effects.changed.own_exts.get_mut(&uses) {
            keys.clone_from(&effects.uses);
        }
        let of_uses = effects.changed.exts.contains_key(&uses);
        if of_uses || whole.contains(&uses) {
            let known = effects.uses.clone().filter(|_| !whole.contains(&uses));
            self.uses.push(known);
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
        if spoils_others {
            let all = crate::answers::kept_questions(now.env());
            self.changed.answers.extend(all);
        }
        Ok(())
    }

    /// Whether what ran from `first` on, and has left `now`, did just what the commands up to `to` did, asked in that way. None where nobody can say it so.
    fn did_the_same(&self, first: &Ran, to: usize, now: &CmdState, how: How) -> Option<bool> {
        let lists = [first.before.get().env(), now.env()].map(kept_list);
        let [before, Some(now_list)] = lists else {
            return Some(false);
        };
        let before = before.unwrap_or_else(nothing_yet);
        let steps = match how {
            How::SoFar => Plain::so_far().steps(&before, &now_list),
            How::IfItsThrough if journal::has_branches(&before, &now_list) => return None,
            How::Through | How::IfItsThrough => Plain::new().steps(&before, &now_list),
        };
        // (one that stands further down notes other lines, and whatever has lines is otherwise by that for all below)
        let was = &self.of.all[first.from..to];
        let theirs: Result<Vec<Obj>, String> = match first.is {
            Some((_, by)) => self.steps(first.from, by).map(|steps| vec![steps]),
            None => Ok(was.iter().map(|c| c.steps.get().clone()).collect()),
        };
        // not a Lean exception: why nobody can say what they did
        let (Ok(steps), Ok(theirs)) = (steps, theirs) else {
            return Some(false);
        };
        let theirs = theirs.iter().map(LArray::<Obj>::cast_ref);
        let theirs: Vec<&Obj> = theirs.flat_map(|steps| steps.iter()).collect();
        let steps = LArray::<Obj>::from_obj(steps);
        let is = |(a, b): (&Obj, &&Obj)| match how {
            How::SoFar => same(&journal::outlined(a), &journal::outlined(b)),
            How::Through | How::IfItsThrough => same(a, b),
        };
        let is_so = steps.len() == theirs.len()
            && steps.iter().zip(&theirs).all(is)
            && was.iter().all(|c| self.would_do_the_same(c, now.env()));
        Some(is_so)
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
        if journal::a_program_was_first(&steps, state.env())? {
            return Err("a program has worked out by now what it asked for".into());
        }
        let env = without(state.env().clone());
        let env = journal::replay(env, &steps, Kernel::ChecksBeside, Some(Noted::of(&c.read)))?;
        let env = slean_lean::env::environment::set_exporting(env, state.env().is_exporting());
        let left = stand.behind(&c.found, self.of.left(k));
        let left = left.ok_or("it has set a generator of names back")?;
        let contexts = c.contexts.get().iter();
        let contexts = contexts.fold(state.used_quot_ctxts().clone(), |all, name| {
            all.insert(quick_cmp, name.clone())
        });
        // (it says nothing: what's in `state` is what the command before it said, and its own linters would take that for this one's)
        Ok(state
            .clone()
            .with_env(env)
            .with_messages(slean_lean::lean_globals::lean::message::EMPTY.get().clone())
            .with_trace_state(slean_lean::elab::language::basic::trace_state_default())
            .with_snapshot_tasks(LArray::new())
            .with_code_quality_entry_tasks(LArray::new())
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

/// The state `left` of a command that's given back, as its linters get it. They take their fresh names from where they had taken them: each task of theirs had two, its own and that of the hole which
/// stands for what they say of terms, and one of the auxiliary declarations' numbers.
fn linted(left: &CmdState) -> GivenBack {
    use lean_types::lean::elab::info_tree::types::InfoState;
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    // (the stateful ones are a task of their own, which was there as well)
    let tasks = 1 + usize::from(slean_lean::reuse::lints::hand_something_on(left.env()));
    let (fresh, aux) = (left.ngen(), left.aux_decl_n_gen());
    let fresh = fresh
        .clone()
        .with_idx(fresh.idx().sub(&Nat::small(2 * tasks)));
    let aux = aux.clone().with_idx(aux.idx().sub(&Nat::small(tasks)));
    let trees = InfoState::mk(
        left.info_state().enabled(),
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
    );
    GivenBack {
        left: (left.clone().with_info_state(trees))
            .with_ngen(fresh)
            .with_aux_decl_n_gen(aux),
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
    let mut run = RUN.get().lock().unwrap_or_else(|e| e.into_inner()).take()?;
    IS_KEPT.with(|is| is.store(false, Relaxed));
    let all = rl::commands(snap)?;
    // (what the run may still end by stays)
    let told = told(|told| Told {
        uses: std::mem::take(&mut told.uses),
        speak: std::mem::take(&mut told.speak),
        acts: told.acts,
        gives: told.gives,
        looks: told.looks,
        lets_go: told.lets_go,
        ..Told::default()
    });
    if all.cmds.len() != run.done.len() {
        log("not kept: the run has commands that nobody noted");
        return None;
    }
    if slean_base::natives::foreign_code() {
        log("not kept: a library's native code ran");
        return None;
    }
    if let Err(why) = outside() {
        log(&format!("not kept: {why}"));
        return None;
    }
    if told.looks {
        log("not kept: something of it takes its time, and may go by what others do meanwhile");
        return None;
    }
    if told.acts {
        // (a run that gave any of these back would end before it, and begin anew)
        log("not kept: something outside Lean was changed");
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
    let recorded = batch::with_stash(|stash| Stash::of(stash, &run.cells));
    if recorded.registers() {
        log("not kept: a command has written one of Lean's registries");
        return None;
    }
    if recorded.shares_with_linters(&run, |cell| run.cells.is_written(cell)) {
        log("not kept: a command uses a reference that linters use, and somebody writes it");
        return None;
    }
    let mut used_there: HashMap<usize, Vec<(u64, Vec<Use>)>> = HashMap::new();
    for (stx, frame, mut its) in told.uses {
        if slean_record::cells::has_gone_on(frame) {
            // (a task of its own did something later)
            let untold = |its: &mut Use| {
                its.found = Content::Untold;
                its.left.iter_mut().for_each(|left| *left = Content::Untold);
            };
            its.iter_mut().for_each(untold);
        }
        used_there.entry(stx).or_default().push((frame, its));
    }
    let mut plain = Plain::new();
    let mut before = Content::First;
    for done in &mut run.done {
        let its = handed_to(done.handed.get(), last.env(), &mut plain);
        if matches!(its, Content::Untold) {
            log("not kept: its linters hand on what no file can have");
            return None;
        }
        // (most leave what they were handed, and a file has that once)
        if !its.is(&before) {
            before = its;
        }
        done.stand.states = before.clone();
    }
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
                true => &Again::All { in_order: false },
                false => again,
            };
            // not a Lean exception: why nobody can say what it did
            let steps = was.steps(*k, *by).ok()?;
            Some((&was.of.all[*k], steps, again))
        });
        let uses = |plain: &mut Plain| {
            // (what each did the last time that it ran: two linters can have one name, so that's told by their frames)
            let last = recorded.ran_last(stx);
            let is_last = |(frame, _): &&(u64, Vec<Use>)| {
                last.as_ref().is_none_or(|last| last.contains(frame))
            };
            let all = used_there.get(&stx.addr()).into_iter().flatten();
            let all = all.filter(is_last).flat_map(|(_, its)| its.iter().cloned());
            let mut all: Vec<Use> = all.collect();
            let mut in_plain = |its: &mut Content| {
                if let Content::Is(content) = its {
                    let data = plain.data(content.get());
                    *its = data.map_or(Content::Untold, |data| Content::Is(Shared::new(data)));
                }
            };
            for its in &mut all {
                in_plain(&mut its.found);
                its.left.iter_mut().for_each(&mut in_plain);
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
                    Again::Linters { names, .. } if names.is_empty() => {}
                    Again::Linters { names, .. } => {
                        kept.linted_again(names, now(), uses(&mut plain))
                    }
                    Again::All { .. } => {
                        let now = now();
                        (kept.lint, kept.linters, kept.uses) =
                            (now.lint, now.linters, uses(&mut plain));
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
                let changes = match changes {
                    true => Some(CHANGES_SCOPES.to_string()),
                    false => {
                        (!next.stand.goes_on_as(&done.stand)).then(|| NAMES_OTHERWISE.to_string())
                    }
                };
                let believed = plain.believed.take().map(str::to_string);
                let (steps, untold) = match steps {
                    Ok(steps) => (Some(steps), None),
                    Err(why) => (None, Some(why)), // not a Lean exception: why nobody can say what it did
                };
                let runs = runs.or(changes).or(believed).or(untold);
                let nothing = || LArray::<Obj>::new().into_obj();
                let mut contexts = Vec::new();
                (next.contexts.get()).added_since(quick_cmp, done.contexts.get(), |name| {
                    contexts.push(name.clone());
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
                    uses: uses(&mut plain),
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
        // (given back, it would run again beside those below it, one of which writes what it reads)
        let its = kept.linters.iter().flat_map(|l| &l.cells);
        let mut its = its.chain(&kept.cells);
        let reads_what_is_written = its.any(|cell| recorded.in_no_order.contains(cell));
        if kept.says.is_some() && reads_what_is_written {
            let why = "it says something, and reads a reference that a command writes";
            kept.runs.get_or_insert_with(|| why.to_string());
        }
        out.push(kept);
    }
    let header = text.get(..run.done.first()?.place[0])?;
    Some(Commands {
        over: over(last.env(), file),
        header: Extent::of(header),
        all: out,
        last: run.done.last()?.stand.clone(),
        in_vain: {
            let had = run.was.as_ref().map_or(0, |was| was.of.in_vain);
            match told.lets_go {
                // (somebody has asked until it was enough: that would be more from build to build)
                true => had,
                false => had.max(slean_record::cells::asked_in_vain() as usize),
            }
        },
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
    /// The linters `names` ran again, of which `now` is known, and what they did with cells.
    fn linted_again(&mut self, names: &[names::Name], now: Linted, uses: Vec<Use>) {
        self.linters.retain(|l| !names.contains(&l.name));
        self.linters.extend(now.linters);
        self.uses.retain(|its| !names.contains(&its.linter));
        self.uses.extend(uses);
        let reads = self.lint.reads.iter().chain(&now.lint.reads);
        self.lint = Arc::new(asked(reads.map(|(read, _)| *read), false));
        self.says = now.says;
    }
}

impl Command {
    /// The names of its linters that had read or written anything.
    fn linted(&self) -> impl Iterator<Item = &names::Name> {
        let read = self.linters.iter().map(|l| &l.name);
        read.chain(self.uses.iter().map(|its| &its.linter))
    }
}

/// The cells that the linter `name` of the command `c` had read or written.
fn cells_of<'a>(c: &'a Command, name: &'a names::Name) -> impl Iterator<Item = Fp> + 'a {
    let its = c.linters.iter().filter(move |l| l.name == *name);
    let read = its.flat_map(|l| l.cells.iter().copied());
    let uses = c.uses.iter().filter(move |its| its.linter == *name);
    read.chain(uses.map(|its| its.cell))
}

/// Why the run can't go by what it was given, asked once all linters have ended: a command that ran again for what it says read a cell that one below it had written by then; or a linter that ran out of
/// the commands' order has used a cell that a linter writes.
fn begins_anew() -> Option<&'static str> {
    let run = RUN.get();
    let run = run.lock().unwrap_or_else(|e| e.into_inner());
    let (run, was) = run
        .as_ref()
        .and_then(|run| Some((run, run.was.as_ref()?)))?;
    let speak = told(|told| told.speak.clone());
    let recorded = batch::with_stash(|stash| Stash::of(stash, &run.cells));
    if recorded.registers() {
        return Some("a command has written one of Lean's registries");
    }
    let its = |done: &Done| recorded.cells_of(done.stx.get().as_obj());
    // (a command that ran may have found there what a linter further down would have left by then, had it not waited for those above it)
    let is_written = |cell| was.used.contains(&cell) || run.cells.is_written(cell);
    if recorded.shares_with_linters(run, is_written) {
        return Some(
            "a command that ran uses a reference that linters use, and somebody writes it",
        );
    }
    // (none had when it was given back)
    let given = run.done.iter().filter_map(|done| done.is.as_ref());
    let mut read = given.flat_map(|(k, ..)| &was.of.all[*k].cells);
    if read.any(|cell| run.cells.is_written(*cell)) {
        return Some("a command that was given back had read a reference that's written now");
    }
    if !is_in_order(run) {
        return Some("linters have used a reference in another order than that of their commands");
    }
    let written = run.done.iter().flat_map(its).flat_map(|[_, wrote]| wrote);
    let written: HashSet<Fp> = written.collect();
    for done in &run.done {
        let Some((_, _, again)) = &done.is else {
            continue;
        };
        let stx = done.stx.get().as_obj();
        let speaks = speak.contains(&stx.addr());
        // (whether all of it ran, and whether that was in its turn)
        let (is_whole, had_its_turn) = match again {
            Again::Linters { has_turn, .. } => (speaks, speaks && *has_turn),
            Again::All { in_order } => (true, *in_order),
        };
        if is_whole && recorded.reads_late(stx) {
            return Some("a command that ran again read what one below it has written");
        }
        let mut runs = its(done);
        if had_its_turn {
            runs.pop();
        }
        let is_used = |cell: &Fp| was.used.contains(cell) || written.contains(cell);
        if runs.iter().flatten().flatten().any(is_used) {
            return Some("a linter uses a reference cell that it hadn't used");
        }
    }
    None
}

/// Whether the linters of the run that used one cell did so in the order of their commands, as far as any of them wrote it: one comes before its turn where nobody else goes on ([`nobody_goes_on`]), and another one above it may
/// still have been at work, for which it waits in no build, but behind which it comes in nearly any.
fn is_in_order(run: &Run) -> bool {
    let places = run.done.iter().enumerate();
    let places: HashMap<usize, usize> = places
        .map(|(i, done)| (done.stx.get().as_obj().addr(), i))
        .collect();
    let (mut all, ran) = told(|told| {
        let ran = told.uses.iter().map(|(stx, frame, _)| (*stx, *frame));
        (told.turns.clone(), ran.collect::<Vec<_>>())
    });
    for (stx, frame) in ran {
        let Some(place) = places.get(&stx) else {
            continue;
        };
        let its = slean_record::cells::times_of(frame);
        all.extend(
            its.into_iter()
                .map(|(cell, times)| (*place, run.cells.name(cell), times)),
        );
    }
    are_in_order(all)
}

/// The same of `all`: each time the place of somebody's command, a cell, and when he used it.
fn are_in_order(mut all: Vec<(usize, Fp, Times)>) -> bool {
    // order: two of one command and one cell are asked together
    all.sort_unstable_by_key(|(place, cell, _)| (*cell, *place));
    all.chunk_by(|a, b| a.1 == b.1).all(|of_one| {
        // (the last use and the last write of those above)
        let mut above = [0; 2];
        of_one.chunk_by(|a, b| a.0 == b.0).all(|here| {
            let times = || here.iter().map(|(.., times)| times);
            let is_behind = times().all(|its| {
                above[1] < its.uses[0] && its.writes.is_none_or(|writes| above[0] < writes[0])
            });
            let used = times().map(|its| its.uses[1]).max();
            let wrote = times().filter_map(|its| Some(its.writes?[1])).max();
            above = [
                above[0].max(used.unwrap_or(0)),
                above[1].max(wrote.unwrap_or(0)),
            ];
            is_behind
        })
    })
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
    /// Whether one has written a registry of Lean's own, in which slean's code looks and tells nobody.
    registers: bool,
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
            registers: false,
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
            let writes = rec.parts().flat_map(Recording::global_writes);
            its.registers |= writes.into_iter().any(
                |w| matches!(w, Read::Global { ref_id } if slean_record::cells::is_builtin(ref_id)),
            );
            its.all.entry(stx).or_default().push(rec);
        }
        its
    }

    /// Whether a command has written one of Lean's registries.
    fn registers(&self) -> bool {
        self.registers
    }

    /// Whether the command `stx`, which ran again beside those below it, read a cell that a command had written by then. (None had when it was given back: [`Was::why_not`].)
    fn reads_late(&self, stx: &Obj) -> bool {
        let rec = self.all.get(&stx.addr()).and_then(|all| all.last());
        rec.is_some_and(|rec| self.beyond(rec).cells.iter().any(|(_, times)| *times != 0))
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
            cells.push(cell);
            its.read.any |= times != 0;
        }
        its.read.any |= rec.wrote_a_cell() || its.read.handed;
        let runs = its.read.any.then(|| "it reads what can't be told".into());
        // (at which bytes and lines it stands, and its names' numbers, are asked with the rest)
        let read = asked(rec.reads.iter().map(|(read, _)| *read), true);
        (Arc::new(read), cells, runs)
    }

    /// The numbers of the frames that the linters of the command `stx` had the last time that they ran. None where nobody knows it.
    fn ran_last(&self, stx: &Obj) -> Option<Vec<u64>> {
        let rec = self.all.get(&stx.addr())?.last()?;
        let each = rec.linters.as_ref()?.each.iter();
        Some(each.map(|(_, rec)| rec.frame).collect())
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
            let mut cells: Vec<Fp> = its.cells.into_iter().map(|(cell, _)| cell).collect();
            cells.dedup();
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
        let says: Option<String> =
            (linted.in_its_cells || !is_told).then(|| "its linters read what can't be told".into());
        linters
            .iter_mut()
            .for_each(|l| l.read.any |= says.is_some());
        Linted {
            says,
            lint,
            linters,
        }
    }

    /// Whether one of the commands that ran itself used a cell that a linter of any used, too, be it in the last build alone, and that `is_written`. (Lean's registries are used by all: [`Stash::registers`].)
    fn shares_with_linters(&self, run: &Run, is_written: impl Fn(Fp) -> bool) -> bool {
        let at = |done: &Done| done.stx.get().as_obj().clone();
        let of_linters = run.done.iter().flat_map(|done| self.cells_of(&at(done)));
        let mut of_linters: HashSet<Fp> = of_linters.flatten().flatten().collect();
        if let Some(was) = &run.was {
            let given = run.done.iter().filter_map(|done| done.is.as_ref());
            let uses = given.flat_map(|(k, ..)| &was.of.all[*k].uses);
            of_linters.extend(uses.map(|its| its.cell));
        }
        let its_own = |done: &Done| {
            let all = self.all.get(&at(done).addr()).into_iter().flatten();
            all.flat_map(|rec| self.beyond(rec).cells)
        };
        let shares = |(cell, _): (Fp, u64)| of_linters.contains(&cell) && is_written(cell);
        run.done.iter().flat_map(its_own).any(shares)
    }

    /// The cells that the linters of the command `stx` read, and those that they wrote, of each time that they ran.
    fn cells_of(&self, stx: &Obj) -> Vec<[Vec<Fp>; 2]> {
        let cell = |r: &Read| match *r {
            Read::Global { ref_id } => Some(self.cells.name(ref_id)),
            _ => None,
        };
        let all = self.all.get(&stx.addr()).into_iter().flatten();
        let linted = all.filter_map(|rec| rec.linters.as_ref());
        linted
            .map(|linted| {
                let read = linted.rec.reads.iter().filter_map(|(r, _)| cell(r));
                let wrote = linted.rec.writes.iter().filter_map(cell);
                [read.collect(), wrote.collect()]
            })
            .collect()
    }

    /// What the recording says of what's read beside the environment.
    fn beyond(&self, rec: &Recording) -> Its {
        let mut its = Its::default();
        for w in rec.global_writes() {
            if let Read::Global { ref_id } = w {
                let cell = self.cells.name(ref_id);
                its.read.any |= has_no_name(cell);
                // (`modifyGet` and `swap` give what was in it, too, and tell nobody that they read it)
                its.cells.push((cell, 0));
            }
        }
        for (what, fp) in &rec.reads {
            match *what {
                Read::Volatile => its.read.any = true,
                Read::Source | Read::IoFile { .. } | Read::IoEnv { .. } => its.read.any = true,
                Read::Byte => its.read.bytes = true,
                Read::Position | Read::Label => its.read.lines = true,
                Read::FreshIdBase | Read::AuxNames => its.read.numbers = true,
                Read::InfoTrees => its.read.trees = true,
                Read::LinterStates => its.read.handed = true,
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
        Read::Global { .. } | Read::InfoTrees | Read::LinterStates => false,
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

#[cfg(test)]
mod tests {
    use super::{Fp, Times, are_in_order};

    /// spec 043 FR39: the linters of two commands that used one cell did so in the order of their commands if the one above was through with it before the one below began, as far as either wrote it.
    #[test]
    fn linters_come_in_the_order_of_their_commands() {
        let reads = |place: usize, cell: Fp, uses| (place, cell, Times { uses, writes: None });
        let writes = |place: usize, cell: Fp, uses, writes| {
            let writes = Some(writes);
            (place, cell, Times { uses, writes })
        };
        let is_so = |all: &[(usize, Fp, Times)]| {
            let mut other = all.to_vec();
            other.reverse();
            assert_eq!(are_in_order(all.to_vec()), are_in_order(other));
            are_in_order(all.to_vec())
        };
        assert!(is_so(&[]));
        // who only reads does so whenever
        assert!(is_so(&[
            reads(1, 7, [5, 6]),
            reads(2, 7, [1, 9]),
            reads(3, 7, [2, 2])
        ]));
        // one above writes, and those below come behind it, or don't
        assert!(is_so(&[writes(1, 7, [1, 4], [2, 3]), reads(2, 7, [5, 6])]));
        assert!(!is_so(&[writes(1, 7, [1, 4], [2, 3]), reads(2, 7, [1, 6])]));
        assert!(!is_so(&[
            writes(3, 7, [10, 11], [10, 11]),
            reads(4, 7, [2, 2])
        ]));
        // one below writes: those above have read before that
        assert!(is_so(&[reads(1, 7, [1, 5]), writes(2, 7, [2, 9], [6, 7])]));
        assert!(!is_so(&[reads(1, 7, [1, 8]), writes(2, 7, [2, 9], [6, 7])]));
        // not only the next one counts
        assert!(!is_so(&[
            writes(1, 7, [8, 9], [8, 9]),
            reads(2, 8, [1, 1]),
            reads(5, 7, [3, 3]),
            reads(6, 7, [10, 10]),
        ]));
        // another cell is no matter, and nor is another linter of the same command
        assert!(is_so(&[
            writes(3, 7, [10, 11], [10, 11]),
            reads(4, 8, [2, 2])
        ]));
        assert!(is_so(&[
            writes(3, 7, [10, 11], [10, 11]),
            reads(3, 7, [2, 2])
        ]));
    }
}
