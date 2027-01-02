//! spec 043 FR39: what slean's elaborator asks of who keeps a module's commands from one build to the next (`slean-reuse`), which is named once a process ([`is_done_by`]). Where there's none,
//! or a run keeps none, each command runs, and nothing is written down.

use super::beside::{GivenBack, Turn};
use super::lints::Lints;
use crate::server::server::references::found::Found;
use lean_obj::{LArray, Obj, Shared};
use lean_types::Task;
use lean_types::init::prelude::{Name, PosRaw, Syntax};
use lean_types::init::system::promise::Promise;
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::lean::types::HeaderParsedSnapshot;
use lean_types::lean::linter::persistent_lint_log::CodeQualityLogEntry;
use slean_base::names;
use slean_base::record::Record;
use slean_base::sync::OnceLock;
use slean_rt::containers::asked;

/// What a command's linters note of code quality.
pub type Entries = LArray<CodeQualityLogEntry>;

/// A command that's given back.
pub struct Given {
    /// What it leaves.
    pub state: CmdState,
    pub beside: Beside,
    /// What it refers to, where it doesn't run.
    pub refs: InfoTree,
    /// How many tasks of code quality entries it adds to those of the commands above, which go from state to state here (from Lean 4.36 on each command has its own).
    pub adds: usize,
    /// What its stateful linters hand on, which `state` has: resolved with that of the command where this one runs after all.
    pub hands_on: Option<Shared<Promise<LArray<Obj>>>>,
}

/// What runs beside the commands below one that's given back, for what it says.
pub enum Beside {
    Nothing,
    /// Some of its linters, on what it left; and what others had found in a reference cell is asked in the commands' order.
    Linters(GivenBack, Lints, Option<Turn>),
    /// The command, and these of its linters.
    All(Lints),
}

/// A run's commands, for the module's file.
pub trait Keeps {
    /// All of them, once the run is over: `snap` is what they left, `last` the state in the end; `found`: what they refer to. An error where the run can't go by what it was given.
    fn commands(
        &self,
        module: &Name,
        ends: (&HeaderParsedSnapshot, &CmdState),
        text: (&str, &FileMap),
        found: &Found,
    ) -> Result<Option<Vec<u8>>, String>;
    /// `run` asks no more: all that it asked its imports, and what was asked for the commands that it was given.
    fn asked(&self, run: asked::Run) -> Record;
    /// The run has written its module, and `asked` this: what the module's file gets of `all` ([`Keeps::commands`]).
    fn of_the_module(&self, all: Vec<u8>, asked: &Record) -> Option<slean_pack::made_of::Commands>;
    /// The run writes no module, since it said an error: whoever corrects that finds what the others left.
    fn of_a_failure(&self, all: Vec<u8>, run: asked::Run);
}

/// Declares [`Keeper`], and for each of its functions the one here that slean's elaborator calls, which has what's behind the `=` where there's no keeper.
macro_rules! asks {
    ($($(#[$doc:meta])* fn $name:ident($($x:ident: $t:ty),*) $(-> $r:ty)? = $else:expr;)*) => {
        /// Who keeps a module's commands: its functions, each for the one here of that name.
        pub struct Keeper {
            $($(#[$doc])* pub $name: fn($($t),*) $(-> $r)?,)*
        }
        $($(#[$doc])* pub(crate) fn $name($($x: $t),*) $(-> $r)? {
            match KEEPER.get() {
                Some(it) => (it.$name)($($x),*),
                None => $else,
            }
        })*
    };
}

asks! {
    /// A run begins, and an earlier one in this process is forgotten: who keeps its commands, if it's told to.
    fn begins() -> Option<Box<dyn Keeps>> = None;
    /// The commands have left `env`, and began with `start`: that, once all that was done again beside them is through. An error where something of it was refused.
    fn ends(start: Option<LeanEnvironment>, env: LeanEnvironment) -> Result<LeanEnvironment, String> = Ok(env);
    /// Whether the run keeps its commands.
    fn is_kept() -> bool = false;
    /// The run has done all that it had to do, and ends well, or with the errors that it has said.
    fn is_through() = ();
    /// The next that a command has to say isn't there, and nothing goes on by itself that may bring it: whether somebody was let go who waited.
    fn nobody_goes_on() -> bool = false;
    /// Whether an environment writes down what's done to it ([`crate::env::journal`]).
    fn writes_down() -> bool = false;
    /// Whether what each command does is done again and compared (`SLEAN_DEBUG=journal`).
    fn is_compared() -> bool = false;
    /// The command that begins at `at` found the state `before` and left `left`: compares.
    fn compares(before: &CmdState, left: &CmdState, at: &PosRaw) = ();
    /// The command `stx`, which stands in the text from the byte `place[0]` to `place[1]`, is to be elaborated on `state`: what it leaves, if it's given back. (`said`: what the parser said of it;
    /// `text`: the file's name and all of it.)
    fn given(stx: &Syntax, place: [usize; 2], said: bool, state: &CmdState, text: (&str, &str)) -> Option<Given> = None;
    /// This thread goes through the file from the command `stx` on, which another one has asked for ([`given`]).
    fn goes_on_here(stx: &Syntax) = ();
    /// The command `stx` runs, and has left all but what its linters do: which of them run.
    fn lints(stx: &Syntax) -> Lints = Lints::default();
    /// The linters of the command `stx`, which run in the commands' order ([`Lints::in_order`]), are the task `its`.
    fn runs_behind(stx: &Syntax, its: Task<Obj>) = ();
    /// The linter `linter` of the command `stx` has ended, whose frame had the number `frame`: what it did with reference cells is known by that.
    fn used_cells(stx: &Syntax, linter: &names::Name, frame: u64) = ();
    /// A linter of the command `stx` has looked at its info trees.
    fn looks_at_trees(stx: &Syntax) = ();
    /// Whether any has.
    fn has_looked_at_trees(stx: &Syntax) -> bool = false;
    /// The command `stx` was given back, and runs after all: some of its linters, which ran again alone, have said something, or a cell that one uses holds something else.
    fn speaks(stx: &Syntax) = ();
}

static KEEPER: OnceLock<Keeper> = OnceLock::new();

/// `it` keeps them from here on, once a process.
pub fn is_done_by(it: Keeper) {
    let _ = KEEPER.set(it);
}
