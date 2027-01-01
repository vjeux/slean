//! spec 043 FR41: what slean's elaborator asks of who has what a module's commands did done again (`slean-reuse`), which is named once a process ([`is_done_by`]). Where there's none, nothing is written
//! down.

use lean_types::init::prelude::PosRaw;
use lean_types::lean::elab::command::State as CmdState;
use lean_types::lean::environment::LeanEnvironment;
use slean_base::sync::OnceLock;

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
    /// The commands have left `env`, and began with `start`: that, once all that was done again beside them is through. An error where something of it was refused.
    fn ends(start: Option<LeanEnvironment>, env: LeanEnvironment) -> Result<LeanEnvironment, String> = Ok(env);
    /// Whether an environment writes down what's done to it ([`crate::env::journal`]).
    fn writes_down() -> bool = false;
    /// Whether what each command does is done again and compared (`SLEAN_DEBUG=journal`).
    fn is_compared() -> bool = false;
    /// The command that begins at `at` found the state `before` and left `left`: compares.
    fn compares(before: &CmdState, left: &CmdState, at: &PosRaw) = ();
}

static KEEPER: OnceLock<Keeper> = OnceLock::new();

/// `it` keeps them from here on, once a process.
pub fn is_done_by(it: Keeper) {
    let _ = KEEPER.set(it);
}
