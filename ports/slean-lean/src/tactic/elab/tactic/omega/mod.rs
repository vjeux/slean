//! `Lean.Elab.Tactic.Omega.*`.

use lean_obj::{LeanLazy, LeanStatic};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::level::{Level, LevelView};
use lean_types::prelude::*;

/// A closed term: an expression without free parts, built once on first use and shared by every
/// use, as compiled Lean shares a module's closed terms. Proof terms built from fresh copies of
/// their constants are bigger graphs, which the kernel and `instantiateMVars` then walk without
/// their pointer-equality shortcuts.
macro_rules! closed {
    ($e:expr) => {{
        static C: lean_obj::LeanLazy<lean_types::lean::expr::Expr> = lean_obj::LeanLazy::new(|| $e);
        C.get().clone()
    }};
}

/// `[levelZero]`, shared.
static LEVEL_ZERO_LIST: LeanLazy<List<Level>> =
    LeanLazy::new(|| List::cons(Level::zero(), List::nil()));

/// A constant's name with its closed terms `.const n []` and `.const n [levelZero]`, set at the
/// module's initialization and shared by every use (see [`closed!`]).
pub struct ConstName {
    name: LeanStatic<Name>,
    c0: LeanStatic<Expr>,
    cz: LeanStatic<Expr>,
}

impl ConstName {
    pub const fn new() -> Self {
        ConstName {
            name: LeanStatic::new(),
            c0: LeanStatic::new(),
            cz: LeanStatic::new(),
        }
    }

    pub fn set(&self, n: Name) {
        self.c0.set(Expr::r#const(n.clone(), List::nil()));
        self.cz
            .set(Expr::r#const(n.clone(), LEVEL_ZERO_LIST.get().clone()));
        self.name.set(n);
    }

    /// The name.
    pub fn get(&self) -> &Name {
        self.name.get()
    }

    /// `.const n us`: the shared closed term when `us` is `[]` or `[levelZero]`.
    pub fn expr(&self, us: Vec<Level>) -> Expr {
        match us.as_slice() {
            [] => self.c0.get().clone(),
            [u] if matches!(u.view(), LevelView::Zero) => self.cz.get().clone(),
            _ => Expr::r#const(self.name.get().clone(), List::from_vec(us)),
        }
    }
}

impl Default for ConstName {
    fn default() -> Self {
        Self::new()
    }
}

pub mod core;
pub mod frontend;
pub mod min_nat_abs;
pub mod native;
pub mod omega_m;
pub mod proof_cache;
