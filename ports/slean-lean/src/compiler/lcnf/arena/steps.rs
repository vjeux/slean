//! Where the passes on pure code say what they do, to whoever wants to write it down (`SLEAN_LOG=lcnf-dump`: slean-frontend's `lcnf_dump`).

use super::{Arena, C, Span, V};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::Decl;
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::monad::CompilerM;

/// A step of the simplifier's that's being written down.
pub trait Step {
    /// The body of the function `name` was put in: a template, `fun params => c`.
    fn put_in(&mut self, name: &Name, params: Span, c: C);
    /// `x` is a copy of the variable `of`.
    fn copied(&mut self, x: V, of: V);
    fn did(&mut self, what: &'static str);
    fn implemented_by(&mut self, f: &Name, by: &Name);
    /// It's through, and the code is `fun params => c`.
    fn end(self: Box<Self>, m: &mut CompilerM<'_>, a: &Arena, params: Span, c: C);
}

/// Who writes them down.
pub trait Writer: Sync {
    /// The simplifier is about to change the code `fun params => c` of the function `name`; `None` where nobody asks for it.
    fn step(
        &self,
        m: &CompilerM<'_>,
        pass: &str,
        a: &Arena,
        name: &Name,
        phase: Phase,
        code: (Span, C),
    ) -> Option<Box<dyn Step>>;
    /// A pass begins with these functions. Whether its steps are written down.
    fn begin(&self, decls: &LArray<Decl>) -> bool;
    /// It's through: they were `before`, and are `after`.
    fn end(
        &self,
        m: &mut CompilerM<'_>,
        pass: &str,
        phase: Phase,
        before: &LArray<Decl>,
        after: &LArray<Decl>,
    );
    /// The pass has made the function `copy` of `of`.
    fn copy_of(&self, copy: &Name, of: &Decl);
}

/// The process's, which slean's programs set as they start.
pub static WRITER: crate::sync::OnceLock<&'static dyn Writer> = crate::sync::OnceLock::new();

thread_local! {
    /// Whether this thread is at work beside Lean's.
    static ASIDE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { aside: cell(ASIDE) }
}

/// Who writes down what's done now. None for work beside Lean's ([`super::super::compiler_m::beside_leans`]): that isn't the pass's.
pub fn writer() -> Option<&'static dyn Writer> {
    match ASIDE.get() {
        true => None,
        false => WRITER.get().copied(),
    }
}

/// Whether this thread is at work beside Lean's.
pub(crate) fn is_aside() -> bool {
    ASIDE.get()
}

/// Does `f` beside Lean's work: nothing of it is written down.
pub(crate) fn aside<T>(f: impl FnOnce() -> T) -> T {
    let _aside = slean_base::scoped::set(&ASIDE, true);
    f()
}
