//! The differential test's entry points for this crate's monad-generic ports
//! (crates/slean-elab-decl/tests/lean/guess_lex_solve_generic.lean): each `@[extern
//! "l_SleanElabDecl_*"]` declaration there is a `native` `export!` entry here. The plain one runs
//! the generic port on the caller's dictionary; the `Orig` one calls the generic compiled symbol
//! through lean-calls (the compiled original under `SLEAN_RUST=none`, the generated entry
//! otherwise). The test compares the two. No `unsafe`: the entries are `export!`'s generated glue.
//! spec 022 FR10.

use lean_obj::{LArray, Obj};
use lean_types::init::prelude::Monad;

lean_obj::export! {
    native fn l_SleanElabDecl_solve(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, measures: lean_obj::LArray<lean_obj::Obj>, calls: lean_obj::LArray<lean_obj::Obj>) -> lean_obj::Obj = crate::elab::pre_definition::wf::guess_lex::entry_solve_generic;
    native fn l_SleanElabDecl_solveOrig(_m: _ O, _a: _ O, monad: lean_types::init::prelude::Monad<lean_obj::Obj>, measures: lean_obj::LArray<lean_obj::Obj>, calls: lean_obj::LArray<lean_obj::Obj>) -> lean_obj::Obj = crate::selftest::solve_orig;
}

/// `GuessLex.solve` through its generic symbol.
pub fn solve_orig(monad: Monad<Obj>, measures: LArray<Obj>, calls: LArray<Obj>) -> Obj {
    lean_calls::lean::elab::pre_definition::wf::guess_lex::solve::<Obj, Obj>(monad, measures, calls)
}

/// The entry points, referenced so that the linker keeps them.
pub fn probes() -> Vec<*const ()> {
    vec![
        l_SleanElabDecl_solve as *const (),
        l_SleanElabDecl_solveOrig as *const (),
    ]
}
