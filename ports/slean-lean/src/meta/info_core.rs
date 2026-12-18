//! `pushInfoLeaf` and `addConstInfo` at `CoreM` (Lean v4.37.0's
//! `src/Lean/Elab/InfoTree/Main.lean`, Copyright Microsoft Corporation and Lean FRO, Apache 2.0),
//! with CoreM's `MonadInfoTree` instance (the `Core.State`'s info state), for the crates below
//! slean-elab: the hint suggestions here, slean-pp's attributes.

use crate::core::rt::core_m::CoreM;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::elab::info_tree::types::{
    ElabInfo, ElabInfoApi as _, Info, InfoApi as _, InfoState, InfoStateApi as _, InfoTree,
    InfoTreeApi as _, TermInfo, TermInfoApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;
use slean_rt::containers::persistent_array::PersistentArrayExt as _;

/// `pushInfoLeaf info` in `CoreM`: the leaf added to the info trees when they are enabled.
pub fn push_info_leaf_core(m: &mut CoreM<'_>, info: Info) {
    let enabled = m.with_state(|s| s.info_state().enabled());
    if !enabled {
        return;
    }
    let leaf = InfoTree::node(
        info,
        lean_types::lean::data::persistent_array::PersistentArray::empty(),
    );
    m.state().update(|s| {
        let is: InfoState = s.info_state().clone();
        let trees = is.trees().clone().push(leaf);
        s.with_info_state(is.with_trees(trees))
    });
}

/// `addConstInfo stx n expectedType?` in `CoreM`: a term info leaf for the constant at its own
/// universe parameters (`mkConstWithLevelParams`, whose `getConstVal` reports an unknown
/// constant), elaborator `.anonymous`, the empty local context.
pub fn add_const_info_core(
    m: &mut CoreM<'_>,
    stx: &Syntax,
    n: &Name,
    expected_type: Option<&Expr>,
) -> Result<(), Exception> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::level::{Level, LevelApi as _};
    let val = crate::core::rt::monad_env::get_const_val(m, n.clone())?;
    let us: Vec<Level> = val
        .level_params()
        .iter()
        .map(|p| Level::param(p.clone()))
        .collect();
    let expr = Expr::r#const(n.clone(), lean_types::List::from_vec(us));
    let info = TermInfo::mk(
        ElabInfo::mk(Name::anonymous(), stx.clone()),
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        lean_types::Option::from_option(expected_type.cloned()),
        expr,
        false,
        false,
    );
    push_info_leaf_core(m, Info::of_term_info(info));
    Ok(())
}
