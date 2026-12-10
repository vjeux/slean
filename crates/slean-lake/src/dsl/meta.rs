//! Port of Lake's `Lake.DSL.Meta` (`src/lake/Lake/DSL/Meta.lean`): elaboration-time control flow
//! in a Lakefile. `meta if` and `run_io`, which evaluate terms, stay the original's. Lake code is
//! not under a heartbeat budget.

#![forbid(unsafe_code)]

use super::quote::{self, name};
use lean_obj::LArray;
use lean_types::init::prelude::{Syntax, TSyntax};

/// `_private.Lake.DSL.Meta.0.Lake.DSL.expandCmdDo`: the commands of `do $cmds*` (a `group`
/// child), or the one command.
pub fn expand_cmd_do(stx: TSyntax) -> LArray<TSyntax> {
    let stx = Syntax::from_obj(stx.into_obj());
    if !quote::is_of_kind(&stx, &name("Lake.DSL.cmdDo")) {
        return LArray::new();
    }
    let c = quote::arg(&stx, 0);
    let cmds = if quote::is_of_kind(&c, &name("group")) {
        quote::args(&quote::arg(&c, 1))
    } else {
        vec![c]
    };
    LArray::from_vec(
        cmds.into_iter()
            .map(|s| TSyntax::from_obj(s.into_obj()))
            .collect(),
    )
}
