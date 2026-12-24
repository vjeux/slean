//! The simproc of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/List.lean` (Copyright Lean FRO, Apache 2.0)
//! by its name, `List.reduceReplicate`, which the engine has ([`own`]).

use super::*;

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `List.reduceReplicate`.
    #[lean_obj::builtin_dsimproc(
        decl = "List.reduceReplicate",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/List.lean:20",
        keys = "c:List.replicate:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("List.reduceReplicate", monad = MetaSimpM, boxed, red_arg(x0, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn reduce_replicate(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::meta_dsimproc(m.meta_m(), "List.reduceReplicate", &e)
    }
}
