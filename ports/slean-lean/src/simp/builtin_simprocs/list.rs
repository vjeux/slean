//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/List.lean` (Copyright Lean FRO,
//! Apache 2.0): `List.reduceReplicate`.

use super::*;

crate::static_name! {
    N_REPLICATE = "List.replicate";
}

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
        let Some(args) = let_expr_m(m, &e, N_REPLICATE.get(), 3) else {
            return Ok(dcontinue());
        };
        let Some(n) = super::super::nat::from_expr(m, &args[1])? else {
            return Ok(dcontinue());
        };
        let n = n.to_u64().unwrap_or(u64::MAX) as usize;
        let xs = vec![args[2].clone(); n];
        let l = crate::meta::app_builder::mk_list_lit(m.meta_m(), args[0].clone(), &xs)?;
        Ok(TransformStep::done(l))
    }
}
