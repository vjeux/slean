//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/ByteArray.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): folding of `ByteArray` literals (`=`, `≠`, `.size`) and
//! `String.toByteArray` on string literals.

use super::util::{eval_eq_prop_step, eval_ne_prop_step};
use super::*;
use lean_obj::Nat;
use lean_types::ByteArray;

crate::static_name! {
    N_EQ = "Eq";
    N_NE = "Ne";
    N_BYTE_ARRAY_SIZE = "ByteArray.size";
    N_BYTE_ARRAY_EMPTY = "ByteArray.empty";
    N_STRING_TO_BYTE_ARRAY = "String.toByteArray";
}

fn from_expr(e: &Expr) -> Option<ByteArray> {
    crate::meta::lit_values::get_byte_array_value_q(e)
}

pub mod exports {
    use super::*;

    #[lean_obj::builtin_simproc(
        decl = "ByteArray.reduceEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/ByteArray.lean:19",
        keys = "c:Eq:3 c:ByteArray:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("ByteArray.reduceEq", monad = MetaSimpM, boxed)]
    pub fn reduce_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        if !is_app_of_arity(&e, N_EQ.get(), 3) {
            return Ok(scontinue());
        }
        let Some(n) = from_expr(&app_fn_arg(&e)) else {
            return Ok(scontinue());
        };
        let Some(rhs) = from_expr(&crate::data::vocab::expr::app_arg_bang(&e)) else {
            return Ok(scontinue());
        };
        let eq = lean_obj::LByteArray::cast_ref(n.as_obj()).as_slice()
            == lean_obj::LByteArray::cast_ref(rhs.as_obj()).as_slice();
        eval_eq_prop_step(m, &e, eq, |_m| {
            Ok(crate::meta::string_lit_proof::mk_byte_array_lit_ne_proof(
                n, rhs,
            ))
        })
    }

    #[lean_obj::builtin_simproc(
        decl = "ByteArray.reduceNe",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/ByteArray.lean:26",
        keys = "c:Not:1 c:Eq:3 c:ByteArray:0 * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("ByteArray.reduceNe", monad = MetaSimpM, boxed)]
    pub fn reduce_ne(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        if !is_app_of_arity(&e, N_NE.get(), 3) {
            return Ok(scontinue());
        }
        let Some(n) = from_expr(&app_fn_arg(&e)) else {
            return Ok(scontinue());
        };
        let Some(rhs) = from_expr(&crate::data::vocab::expr::app_arg_bang(&e)) else {
            return Ok(scontinue());
        };
        let ne = lean_obj::LByteArray::cast_ref(n.as_obj()).as_slice()
            != lean_obj::LByteArray::cast_ref(rhs.as_obj()).as_slice();
        eval_ne_prop_step(m, &e, ne, |_m| {
            Ok(crate::meta::string_lit_proof::mk_byte_array_lit_ne_proof(
                n, rhs,
            ))
        })
    }

    #[lean_obj::builtin_dsimproc(
        decl = "ByteArray.reduceSize",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/ByteArray.lean:33",
        keys = "c:ByteArray.size:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export(
        "ByteArray.reduceSize",
        monad = MetaSimpM,
        boxed,
        red_arg(x0 borrowed, void),
        red_arg_boxed
    )]
    pub fn reduce_size(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_BYTE_ARRAY_SIZE.get(), 1) {
            return Ok(dcontinue());
        }
        let Some(b) = from_expr(&crate::data::vocab::expr::app_arg_bang(e)) else {
            return Ok(dcontinue());
        };
        let n = lean_obj::LByteArray::cast_ref(b.as_obj()).as_slice().len() as u64;
        Ok(TransformStep::done(crate::data::vocab::expr::mk_nat_lit(
            Nat::from_u64(n),
        )))
    }

    #[lean_obj::builtin_dsimproc(
        decl = "String.reduceToByteArray",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/ByteArray.lean:49",
        pre,
        keys = "c:String.toByteArray:1 *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export(
        "String.reduceToByteArray",
        monad = MetaSimpM,
        boxed,
        red_arg(x0 borrowed, void),
        red_arg_boxed
    )]
    pub fn reduce_to_byte_array(_m: &mut SimpM<'_>, e: &Expr) -> R<TransformStep> {
        if !is_app_of_arity(e, N_STRING_TO_BYTE_ARRAY.get(), 1) {
            return Ok(dcontinue());
        }
        let Some(s) =
            crate::meta::lit_values::get_string_value_q(&crate::data::vocab::expr::app_arg_bang(e))
        else {
            return Ok(dcontinue());
        };
        if s.as_str().is_empty() {
            return Ok(TransformStep::done(mk_const(N_BYTE_ARRAY_EMPTY.get())));
        }
        use lean_obj::Value as _;
        Ok(TransformStep::done(Expr::lit(Literal::byte_array_val(
            ByteArray::from_obj(lean_obj::LByteArray::from_slice(s.as_bytes()).into_obj()),
        ))))
    }
}
