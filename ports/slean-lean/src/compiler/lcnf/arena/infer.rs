//! Type inference on arena code (`Lean.Compiler.LCNF.InferType`, src/Lean/Compiler/LCNF/
//! InferType.lean, its pure part): the types of the code's variables are the arena's, so no
//! lookup reaches the LCNF local context. Expression-level inference and the projections' field
//! types are the object-level port's.

use super::{Arena, ArgN, C, CodeN, Span, V, Val};
use crate::compiler::lcnf::infer_type as obj;
use crate::compiler::lcnf::types::join_types;
use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::Arg;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

impl Arena {
    /// The arguments of `s` as Lean `Arg`s (what `instantiateRevRangeArgs` instantiates with).
    fn lean_args(&self, s: Span) -> LArray<Arg> {
        self.encode_args(s)
    }

    /// `inferAppTypeCore fType args`.
    pub fn infer_app_type(&self, m: &mut CompilerM<'_>, f_type: Expr, args: Span) -> Res<Expr> {
        let args = self.lean_args(args);
        obj::infer_app_type_core(m, &obj::empty_lctx(), f_type, &args)
    }

    /// `inferAppTypeCore fType args` for arguments not in the arena's lists.
    pub fn infer_app_type_of(
        &self,
        m: &mut CompilerM<'_>,
        f_type: Expr,
        args: &[ArgN],
    ) -> Res<Expr> {
        let args = LArray::from_vec(args.iter().map(|a| self.encode_arg(a)).collect());
        obj::infer_app_type_core(m, &obj::empty_lctx(), f_type, &args)
    }

    /// `LetValue.inferType e`.
    pub fn infer_val_type(&self, m: &mut CompilerM<'_>, v: &Val) -> Res<Expr> {
        match v {
            Val::Erased => Ok(crate::compiler::lcnf::types::erased_expr()),
            Val::Lit(l) => Ok(obj::infer_lit_value_type(l)),
            Val::Proj(type_name, idx, s) => {
                let st = self.var(*s);
                obj::infer_proj_type_of(m, &obj::empty_lctx(), type_name, idx, &st.fvar, &st.ty)
            }
            Val::Const(decl_name, us, args) => {
                let t = obj::infer_const_type(m, decl_name, us)?;
                self.infer_app_type(m, t, *args)
            }
            Val::Var(f, args) => {
                let t = self.var(*f).ty.clone();
                self.infer_app_type(m, t, *args)
            }
        }
    }

    /// `Code.inferType code`.
    pub fn infer_code_type(&self, m: &mut CompilerM<'_>, c: C) -> Res<Expr> {
        let mut c = c;
        loop {
            match self.code(c) {
                CodeN::Let(_, k) | CodeN::Fun(_, k) | CodeN::Jp(_, k) => c = *k,
                CodeN::Return(x) => return Ok(self.var(*x).ty.clone()),
                CodeN::Jmp(j, args) => {
                    let t = self.var(*j).ty.clone();
                    return self.infer_app_type(m, t, *args);
                }
                CodeN::Unreach(t) => return Ok(t.clone()),
                CodeN::Cases(i) => return Ok(self.cases[*i as usize].result_type.clone()),
            }
        }
    }

    /// `mkForallParams params type` (`mkForallFVars` over the parameters' variables, their names
    /// and types the arena's).
    pub fn mk_forall_params(&self, params: &[V], ty: Expr) -> Expr {
        let xs: Vec<Expr> = params
            .iter()
            .map(|&p| Expr::fvar(self.var(p).fvar.clone()))
            .collect();
        let xs_arr = LArray::from_vec(xs);
        let mut b = slean_leanobj::abstract_::abstract_(&ty, &xs_arr);
        for i in (0..params.len()).rev() {
            let var = self.var(params[i]);
            let t = slean_leanobj::abstract_::abstract_range(
                &var.ty,
                &Nat::from_u64(i as u64),
                &xs_arr,
            );
            b = Expr::forall_e(var.name.clone(), t, b, BinderInfo::Default);
        }
        b
    }

    /// `mkCasesResultType alts` over alternatives' codes.
    pub fn mk_cases_result_type(&self, m: &mut CompilerM<'_>, codes: &[C]) -> Res<Expr> {
        let Some((&first, rest)) = codes.split_first() else {
            return crate::compiler::lcnf::compiler_m::throw_error(
                m,
                "`Code.bind` failed, empty `cases` found",
            );
        };
        let mut result_type = self.infer_code_type(m, first)?;
        for &c in rest {
            let t = self.infer_code_type(m, c)?;
            result_type = join_types(&result_type, &t);
        }
        Ok(result_type)
    }

    /// `Code.inferParamType params code`.
    pub fn infer_param_type(&self, m: &mut CompilerM<'_>, params: &[V], c: C) -> Res<Expr> {
        let ty = self.infer_code_type(m, c)?;
        Ok(self.mk_forall_params(params, ty))
    }
}
