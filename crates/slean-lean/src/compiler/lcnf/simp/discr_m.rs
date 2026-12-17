//! Port of `Lean.Compiler.LCNF.Simp.DiscrM` (`src/Lean/Compiler/LCNF/Simp/DiscrM.lean`) at Lean's
//! ABI: the discriminant/constructor maps of Lean's `DiscrM.Context` (the `LcnfDiscrM` handle; the
//! Rust driver keeps its own maps, `simp.rs`). `CtorInfo`'s getters and `getIndInfo?` are in
//! `simp.rs`'s `tdo_entries`.

use crate::core::rt::core_m::CoreOps;
use lean_containers::phash_map::PersistentHashMapExt;
use lean_containers::tree_map::TreeMapExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{Arg, LetValue, LetValueView, Param};
use lean_types::lean::compiler::lcnf::simp::discr_m::{Context, ContextApi, CtorInfo, CtorInfoApi};
use lean_types::lean::declaration::{ConstantInfoView, ConstantValApi, ConstructorValApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId, FVarIdApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{CompilerM, LcnfDiscrM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

type DiscrCtorMap = TreeMap<FVarId, CtorInfo>;
type CtorDiscrMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Expr, FVarId>;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

fn compiler<'a, 'b>(d: &'a mut LcnfDiscrM<'b>) -> &'a mut CompilerM<'b> {
    d.inner_mut()
}

mod imports {
    lean_obj::import! {
        /// `withDiscrCtor`'s `withDiscrCtorImp discr ctorName ctorFields` (its exported lambda).
        pub pap fn with_discr_ctor_lam_0_pap(discr: lean_obj::Obj, ctor_name: lean_obj::Obj, fields: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Compiler_LCNF_Simp_withDiscrCtor___redArg___lam__0___boxed" / 11;
    }
}

/// `findCtor? fvarId`: what `fvarId` is known to be in this alternative, or the constructor
/// application (or natural number literal) it is bound to.
pub fn find_ctor_q(d: &mut LcnfDiscrM<'_>, fvar_id: &FVarId) -> Res<Option<CtorInfo>> {
    let map = DiscrCtorMap::from_obj(d.ctx().discr_ctor_map().clone());
    // v4.36 reads the map first; before, only for a variable whose value is neither a natural
    // literal nor a constant application.
    let new_order = slean_version::LEAN_MINOR >= 36;
    let from_map = || map.get(fvar_cmp, fvar_id).cloned();
    if new_order && let Some(info) = from_map() {
        return Ok(Some(info));
    }
    let otherwise = || if new_order { None } else { from_map() };
    let decl = crate::compiler::lcnf::compiler_m_ports::entries::find_let_decl_q(
        compiler(d),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        fvar_id,
    )?;
    let Some(decl) = decl.get() else {
        return Ok(otherwise());
    };
    match decl.value().view() {
        LetValueView::Lit { value } => match value.view() {
            lean_types::lean::compiler::lcnf::basic::LitValueView::Nat { val } => {
                Ok(Some(CtorInfo::nat_val(val.clone())))
            }
            _ => Ok(otherwise()),
        },
        LetValueView::Const {
            decl_name, args, ..
        } => {
            let env = compiler(d).inner().env().clone();
            match crate::env::environment::find_q(env, decl_name.clone(), false).get() {
                Some(info) => match info.view() {
                    ConstantInfoView::CtorInfo { val } => {
                        Ok(Some(CtorInfo::ctor(val.clone(), args.clone())))
                    }
                    _ => Ok(None),
                },
                None => Ok(None),
            }
        }
        _ => Ok(otherwise()),
    }
}

/// `findCtorName? fvarId`.
pub fn find_ctor_name_q(d: &mut LcnfDiscrM<'_>, fvar_id: &FVarId) -> Res<Option<Name>> {
    Ok(find_ctor_q(d, fvar_id)?
        .map(|c| crate::compiler::lcnf::simp::tdo_entries::ctor_info_get_name(&c)))
}

/// `withDiscrCtorImp.updateCtx discr ctorName ctorFields`: the context with `discr` known to be
/// `ctorName ctorFields` (and that application known to be `discr` when its parameters are known).
pub fn with_discr_ctor_imp_update_ctx(
    d: &mut LcnfDiscrM<'_>,
    discr: &FVarId,
    ctor_name: &Name,
    ctor_fields: &LArray<Param>,
) -> Res<Context> {
    // `getConstInfoCtor ctorName` (Lean.getConstInfoCtor at DiscrM).
    let ctor_val = crate::core::rt::monad_env::get_const_info_ctor(
        compiler(d).inner_mut(),
        ctor_name.clone(),
    )?;
    let field_args: Vec<Arg> = ctor_fields
        .iter()
        .map(|p| Arg::fvar(p.fvar_id().clone()))
        .collect();
    let ctx = d.ctx().clone();
    let discr_type =
        crate::compiler::lcnf::compiler_m_ports::entries::get_type(compiler(d), discr.clone())?;
    let ind_info = crate::compiler::lcnf::simp::get_ind_info(
        compiler(d).inner_mut(),
        &discr_type,
        ctor_val.induct(),
    )?;
    let map = DiscrCtorMap::from_obj(ctx.discr_ctor_map().clone());
    match ind_info {
        Some((us, params)) => {
            let ctor_args: LArray<Arg> = params.into_iter().chain(field_args).collect();
            let info = CtorInfo::ctor(ctor_val.clone(), ctor_args.clone());
            let ctor = LetValue::r#const(ctor_val.to_constant_val().name().clone(), us, ctor_args);
            let map = map.insert(fvar_cmp, discr.clone(), info);
            let cmap = CtorDiscrMap::from_obj(ctx.ctor_discr_map().clone()).insert(
                crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    ctor,
                ),
                discr.clone(),
            );
            Ok(ctx
                .with_discr_ctor_map(map.into_obj())
                .with_ctor_discr_map(cmap.into_obj()))
        }
        None => {
            let n = ctor_val
                .num_params()
                .to_u64()
                .map_or(usize::MAX, |v| v as usize);
            let args: LArray<Arg> = std::iter::repeat_n(Arg::erased(), n)
                .chain(field_args)
                .collect();
            let info = CtorInfo::ctor(ctor_val, args);
            let map = map.insert(fvar_cmp, discr.clone(), info);
            Ok(ctx.with_discr_ctor_map(map.into_obj()))
        }
    }
}

/// `withDiscrCtorImp discr ctorName ctorFields x`: `x` with the updated context.
pub fn with_discr_ctor_imp(
    d: &mut LcnfDiscrM<'_>,
    discr: &FVarId,
    ctor_name: &Name,
    ctor_fields: &LArray<Param>,
    x: &Obj,
) -> Res<Obj> {
    let ctx = with_discr_ctor_imp_update_ctx(d, discr, ctor_name, ctor_fields)?;
    d.with_ctx(&ctx, |d| {
        Closure::from_obj(x.clone())
            .call(d, vec![])
            .map_err(Exception::from_obj)
    })
}

/// `simpCtorDiscrCore? e`: the discriminant `e` is known to equal, when its type matches.
pub fn simp_ctor_discr_core_q(d: &mut LcnfDiscrM<'_>, e: &Expr) -> Res<Option<FVarId>> {
    let map = CtorDiscrMap::from_obj(d.ctx().ctor_discr_map().clone());
    let Some(discr) = map.find(e).cloned() else {
        return Ok(None);
    };
    let t1 =
        crate::compiler::lcnf::compiler_m_ports::entries::get_type(compiler(d), discr.clone())?;
    let t2 = crate::compiler::lcnf::infer_type::infer_type(compiler(d), e)?;
    if !crate::compiler::lcnf::infer_type::entries::eqv_types(t1, t2) {
        return Ok(None);
    }
    Ok(Some(discr))
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.findCtor?", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn find_ctor_q(
        d: &mut LcnfDiscrM<'_>,
        fvar_id: &FVarId,
    ) -> Res<lean_types::Option<CtorInfo>> {
        Ok(lean_types::Option::from_option(super::find_ctor_q(
            d, fvar_id,
        )?))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.findCtorName?", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn find_ctor_name_q(
        d: &mut LcnfDiscrM<'_>,
        fvar_id: &FVarId,
    ) -> Res<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::find_ctor_name_q(
            d, fvar_id,
        )?))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.withDiscrCtorImp", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_discr_ctor_imp(
        d: &mut LcnfDiscrM<'_>,
        discr: FVarId,
        ctor_name: Name,
        ctor_fields: LArray<Param>,
        x: Obj,
    ) -> Res<Obj> {
        super::with_discr_ctor_imp(d, &discr, &ctor_name, &ctor_fields, &x)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.DiscrM.0.Lean.Compiler.LCNF.Simp.withDiscrCtorImp.updateCtx",
        boxed
    )]
    pub fn with_discr_ctor_imp_update_ctx(
        d: &mut LcnfDiscrM<'_>,
        discr: FVarId,
        ctor_name: Name,
        ctor_fields: LArray<Param>,
    ) -> Res<Context> {
        super::with_discr_ctor_imp_update_ctx(d, &discr, &ctor_name, &ctor_fields)
    }

    /// `withDiscrCtor discr ctorName ctorFields x`: `monadMap (withDiscrCtorImp …) x` through
    /// `MonadFunctorT DiscrM m` (a one-field class: its function).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.withDiscrCtor", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
    pub fn with_discr_ctor(
        inst: lean_types::init::prelude::MonadFunctorT<Obj, Obj>,
        discr: FVarId,
        ctor_name: Name,
        ctor_fields: LArray<Param>,
        x: Obj,
    ) -> Obj {
        let f = imports::with_discr_ctor_lam_0_pap(
            discr.into_obj(),
            ctor_name.into_obj(),
            ctor_fields.into_obj(),
        );
        Closure::from_obj(inst.into_obj()).apply(vec![Obj::boxed(0), f.into_obj(), x])
    }

    /// `withDiscrCtor._lam_0 discr ctorName ctorFields x`: `withDiscrCtorImp discr ctorName ctorFields x`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.withDiscrCtor._redArg._lam_0", erased = [3], via = "Lean.Compiler.LCNF.Simp.DiscrM", boxed)]
    pub fn with_discr_ctor_lam_0(
        d: &mut LcnfDiscrM<'_>,
        discr: Obj,
        ctor_name: Obj,
        ctor_fields: Obj,
        x: Obj,
    ) -> Res<Obj> {
        super::with_discr_ctor_imp(
            d,
            &FVarId::from_obj(discr),
            &Name::from_obj(ctor_name),
            &LArray::<Param>::from_obj(ctor_fields),
            &x,
        )
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpCtorDiscrCore?", boxed)]
    pub fn simp_ctor_discr_core_q(
        d: &mut LcnfDiscrM<'_>,
        e: Expr,
    ) -> Res<lean_types::Option<FVarId>> {
        Ok(lean_types::Option::from_option(
            super::simp_ctor_discr_core_q(d, &e)?,
        ))
    }
}
