//! Port of `Lean.Compiler.LCNF.Simp.SimpM` (`src/Lean/Compiler/LCNF/Simp/SimpM.lean`) at Lean's
//! ABI: the simplifier monad's operations over Lean's `Simp.Context` and `Simp.State` (the
//! `LcnfSimpM` handle). The Rust driver (`simp.rs`) keeps its own state in Rust maps; these are
//! the ports of the compiled entries.

use crate::compiler::lcnf::compiler_m::throw_error;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Arg, Code, FunDecl, LetDecl, LetValue, LetValueView, Param,
};
use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi;
use lean_types::lean::compiler::lcnf::simp::fun_decl_info::{
    FunDeclInfo, FunDeclInfoMap, FunDeclInfoMapApi,
};
use lean_types::lean::compiler::lcnf::simp::simp_m::{Context, ContextApi, State, StateApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{FVarId, FVarIdApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::monad::{CompilerM, LcnfSimpM};
use lean_types::prelude::*;
use lean_types::{Boxed, List};
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;
use slean_rt::containers::phash_map::PersistentHashMapExt;
use slean_rt::containers::tree_map::TreeMapExt;

type Res<T> = Result<T, Exception>;

/// The simplifier's `CompilerM`.
fn compiler<'a, 'b>(s: &'a mut LcnfSimpM<'b>) -> &'a mut CompilerM<'b> {
    s.inner_mut().inner_mut()
}

/// `modify f` on the simplifier's state.
fn modify(s: &mut LcnfSimpM<'_>, f: impl FnOnce(State) -> State) {
    s.state().update(f)
}

/// A `SimpM` action of the caller (a closure taking the monad's arguments), run.
fn run(s: &mut LcnfSimpM<'_>, x: &Obj) -> Res<Obj> {
    Closure::from_obj(x.clone())
        .call(s, vec![])
        .map_err(Exception::from_obj)
}

fn nat_succ(n: &Nat) -> Nat {
    Nat::from_u64(n.to_u64().unwrap_or(u64::MAX).saturating_add(1))
}

/// `markSimplified`.
pub fn mark_simplified(s: &mut LcnfSimpM<'_>) {
    modify(s, |st| st.with_simplified(true))
}

/// `incVisited`.
pub fn inc_visited(s: &mut LcnfSimpM<'_>) {
    modify(s, |st| {
        let v = nat_succ(st.visited());
        st.with_visited(v)
    })
}

/// `incInline`.
pub fn inc_inline(s: &mut LcnfSimpM<'_>) {
    modify(s, |st| {
        let v = nat_succ(st.inline());
        st.with_inline(v)
    })
}

/// `incInlineLocal`.
pub fn inc_inline_local(s: &mut LcnfSimpM<'_>) {
    modify(s, |st| {
        let v = nat_succ(st.inline_local());
        st.with_inline_local(v)
    })
}

fn modify_fun_decl_info_map(
    s: &mut LcnfSimpM<'_>,
    f: impl FnOnce(FunDeclInfoMap) -> FunDeclInfoMap,
) {
    modify(s, |st| {
        let map = st.fun_decl_info_map().clone();
        st.with_fun_decl_info_map(f(map))
    })
}

/// `addMustInline fvarId`.
pub fn add_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) {
    modify_fun_decl_info_map(s, |m| {
        crate::compiler::lcnf::simp::fun_decl_info::entries::add_must_inline(m, fvar_id.clone())
    })
}

/// `addFunOcc fvarId`.
pub fn add_fun_occ(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) {
    modify_fun_decl_info_map(s, |m| {
        crate::compiler::lcnf::simp::fun_decl_info::entries::add(m, fvar_id.clone())
    })
}

/// `addFunHoOcc fvarId`.
pub fn add_fun_ho_occ(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) {
    modify_fun_decl_info_map(s, |m| {
        crate::compiler::lcnf::simp::fun_decl_info::entries::add_ho(m, fvar_id.clone())
    })
}

/// `updateFunDeclInfo code mustInline`.
pub fn update_fun_decl_info(s: &mut LcnfSimpM<'_>, code: &Code, must_inline: bool) -> Res<()> {
    let map = s.with_state(|st| st.fun_decl_info_map().clone());
    modify(s, |st| {
        st.with_fun_decl_info_map(FunDeclInfoMap::mk(HashMap::empty()))
    });
    let map = crate::compiler::lcnf::simp::fun_decl_info::entries::update(
        compiler(s),
        map,
        code.clone(),
        must_inline,
    )?;
    modify(s, |st| st.with_fun_decl_info_map(map));
    Ok(())
}

type Occs = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Nat>;

fn occs(ctx: &Context) -> Occs {
    Occs::from_obj(ctx.inline_stack_occs().clone())
}

/// `withInlining.check declName`: `declName`'s occurrences on the inline stack, plus one; an
/// error past `compiler.maxRecInlineIfReduce` for a recursive `[inline_if_reduce]` declaration.
pub fn with_inlining_check(s: &mut LcnfSimpM<'_>, recursive: bool, decl_name: &Name) -> Res<Nat> {
    use lean_types::lean::compiler::lcnf::basic::DeclApi;
    let trace_cls = crate::compiler::lcnf::simp::trace_class(&["Compiler", "simp", "inline"]);
    if crate::compiler::lcnf::simp::tracing(compiler(s), &trace_cls) {
        let msg = crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false);
        crate::compiler::lcnf::simp::add_trace(compiler(s), &trace_cls, msg)?;
    }
    let num_occs = occs(s.ctx())
        .find(decl_name)
        .cloned()
        .unwrap_or_else(|| Nat::small(0));
    let num_occs = nat_succ(&num_occs);
    let inline_if_reduce =
        match crate::compiler::lcnf::phase_ext::get_decl_q(compiler(s), decl_name.clone())?.get() {
            Some(sigma) => {
                let decl =
                    lean_types::lean::compiler::lcnf::basic::Decl::from_obj(sigma.snd().clone());
                decl.inline_attr_q().get().is_some_and(|k| {
                    k.get() as u8
                    == lean_types::lean::compiler::inline_attrs::InlineAttributeKind::InlineIfReduce
                        as u8
                })
            }
            None => false,
        };
    let max = crate::compiler::lcnf::compiler_m_ports::entries::get_config(compiler(s))?
        .max_rec_inline_if_reduce()
        .clone();
    if recursive && inline_if_reduce && num_occs > max {
        let msg = crate::m!(
            "function `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "` has been recursively inlined more than #",
            max.to_u64().unwrap_or(u64::MAX) as usize,
            ", consider removing the attribute `[inline_if_reduce]` from this declaration or increasing the limit using `set_option compiler.maxRecInlineIfReduce <num>`"
        );
        return throw_error(compiler(s), msg);
    }
    Ok(num_occs)
}

/// `withInlining value recursive x`: `x` with `declName` pushed on the inline stack when `value`
/// is `.const declName ..`.
pub fn with_inlining(
    s: &mut LcnfSimpM<'_>,
    value: &LetValue,
    recursive: bool,
    x: &Obj,
) -> Res<Obj> {
    let LetValueView::Const { decl_name, .. } = value.view() else {
        return run(s, x);
    };
    let num_occs = with_inlining_check(s, recursive, decl_name)?;
    let ctx = s.ctx().clone();
    let stack = List::cons(decl_name.clone(), ctx.inline_stack().clone());
    let occs2 = occs(&ctx).insert(decl_name.clone(), num_occs);
    let ctx2 = ctx
        .with_inline_stack(stack)
        .with_inline_stack_occs(occs2.into_obj());
    s.with_ctx(&ctx2, |s| run(s, x))
}

/// `withIncRecDepth.throwMaxRecDepth`: the inline stack in the message.
pub fn throw_max_rec_depth<T>(s: &mut LcnfSimpM<'_>) -> Res<T> {
    let stack: Vec<Name> = s.ctx().inline_stack().iter().cloned().collect();
    let Some((decl_name, rest)) = stack.split_first() else {
        let msg = slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
            .get()
            .clone();
        return throw_error(compiler(s), msg.as_str());
    };
    let of_const =
        |n: &Name| crate::data::vocab::message_format::of_const_name_port(n.clone(), false);
    let mut fmt = crate::m!(of_const(decl_name), "\n");
    let mut prev = decl_name.clone();
    let mut ellipsis = false;
    for d in rest {
        if prev.key_eq(d) {
            if !ellipsis {
                ellipsis = true;
                fmt = crate::m!(fmt, "...\n");
            }
        } else {
            fmt = crate::m!(fmt, crate::m!(of_const(d), "\n"));
            prev = d.clone();
            ellipsis = false;
        }
    }
    let msg = crate::m!(
        "maximum recursion depth reached in the code generator\nfunction inline stack:\n",
        fmt
    );
    throw_error(compiler(s), msg)
}

/// `withIncRecDepth x`: `x` one level deeper, with the inline stack in the error at the limit.
pub fn with_inc_rec_depth(s: &mut LcnfSimpM<'_>, x: &Obj) -> Res<Obj> {
    let (curr, max) = crate::compiler::lcnf::compiler_m::rec_depth(compiler(s));
    if max != 0 && curr == max {
        return throw_max_rec_depth(s);
    }
    let core_ctx = {
        use lean_types::lean::core_m::ContextApi as _;
        compiler(s)
            .inner()
            .ctx()
            .clone()
            .with_curr_rec_depth(Nat::from_u64(curr as u64 + 1))
    };
    let mut s2 =
        s.map_inner(|d| d.map_inner(|c| c.map_inner(|core| core.reborrow_with_ctx(&core_ctx))));
    run(&mut s2, x)
}

/// `funDeclInfoMap.map[fvarId]?`.
fn fun_decl_info_of(s: &LcnfSimpM<'_>, fvar_id: &FVarId) -> Option<FunDeclInfo> {
    s.with_state(|st| st.fun_decl_info_map().map().get(fvar_id).map(|b| b.get()))
}

/// `withAddMustInline fvarId x`: `x` with `fvarId` marked `mustInline`, the old mark restored
/// afterwards (also when `x` throws).
pub fn with_add_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId, x: &Obj) -> Res<Obj> {
    let saved = lean_types::Option::from_option(fun_decl_info_of(s, fvar_id).map(Boxed::new));
    add_must_inline(s, fvar_id);
    let r = run(s, x);
    let f = fvar_id.clone();
    modify_fun_decl_info_map(s, |m| {
        crate::compiler::lcnf::simp::fun_decl_info::entries::restore(m, f, saved)
    });
    r
}

/// `isOnceOrMustInline fvarId`.
pub fn is_once_or_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) -> bool {
    matches!(
        fun_decl_info_of(s, fvar_id),
        Some(FunDeclInfo::Once) | Some(FunDeclInfo::MustInline)
    )
}

/// `isSmall code`: `code.sizeLe (← getConfig).smallThreshold`.
pub fn is_small(s: &mut LcnfSimpM<'_>, code: &Code) -> Res<bool> {
    let n = crate::compiler::lcnf::compiler_m_ports::entries::get_config(compiler(s))?
        .small_threshold()
        .clone();
    Ok(crate::compiler::lcnf::basic::size_le(
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        code,
        &n,
    ))
}

/// `shouldInlineLocal decl`.
pub fn should_inline_local(s: &mut LcnfSimpM<'_>, decl: &FunDecl) -> Res<bool> {
    if is_once_or_must_inline(s, decl.fvar_id()) {
        return Ok(true);
    }
    is_small(s, decl.value())
}

/// `betaReduce params code args mustInline`: `code` internalized with each parameter replaced by
/// its argument, its local functions' occurrences recorded.
pub fn beta_reduce(
    s: &mut LcnfSimpM<'_>,
    params: &LArray<Param>,
    code: &Code,
    args: &LArray<Arg>,
    must_inline: bool,
) -> Res<Code> {
    let mut subst: HashMap<FVarId, Arg> = HashMap::empty();
    for (p, a) in params.iter().zip(args.iter()) {
        subst = subst.insert(p.fvar_id().clone(), a.clone());
    }
    let code = crate::compiler::lcnf::internalize::code_internalize(
        compiler(s),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        code.clone(),
        subst.into_obj(),
        false,
    )?;
    update_fun_decl_info(s, &code, must_inline)?;
    Ok(code)
}

/// `eraseLetDecl decl`.
pub fn erase_let_decl(s: &mut LcnfSimpM<'_>, decl: &LetDecl) -> Res<()> {
    crate::compiler::lcnf::compiler_m_ports::entries::erase_let_decl(
        compiler(s),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        decl,
    )?;
    mark_simplified(s);
    Ok(())
}

/// `eraseFunDecl decl`.
pub fn erase_fun_decl(s: &mut LcnfSimpM<'_>, decl: &FunDecl) -> Res<()> {
    crate::compiler::lcnf::compiler_m_ports::entries::erase_fun_decl(
        compiler(s),
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        decl,
        true,
    )?;
    mark_simplified(s);
    Ok(())
}

/// `addFVarSubst fvarId fvarId'`: the substitution entry, and the user's binder name kept on
/// `fvarId'` when it has an internal one.
pub fn add_fvar_subst(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId, fvar_id2: &FVarId) -> Res<()> {
    modify(s, |st| {
        let subst = HashMap::<FVarId, Arg>::from_obj(st.subst().clone())
            .insert(fvar_id.clone(), Arg::fvar(fvar_id2.clone()));
        st.with_subst(subst.into_obj())
    });
    let binder_name = crate::compiler::lcnf::compiler_m_ports::entries::get_binder_name(
        compiler(s),
        fvar_id.clone(),
    )?;
    if !crate::data::data::name::is_internal(&binder_name) {
        let binder_name2 = crate::compiler::lcnf::compiler_m_ports::entries::get_binder_name(
            compiler(s),
            fvar_id2.clone(),
        )?;
        if crate::data::data::name::is_internal(&binder_name2) {
            let f2 = fvar_id2.clone();
            modify(s, |st| {
                let r = TreeMap::<FVarId, Name>::from_obj(st.binder_renaming().clone()).insert(
                    |a: &FVarId, b: &FVarId| {
                        slean_rt::containers::name::quick_cmp(a.name(), b.name())
                    },
                    f2,
                    binder_name,
                );
                st.with_binder_renaming(r.into_obj())
            });
        }
    }
    Ok(())
}

/// Entries for the generated exports (`ports.txt`, tactic-do's section).
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.markSimplified", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn mark_simplified(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::mark_simplified(s);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.incVisited", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn inc_visited(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::inc_visited(s);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.incInline", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn inc_inline(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::inc_inline(s);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.incInlineLocal", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn inc_inline_local(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::inc_inline_local(s);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.addMustInline", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn add_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: FVarId) -> Res<()> {
        super::add_must_inline(s, &fvar_id);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.addFunOcc", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn add_fun_occ(s: &mut LcnfSimpM<'_>, fvar_id: FVarId) -> Res<()> {
        super::add_fun_occ(s, &fvar_id);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.addFunHoOcc", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn add_fun_ho_occ(s: &mut LcnfSimpM<'_>, fvar_id: FVarId) -> Res<()> {
        super::add_fun_ho_occ(s, &fvar_id);
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.updateFunDeclInfo", boxed, red_arg(x0, x1, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn update_fun_decl_info(s: &mut LcnfSimpM<'_>, code: Code, must_inline: bool) -> Res<()> {
        super::update_fun_decl_info(s, &code, must_inline)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.withInlining", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_inlining(
        s: &mut LcnfSimpM<'_>,
        value: LetValue,
        recursive: bool,
        x: Obj,
    ) -> Res<Obj> {
        super::with_inlining(s, &value, recursive, &x)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.SimpM.0.Lean.Compiler.LCNF.Simp.withInlining.check",
        boxed
    )]
    pub fn with_inlining_check(
        s: &mut LcnfSimpM<'_>,
        recursive: bool,
        decl_name: Name,
    ) -> Res<Nat> {
        super::with_inlining_check(s, recursive, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.withIncRecDepth", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_inc_rec_depth(s: &mut LcnfSimpM<'_>, x: Obj) -> Res<Obj> {
        super::with_inc_rec_depth(s, &x)
    }

    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Simp.SimpM.0.Lean.Compiler.LCNF.Simp.withIncRecDepth.throwMaxRecDepth", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn throw_max_rec_depth(s: &mut LcnfSimpM<'_>) -> Res<Obj> {
        super::throw_max_rec_depth(s)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.withAddMustInline", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_add_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: FVarId, x: Obj) -> Res<Obj> {
        super::with_add_must_inline(s, &fvar_id, &x)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.isOnceOrMustInline", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_once_or_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) -> Res<bool> {
        Ok(super::is_once_or_must_inline(s, fvar_id))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.isSmall", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn is_small(s: &mut LcnfSimpM<'_>, code: &Code) -> Res<bool> {
        super::is_small(s, code)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.shouldInlineLocal", boxed, red_arg(x0 borrowed, x2 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn should_inline_local(s: &mut LcnfSimpM<'_>, decl: &FunDecl) -> Res<bool> {
        super::should_inline_local(s, decl)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.betaReduce", boxed)]
    pub fn beta_reduce(
        s: &mut LcnfSimpM<'_>,
        params: &LArray<Param>,
        code: Code,
        args: LArray<Arg>,
        must_inline: bool,
    ) -> Res<Code> {
        super::beta_reduce(s, params, &code, &args, must_inline)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.eraseLetDecl", boxed, red_arg(x0 borrowed, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn erase_let_decl(s: &mut LcnfSimpM<'_>, decl: &LetDecl) -> Res<()> {
        super::erase_let_decl(s, decl)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.eraseFunDecl", boxed, red_arg(x0 borrowed, x2 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn erase_fun_decl(s: &mut LcnfSimpM<'_>, decl: &FunDecl) -> Res<()> {
        super::erase_fun_decl(s, decl)
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.addFVarSubst", boxed, red_arg(x0, x1, x3 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn add_fvar_subst(s: &mut LcnfSimpM<'_>, fvar_id: FVarId, fvar_id2: FVarId) -> Res<()> {
        super::add_fvar_subst(s, &fvar_id, &fvar_id2)
    }

    mod inst_paps {
        lean_obj::import! {
            pub pap fn get_subst() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0___boxed" / 8;
            pub pap fn modify_subst() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0___boxed" / 9;
        }
    }

    /// `instMonadFVarSubstSimpMPureFalse`: its `getSubst` (a closed term; a one-method class).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstSimpMPureFalse",
        module = "Lean.Compiler.LCNF.Simp.SimpM"
    )]
    pub fn inst_monad_fvar_subst_simp_m_pure_false() -> lean_obj::Obj {
        inst_paps::get_subst().into_obj()
    }

    /// `instMonadFVarSubstSimpMPureFalse._lam_0`: `getSubst`, `return (← get).subst`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstSimpMPureFalse._lam_0",
        via = "Lean.Compiler.LCNF.Simp.SimpM",
        boxed
    )]
    pub fn get_subst_lam(s: &mut LcnfSimpM<'_>) -> Res<lean_obj::Obj> {
        Ok(s.with_state(|st| st.subst().clone()))
    }

    /// `instMonadFVarSubstStateSimpMPure`: its `modifySubst` (a closed term; a one-method class).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstStateSimpMPure",
        module = "Lean.Compiler.LCNF.Simp.SimpM"
    )]
    pub fn inst_monad_fvar_subst_state_simp_m_pure() -> lean_obj::Obj {
        inst_paps::modify_subst().into_obj()
    }

    /// `instMonadFVarSubstStateSimpMPure._lam_0 f`: `modifySubst f`,
    /// `modify fun s => { s with subst := f s.subst }`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.instMonadFVarSubstStateSimpMPure._lam_0",
        via = "Lean.Compiler.LCNF.Simp.SimpM",
        boxed
    )]
    pub fn modify_subst_lam(s: &mut LcnfSimpM<'_>, f: lean_obj::Obj) -> Res<lean_obj::Obj> {
        s.state().update(|st| {
            let v = lean_obj::closure::Closure::cast_ref(&f).apply1(st.subst().clone());
            st.with_subst(v)
        });
        Ok(lean_obj::Obj::boxed(0))
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        fn f_l_instmonadeio(a0: lean_obj::Obj) -> lean_obj::Obj = "l_instMonadEIO";
        fn f_l_readert_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_ReaderT_instMonad___redArg";
        fn f_l_statereft_x27_instmonad_redarg(a0: lean_obj::Obj) -> lean_obj::Obj = "l_StateRefT_x27_instMonad___redArg";
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed" / 7;
        pap fn p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed" / 9;
        pap fn p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed" / 10;
        pap fn p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed" / 12;
        pap fn p_l_lean_core_instmonadcorem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__0___boxed" / 5;
        pap fn p_l_lean_core_instmonadcorem_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Core_instMonadCoreM___lam__1___boxed" / 7;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__1" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_3_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__3" / 6;
        pap fn p_l_readert_instapplicativeofmonad_redarg_lam_4_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instApplicativeOfMonad___redArg___lam__4" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__0" / 6;
        pap fn p_l_readert_instfunctorofmonad_redarg_lam_1_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_ReaderT_instFunctorOfMonad___redArg___lam__1" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.instMonadSimpM", module = "Lean.Compiler.LCNF.Simp.SimpM")] pub c_l_lean_compiler_lcnf_simp_instmonadsimpm "Lean.Compiler.LCNF.Simp.instMonadSimpM" = {
        let v82_x_1 = f_l_instmonadeio(boxed(0));
        let x_1 = f_l_statereft_x27_instmonad_redarg(v82_x_1.clone());
        let x_2 = x_1.ctor().expect("a constructor object").field(0).clone();
        let x_3 = x_2.ctor().expect("a constructor object").field(0).clone();
        let x_4 = x_2.ctor().expect("a constructor object").field(2).clone();
        let x_5 = x_2.ctor().expect("a constructor object").field(3).clone();
        let x_6 = x_2.ctor().expect("a constructor object").field(4).clone();
        let x_7 = obj(p_l_lean_core_instmonadcorem_lam_0_boxed_0());
        let x_8 = obj(p_l_lean_core_instmonadcorem_lam_1_boxed_0());
        let x_9 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_3.clone()));
        let x_10 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_3.clone()));
        let x_11 = ctor(0, [x_9.clone(), x_10.clone()], 0).finish();
        let x_12 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_6.clone()));
        let x_13 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_5.clone()));
        let x_14 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_4.clone()));
        let x_15 = ctor(0, [x_11.clone(), x_7.clone(), x_14.clone(), x_13.clone(), x_12.clone()], 0).finish();
        let x_16 = ctor(0, [x_15.clone(), x_8.clone()], 0).finish();
        let x_17 = f_l_statereft_x27_instmonad_redarg(x_16.clone());
        let x_18 = x_17.ctor().expect("a constructor object").field(0).clone();
        let _x_19 = boxed(0);
        let x_21 = x_18.ctor().expect("a constructor object").field(0).clone();
        let x_22 = x_18.ctor().expect("a constructor object").field(2).clone();
        let x_23 = x_18.ctor().expect("a constructor object").field(3).clone();
        let x_24 = x_18.ctor().expect("a constructor object").field(4).clone();
        let _x_25 = boxed(0);
        let x_27 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_0_boxed_0());
        let x_28 = obj(p_l_lean_compiler_lcnf_instmonadcompilerm_lam_1_boxed_0());
        let x_29 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_21.clone()));
        let x_30 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_21.clone()));
        let x_31 = ctor(0, [x_29.clone(), x_30.clone()], 0).finish();
        let x_32 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_24.clone()));
        let x_33 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_23.clone()));
        let x_34 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_22.clone()));
        let x_65 = ctor(0, [x_31.clone(), x_27.clone(), x_34.clone(), x_33.clone(), x_32.clone()], 0).finish();
        let x_35 = x_65.clone();
        let x_64 = ctor(0, [x_35.clone(), x_28.clone()], 0).finish();
        let x_36 = x_64.clone();
        let x_37 = f_l_readert_instmonad_redarg(x_36.clone());
        let x_38 = f_l_statereft_x27_instmonad_redarg(x_37.clone());
        let x_39 = x_38.ctor().expect("a constructor object").field(0).clone();
        let _x_40 = boxed(0);
        let x_42 = x_39.ctor().expect("a constructor object").field(0).clone();
        let x_43 = x_39.ctor().expect("a constructor object").field(2).clone();
        let x_44 = x_39.ctor().expect("a constructor object").field(3).clone();
        let x_45 = x_39.ctor().expect("a constructor object").field(4).clone();
        let _x_46 = boxed(0);
        let x_48 = obj(p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_0_boxed_0());
        let x_49 = obj(p_l_lean_compiler_lcnf_simp_instmonadsimpm_lam_1_boxed_0());
        let x_50 = obj(p_l_readert_instfunctorofmonad_redarg_lam_0_1(x_42.clone()));
        let x_51 = obj(p_l_readert_instfunctorofmonad_redarg_lam_1_1(x_42.clone()));
        let x_52 = ctor(0, [x_50.clone(), x_51.clone()], 0).finish();
        let x_53 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_1_1(x_45.clone()));
        let x_54 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_3_1(x_44.clone()));
        let x_55 = obj(p_l_readert_instapplicativeofmonad_redarg_lam_4_1(x_43.clone()));
        let x_59 = ctor(0, [x_52.clone(), x_48.clone(), x_55.clone(), x_54.clone(), x_53.clone()], 0).finish();
        let x_56 = x_59.clone();
        let x_58 = ctor(0, [x_56.clone(), x_49.clone()], 0).finish();
        x_58.clone()
    } }
}
