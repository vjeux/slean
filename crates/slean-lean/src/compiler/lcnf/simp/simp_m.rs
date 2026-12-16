//! Port of `Lean.Compiler.LCNF.Simp.SimpM` (`src/Lean/Compiler/LCNF/Simp/SimpM.lean`) at Lean's
//! ABI: the simplifier monad's operations over Lean's `Simp.Context` and `Simp.State` (the
//! `LcnfSimpM` handle). The Rust driver (`simp.rs`) keeps its own state in Rust maps; these are
//! the ports of the compiled entries.

use crate::compiler::lcnf::compiler_m::throw_error;
use lean_containers::hash_map::HashMapExt;
use lean_containers::key::Key;
use lean_containers::phash_map::PersistentHashMapExt;
use lean_containers::tree_map::TreeMapExt;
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
                    |a: &FVarId, b: &FVarId| lean_containers::name::quick_cmp(a.name(), b.name()),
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

    pub fn mark_simplified(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::mark_simplified(s);
        Ok(())
    }

    pub fn inc_visited(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::inc_visited(s);
        Ok(())
    }

    pub fn inc_inline(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::inc_inline(s);
        Ok(())
    }

    pub fn inc_inline_local(s: &mut LcnfSimpM<'_>) -> Res<()> {
        super::inc_inline_local(s);
        Ok(())
    }

    pub fn add_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: FVarId) -> Res<()> {
        super::add_must_inline(s, &fvar_id);
        Ok(())
    }

    pub fn add_fun_occ(s: &mut LcnfSimpM<'_>, fvar_id: FVarId) -> Res<()> {
        super::add_fun_occ(s, &fvar_id);
        Ok(())
    }

    pub fn add_fun_ho_occ(s: &mut LcnfSimpM<'_>, fvar_id: FVarId) -> Res<()> {
        super::add_fun_ho_occ(s, &fvar_id);
        Ok(())
    }

    pub fn update_fun_decl_info(s: &mut LcnfSimpM<'_>, code: Code, must_inline: bool) -> Res<()> {
        super::update_fun_decl_info(s, &code, must_inline)
    }

    pub fn with_inlining(
        s: &mut LcnfSimpM<'_>,
        value: LetValue,
        recursive: bool,
        x: Obj,
    ) -> Res<Obj> {
        super::with_inlining(s, &value, recursive, &x)
    }

    pub fn with_inlining_check(
        s: &mut LcnfSimpM<'_>,
        recursive: bool,
        decl_name: Name,
    ) -> Res<Nat> {
        super::with_inlining_check(s, recursive, &decl_name)
    }

    pub fn with_inc_rec_depth(s: &mut LcnfSimpM<'_>, x: Obj) -> Res<Obj> {
        super::with_inc_rec_depth(s, &x)
    }

    pub fn throw_max_rec_depth(s: &mut LcnfSimpM<'_>) -> Res<Obj> {
        super::throw_max_rec_depth(s)
    }

    pub fn with_add_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: FVarId, x: Obj) -> Res<Obj> {
        super::with_add_must_inline(s, &fvar_id, &x)
    }

    pub fn is_once_or_must_inline(s: &mut LcnfSimpM<'_>, fvar_id: &FVarId) -> Res<bool> {
        Ok(super::is_once_or_must_inline(s, fvar_id))
    }

    pub fn is_small(s: &mut LcnfSimpM<'_>, code: &Code) -> Res<bool> {
        super::is_small(s, code)
    }

    pub fn should_inline_local(s: &mut LcnfSimpM<'_>, decl: &FunDecl) -> Res<bool> {
        super::should_inline_local(s, decl)
    }

    pub fn beta_reduce(
        s: &mut LcnfSimpM<'_>,
        params: &LArray<Param>,
        code: Code,
        args: LArray<Arg>,
        must_inline: bool,
    ) -> Res<Code> {
        super::beta_reduce(s, params, &code, &args, must_inline)
    }

    pub fn erase_let_decl(s: &mut LcnfSimpM<'_>, decl: &LetDecl) -> Res<()> {
        super::erase_let_decl(s, decl)
    }

    pub fn erase_fun_decl(s: &mut LcnfSimpM<'_>, decl: &FunDecl) -> Res<()> {
        super::erase_fun_decl(s, decl)
    }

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
    pub fn inst_monad_fvar_subst_simp_m_pure_false() -> lean_obj::Obj {
        inst_paps::get_subst().into_obj()
    }

    /// `instMonadFVarSubstSimpMPureFalse._lam_0`: `getSubst`, `return (← get).subst`.
    pub fn get_subst_lam(s: &mut LcnfSimpM<'_>) -> Res<lean_obj::Obj> {
        Ok(s.with_state(|st| st.subst().clone()))
    }

    /// `instMonadFVarSubstStateSimpMPure`: its `modifySubst` (a closed term; a one-method class).
    pub fn inst_monad_fvar_subst_state_simp_m_pure() -> lean_obj::Obj {
        inst_paps::modify_subst().into_obj()
    }

    /// `instMonadFVarSubstStateSimpMPure._lam_0 f`: `modifySubst f`,
    /// `modify fun s => { s with subst := f s.subst }`.
    pub fn modify_subst_lam(s: &mut LcnfSimpM<'_>, f: lean_obj::Obj) -> Res<lean_obj::Obj> {
        s.state().update(|st| {
            let v = lean_obj::closure::Closure::cast_ref(&f).apply1(st.subst().clone());
            st.with_subst(v)
        });
        Ok(lean_obj::Obj::boxed(0))
    }
}
