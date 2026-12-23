//! Port of `Lean.Compiler.LCNF.ResetReuse` (`src/Lean/Compiler/LCNF/ResetReuse.lean`): `reset`/
//! `reuse` pairs where a constructor cell dies before a compatible allocation (the `R`, `D` and
//! `S` functions of "Counting Immutable Beans"). The context's sets are Rust data (spec 023 FR71);
//! the pass structure stays Lean's.

use crate::compiler::lcnf::basic::FKey;
use crate::compiler::lcnf::impure::lcnf_m::{
    code_update_alts, code_update_cont, code_update_jp, fun_decl_update, let_decl_update,
    map_alts_code,
};
use crate::compiler::lcnf::impure::propagate_borrow::{
    decl_analyze_propagated_borrows, decl_apply_ownedness,
};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    AltView, ArgView, Code, CodeDecl, CodeDeclView, CodeView, CtorInfo, Decl, DeclApi, DeclValue,
    DeclValueView, FunDeclApi, LetDecl, LetValue, LetValueView, ParamApi, Purity, SignatureApi,
};
use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi;
use lean_types::lean::compiler::lcnf::propagate_borrow::Ownedness;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId};
use lean_types::lean_std::data::hash_map::basic::HashMap as LHashMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, ListApi, OptionApi};
use rustc_hash::FxHashSet;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::name::quick_cmp;

type Res<T> = Result<T, Exception>;
const IMPURE: u8 = Purity::Impure as u8;

crate::static_name! {
    TOBJ_N = "tobj";
}

/// `ReuseM`'s `Context`.
struct Ctx<'o> {
    already_found: FxHashSet<FKey>,
    relaxed_reuse: bool,
    ownedness: &'o LHashMap<FVarId, Boxed<Ownedness>>,
}

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    quick_cmp(a.name(), b.name())
}

/// `{ x }` as an `FVarIdSet`.
fn singleton(x: &FVarId) -> TreeSet<FVarId> {
    TreeSet::<FVarId>::empty().insert(fvar_cmp, x.clone())
}

/// `Name.getPrefix`.
fn get_prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
        _ => Name::anonymous(),
    }
}

/// `Lean.Compiler.LCNF.mayReuse`.
fn may_reuse(ctx: &Ctx<'_>, c1: &CtorInfo, c2: &CtorInfo) -> bool {
    let (a, b) = (c1.view(), c2.view());
    a.size == b.size
        && a.usize == b.usize
        && a.ssize == b.ssize
        && (ctx.relaxed_reuse || get_prefix(a.name) == get_prefix(b.name))
}

/// `Lean.Compiler.LCNF.S`: `reset`/`reuse` of `x`'s cell in `c` (where `x` is dead).
fn s(m: &mut CompilerM<'_>, ctx: &Ctx<'_>, x: &FVarId, info: &CtorInfo, c: &Code) -> Res<Code> {
    let w = crate::compiler::lcnf::impure::lcnf_m::mk_fresh_fvar_id(m);
    let (c, changed) = s_go(m, ctx, &w, info, c)?;
    if changed {
        let binder = crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(
            m,
            Name::str(Name::anonymous(), lean_obj::LString::new("_x")),
        )?;
        let decl = LetDecl::mk(
            w,
            binder,
            Expr::r#const(TOBJ_N.get().clone(), List::nil()),
            LetValue::reset(info.view().size.clone(), x.clone()),
        );
        crate::compiler::lcnf::lctx_store::add_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            decl.clone(),
        );
        Ok(Code::r#let(decl, c))
    } else {
        Ok(c)
    }
}

/// `S.go`.
fn s_go(
    m: &mut CompilerM<'_>,
    ctx: &Ctx<'_>,
    w: &FVarId,
    info: &CtorInfo,
    c: &Code,
) -> Res<(Code, bool)> {
    match c.view() {
        CodeView::Let { decl, k } => {
            if let LetValueView::Ctor { i: info2, args } = decl.value().view() {
                if may_reuse(ctx, info, info2) {
                    let update = info.view().cidx != info2.view().cidx;
                    let d = let_decl_update(
                        m,
                        decl,
                        decl.r#type().clone(),
                        LetValue::reuse(w.clone(), info2.clone(), update, args.clone()),
                    );
                    return Ok((Code::r#let(d, k.clone()), true));
                }
            }
            let (k, changed) = s_go(m, ctx, w, info, k)?;
            Ok((code_update_cont(c, k), changed))
        }
        CodeView::Jp { decl, k } => {
            let (value, changed) = s_go(m, ctx, w, info, decl.value())?;
            if changed {
                let d =
                    fun_decl_update(m, decl, decl.r#type().clone(), decl.params().clone(), value);
                Ok((code_update_jp(c, d, k.clone()), true))
            } else {
                let (k, changed) = s_go(m, ctx, w, info, k)?;
                Ok((code_update_cont(c, k), changed))
            }
        }
        CodeView::Cases { cases } => {
            let mut any = false;
            let alts = map_alts_code(m, cases.view().alts, |m, code| {
                let (code, changed) = s_go(m, ctx, w, info, code)?;
                any |= changed;
                Ok(code)
            })?;
            Ok((code_update_alts(c, alts), any))
        }
        CodeView::Sset { k, .. } | CodeView::Uset { k, .. } => {
            let (k, changed) = s_go(m, ctx, w, info, k)?;
            Ok((code_update_cont(c, k), changed))
        }
        CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => {
            Ok((c.clone(), false))
        }
        _ => {
            crate::compiler::unreachable_unit(
                "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.S.go",
                "Lean.Compiler.LCNF.ResetReuse",
                125,
                61,
            );
            Ok((default_impure_code(), false))
        }
    }
}

/// `Lean.Compiler.LCNF.isCtorUsing`.
fn is_ctor_using(instr: &CodeDecl, x: &FVarId) -> bool {
    match instr.view() {
        CodeDeclView::Let { decl } => match decl.value().view() {
            LetValueView::Ctor { args, .. } => {
                let set = singleton(x);
                args.iter().any(|a| {
                    crate::compiler::lcnf::depends_on::entries::arg_depends_on(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        a,
                        &set,
                    )
                })
            }
            _ => false,
        },
        _ => false,
    }
}

/// `Lean.Compiler.LCNF.UseClassification`.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    OwnedArg,
    Other,
    None,
}

/// `Lean.Compiler.LCNF.classifyUse`.
fn classify_use(m: &mut CompilerM<'_>, instr: &CodeDecl, x: &FVarId) -> Res<Use> {
    let set = singleton(x);
    if let CodeDeclView::Let { decl } = instr.view() {
        match decl.value().view() {
            LetValueView::Fap { r#fn, args } => {
                if let Some(sig) = crate::compiler::lcnf::phase_ext::get_impure_signature(
                    m.inner_mut(),
                    r#fn.clone(),
                )?
                .get()
                .cloned()
                {
                    let mut result = Use::None;
                    for (a, p) in args.iter().zip(sig.params().iter()) {
                        if let ArgView::Fvar { fvar_id } = a.view() {
                            if fvar_id == x {
                                result = match (result, p.borrow()) {
                                    (Use::OwnedArg, true) => Use::Other,
                                    (Use::OwnedArg, false) => Use::OwnedArg,
                                    (Use::Other, _) => Use::Other,
                                    (Use::None, true) => Use::Other,
                                    (Use::None, false) => Use::OwnedArg,
                                };
                            }
                        }
                    }
                    return Ok(result);
                }
                return Ok(
                    if crate::compiler::lcnf::depends_on::entries::let_value_depends_on(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        decl.value(),
                        &set,
                    ) {
                        Use::OwnedArg
                    } else {
                        Use::None
                    },
                );
            }
            LetValueView::Pap { .. } | LetValueView::Fvar { .. } => {
                return Ok(
                    if crate::compiler::lcnf::depends_on::entries::let_value_depends_on(
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                        decl.value(),
                        &set,
                    ) {
                        Use::OwnedArg
                    } else {
                        Use::None
                    },
                );
            }
            _ => {}
        }
    }
    Ok(
        if crate::compiler::lcnf::depends_on::entries::code_decl_depends_on(
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
            instr,
            &set,
        ) {
            Use::Other
        } else {
            Use::None
        },
    )
}

/// `Lean.Compiler.LCNF.D`: `S` after the points where `x` dies in `c`.
fn d(m: &mut CompilerM<'_>, ctx: &Ctx<'_>, x: &FVarId, info: &CtorInfo, c: &Code) -> Res<Code> {
    let (c, alive) = d_go(m, ctx, x, info, c)?;
    if alive { Ok(c) } else { s(m, ctx, x, info, &c) }
}

/// `D.go`: the new code, and whether `x` is live anywhere in `c`.
fn d_go(
    m: &mut CompilerM<'_>,
    ctx: &Ctx<'_>,
    x: &FVarId,
    info: &CtorInfo,
    c: &Code,
) -> Res<(Code, bool)> {
    match c.view() {
        CodeView::Cases { cases } => {
            if crate::compiler::lcnf::live_vars::entries::code_is_fvar_live_in(
                m,
                c.clone(),
                x.clone(),
            )? {
                let alts = map_alts_code(m, cases.view().alts, |m, code| d(m, ctx, x, info, code))?;
                Ok((code_update_alts(c, alts), true))
            } else {
                Ok((c.clone(), false))
            }
        }
        CodeView::Jp { decl, k } => {
            let (k, found) = d_go(m, ctx, x, info, k)?;
            let (value, _) = d_go(m, ctx, x, info, decl.value())?;
            let dcl = fun_decl_update(m, decl, decl.r#type().clone(), decl.params().clone(), value);
            Ok((code_update_jp(c, dcl, k), found))
        }
        CodeView::Let { k, .. } | CodeView::Sset { k, .. } | CodeView::Uset { k, .. } => {
            let instr = crate::compiler::lcnf::basic_ports::entries::code_to_code_decl_x21(
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(IMPURE),
                c,
            );
            if is_ctor_using(&instr, x) {
                return Ok((c.clone(), true));
            }
            let (k, found) = d_go(m, ctx, x, info, k)?;
            if found {
                return Ok((code_update_cont(c, k), true));
            }
            match classify_use(m, &instr, x)? {
                Use::OwnedArg => Ok((code_update_cont(c, k), true)),
                Use::Other => {
                    let k = s(m, ctx, x, info, &k)?;
                    Ok((code_update_cont(c, k), true))
                }
                Use::None => Ok((code_update_cont(c, k), false)),
            }
        }
        CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => {
            let live = crate::compiler::lcnf::live_vars::entries::code_is_fvar_live_in(
                m,
                c.clone(),
                x.clone(),
            )?;
            Ok((c.clone(), live))
        }
        _ => {
            crate::compiler::unreachable_unit(
                "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.D.go",
                "Lean.Compiler.LCNF.ResetReuse",
                247,
                61,
            );
            Ok((default_impure_code(), false))
        }
    }
}

/// `Code .impure`'s `default`.
fn default_impure_code() -> Code {
    crate::compiler::lcnf::basic_ports::entries::default_code(
        lean_types::lean::compiler::lcnf::basic::Purity::Impure,
    )
}

/// `Lean.Compiler.LCNF.Code.insertResetReuse` (`R`).
fn insert_reset_reuse(m: &mut CompilerM<'_>, ctx: &mut Ctx<'_>, c: &Code) -> Res<Code> {
    match c.view() {
        CodeView::Cases { cases } => {
            let cv = cases.view();
            let already_found = ctx.already_found.contains(&FKey(cv.discr.clone()));
            let borrowed = ctx
                .ownedness
                .get(cv.discr)
                .map(|o| o.get())
                .unwrap_or(Ownedness::Bot)
                == Ownedness::Borrow;
            let inserted = ctx.already_found.insert(FKey(cv.discr.clone()));
            let mut out = Vec::with_capacity(cv.alts.len());
            let mut r = Ok(());
            for alt in cv.alts.iter() {
                let step = (|| -> Res<lean_types::lean::compiler::lcnf::basic::Alt> {
                    let alts1 =
                        map_alts_code(m, &LArray::from_vec(vec![alt.clone()]), |m, code| {
                            insert_reset_reuse(m, ctx, code)
                        })?;
                    let alt = alts1.get(0).cloned().expect("one alternative");
                    match alt.view() {
                        AltView::CtorAlt { info, code } => {
                            let iv = info.view();
                            let scalar =
                                iv.size.is_zero() && iv.usize.is_zero() && iv.ssize.is_zero();
                            if scalar || already_found || borrowed {
                                Ok(alt.clone())
                            } else {
                                let k = d(m, ctx, cv.discr, info, code)?;
                                Ok(if k.as_obj().ptr_eq(code.as_obj()) {
                                    alt.clone()
                                } else {
                                    lean_types::lean::compiler::lcnf::basic::Alt::ctor_alt(
                                        info.clone(),
                                        k,
                                    )
                                })
                            }
                        }
                        _ => Ok(alt.clone()),
                    }
                })();
                match step {
                    Ok(a) => out.push(a),
                    Err(e) => {
                        r = Err(e);
                        break;
                    }
                }
            }
            if inserted {
                ctx.already_found.remove(&FKey(cv.discr.clone()));
            }
            r?;
            // `cs.alts.mapM`: a new array (no `ptrEq` check), so `updateAlts!` rebuilds.
            Ok(code_update_alts(c, LArray::from_vec(out)))
        }
        CodeView::Jp { decl, k } => {
            let value = insert_reset_reuse(m, ctx, decl.value())?;
            let dcl = fun_decl_update(m, decl, decl.r#type().clone(), decl.params().clone(), value);
            let k = insert_reset_reuse(m, ctx, k)?;
            Ok(code_update_jp(c, dcl, k))
        }
        CodeView::Let { k, .. } | CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => {
            let k = insert_reset_reuse(m, ctx, k)?;
            Ok(code_update_cont(c, k))
        }
        CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => Ok(c.clone()),
        _ => {
            crate::compiler::unreachable_unit(
                "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.Code.insertResetReuse",
                "Lean.Compiler.LCNF.ResetReuse",
                281,
                59,
            );
            Ok(default_impure_code())
        }
    }
}

/// `Decl.insertResetReuseCore.collectResets`: the variables already `reset` in `c`.
fn collect_resets(c: &Code, s: &mut FxHashSet<FKey>) {
    let mut c = c;
    loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                if let LetValueView::Reset { var, .. } = decl.value().view() {
                    s.insert(FKey(var.clone()));
                }
                c = k;
            }
            CodeView::Uset { k, .. } | CodeView::Sset { k, .. } => c = k,
            CodeView::Jp { decl, k } => {
                collect_resets(decl.value(), s);
                c = k;
            }
            CodeView::Cases { cases } => {
                for alt in cases.view().alts.iter() {
                    collect_resets(crate::compiler::lcnf::impure::emit_util::alt_code(alt), s);
                }
                return;
            }
            CodeView::Return { .. } | CodeView::Jmp { .. } | CodeView::Unreach { .. } => return,
            _ => {
                crate::compiler::unreachable_unit(
                    "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.Decl.insertResetReuseCore.collectResets",
                    "Lean.Compiler.LCNF.ResetReuse",
                    304,
                    61,
                );
                return;
            }
        }
    }
}

/// `Lean.Compiler.LCNF.Decl.insertResetReuseCore`.
fn insert_reset_reuse_core(
    m: &mut CompilerM<'_>,
    relaxed: bool,
    ownedness: &LHashMap<FVarId, Boxed<Ownedness>>,
    decl: Decl,
) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => {
            let mut already_found = FxHashSet::default();
            if relaxed {
                collect_resets(code, &mut already_found);
            }
            let mut ctx = Ctx {
                already_found,
                relaxed_reuse: relaxed,
                ownedness,
            };
            DeclValue::code(insert_reset_reuse(m, &mut ctx, code)?)
        }
        _ => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

/// `Lean.Compiler.LCNF.Decl.insertResetReuse`: twice, first between cells of the same
/// constructor, then between compatible layouts.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.Decl.insertResetReuse",
    boxed
)]
pub fn decl_insert_reset_reuse(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    if !m.ctx().config().reset_reuse() {
        return Ok(decl);
    }
    let ownedness = decl_analyze_propagated_borrows(m, &decl)?;
    let decl = decl_apply_ownedness(m, decl, ownedness.clone())?;
    let decl = insert_reset_reuse_core(m, false, &ownedness, decl)?;
    insert_reset_reuse_core(m, true, &ownedness, decl)
}

#[allow(dead_code)]
fn _unused(_: Nat) {}

/// `def insertResetReuse : Pass := Pass.mkPerDeclaration `resetReuse .impure Decl.insertResetReuse 0` (own constant, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.insertResetReuse",
    module = "Lean.Compiler.LCNF.ResetReuse"
)]
pub fn insert_reset_reuse_pass() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    static PASS: lean_obj::LeanLazy<lean_types::lean::compiler::lcnf::pass_manager::Pass> =
        lean_obj::LeanLazy::new(|| {
            crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
                crate::core::rt::names::name(&["resetReuse"]),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::Impure,
                lean_obj::Value::into_obj(insert_reset_reuse_pass_run()),
                lean_obj::Nat::from_u64(0),
            )
        });
    PASS.get().clone()
}

lean_obj::import! {
    pap fn insert_reset_reuse_pass_run() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_ResetReuse_0__Lean_Compiler_LCNF_Decl_insertResetReuse___boxed" / 6;
}

/// `builtin_initialize registerTraceClass `Compiler.resetReuse (inherited := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.ResetReuse.2506150707._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[("Compiler.resetReuse", true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "ResetReuse"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            2506150707,
            2,
        ),
    )
}
