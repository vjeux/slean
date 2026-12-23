//! Port of `Lean.Compiler.LCNF.CoalesceRC` (`src/Lean/Compiler/LCNF/CoalesceRC.lean`): the
//! `inc`s of a variable in a basic block merged into its first one, its `dec`s into its last one.
//! The pass structure stays Lean's; the counts are Rust data (spec 023 FR71).

use crate::compiler::lcnf::impure::lcnf_m::{
    code_update_alts, code_update_cont, code_update_jp, fun_decl_update, map_alts_code,
};
use lean_obj::{Nat, Obj};
use lean_types::lean::compiler::lcnf::basic::{
    Code, CodeApi, CodeView, Decl, DeclApi, DeclValue, DeclValueView, FunDeclApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap as HashMap, FxHashSet as HashSet};

type Res<T> = Result<T, Exception>;

/// `CoalesceRC`'s `State`.
#[derive(Default)]
struct State {
    inc_total: HashMap<FVarId, Nat>,
    dec_total: HashMap<FVarId, Nat>,
    inc_accum: HashMap<FVarId, Nat>,
    dec_placed: HashSet<FVarId>,
}

fn add(map: &mut HashMap<FVarId, Nat>, f: &FVarId, n: &Nat) {
    let v = map.get(f).cloned().unwrap_or_else(|| Nat::small(0)).add(n);
    map.insert(f.clone(), v);
}

fn get(map: &HashMap<FVarId, Nat>, f: &FVarId) -> Nat {
    match map.get(f) {
        Some(v) => v.clone(),
        None => crate::compiler_ir::hash_map_get_bang_missing(Nat::small(0)),
    }
}

/// `Code.coalesceRC.go`.
fn go(m: &mut CompilerM<'_>, s: &mut State, code: &Code) -> Res<Code> {
    match code.view() {
        CodeView::Inc {
            fvar_id,
            n,
            check,
            persistent,
            k,
        } => {
            add(&mut s.inc_total, fvar_id, n);
            let k = go(m, s, k)?;
            add(&mut s.inc_accum, fvar_id, n);
            let total = get(&s.inc_total, fvar_id);
            if get(&s.inc_accum, fvar_id) == total {
                Ok(Code::inc(fvar_id.clone(), total, check, persistent, k))
            } else {
                Ok(k)
            }
        }
        CodeView::Dec {
            fvar_id,
            n,
            check,
            persistent,
            objs_q,
            k,
        } => {
            add(&mut s.dec_total, fvar_id, n);
            let k = go(m, s, k)?;
            if !s.dec_placed.contains(fvar_id) {
                s.dec_placed.insert(fvar_id.clone());
                Ok(Code::dec(
                    fvar_id.clone(),
                    get(&s.dec_total, fvar_id),
                    check,
                    persistent,
                    objs_q.clone(),
                    k,
                ))
            } else {
                Ok(k)
            }
        }
        CodeView::Jp { decl, k } => {
            let value = code_coalesce_rc(m, decl.value())?;
            let decl =
                fun_decl_update(m, decl, decl.r#type().clone(), decl.params().clone(), value);
            let k = go(m, s, k)?;
            Ok(code_update_jp(code, decl, k))
        }
        CodeView::Cases { cases } => {
            let alts = map_alts_code(m, cases.view().alts, |m, c| code_coalesce_rc(m, c))?;
            Ok(code_update_alts(code, alts))
        }
        CodeView::Let { k, .. }
        | CodeView::Del { k, .. }
        | CodeView::Oset { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::SetTag { k, .. } => {
            let k = go(m, s, k)?;
            Ok(code_update_cont(code, k))
        }
        _ => Ok(code.clone()),
    }
}

/// `Lean.Compiler.LCNF.Code.coalesceRC`.
pub fn code_coalesce_rc(m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
    go(m, &mut State::default(), code)
}

/// `Lean.Compiler.LCNF.Code.coalesceRC` (owned code).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.CoalesceRC.0.Lean.Compiler.LCNF.Code.coalesceRC",
    boxed
)]
pub fn code_coalesce_rc_entry(m: &mut CompilerM<'_>, code: Code) -> Res<Code> {
    code_coalesce_rc(m, &code)
}

/// `Lean.Compiler.LCNF.Decl.coalesceRC`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.CoalesceRC.0.Lean.Compiler.LCNF.Decl.coalesceRC",
    boxed
)]
pub fn decl_coalesce_rc(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(code_coalesce_rc(m, code)?),
        _ => decl.value().clone(),
    };
    Ok(decl.with_value(value))
}

#[allow(dead_code)]
fn _unused(_: Obj) {}

/// `def coalesceRC : Pass := .mkPerDeclaration `coalesceRc .impure Decl.coalesceRC` (own constant, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.coalesceRC",
    module = "Lean.Compiler.LCNF.CoalesceRC"
)]
pub fn coalesce_rc_pass() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    static PASS: lean_obj::LeanLazy<lean_types::lean::compiler::lcnf::pass_manager::Pass> =
        lean_obj::LeanLazy::new(|| {
            crate::compiler::lcnf::pass_manager::pass_entries::mk_per_declaration(
                crate::core::rt::names::name(&["coalesceRc"]),
                lean_types::lean::compiler::lcnf::compiler_m::Phase::Impure,
                lean_obj::Value::into_obj(coalesce_rc_pass_run()),
                lean_obj::Nat::from_u64(0),
            )
        });
    PASS.get().clone()
}

lean_obj::import! {
    pap fn coalesce_rc_pass_run() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_CoalesceRC_0__Lean_Compiler_LCNF_Decl_coalesceRC___boxed" / 6;
}

/// `builtin_initialize registerTraceClass `Compiler.coalesceRc (inherited := true)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.CoalesceRC.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.CoalesceRC.3124848603._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::core::rt::trace::register_trace_classes(
        &[(name!("Compiler.coalesceRc"), true)],
        crate::core::rt::names::hygienic_private_name(
            &["Lean", "Compiler", "LCNF", "CoalesceRC"],
            &["Lean", "Compiler", "LCNF", "initFn"],
            3124848603,
            2,
        ),
    )
}
