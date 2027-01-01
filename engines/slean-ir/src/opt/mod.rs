//! Whole-program and module-level IR optimization passes (`wip/multi-version-rc-layout`).
//!
//! Organized cleanly under `engines/slean-ir/src/opt/` to stay disjoint from Cranelift lowering
//! (`jit/mod.rs`, `jit/ops.rs`) and calling-convention work (`conv/`):
//! - [`rc_opt`]: `isShared` constant folding after an `inc`, and reference counts that cancel within
//!   a function.

pub mod early;
pub mod held_more;
pub mod judged;
pub mod known;
pub mod loops;
pub mod own;
pub mod rc_opt;
pub mod reuse;
pub mod slot;
pub mod take;

use crate::code::{FxMap, FxSet};
use judged::Judged;
use std::sync::Arc;

use crate::code::{Code, FnId, name_of};
use crate::interp::Env;
use crate::jit::JitEnv;
use crate::name::Name;
use crate::rename::Numbers;
use crate::types::{
    Arg, Decl, Expr, FnBody, Instr, JoinPointId, LitObj, LitVal, Nat, Param, Signature, Terminal,
    VarId,
};

/// A `JitEnv` with the declarations the passes over a module made or rewrote (such as the copies
/// `<f>._slean_spec_<i>.<closure>`, spec 046 FR7) in front of `base`'s.
pub struct OverlayEnv {
    base: Arc<dyn JitEnv>,
    extra: FxMap<Name, Judged>,
}

impl OverlayEnv {
    pub fn new(base: Arc<dyn JitEnv>, extra: FxMap<Name, Judged>) -> Self {
        Self { base, extra }
    }
}

impl Env for OverlayEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        if self.extra.contains_key(name_of(f)) {
            return None;
        }
        self.base.code(f)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        self.base.symbol_stem(f)
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        if self.extra.contains_key(f) {
            return None;
        }
        self.base.export_name(f)
    }

    fn stock_links(&self, f: &Name) -> bool {
        !self.extra.contains_key(f) && self.base.stock_links(f)
    }

    fn is_look(&self, f: &Name) -> bool {
        self.base.is_look(f)
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        if self.extra.contains_key(f) {
            return false;
        }
        self.base.has_init_attr(f)
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        if self.extra.contains_key(f) {
            return None;
        }
        self.base.regular_init_fn_name(f)
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        if self.extra.contains_key(f) {
            return None;
        }
        self.base.sorry_dep(f)
    }

    fn main_returns_uint32(&self) -> bool {
        self.base.main_returns_uint32()
    }

    fn identity(&self) -> (usize, usize) {
        self.base.identity()
    }

    fn closure_ctx(&self) -> (crate::abi::Obj, crate::abi::Obj) {
        self.base.closure_ctx()
    }
}

impl JitEnv for OverlayEnv {
    fn declared_in(&self, f: &Name) -> Option<Name> {
        (!self.extra.contains_key(f)).then(|| self.base.declared_in(f))?
    }

    fn is_closed_term(&self, f: &Name) -> bool {
        self.base.is_closed_term(f)
    }

    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        if let Some(d) = self.extra.get(f) {
            return Some(d.decl().clone());
        }
        self.base.body(f)
    }

    fn signature(&self, f: &Name) -> Option<Signature> {
        if let Some(d) = self.extra.get(f) {
            return Some(Signature::new(d.decl().clone(), |_| false));
        }
        self.base.signature(f)
    }
}

/// The variable each of `params` is when they are given `args`. An erased argument is `box(0)` in a
/// variable of its own, added to `out`, as Lean's C passes it: the parameter may be used where an
/// instruction takes a variable (`inc`, `dec`, a projection), which an [`Arg::Erased`] is not.
pub(crate) fn bind_args(
    params: &[Param],
    args: &[Arg],
    numbers: &mut Numbers,
    out: &mut Vec<Instr>,
) -> Vec<(VarId, VarId)> {
    let bound = params.iter().zip(args).map(|(p, a)| match a {
        Arg::Var(v) => (p.x, *v),
        Arg::Erased => {
            let zero = numbers.var();
            out.push(Instr::Vdecl(zero, p.ty.clone(), BOXED_ZERO));
            (p.x, zero)
        }
    });
    bound.collect()
}

/// What an erased value is in compiled code: `box(0)`.
pub(crate) const BOXED_ZERO: Expr = Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0));

/// Structural IR scope verifier: checks that every `VarId` referenced in `body` is defined either
/// in `params` or in a dominating `Instr::Vdecl` / `Instr::Jdecl` param, and every `Terminal::Jmp`
/// targets a dominating `Instr::Jdecl`. Returns `Err(bad_var)` on the first undefined `VarId` (or
/// `Err(u32::MAX)` on an undefined `JoinPointId`).
pub fn verify_vars_defined(params: &[Param], body: &FnBody) -> Result<(), VarId> {
    let mut vars: FxSet<VarId> = params.iter().map(|p| p.x).collect();
    let mut jps: FxSet<JoinPointId> = FxSet::default();
    verify_body_go(body, &mut vars, &mut jps)
}

fn check_var(v: VarId, vars: &FxSet<VarId>) -> Result<(), VarId> {
    if vars.contains(&v) { Ok(()) } else { Err(v) }
}

fn check_args(args: &[Arg], vars: &FxSet<VarId>) -> Result<(), VarId> {
    for a in args {
        if let Arg::Var(v) = a {
            check_var(*v, vars)?;
        }
    }
    Ok(())
}

fn verify_body_go(
    b: &FnBody,
    vars: &mut FxSet<VarId>,
    jps: &mut FxSet<JoinPointId>,
) -> Result<(), VarId> {
    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, _, e) => {
                match e {
                    Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => check_args(a, vars)?,
                    Expr::Reuse(p, _, _, a) | Expr::Ap(p, a) => {
                        check_var(*p, vars)?;
                        check_args(a, vars)?;
                    }
                    Expr::Reset(_, p)
                    | Expr::Proj(_, p)
                    | Expr::UProj(_, p)
                    | Expr::SProj(_, _, p)
                    | Expr::Box(_, p)
                    | Expr::Unbox(p)
                    | Expr::IsShared(p) => check_var(*p, vars)?,
                    Expr::Lit(..) => {}
                }
                vars.insert(*x);
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut jvars = vars.clone();
                let mut jjps = jps.clone();
                for p in ps {
                    jvars.insert(p.x);
                }
                verify_body_go(jb, &mut jvars, &mut jjps)?;
                jps.insert(*j);
            }
            Instr::Set(x, _, a) => {
                check_var(*x, vars)?;
                if let Arg::Var(v) = a {
                    check_var(*v, vars)?;
                }
            }
            Instr::SetTag(x, _) | Instr::Del(x) | Instr::Inc { x, .. } | Instr::Dec { x, .. } => {
                check_var(*x, vars)?;
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                check_var(*x, vars)?;
                check_var(*y, vars)?;
            }
        }
    }
    match &b.term {
        Terminal::Ret(a) => {
            if let Arg::Var(v) = a {
                check_var(*v, vars)?;
            }
            Ok(())
        }
        Terminal::Jmp(j, a) => {
            if !jps.contains(j) {
                return Err(u32::MAX);
            }
            check_args(a, vars)
        }
        Terminal::Case { x, alts, .. } => {
            check_var(*x, vars)?;
            for a in alts {
                let mut cv = vars.clone();
                let mut cj = jps.clone();
                verify_body_go(a.body(), &mut cv, &mut cj)?;
            }
            Ok(())
        }
        Terminal::Unreachable => Ok(()),
    }
}
