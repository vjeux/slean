//! Whole-program and module-level IR optimization passes (`wip/multi-version-rc-layout`).
//!
//! Organized cleanly under `engines/slean-ir/src/opt/` to stay disjoint from Cranelift lowering
//! (`jit/mod.rs`, `jit/ops.rs`) and calling-convention work (`conv/`):
//! - [`rc_opt`]: whole-program `Task`-freeness (single-threaded RC lowering), interprocedural
//!   static uniqueness (`ShallowUnique` + `UniqueFields`) + `_uniq` specialization, `isShared`
//!   constant folding, intraprocedural RC cancellation, `proj+inc+dec -> del` fusion, and
//!   same-size `del -> reuse` in-place mutation.

pub mod cross_inline;
pub mod flat_layout;
pub mod rc_opt;

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::code::{Code, FnId, name_of};
use crate::interp::Env;
use crate::jit::JitEnv;
use crate::name::Name;
use crate::types::{Alt, Arg, Decl, Expr, FnBody, Instr, JoinPointId, Param, Terminal, VarId};

/// A lightweight `JitEnv` overlay that exposes module-local specialized clones (such as
/// `<f>._slean_uniq`) to `Jit::callee` without mutating the underlying `FileEnv`.
pub struct OverlayEnv {
    base: Arc<dyn JitEnv>,
    extra: HashMap<Name, Arc<Decl>>,
}

impl OverlayEnv {
    pub fn new(base: Arc<dyn JitEnv>, extra: HashMap<Name, Arc<Decl>>) -> Self {
        Self { base, extra }
    }
}

impl Env for OverlayEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        if self.extra.contains_key(&name_of(f)) {
            return None;
        }
        self.base.code(f)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        if self.extra.contains_key(f) {
            let suffix = f.last_str().unwrap_or("_slean_opt");
            return format!("{}{}", self.base.symbol_stem(&f.prefix()), suffix);
        }
        self.base.symbol_stem(f)
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        if self.extra.contains_key(f) {
            return None;
        }
        self.base.export_name(f)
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
    fn decl(&self, f: &Name) -> Option<Arc<Decl>> {
        if let Some(d) = self.extra.get(f) {
            return Some(d.clone());
        }
        self.base.decl(f)
    }

    fn jitted(&self, f: &Name) -> Option<usize> {
        if self.extra.contains_key(f) {
            return None;
        }
        self.base.jitted(f)
    }

    fn facts(&self, f: &Name) -> Option<Arc<crate::facts::DeclFacts>> {
        if self.extra.contains_key(f) {
            return None;
        }
        self.base.facts(f)
    }
}

/// Clones a `Decl::Fdecl` under a fresh local symbol name `new_name`, optionally renaming self-calls
/// from `old_name` to `new_name` and/or remapping a subset of callees via `call_remap`.
///
/// Designed as a clean shared helper usable by uniqueness specialization (`_uniq`), constant/tag
/// cloning, and calling-convention specialization.
pub fn clone_decl(decl: &Decl, new_name: Name, call_remap: &HashMap<Name, Name>) -> Option<Decl> {
    let Decl::Fdecl {
        params,
        ty,
        body,
        info,
        ..
    } = decl
    else {
        return None;
    };
    let body = remap_calls(body, call_remap);
    Some(Decl::Fdecl {
        name: new_name,
        params: params.clone(),
        ty: ty.clone(),
        body,
        info: info.clone(),
    })
}

/// Rewrites every direct `Expr::Fap(f, args)` in `b` whose `f` appears in `remap` to its mapped
/// target name. Partial applications (`Expr::Pap`) keep the original exported function so closure
/// ABI and equality are preserved.
pub fn remap_calls(b: &FnBody, remap: &HashMap<Name, Name>) -> FnBody {
    if remap.is_empty() {
        return b.clone();
    }
    let instrs = b
        .instrs
        .iter()
        .map(|i| match i {
            Instr::Vdecl(x, ty, Expr::Fap(f, args)) => {
                let target = remap.get(f).cloned().unwrap_or_else(|| f.clone());
                Instr::Vdecl(*x, ty.clone(), Expr::Fap(target, args.clone()))
            }
            Instr::Jdecl(j, ps, jb) => Instr::Jdecl(*j, ps.clone(), remap_calls(jb, remap)),
            other => other.clone(),
        })
        .collect();
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), remap_calls(ab, remap)),
                    Alt::Default(ab) => Alt::Default(remap_calls(ab, remap)),
                })
                .collect(),
        },
        t => t.clone(),
    };
    FnBody { instrs, term }
}

/// Computes `max_var` and `max_jp` present in `params` and `b` so `DeclInfo` stays accurate after
/// IR rewrites.
pub(crate) fn recompute_max_ids(params: &[Param], b: &FnBody) -> (VarId, JoinPointId) {
    let mut mv = params.iter().map(|p| p.x).max().unwrap_or(0);
    let mut mj = 0u32;
    fn walk(b: &FnBody, mv: &mut VarId, mj: &mut JoinPointId) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, _) => *mv = (*mv).max(*x),
                Instr::Jdecl(j, ps, jb) => {
                    *mj = (*mj).max(*j);
                    for p in ps {
                        *mv = (*mv).max(p.x);
                    }
                    walk(jb, mv, mj);
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                walk(a.body(), mv, mj);
            }
        }
    }
    walk(b, &mut mv, &mut mj);
    (mv, mj)
}

/// Substitutes variable occurrences in `b` according to `map` (binders unchanged).
pub(crate) fn subst_vars(b: &FnBody, map: &HashMap<VarId, Arg>) -> FnBody {
    if map.is_empty() {
        return b.clone();
    }
    let mut cur_map = map.clone();
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in &b.instrs {
        let get_arg = |m: &HashMap<VarId, Arg>, a: &Arg| -> Arg {
            match a {
                Arg::Var(x) => m.get(x).copied().unwrap_or(Arg::Var(*x)),
                Arg::Erased => Arg::Erased,
            }
        };
        let get_var = |m: &HashMap<VarId, Arg>, x: VarId| -> VarId {
            match m.get(&x) {
                Some(Arg::Var(y)) => *y,
                _ => x,
            }
        };
        let get_args = |m: &HashMap<VarId, Arg>, args: &[Arg]| -> Vec<Arg> {
            args.iter().map(|a| get_arg(m, a)).collect()
        };
        let ni = match i {
            Instr::Vdecl(x, ty, e) => {
                let e = match e {
                    Expr::Ctor(c, a) => Expr::Ctor(c.clone(), get_args(&cur_map, a)),
                    Expr::Reset(n, y) => Expr::Reset(*n, get_var(&cur_map, *y)),
                    Expr::Reuse(y, c, u, a) => {
                        Expr::Reuse(get_var(&cur_map, *y), c.clone(), *u, get_args(&cur_map, a))
                    }
                    Expr::Proj(n, y) => Expr::Proj(*n, get_var(&cur_map, *y)),
                    Expr::UProj(n, y) => Expr::UProj(*n, get_var(&cur_map, *y)),
                    Expr::SProj(n, o, y) => Expr::SProj(*n, *o, get_var(&cur_map, *y)),
                    Expr::Fap(f, a) => Expr::Fap(f.clone(), get_args(&cur_map, a)),
                    Expr::Pap(f, a) => Expr::Pap(f.clone(), get_args(&cur_map, a)),
                    Expr::Ap(y, a) => Expr::Ap(get_var(&cur_map, *y), get_args(&cur_map, a)),
                    Expr::Box(t, y) => Expr::Box(t.clone(), get_var(&cur_map, *y)),
                    Expr::Unbox(y) => Expr::Unbox(get_var(&cur_map, *y)),
                    Expr::Lit(v, o) => Expr::Lit(v.clone(), *o),
                    Expr::IsShared(y) => Expr::IsShared(get_var(&cur_map, *y)),
                };
                // Shadowing hygiene: any subsequent reference to `x` refers to this new binding.
                cur_map.remove(x);
                Instr::Vdecl(*x, ty.clone(), e)
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut jmap = cur_map.clone();
                for p in ps {
                    jmap.remove(&p.x);
                }
                Instr::Jdecl(*j, ps.clone(), subst_vars(jb, &jmap))
            }
            Instr::Set(x, n, a) => Instr::Set(get_var(&cur_map, *x), *n, get_arg(&cur_map, a)),
            Instr::SetTag(x, c) => Instr::SetTag(get_var(&cur_map, *x), *c),
            Instr::USet(x, n, y) => Instr::USet(get_var(&cur_map, *x), *n, get_var(&cur_map, *y)),
            Instr::SSet(x, n, o, y, t) => Instr::SSet(
                get_var(&cur_map, *x),
                *n,
                *o,
                get_var(&cur_map, *y),
                t.clone(),
            ),
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => Instr::Inc {
                x: get_var(&cur_map, *x),
                n: *n,
                check: *check,
                persistent: *persistent,
            },
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => Instr::Dec {
                x: get_var(&cur_map, *x),
                n: *n,
                check: *check,
                persistent: *persistent,
            },
            Instr::Del(x) => Instr::Del(get_var(&cur_map, *x)),
        };
        instrs.push(ni);
    }
    let get_arg_t = |a: &Arg| -> Arg {
        match a {
            Arg::Var(x) => cur_map.get(x).copied().unwrap_or(Arg::Var(*x)),
            Arg::Erased => Arg::Erased,
        }
    };
    let get_var_t = |x: VarId| -> VarId {
        match cur_map.get(&x) {
            Some(Arg::Var(y)) => *y,
            _ => x,
        }
    };
    let get_args_t = |args: &[Arg]| -> Vec<Arg> { args.iter().map(get_arg_t).collect() };
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: get_var_t(*x),
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), subst_vars(ab, &cur_map)),
                    Alt::Default(ab) => Alt::Default(subst_vars(ab, &cur_map)),
                })
                .collect(),
        },
        Terminal::Ret(a) => Terminal::Ret(get_arg_t(a)),
        Terminal::Jmp(j, a) => Terminal::Jmp(*j, get_args_t(a)),
        Terminal::Unreachable => Terminal::Unreachable,
    };
    FnBody { instrs, term }
}

/// Alpha-renames every `VarId` and `JoinPointId` locally bound inside `b` to fresh ids starting
/// at `*next_var` / `*next_jp`. Free variables (outer bindings / parameters) are left untouched.
pub fn alpha_rename_body(b: &FnBody, next_var: &mut u32, next_jp: &mut u32) -> FnBody {
    let mut vmap: HashMap<VarId, VarId> = HashMap::new();
    let mut jmap: HashMap<JoinPointId, JoinPointId> = HashMap::new();
    alpha_rename_go(b, &mut vmap, &mut jmap, next_var, next_jp)
}

fn rename_v(v: VarId, vmap: &HashMap<VarId, VarId>) -> VarId {
    vmap.get(&v).copied().unwrap_or(v)
}

fn rename_arg(a: &Arg, vmap: &HashMap<VarId, VarId>) -> Arg {
    match a {
        Arg::Var(v) => Arg::Var(rename_v(*v, vmap)),
        Arg::Erased => Arg::Erased,
    }
}

fn rename_args(args: &[Arg], vmap: &HashMap<VarId, VarId>) -> Vec<Arg> {
    args.iter().map(|a| rename_arg(a, vmap)).collect()
}

fn rename_expr(e: &Expr, vmap: &HashMap<VarId, VarId>) -> Expr {
    match e {
        Expr::Ctor(ci, args) => Expr::Ctor(ci.clone(), rename_args(args, vmap)),
        Expr::Reset(n, x) => Expr::Reset(*n, rename_v(*x, vmap)),
        Expr::Reuse(x, ci, upd, args) => Expr::Reuse(
            rename_v(*x, vmap),
            ci.clone(),
            *upd,
            rename_args(args, vmap),
        ),
        Expr::Proj(k, x) => Expr::Proj(*k, rename_v(*x, vmap)),
        Expr::UProj(k, x) => Expr::UProj(*k, rename_v(*x, vmap)),
        Expr::SProj(n, o, x) => Expr::SProj(*n, *o, rename_v(*x, vmap)),
        Expr::Fap(f, args) => Expr::Fap(f.clone(), rename_args(args, vmap)),
        Expr::Pap(f, args) => Expr::Pap(f.clone(), rename_args(args, vmap)),
        Expr::Ap(x, args) => Expr::Ap(rename_v(*x, vmap), rename_args(args, vmap)),
        Expr::Box(t, x) => Expr::Box(t.clone(), rename_v(*x, vmap)),
        Expr::Unbox(x) => Expr::Unbox(rename_v(*x, vmap)),
        Expr::Lit(v, o) => Expr::Lit(v.clone(), *o),
        Expr::IsShared(x) => Expr::IsShared(rename_v(*x, vmap)),
    }
}

fn alpha_rename_go(
    b: &FnBody,
    vmap: &mut HashMap<VarId, VarId>,
    jmap: &mut HashMap<JoinPointId, JoinPointId>,
    next_var: &mut u32,
    next_jp: &mut u32,
) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, ty, e) => {
                let e2 = rename_expr(e, vmap);
                *next_var += 1;
                let nx = *next_var;
                vmap.insert(*x, nx);
                instrs.push(Instr::Vdecl(nx, ty.clone(), e2));
            }
            Instr::Jdecl(j, ps, jb) => {
                *next_jp += 1;
                let nj = *next_jp;
                jmap.insert(*j, nj);
                let mut inner_vmap = vmap.clone();
                let mut inner_jmap = jmap.clone();
                let nps: Vec<Param> = ps
                    .iter()
                    .map(|p| {
                        *next_var += 1;
                        let nx = *next_var;
                        inner_vmap.insert(p.x, nx);
                        Param {
                            x: nx,
                            borrow: p.borrow,
                            ty: p.ty.clone(),
                        }
                    })
                    .collect();
                let njb = alpha_rename_go(jb, &mut inner_vmap, &mut inner_jmap, next_var, next_jp);
                instrs.push(Instr::Jdecl(nj, nps, njb));
            }
            Instr::Set(x, k, a) => {
                instrs.push(Instr::Set(rename_v(*x, vmap), *k, rename_arg(a, vmap)));
            }
            Instr::SetTag(x, c) => instrs.push(Instr::SetTag(rename_v(*x, vmap), *c)),
            Instr::USet(x, k, y) => {
                instrs.push(Instr::USet(rename_v(*x, vmap), *k, rename_v(*y, vmap)));
            }
            Instr::SSet(x, n, o, y, ty) => instrs.push(Instr::SSet(
                rename_v(*x, vmap),
                *n,
                *o,
                rename_v(*y, vmap),
                ty.clone(),
            )),
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => instrs.push(Instr::Inc {
                x: rename_v(*x, vmap),
                n: *n,
                check: *check,
                persistent: *persistent,
            }),
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => instrs.push(Instr::Dec {
                x: rename_v(*x, vmap),
                n: *n,
                check: *check,
                persistent: *persistent,
            }),
            Instr::Del(x) => instrs.push(Instr::Del(rename_v(*x, vmap))),
        }
    }
    let term = match &b.term {
        Terminal::Ret(a) => Terminal::Ret(rename_arg(a, vmap)),
        Terminal::Jmp(j, args) => {
            Terminal::Jmp(jmap.get(j).copied().unwrap_or(*j), rename_args(args, vmap))
        }
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: rename_v(*x, vmap),
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| {
                    let mut cv = vmap.clone();
                    let mut cj = jmap.clone();
                    match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(
                            c.clone(),
                            alpha_rename_go(ab, &mut cv, &mut cj, next_var, next_jp),
                        ),
                        Alt::Default(ab) => {
                            Alt::Default(alpha_rename_go(ab, &mut cv, &mut cj, next_var, next_jp))
                        }
                    }
                })
                .collect(),
        },
        Terminal::Unreachable => Terminal::Unreachable,
    };
    FnBody { instrs, term }
}

/// Structural IR scope verifier: checks that every `VarId` referenced in `body` is defined either
/// in `params` or in a dominating `Instr::Vdecl` / `Instr::Jdecl` param, and every `Terminal::Jmp`
/// targets a dominating `Instr::Jdecl`. Returns `Err(bad_var)` on the first undefined `VarId` (or
/// `Err(u32::MAX)` on an undefined `JoinPointId`).
pub fn verify_vars_defined(params: &[Param], body: &FnBody) -> Result<(), VarId> {
    let mut vars: HashSet<VarId> = params.iter().map(|p| p.x).collect();
    let mut jps: HashSet<JoinPointId> = HashSet::new();
    verify_body_go(body, &mut vars, &mut jps)
}

fn check_var(v: VarId, vars: &HashSet<VarId>) -> Result<(), VarId> {
    if vars.contains(&v) { Ok(()) } else { Err(v) }
}

fn check_args(args: &[Arg], vars: &HashSet<VarId>) -> Result<(), VarId> {
    for a in args {
        if let Arg::Var(v) = a {
            check_var(*v, vars)?;
        }
    }
    Ok(())
}

fn verify_body_go(
    b: &FnBody,
    vars: &mut HashSet<VarId>,
    jps: &mut HashSet<JoinPointId>,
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
