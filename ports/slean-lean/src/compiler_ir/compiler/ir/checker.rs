//! Port of `Lean.Compiler.IR.Checker` (`src/Lean/Compiler/IR/Checker.lean`, Lean v4.35.0): the
//! IR's well-formedness check (indices used once, known variables and join points, arities, types),
//! run on every compiled declaration. The checker's context and state are Rust data: they never
//! escape (spec 023 FR71).

use crate::compiler_ir::compiler::ir::basic::{
    alt_body_ref, ctor_info_is_ref, decl_name_ref, decl_params_ref, ir_type_beq, ir_type_is_obj,
    ir_type_is_scalar, jp_idx, var_idx,
};
use crate::compiler_ir::compiler::ir::compiler_m::find_env_decl_ref;
use crate::compiler_ir::compiler::ir::format::{format_ir_type, pretty};

// v4.34.1: the runtime's limits are `Lean.IR.Checker`'s own (`getMaxCtorTag ()` & co.).
mod limits {
    lean_obj::global! {
        pub static MAX_CTOR_FIELDS: lean_obj::Nat = "l_Lean_IR_Checker_maxCtorFields";
        pub static MAX_CTOR_SCALARS_SIZE: lean_obj::Nat = "l_Lean_IR_Checker_maxCtorScalarsSize";
        pub static MAX_CTOR_TAG: lean_obj::Nat = "l_Lean_IR_Checker_maxCtorTag";
        pub static USIZE_SIZE: lean_obj::Nat = "l_Lean_IR_Checker_usizeSize";
    }
}
use limits::{MAX_CTOR_FIELDS, MAX_CTOR_SCALARS_SIZE, MAX_CTOR_TAG, USIZE_SIZE};

use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, Nat, Obj};
use lean_types::lean::compiler::ir::basic::{
    Arg, ArgView, Decl, DeclView, Expr, ExprView, FnBody, FnBodyView, IRType, IRTypeView,
    JoinPointId, LitValView, Param, VarId,
};
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_base::hash::table::{FxHashMap, FxHashSet};

type Res<T> = Result<T, Exception>;

/// `Lean.IR.Checker.CheckerContext` and `CheckerState` (`M := ReaderT CheckerContext
/// (StateRefT CheckerState CompilerM)`); the local context is scoped by the callers.
struct Checker<'d> {
    current_decl: &'d Decl,
    decls: &'d DeclIndex<'d>,
    /// `CheckerState.foundVars`: the indices used so far, by variables and join points alike.
    found_vars: FxHashSet<Idx>,
}

/// `toString (x : VarId)`.
fn var_str(x: &VarId) -> String {
    format!("x_{}", var_idx(x))
}

/// `toString (j : JoinPointId)`.
fn jp_str(j: &JoinPointId) -> String {
    format!("block_{}", jp_idx(j))
}

/// `toString (ty : IRType)`: `(format ty).pretty`.
fn type_str(t: &IRType) -> String {
    pretty(format_ir_type(t)).as_str().to_string()
}

impl Checker<'_> {
    /// `Lean.IR.Checker.throwCheckerError`.
    fn throw_checker_error<T>(&self, m: &mut CoreM<'_>, msg: &str) -> Res<T> {
        let decl_name = decl_name_ref(self.current_decl).clone();
        let msg = crate::m!(
            "failed to compile definition, compiler IR check failed at `",
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "`. Error: ",
            msg.to_string()
        );
        crate::compiler_ir::throw_error(m, msg)
    }

    /// `Lean.IR.Checker.markIndex`.
    fn mark_index(&mut self, m: &mut CoreM<'_>, i: &Nat) -> Res<()> {
        if self.found_vars.contains(&Idx::of(i)) {
            return self.throw_checker_error(
                m,
                &format!("variable / join point index {i} has already been used"),
            );
        }
        self.found_vars.insert(Idx::of(i));
        Ok(())
    }

    /// `Lean.IR.Checker.markVar`.
    fn mark_var(&mut self, m: &mut CoreM<'_>, x: &VarId) -> Res<()> {
        self.mark_index(m, var_idx(x))
    }

    /// `Lean.IR.Checker.markJP`.
    fn mark_jp(&mut self, m: &mut CoreM<'_>, j: &JoinPointId) -> Res<()> {
        self.mark_index(m, jp_idx(j))
    }

    /// `Lean.IR.Checker.getDecl`.
    fn get_decl(&self, m: &mut CoreM<'_>, c: &lean_types::init::prelude::Name) -> Res<Decl> {
        let found = match self.decls.find(c) {
            Some(d) => Some(d.clone()),
            None => m.with_env_ref(|env| find_env_decl_ref(env, c)),
        };
        match found {
            Some(d) => Ok(d),
            None => self.throw_checker_error(
                m,
                &format!(
                    "depends on declaration '{}', which has no executable code; consider marking definition as 'noncomputable'",
                    c
                ),
            ),
        }
    }

    /// `Lean.IR.Checker.checkVar`.
    fn check_var(&self, m: &mut CoreM<'_>, ctx: &Scope, x: &VarId) -> Res<()> {
        if !ctx.vars.contains_key(&Idx::of(var_idx(x))) {
            return self.throw_checker_error(m, &format!("unknown variable '{}'", var_str(x)));
        }
        Ok(())
    }

    /// `Lean.IR.Checker.checkJP`.
    fn check_jp(&self, m: &mut CoreM<'_>, ctx: &Scope, j: &JoinPointId) -> Res<()> {
        if !ctx.jps.contains(&Idx::of(jp_idx(j))) {
            return self.throw_checker_error(m, &format!("unknown join point '{}'", jp_str(j)));
        }
        Ok(())
    }

    /// `Lean.IR.Checker.checkArg`.
    fn check_arg(&self, m: &mut CoreM<'_>, ctx: &Scope, a: &Arg) -> Res<()> {
        match a.view() {
            ArgView::Var { id } => self.check_var(m, ctx, id),
            _ => Ok(()),
        }
    }

    /// `Lean.IR.Checker.checkArgs`.
    fn check_args(&self, m: &mut CoreM<'_>, ctx: &Scope, as_: &LArray<Arg>) -> Res<()> {
        for a in as_.iter() {
            self.check_arg(m, ctx, a)?;
        }
        Ok(())
    }

    /// `Lean.IR.Checker.checkEqTypes` (its message is a plain literal in Lean, braces included).
    fn check_eq_types(&self, m: &mut CoreM<'_>, ty1: &IRType, ty2: &IRType) -> Res<()> {
        if !ir_type_beq(ty1, ty2) {
            return self.throw_checker_error(m, "unexpected type '{ty₁}' != '{ty₂}'");
        }
        Ok(())
    }

    /// `Lean.IR.Checker.checkType`.
    fn check_type(
        &self,
        m: &mut CoreM<'_>,
        ty: &IRType,
        p: impl Fn(&IRType) -> bool,
        suffix_q: Option<&str>,
    ) -> Res<()> {
        if !p(ty) {
            let mut msg = format!("unexpected type '{}'", type_str(ty));
            if let Some(suffix) = suffix_q {
                msg = format!("{msg}, {suffix}");
            }
            return self.throw_checker_error(m, &msg);
        }
        Ok(())
    }

    /// `Lean.IR.Checker.checkObjType`.
    fn check_obj_type(&self, m: &mut CoreM<'_>, ty: &IRType) -> Res<()> {
        self.check_type(m, ty, ir_type_is_obj, Some("object expected"))
    }

    /// `Lean.IR.Checker.checkScalarType`.
    fn check_scalar_type(&self, m: &mut CoreM<'_>, ty: &IRType) -> Res<()> {
        self.check_type(m, ty, ir_type_is_scalar, Some("scalar expected"))
    }

    /// `Lean.IR.Checker.getType`.
    fn get_type(&self, m: &mut CoreM<'_>, ctx: &Scope, x: &VarId) -> Res<IRType> {
        match ctx.vars.get(&Idx::of(var_idx(x))) {
            Some(ty) => Ok(ty.clone()),
            None => self.throw_checker_error(m, &format!("unknown variable '{}'", var_str(x))),
        }
    }

    /// `Lean.IR.Checker.checkVarType`.
    fn check_var_type(
        &self,
        m: &mut CoreM<'_>,
        ctx: &Scope,
        x: &VarId,
        p: impl Fn(&IRType) -> bool,
        suffix_q: Option<&str>,
    ) -> Res<()> {
        let ty = self.get_type(m, ctx, x)?;
        self.check_type(m, &ty, p, suffix_q)
    }

    /// `Lean.IR.Checker.checkObjVar`.
    fn check_obj_var(&self, m: &mut CoreM<'_>, ctx: &Scope, x: &VarId) -> Res<()> {
        self.check_var_type(m, ctx, x, ir_type_is_obj, Some("object expected"))
    }

    /// `Lean.IR.Checker.checkScalarVar`.
    fn check_scalar_var(&self, m: &mut CoreM<'_>, ctx: &Scope, x: &VarId) -> Res<()> {
        self.check_var_type(m, ctx, x, ir_type_is_scalar, Some("scalar expected"))
    }

    /// `Lean.IR.Checker.checkFullApp`.
    fn check_full_app(
        &self,
        m: &mut CoreM<'_>,
        ctx: &Scope,
        c: &lean_types::init::prelude::Name,
        ys: &LArray<Arg>,
    ) -> Res<()> {
        let decl = self.get_decl(m, c)?;
        let n = decl_params_ref(&decl).len();
        if ys.len() != n {
            return self.throw_checker_error(
                m,
                &format!(
                    "incorrect number of arguments to '{}', {} provided, {} expected",
                    c,
                    ys.len(),
                    n
                ),
            );
        }
        self.check_args(m, ctx, ys)
    }

    /// `Lean.IR.Checker.checkPartialApp`.
    fn check_partial_app(
        &self,
        m: &mut CoreM<'_>,
        ctx: &Scope,
        c: &lean_types::init::prelude::Name,
        ys: &LArray<Arg>,
    ) -> Res<()> {
        let decl = self.get_decl(m, c)?;
        let n = decl_params_ref(&decl).len();
        if ys.len() >= n {
            return self.throw_checker_error(
                m,
                &format!(
                    "too many arguments to partial application '{}', num. args: {}, arity: {}",
                    c,
                    ys.len(),
                    n
                ),
            );
        }
        self.check_args(m, ctx, ys)
    }

    /// `Lean.IR.Checker.checkExpr`.
    fn check_expr(&self, m: &mut CoreM<'_>, ctx: &Scope, ty: &IRType, e: &Expr) -> Res<()> {
        match e.view() {
            ExprView::Pap { c, ys } => {
                self.check_partial_app(m, ctx, c, ys)?;
                self.check_obj_type(m, ty)
            }
            ExprView::Ap { x, ys } => {
                self.check_obj_var(m, ctx, x)?;
                self.check_args(m, ctx, ys)?;
                self.check_obj_type(m, ty)
            }
            ExprView::Fap { c, ys } => self.check_full_app(m, ctx, c, ys),
            ExprView::Ctor { i, ys } => {
                let v = i.view();
                let name = || v.name.to_string();
                if v.cidx > MAX_CTOR_TAG.get() && ctor_info_is_ref(i) {
                    return self.throw_checker_error(
                        m,
                        &format!(
                            "tag for constructor '{}' is too big, this is a limitation of the current runtime",
                            name()
                        ),
                    );
                }
                // spec 003 FR29: an object's header has 8 bits for the number of its fields, so 256 are too many, as Lean's
                // check says from v4.35 on. (v4.34.1: `c.size > maxCtorFields`, which is 256.)
                if v.size >= MAX_CTOR_FIELDS.get() {
                    return self.throw_checker_error(
                        m,
                        &format!("constructor '{}' has too many fields", name()),
                    );
                }
                let scalars = v.ssize.add(&v.usize.mul(USIZE_SIZE.get()));
                // v4.34.1: `c.ssize + c.usize * usizeSize > maxCtorScalarsSize`
                if &scalars > MAX_CTOR_SCALARS_SIZE.get() {
                    return self.throw_checker_error(
                        m,
                        &format!("constructor '{}' has too many scalar fields", name()),
                    );
                }
                if ctor_info_is_ref(i) {
                    self.check_obj_type(m, ty)?;
                    self.check_args(m, ctx, ys)?;
                }
                Ok(())
            }
            ExprView::Reset { x, .. } => {
                self.check_obj_var(m, ctx, x)?;
                self.check_obj_type(m, ty)
            }
            ExprView::Reuse { x, ys, .. } => {
                self.check_obj_var(m, ctx, x)?;
                self.check_args(m, ctx, ys)?;
                self.check_obj_type(m, ty)
            }
            ExprView::Box { ty: xty, x } => {
                self.check_obj_type(m, ty)?;
                self.check_scalar_var(m, ctx, x)?;
                self.check_var_type(m, ctx, x, |t| ir_type_beq(t, xty), None)
            }
            ExprView::Unbox { x } => {
                self.check_scalar_type(m, ty)?;
                self.check_obj_var(m, ctx, x)
            }
            ExprView::Proj { i, x } => {
                let x_type = self.get_type(m, ctx, x)?;
                match x_type.view() {
                    IRTypeView::Object | IRTypeView::Tobject => self.check_obj_type(m, ty),
                    IRTypeView::Struct { types, .. } | IRTypeView::Union { types, .. } => {
                        match i.to_u64().and_then(|i| types.get(i as usize)) {
                            Some(t) => self.check_eq_types(m, t, ty),
                            None => self.throw_checker_error(m, "invalid proj index"),
                        }
                    }
                    IRTypeView::Tagged => Ok(()),
                    _ => self.throw_checker_error(
                        m,
                        &format!("unexpected IR type '{}'", type_str(&x_type)),
                    ),
                }
            }
            ExprView::Uproj { x, .. } => {
                self.check_obj_var(m, ctx, x)?;
                self.check_type(m, ty, |t| matches!(t.view(), IRTypeView::Usize), None)
            }
            ExprView::Sproj { x, .. } => {
                self.check_obj_var(m, ctx, x)?;
                self.check_scalar_type(m, ty)
            }
            ExprView::IsShared { x } => {
                self.check_obj_var(m, ctx, x)?;
                self.check_type(m, ty, |t| matches!(t.view(), IRTypeView::Uint8), None)
            }
            ExprView::Lit { v } => match v.view() {
                LitValView::Str { .. } => self.check_obj_type(m, ty),
                _ => Ok(()),
            },
            ExprView::_Phantom(..) => unreachable!(),
        }
    }

    /// `Lean.IR.Checker.withParams`: marks the parameters and adds them to the context (the
    /// caller restores it to its mark when the parameters' scope ends).
    fn with_params(&mut self, m: &mut CoreM<'_>, ctx: &mut Scope, ps: &LArray<Param>) -> Res<()> {
        for p in ps.iter() {
            self.mark_var(m, p.x())?;
            ctx.add_var(var_idx(p.x()), p.ty().clone());
        }
        Ok(())
    }

    /// `Lean.IR.Checker.checkFnBody`.
    fn check_fn_body(&mut self, m: &mut CoreM<'_>, ctx: &mut Scope, b: &FnBody) -> Res<()> {
        // The body's bindings are visible in the rest of the body only (Lean extends a persistent
        // context): the scope goes back to this mark on return.
        let mark = ctx.mark();
        let r = self.check_fn_body_scoped(m, ctx, b);
        ctx.restore(mark);
        r
    }

    fn check_fn_body_scoped(&mut self, m: &mut CoreM<'_>, ctx: &mut Scope, b: &FnBody) -> Res<()> {
        let mut b = b;
        loop {
            match b.view() {
                FnBodyView::Vdecl { x, ty, e, b: k } => {
                    self.check_expr(m, ctx, ty, e)?;
                    self.mark_var(m, x)?;
                    ctx.add_var(var_idx(x), ty.clone());
                    b = k;
                }
                FnBodyView::Jdecl { j, xs, v, b: k } => {
                    self.mark_jp(m, j)?;
                    let inner = ctx.mark();
                    self.with_params(m, ctx, xs)?;
                    self.check_fn_body(m, ctx, v)?;
                    ctx.restore(inner);
                    ctx.add_jp(jp_idx(j));
                    b = k;
                }
                FnBodyView::Set { x, y, b: k, .. } => {
                    self.check_var(m, ctx, x)?;
                    self.check_arg(m, ctx, y)?;
                    b = k;
                }
                FnBodyView::Uset { x, y, b: k, .. } | FnBodyView::Sset { x, y, b: k, .. } => {
                    self.check_var(m, ctx, x)?;
                    self.check_var(m, ctx, y)?;
                    b = k;
                }
                FnBodyView::SetTag { x, b: k, .. }
                | FnBodyView::Inc { x, b: k, .. }
                | FnBodyView::Dec { x, b: k, .. }
                | FnBodyView::Del { x, b: k } => {
                    self.check_var(m, ctx, x)?;
                    b = k;
                }
                FnBodyView::Jmp { j, ys } => {
                    self.check_jp(m, ctx, j)?;
                    return self.check_args(m, ctx, ys);
                }
                FnBodyView::Ret { x } => return self.check_arg(m, ctx, x),
                FnBodyView::Case { x, cs, .. } => {
                    self.check_var(m, ctx, x)?;
                    for alt in cs.iter() {
                        self.check_fn_body(m, ctx, alt_body_ref(alt))?;
                    }
                    return Ok(());
                }
                FnBodyView::Unreachable => return Ok(()),
                FnBodyView::_Phantom(..) => unreachable!(),
            }
        }
    }

    /// `Lean.IR.Checker.checkDecl`.
    fn check_decl(&mut self, m: &mut CoreM<'_>, ctx: &mut Scope, d: &Decl) -> Res<()> {
        match d.view() {
            DeclView::Fdecl { xs, body, .. } => {
                self.with_params(m, ctx, xs)?;
                self.check_fn_body(m, ctx, body)
            }
            DeclView::Extern { xs, .. } => {
                self.with_params(m, ctx, xs)?;
                Ok(())
            }
            DeclView::_Phantom(..) => unreachable!(),
        }
    }
}

/// A variable or join point index (`Lean.IR.Index`, a `Nat`) as a hash key: by value.
#[derive(Clone, PartialEq, Eq)]
struct Idx(Nat);

impl Idx {
    fn of(n: &Nat) -> Idx {
        Idx(n.clone())
    }
}

impl std::hash::Hash for Idx {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        match self.0.to_u64() {
            Some(v) => v.hash(h),
            None => self.0.to_string().hash(h),
        }
    }
}

/// The checker's local context: `Lean.IR.LocalContext` as the checks read it (each variable's
/// type, parameter or local alike, and the join points), in hash maps scoped by an undo log where
/// Lean extends a persistent tree map per binder (the checks and their errors are the same).
#[derive(Default)]
struct Scope {
    vars: FxHashMap<Idx, IRType>,
    jps: FxHashSet<Idx>,
    undo: Vec<Undo>,
}

/// What an addition replaced, to put back.
enum Undo {
    Var(Idx, Option<IRType>),
    Jp(Idx, bool),
}

impl Scope {
    fn mark(&self) -> usize {
        self.undo.len()
    }

    /// Undoes the additions made since `mark`, latest first.
    fn restore(&mut self, mark: usize) {
        while self.undo.len() > mark {
            match self.undo.pop() {
                Some(Undo::Var(k, Some(t))) => {
                    self.vars.insert(k, t);
                }
                Some(Undo::Var(k, None)) => {
                    self.vars.remove(&k);
                }
                Some(Undo::Jp(k, false)) => {
                    self.jps.remove(&k);
                }
                _ => {}
            }
        }
    }

    /// `LocalContext.addLocal` or `addParam` (the entry replaces any earlier one at the index).
    fn add_var(&mut self, x: &Nat, t: IRType) {
        let k = Idx::of(x);
        let old = self.vars.insert(k.clone(), t);
        self.undo.push(Undo::Var(k, old));
    }

    /// `LocalContext.addJP`.
    fn add_jp(&mut self, j: &Nat) {
        let k = Idx::of(j);
        let present = !self.jps.insert(k.clone());
        self.undo.push(Undo::Jp(k, present));
    }
}

/// The declarations being checked, by name, for `getDecl`'s `findEnvDecl' env c decls`: the first
/// declaration named `c` (`decls.find? (·.name == c)`), found without a walk of `decls` per call.
/// A mutual block of thousands of declarations (a big table's closed terms, extracted by
/// `extractClosed`) made the walks quadratic.
struct DeclIndex<'d> {
    decls: &'d LArray<Decl>,
    by_name: FxHashMap<lean_types::init::prelude::Name, usize>,
}

impl<'d> DeclIndex<'d> {
    fn new(decls: &'d LArray<Decl>) -> Self {
        let mut by_name = FxHashMap::default();
        for (i, d) in decls.iter().enumerate() {
            by_name.entry(decl_name_ref(d).clone()).or_insert(i);
        }
        DeclIndex { decls, by_name }
    }

    fn find(&self, c: &lean_types::init::prelude::Name) -> Option<&'d Decl> {
        let i = *self.by_name.get(c)?;
        self.decls.get(i)
    }
}

/// `Lean.IR.checkDecl`: checks `decl`, whose callees may be among `decls`.
pub fn check_decl(m: &mut CoreM<'_>, decls: &LArray<Decl>, decl: &Decl) -> Res<Obj> {
    check_decl_in(m, &DeclIndex::new(decls), decl)
}

fn check_decl_in(m: &mut CoreM<'_>, decls: &DeclIndex<'_>, decl: &Decl) -> Res<Obj> {
    let mut c = Checker {
        current_decl: decl,
        decls,
        found_vars: FxHashSet::default(),
    };
    c.check_decl(m, &mut Scope::default(), decl)?;
    Ok(Obj::boxed(0))
}

/// `Lean.IR.checkDecl` (owned arguments).
#[lean_obj::lean_export("Lean.IR.checkDecl", boxed, types(ret = "()"))]
pub fn check_decl_entry(m: &mut CoreM<'_>, decls: LArray<Decl>, decl: Decl) -> Res<Obj> {
    check_decl(m, &decls, &decl)
}

/// `Lean.IR.checkDecls`: one name index for all of them.
#[lean_obj::lean_export("Lean.IR.checkDecls", boxed, types(ret = "()"))]
pub fn check_decls(m: &mut CoreM<'_>, decls: LArray<Decl>) -> Res<Obj> {
    let index = DeclIndex::new(&decls);
    for d in decls.iter() {
        check_decl_in(m, &index, d)?;
    }
    Ok(Obj::boxed(0))
}

/// `Lean.IR.Checker.maxCtorFields` (v4.34.1: `getMaxCtorFields ()`).
#[lean_obj::lean_export("Lean.IR.Checker.maxCtorFields", module = "Lean.Compiler.IR.Checker")]
pub fn max_ctor_fields() -> Nat {
    Nat::from_u64(slean_rt::lean::LEAN_MAX_CTOR_FIELDS as u64)
}

/// `Lean.IR.Checker.maxCtorScalarsSize` (v4.34.1: `getMaxCtorScalarsSize ()`).
#[lean_obj::lean_export(
    "Lean.IR.Checker.maxCtorScalarsSize",
    module = "Lean.Compiler.IR.Checker"
)]
pub fn max_ctor_scalars_size() -> Nat {
    Nat::from_u64(slean_rt::lean::LEAN_MAX_CTOR_SCALARS_SIZE as u64)
}

/// `Lean.IR.Checker.maxCtorTag` (v4.34.1: `getMaxCtorTag ()`).
#[lean_obj::lean_export("Lean.IR.Checker.maxCtorTag", module = "Lean.Compiler.IR.Checker")]
pub fn max_ctor_tag() -> Nat {
    Nat::from_u64(slean_rt::lean::LeanMaxCtorTag as u64)
}

/// `Lean.IR.Checker.usizeSize` (v4.34.1: `getUSizeSize ()`).
#[lean_obj::lean_export("Lean.IR.Checker.usizeSize", module = "Lean.Compiler.IR.Checker")]
pub fn usize_size() -> Nat {
    Nat::from_u64(std::mem::size_of::<usize>() as u64)
}

/// `getMaxCtorFields ()` (`@[extern "lean_get_max_ctor_fields"]`, `static inline` in lean.h: no symbol to call): the native and the
/// boxed form that compiled code and the interpreter call.
#[lean_obj::lean_export(
    "Lean.IR.Checker.getMaxCtorFields",
    symbol = "lean_get_max_ctor_fields",
    boxed
)]
pub fn get_max_ctor_fields(_: Obj) -> Nat {
    max_ctor_fields()
}

/// `getMaxCtorScalarsSize ()` (`lean_get_max_ctor_scalars_size`).
#[lean_obj::lean_export(
    "Lean.IR.Checker.getMaxCtorScalarsSize",
    symbol = "lean_get_max_ctor_scalars_size",
    boxed
)]
pub fn get_max_ctor_scalars_size(_: Obj) -> Nat {
    max_ctor_scalars_size()
}

/// `getMaxCtorTag ()` (`lean_get_max_ctor_tag`).
#[lean_obj::lean_export(
    "Lean.IR.Checker.getMaxCtorTag",
    symbol = "lean_get_max_ctor_tag",
    boxed
)]
pub fn get_max_ctor_tag(_: Obj) -> Nat {
    max_ctor_tag()
}

/// `getUSizeSize ()` (`lean_get_usize_size`).
#[lean_obj::lean_export("Lean.IR.Checker.getUSizeSize", symbol = "lean_get_usize_size", boxed)]
pub fn get_usize_size(_: Obj) -> Nat {
    usize_size()
}
