//! Port of `Lean.Compiler.IR.ToIR` (`src/Lean/Compiler/IR/ToIR.lean`): lowering LCNF's impure
//! phase to the IR. The builder's state (variable and join point bindings, counters) is Rust data
//! (spec 023 FR71); the IR it builds is Lean's.

use crate::compiler::to_ir_type::{name_to_ir_type, to_ir_type};
use crate::compiler_ir::compiler::ir::basic::{ir_type_is_scalar, mk_dummy_extern_decl};
use crate::compiler_ir::compiler::ir::compiler_m::add_decl_to_env;
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, Nat, Obj};
use lean_types::lean::compiler::ir::basic as ir;
use lean_types::lean::compiler::ir::basic::DeclInfoApi as _;
use lean_types::lean::compiler::ir::basic::{
    AltApi as _, ArgApi as _, CtorInfoApi as _, DeclApi as _, ExprApi as _, FnBodyApi as _,
    JoinPointIdApi as _, LitValApi as _, ParamApi as _, VarIdApi as _,
};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Code, CodeView, CtorInfo, Decl, DeclValueView, LetDecl,
    LetValueView, LitValue, LitValueView, Param,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CoreM;
use lean_types::{Option as LOption, OptionApi, Prod, ProdApi};
use rustc_hash::FxHashMap as HashMap;

type Res<T> = Result<T, Exception>;

/// `Lean.IR.ToIR.BuilderState`.
struct Builder {
    vars: HashMap<FVarId, ir::Arg>,
    join_points: HashMap<FVarId, ir::JoinPointId>,
    next_var_id: u64,
    next_jp_id: u64,
}

impl Builder {
    fn new() -> Self {
        Builder {
            vars: HashMap::default(),
            join_points: HashMap::default(),
            next_var_id: 1,
            next_jp_id: 1,
        }
    }

    /// `Lean.IR.ToIR.getFVarValue` (`get!`: a missing binding panics with `Arg`'s default).
    fn get_fvar_value(&self, fvar_id: &FVarId) -> ir::Arg {
        match self.vars.get(fvar_id) {
            Some(a) => a.clone(),
            None => crate::compiler_ir::hash_map_get_bang_missing(ir::Arg::var(ir::VarId::mk(
                Nat::small(0),
            ))),
        }
    }

    /// `Lean.IR.ToIR.getJoinPointValue`.
    fn get_join_point_value(&self, fvar_id: &FVarId) -> ir::JoinPointId {
        match self.join_points.get(fvar_id) {
            Some(j) => j.clone(),
            None => {
                crate::compiler_ir::hash_map_get_bang_missing(ir::JoinPointId::mk(Nat::small(0)))
            }
        }
    }

    /// `Lean.IR.ToIR.bindVar`: a fresh variable (an existing binding stays: `insertIfNew`).
    fn bind_var(&mut self, fvar_id: &FVarId) -> ir::VarId {
        let var_id = ir::VarId::mk(Nat::from_u64(self.next_var_id));
        self.vars
            .entry(fvar_id.clone())
            .or_insert_with(|| ir::Arg::var(var_id.clone()));
        self.next_var_id += 1;
        var_id
    }

    /// `Lean.IR.ToIR.bindJoinPoint`.
    fn bind_join_point(&mut self, fvar_id: &FVarId) -> ir::JoinPointId {
        let id = {
            let n = self.next_jp_id;
            self.next_jp_id += 1;
            n
        };
        let jp = ir::JoinPointId::mk(Nat::from_u64(id));
        self.join_points
            .entry(fvar_id.clone())
            .or_insert_with(|| jp.clone());
        jp
    }

    /// `Lean.IR.ToIR.bindErased`.
    fn bind_erased(&mut self, fvar_id: &FVarId) {
        self.vars
            .entry(fvar_id.clone())
            .or_insert_with(ir::Arg::erased);
    }

    /// `Lean.IR.ToIR.lowerArg`.
    fn lower_arg(&self, a: &Arg) -> ir::Arg {
        match a.view() {
            ArgView::Fvar { fvar_id } => self.get_fvar_value(fvar_id),
            _ => ir::Arg::erased(),
        }
    }

    fn lower_args(&self, args: &LArray<Arg>) -> LArray<ir::Arg> {
        LArray::from_vec(args.iter().map(|a| self.lower_arg(a)).collect())
    }

    /// `Lean.IR.ToIR.lowerParam`.
    fn lower_param(&mut self, p: &Param) -> ir::Param {
        let v = p.view();
        let x = self.bind_var(v.fvar_id);
        let ty = to_ir_type(v.r#type);
        // v4.35 on: a scalar parameter is never borrowed.
        let borrow = v.borrow && !ir_type_is_scalar(&ty);
        ir::Param::mk(x, borrow, ty)
    }

    fn lower_params(&mut self, ps: &LArray<Param>) -> LArray<ir::Param> {
        LArray::from_vec(ps.iter().map(|p| self.lower_param(p)).collect())
    }
}

/// `unreachable!` in `M FnBody`: the panic, then CoreM's `Inhabited` error.
fn unreachable_code(line: u32, col: u32) -> Res<ir::FnBody> {
    crate::compiler_ir::panic_at(
        Obj::boxed(0),
        "Lean.IR.ToIR.lowerCode",
        "Lean.Compiler.IR.ToIR",
        line,
        col,
        "unreachable code has been reached",
    );
    Ok(ir::FnBody::unreachable())
}

/// The variable an LCNF variable is bound to (`let .var x ← getFVarValue fvarId | unreachable!`).
fn var_of(b: &Builder, fvar_id: &FVarId) -> Option<ir::VarId> {
    match b.get_fvar_value(fvar_id).view() {
        ir::ArgView::Var { id } => Some(id.clone()),
        _ => None,
    }
}

/// `Lean.IR.ToIR.lowerLitValue`: the IR literal and its type.
pub fn lower_lit_value_rs(v: &LitValue) -> (ir::LitVal, ir::IRType) {
    use lean_types::lean::compiler::ir::basic::IRTypeApi;
    match v.view() {
        LitValueView::Nat { val } => {
            let ty = if *val < Nat::from_u64(1 << 32) {
                ir::IRType::tagged()
            } else {
                ir::IRType::tobject()
            };
            (ir::LitVal::num(val.clone()), ty)
        }
        LitValueView::Str { val } => (ir::LitVal::str(val.clone()), ir::IRType::object()),
        LitValueView::ByteArray { val } => {
            (ir::LitVal::byte_array(val.clone()), ir::IRType::object())
        }
        LitValueView::Uint8 { val } => (
            ir::LitVal::num(Nat::from_u64(val as u64)),
            ir::IRType::uint8(),
        ),
        LitValueView::Uint16 { val } => (
            ir::LitVal::num(Nat::from_u64(val as u64)),
            ir::IRType::uint16(),
        ),
        LitValueView::Uint32 { val } => (
            ir::LitVal::num(Nat::from_u64(val as u64)),
            ir::IRType::uint32(),
        ),
        LitValueView::Uint64 { val } => (ir::LitVal::num(Nat::from_u64(val)), ir::IRType::uint64()),
        LitValueView::Usize { val } => (ir::LitVal::num(Nat::from_u64(val)), ir::IRType::usize()),
        LitValueView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.ToIR.lowerLitValue`.
#[lean_obj::lean_export("Lean.IR.ToIR.lowerLitValue")]
pub fn lower_lit_value(v: LitValue) -> Prod<ir::LitVal, ir::IRType> {
    let (l, t) = lower_lit_value_rs(&v);
    Prod::new(l, t)
}

/// `Lean.IR.ToIR.lowerCtorInfo`.
pub fn lower_ctor_info(i: &CtorInfo) -> ir::CtorInfo {
    let v = i.view();
    ir::CtorInfo::mk(
        v.name.clone(),
        v.cidx.clone(),
        v.size.clone(),
        v.usize.clone(),
        v.ssize.clone(),
    )
}

/// `Lean.IR.ToIR.lowerCtorInfo` (owned argument).
#[lean_obj::lean_export("Lean.IR.ToIR.lowerCtorInfo")]
pub fn lower_ctor_info_entry(i: CtorInfo) -> ir::CtorInfo {
    lower_ctor_info(&i)
}

/// An instruction lowered before its continuation (`lowerCode`'s frames, built back to front).
enum Frame {
    Vdecl(ir::VarId, ir::IRType, ir::Expr),
    Jdecl(ir::JoinPointId, LArray<ir::Param>, ir::FnBody),
    Set(ir::VarId, Nat, ir::Arg),
    Sset(ir::VarId, Nat, Nat, ir::VarId, ir::IRType),
    Uset(ir::VarId, Nat, ir::VarId),
    SetTag(ir::VarId, Nat),
    Inc(ir::VarId, Nat, bool, bool),
    Dec(ir::VarId, Nat, bool, bool),
    Del(ir::VarId),
}

/// `Lean.IR.ToIR.lowerCode` (with `lowerLet`): the instructions in order, so the bindings and
/// counters advance as Lean's do; the body is built from its terminal back.
fn lower_code(m: &mut CoreM<'_>, b: &mut Builder, c: &Code) -> Res<ir::FnBody> {
    let mut frames: Vec<Frame> = Vec::new();
    let mut c = c;
    let term = loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                if let Some(f) = lower_let(m, b, decl) {
                    frames.push(f);
                }
                c = k;
            }
            CodeView::Jp { decl, k } => {
                let d = decl.view();
                let join_point = b.bind_join_point(d.fvar_id);
                let params = b.lower_params(d.params);
                let body = lower_code(m, b, d.value)?;
                frames.push(Frame::Jdecl(join_point, params, body));
                c = k;
            }
            CodeView::Jmp { fvar_id, args } => {
                let j = b.get_join_point_value(fvar_id);
                break ir::FnBody::jmp(j, b.lower_args(args));
            }
            CodeView::Cases { cases } => {
                let cv = cases.view();
                let Some(var_id) = var_of(b, cv.discr) else {
                    break unreachable_code(104, 53)?;
                };
                let mut alts = Vec::with_capacity(cv.alts.len());
                for alt in cv.alts.iter() {
                    alts.push(lower_alt(m, b, alt)?);
                }
                break ir::FnBody::case(
                    cv.type_name.clone(),
                    var_id,
                    name_to_ir_type(cv.type_name),
                    LArray::from_vec(alts),
                );
            }
            CodeView::Return { fvar_id } => break ir::FnBody::ret(b.get_fvar_value(fvar_id)),
            CodeView::Unreach { .. } => break ir::FnBody::unreachable(),
            CodeView::Oset { fvar_id, i, y, k } => {
                let y = b.lower_arg(y);
                let Some(x) = var_of(b, fvar_id) else {
                    break unreachable_code(115, 44)?;
                };
                frames.push(Frame::Set(x, i.clone(), y));
                c = k;
            }
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty,
                k,
            } => {
                let Some(y) = var_of(b, y) else {
                    break unreachable_code(118, 34)?;
                };
                let Some(x) = var_of(b, fvar_id) else {
                    break unreachable_code(119, 44)?;
                };
                frames.push(Frame::Sset(x, i.clone(), offset.clone(), y, to_ir_type(ty)));
                c = k;
            }
            CodeView::Uset { fvar_id, i, y, k } => {
                let Some(y) = var_of(b, y) else {
                    break unreachable_code(122, 34)?;
                };
                let Some(x) = var_of(b, fvar_id) else {
                    break unreachable_code(123, 44)?;
                };
                frames.push(Frame::Uset(x, i.clone(), y));
                c = k;
            }
            CodeView::SetTag { fvar_id, cidx, k } => {
                let Some(x) = var_of(b, fvar_id) else {
                    break unreachable_code(126, 41)?;
                };
                frames.push(Frame::SetTag(x, cidx.clone()));
                c = k;
            }
            CodeView::Inc {
                fvar_id,
                n,
                check,
                persistent,
                k,
            } => {
                let Some(x) = var_of(b, fvar_id) else {
                    break unreachable_code(129, 41)?;
                };
                frames.push(Frame::Inc(x, n.clone(), check, persistent));
                c = k;
            }
            CodeView::Dec {
                fvar_id,
                n,
                check,
                persistent,
                k,
                ..
            } => {
                let Some(x) = var_of(b, fvar_id) else {
                    break unreachable_code(132, 41)?;
                };
                frames.push(Frame::Dec(x, n.clone(), check, persistent));
                c = k;
            }
            CodeView::Del { fvar_id, k } => {
                let Some(x) = var_of(b, fvar_id) else {
                    break unreachable_code(135, 41)?;
                };
                frames.push(Frame::Del(x));
                c = k;
            }
            CodeView::Fun { .. } => {
                break crate::compiler_ir::panic_at(
                    ir::FnBody::unreachable(),
                    "Lean.IR.ToIR.lowerCode",
                    "Lean.Compiler.IR.ToIR",
                    137,
                    15,
                    "all local functions should be λ-lifted",
                );
            }
            CodeView::_Phantom(..) => unreachable!(),
        }
    };
    let _ = m;
    Ok(frames.into_iter().rev().fold(term, |k, f| match f {
        Frame::Vdecl(x, t, e) => ir::FnBody::vdecl(x, t, e, k),
        Frame::Jdecl(j, ps, v) => ir::FnBody::jdecl(j, ps, v, k),
        Frame::Set(x, i, y) => ir::FnBody::set(x, i, y, k),
        Frame::Sset(x, i, o, y, t) => ir::FnBody::sset(x, i, o, y, t, k),
        Frame::Uset(x, i, y) => ir::FnBody::uset(x, i, y, k),
        Frame::SetTag(x, i) => ir::FnBody::set_tag(x, i, k),
        Frame::Inc(x, n, c, p) => ir::FnBody::inc(x, n, c, p, k),
        Frame::Dec(x, n, c, p) => ir::FnBody::dec(x, n, c, p, k),
        Frame::Del(x) => ir::FnBody::del(x, k),
    }))
}

/// `Lean.IR.ToIR.getDeclModule fn`: the module declaring `fn`, or the current `mainModule`.
fn get_decl_module(
    m: &mut CoreM<'_>,
    fn_name: &lean_types::init::prelude::Name,
) -> lean_types::init::prelude::Name {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let env = m.with_state(|s| s.env().clone());
    let header = crate::env::environment::header(&env);
    if let Some(idx) = crate::env::environment::get_module_idx_for_q(&env, fn_name).get() {
        let names = header.module_names();
        if let Some(i) = idx.to_small()
            && let Some(n) = names.get(i)
        {
            return n.clone();
        }
    }
    header.main_module().clone()
}

/// `Lean.IR.ToIR.lowerLet`: the `vdecl` of `decl` (`None` when it is erased: its variable is bound
/// to `◾`, `mkErased`).
fn lower_let(m: &mut CoreM<'_>, b: &mut Builder, decl: &LetDecl) -> Option<Frame> {
    let d = decl.view();
    let ty = to_ir_type(d.r#type);
    // `withGetFVarValue fvarId f`: `f x` for a variable, `mkErased ()` for `◾`.
    let get = |b: &Builder, fvar_id: &FVarId| var_of(b, fvar_id);
    let e = match d.value.view() {
        LetValueView::Lit { value } => Some(ir::Expr::lit(lower_lit_value_rs(value).0)),
        LetValueView::Oproj { i, var } => get(b, var).map(|v| ir::Expr::proj(i.clone(), v)),
        LetValueView::Uproj { i, var } => get(b, var).map(|v| ir::Expr::uproj(i.clone(), v)),
        LetValueView::Sproj { n, offset, var } => {
            get(b, var).map(|v| ir::Expr::sproj(n.clone(), offset.clone(), v))
        }
        LetValueView::Ctor { i, args } => {
            Some(ir::Expr::ctor(lower_ctor_info(i), b.lower_args(args)))
        }
        LetValueView::Fap { r#fn, args } => Some(ir::Expr::fap(
            r#fn.clone(),
            b.lower_args(args),
            get_decl_module(m, r#fn),
        )),
        LetValueView::Pap { r#fn, args } => Some(ir::Expr::pap(
            r#fn.clone(),
            b.lower_args(args),
            get_decl_module(m, r#fn),
        )),
        LetValueView::Fvar { fvar_id, args } => {
            get(b, fvar_id).map(|id| ir::Expr::ap(id, b.lower_args(args)))
        }
        LetValueView::Reset { n, var } => get(b, var).map(|v| ir::Expr::reset(n.clone(), v)),
        LetValueView::Reuse {
            var,
            i,
            update_header,
            args,
        } => get(b, var)
            .map(|v| ir::Expr::reuse(v, lower_ctor_info(i), update_header, b.lower_args(args))),
        LetValueView::Box { ty: t, fvar_id } => {
            get(b, fvar_id).map(|v| ir::Expr::r#box(to_ir_type(t), v))
        }
        LetValueView::Unbox { fvar_id } => get(b, fvar_id).map(ir::Expr::unbox),
        LetValueView::IsShared { fvar_id } => get(b, fvar_id).map(ir::Expr::is_shared),
        LetValueView::Erased => None,
        // Pure-phase values do not occur in impure code.
        _ => None,
    };
    match e {
        Some(e) => {
            let let_var = b.bind_var(d.fvar_id);
            Some(Frame::Vdecl(let_var, ty, e))
        }
        None => {
            b.bind_erased(d.fvar_id);
            None
        }
    }
}

/// `Lean.IR.ToIR.lowerAlt`.
fn lower_alt(m: &mut CoreM<'_>, b: &mut Builder, a: &Alt) -> Res<ir::Alt> {
    match a.view() {
        AltView::CtorAlt { info, code } => {
            let info = lower_ctor_info(info);
            Ok(ir::Alt::ctor(info, lower_code(m, b, code)?))
        }
        AltView::Default { code } => Ok(ir::Alt::default(lower_code(m, b, code)?)),
        _ => Ok(ir::Alt::default(ir::FnBody::unreachable())),
    }
}

/// `Lean.IR.ToIR.lowerDecl`: the IR of an impure declaration (`none` for an `@[extern]` without
/// entries, whose stub is added to the environment instead).
fn lower_decl(m: &mut CoreM<'_>, b: &mut Builder, d: &Decl) -> Res<Option<ir::Decl>> {
    let dv = d.view();
    let sig = dv.to_signature.view();
    let params = b.lower_params(sig.params);
    let result_type = to_ir_type(sig.r#type);
    match dv.value.view() {
        DeclValueView::Code { code } => {
            let body = lower_code(m, b, code)?;
            let max_jp = Nat::from_u64(b.next_jp_id - 1);
            let max_var = Nat::from_u64(b.next_var_id - 1);
            Ok(Some(ir::Decl::fdecl(
                sig.name.clone(),
                params,
                result_type,
                body,
                lean_types::lean::compiler::ir::basic::DeclInfo::mk(
                    LOption::none(),
                    max_jp,
                    max_var,
                ),
            )))
        }
        DeclValueView::Extern { extern_attr_data } => {
            use lean_types::ListApi;
            use lean_types::lean::compiler::extern_attr::ExternAttrDataApi;
            if extern_attr_data.entries().is_nil() {
                let stub = mk_dummy_extern_decl(sig.name.clone(), params, result_type);
                m.modify_env(|env| add_decl_to_env(env, stub));
                Ok(None)
            } else {
                Ok(Some(ir::Decl::r#extern(
                    sig.name.clone(),
                    params,
                    result_type,
                    extern_attr_data.clone(),
                )))
            }
        }
        DeclValueView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.IR.toIR`: the IR of impure LCNF declarations, each lowered from a fresh builder.
#[lean_obj::lean_export("Lean.IR.toIR", boxed)]
pub fn to_ir(m: &mut CoreM<'_>, decls: &LArray<Decl>) -> Res<LArray<ir::Decl>> {
    let mut ir_decls = Vec::with_capacity(decls.len());
    for decl in decls.iter() {
        let mut b = Builder::new();
        if let Some(d) = lower_decl(m, &mut b, decl)? {
            ir_decls.push(d);
        }
    }
    Ok(LArray::from_vec(ir_decls))
}
