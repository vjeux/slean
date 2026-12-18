//! Port of `Lean.Compiler.LCNF.Basic` (`src/Lean/Compiler/LCNF/Basic.lean`): code size measures,
//! used free variables, recursion marks and argument instantiation.

use lean_obj::{LArray, Nat};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeDecl, CodeDeclView, CodeView, CtorInfo, Decl,
    DeclValueView, FunDecl, LetDecl, LetValue, LetValueView, LitValue, Param, Purity,
};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_rt::containers::hash_set::HashSetExt;
use slean_rt::containers::key::Key;

/// `Lean.Compiler.LCNF.instInhabitedLitValue.default`: `deriving Inhabited` takes the first
/// constructor with default arguments, `.nat 0`.
pub fn inst_inhabited_lit_value_default() -> LitValue {
    LitValue::nat(Nat::from_u64(0))
}

/// `Alt.getCode`.
pub(crate) fn alt_code(alt: &Alt) -> &Code {
    match alt.view() {
        AltView::Alt { code, .. } | AltView::CtorAlt { code, .. } | AltView::Default { code } => {
            code
        }
    }
}

/// `Alt.updateCode` (`updateAltCodeImp`): `alt` itself when `k` is its code.
pub(crate) fn alt_update_code(alt: &Alt, k: Code) -> Alt {
    match alt.view() {
        AltView::Default { code } if !code.ptr_eq(&k) => Alt::default(k),
        AltView::Alt {
            ctor_name,
            params,
            code,
        } if !code.ptr_eq(&k) => Alt::alt(ctor_name.clone(), params.clone(), k),
        AltView::CtorAlt { info, code } if !code.ptr_eq(&k) => Alt::ctor_alt(info.clone(), k),
        _ => alt.clone(),
    }
}

/// `Array.mapMonoM`: the same array when `f` returns every element itself, else a new array.
pub(crate) fn map_mono_m<T: lean_obj::Value, E>(
    a: &LArray<T>,
    mut f: impl FnMut(&T) -> Result<T, E>,
) -> Result<LArray<T>, E> {
    let mut out: Option<Vec<T>> = None;
    for (i, x) in a.iter().enumerate() {
        let y = f(x)?;
        if out.is_none() && !y.as_obj().ptr_eq(x.as_obj()) {
            out = Some(a.iter().take(i).cloned().collect());
        }
        if let Some(v) = &mut out {
            v.push(y);
        }
    }
    Ok(match out {
        None => a.clone(),
        Some(v) => LArray::from_vec(v),
    })
}

/// `Lean.Compiler.LCNF.attachCodeDecls`: `code` under `decls`, the last one innermost.
#[lean_obj::lean_export("Lean.Compiler.LCNF.attachCodeDecls", boxed, red_arg(x1 borrowed, x2), red_arg_boxed, repr(x0 = u8))]
pub fn attach_code_decls(_pu: Purity, decls: &LArray<CodeDecl>, code: Code) -> Code {
    let decls: Vec<CodeDecl> = decls.iter().cloned().collect();
    attach(&decls, code)
}

/// `attachCodeDecls.go` over `decls` in order (the last one innermost).
pub(crate) fn attach(decls: &[CodeDecl], code: Code) -> Code {
    decls.iter().rev().fold(code, |code, d| match d.view() {
        CodeDeclView::Let { decl } => Code::r#let(decl.clone(), code),
        CodeDeclView::Fun { decl } => Code::fun(decl.clone(), code),
        CodeDeclView::Jp { decl } => Code::jp(decl.clone(), code),
        CodeDeclView::Oset { fvar_id, i, y } => {
            Code::oset(fvar_id.clone(), i.clone(), y.clone(), code)
        }
        CodeDeclView::Uset { fvar_id, i, y } => {
            Code::uset(fvar_id.clone(), i.clone(), y.clone(), code)
        }
        CodeDeclView::Sset {
            fvar_id,
            i,
            offset,
            y,
            ty,
        } => Code::sset(
            fvar_id.clone(),
            i.clone(),
            offset.clone(),
            y.clone(),
            ty.clone(),
            code,
        ),
        CodeDeclView::SetTag { fvar_id, cidx } => {
            Code::set_tag(fvar_id.clone(), cidx.clone(), code)
        }
        CodeDeclView::Inc {
            fvar_id,
            n,
            check,
            persistent,
        } => Code::inc(fvar_id.clone(), n.clone(), check, persistent, code),
        CodeDeclView::Dec {
            fvar_id,
            n,
            check,
            persistent,
            objs_q,
        } => Code::dec(
            fvar_id.clone(),
            n.clone(),
            check,
            persistent,
            objs_q.clone(),
            code,
        ),
        CodeDeclView::Del { fvar_id } => Code::del(fvar_id.clone(), code),
    })
}

/// `Code.size.go`: `n` plus the size of `c`. Lean's `go k (n + 1)` is a tail call, so the
/// continuation spine is a loop here; only declaration values and alternatives recurse.
pub(crate) fn size_go(mut c: &Code, mut n: u64) -> u64 {
    loop {
        match c.view() {
            CodeView::Let { k, .. }
            | CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Del { k, .. } => {
                n += 1;
                c = k;
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                n = size_go(decl.value(), n);
                c = k;
            }
            CodeView::Cases { cases } => {
                return cases
                    .alts()
                    .iter()
                    .fold(n + 1, |n, alt| size_go(alt_code(alt), n + 1));
            }
            CodeView::Jmp { .. } => return n + 1,
            // `return` and `unreach` weigh zero.
            CodeView::Return { .. } | CodeView::Unreach { .. } => return n,
        }
    }
}

/// `Lean.Compiler.LCNF.Code.size`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.size", boxed, repr(x0 = u8))]
pub fn code_size(_pu: Purity, c: &Code) -> Nat {
    Nat::from_u64(size_go(c, 0))
}

/// `Code.sizeLe.go`: counts `c`'s instructions into `count`, failing as soon as the count exceeds
/// `limit` (`inc` in Lean, which throws at the first increment past `n`).
pub(crate) fn size_le_go(mut c: &Code, count: &mut u64, limit: u64) -> Result<(), ()> {
    let inc = |count: &mut u64| {
        *count += 1;
        if *count <= limit { Ok(()) } else { Err(()) }
    };
    loop {
        match c.view() {
            CodeView::Let { k, .. }
            | CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Del { k, .. } => {
                inc(count)?;
                c = k;
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                inc(count)?;
                size_le_go(decl.value(), count, limit)?;
                c = k;
            }
            CodeView::Cases { cases } => {
                inc(count)?;
                for alt in cases.alts().iter() {
                    size_le_go(alt_code(alt), count, limit)?;
                }
                return Ok(());
            }
            CodeView::Jmp { .. } => return inc(count),
            CodeView::Return { .. } | CodeView::Unreach { .. } => return Ok(()),
        }
    }
}

/// `Lean.Compiler.LCNF.Code.sizeLe`: whether `c.size ≤ n`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.sizeLe", boxed, repr(x0 = u8))]
pub fn size_le(_pu: Purity, c: &Code, n: &Nat) -> bool {
    // A big `n` exceeds any count.
    let limit = n.to_u64().unwrap_or(u64::MAX);
    let mut count = 0;
    size_le_go(c, &mut count, limit).is_ok()
}

/// `Lean.FVarIdHashSet` (`Std.HashSet FVarId`).
pub type FVarIdHashSet = HashSet<FVarId>;

/// `ptrEq a b`.
pub(crate) fn same<T: lean_obj::Value>(a: &T, b: &T) -> bool {
    a.as_obj().ptr_eq(b.as_obj())
}

/// An `FVarId` as a key of pass-internal Rust maps (spec 023 FR71): hashed and compared with Lean's
/// instances.
#[derive(Clone)]
pub(crate) struct FKey(pub(crate) FVarId);

impl PartialEq for FKey {
    fn eq(&self, other: &Self) -> bool {
        self.0.key_eq(&other.0)
    }
}

impl Eq for FKey {}

impl std::hash::Hash for FKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.key_hash());
    }
}

/// `Arg.updateFVar!` (`Arg.updateFVarImp`): `arg` itself when the variable is equal.
pub(crate) fn arg_update_fvar(arg: &Arg, fvar_id: FVarId) -> Arg {
    match arg.view() {
        ArgView::Fvar { fvar_id: old } if fvar_id.key_eq(old) => arg.clone(),
        _ => Arg::fvar(fvar_id),
    }
}

/// `Arg.updateType!` (`Arg.updateTypeImp`): `arg` itself when the type is the same object.
pub(crate) fn arg_update_type(arg: &Arg, ty: Expr) -> Arg {
    match arg.view() {
        ArgView::Type { expr } if same(expr, &ty) => arg.clone(),
        _ => Arg::r#type(ty),
    }
}

/// `LetValue.updateProj!` (`LetValue.updateProjImp`), for `proj`, `sproj`, `uproj` and `oproj`.
pub(crate) fn let_value_update_proj(e: &LetValue, fvar_id: FVarId) -> LetValue {
    match e.view() {
        LetValueView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if r#struct.key_eq(&fvar_id) {
                e.clone()
            } else {
                LetValue::proj(type_name.clone(), idx.clone(), fvar_id)
            }
        }
        LetValueView::Sproj { n, offset, var } => {
            if var.key_eq(&fvar_id) {
                e.clone()
            } else {
                LetValue::sproj(n.clone(), offset.clone(), fvar_id)
            }
        }
        LetValueView::Uproj { i, var } => {
            if var.key_eq(&fvar_id) {
                e.clone()
            } else {
                LetValue::uproj(i.clone(), fvar_id)
            }
        }
        LetValueView::Oproj { i, var } => {
            if var.key_eq(&fvar_id) {
                e.clone()
            } else {
                LetValue::oproj(i.clone(), fvar_id)
            }
        }
        _ => unreachable!("LetValue.updateProj!: not a projection"),
    }
}

/// `LetValue.updateReset!` (`LetValue.updateResetImp`).
pub(crate) fn let_value_update_reset(e: &LetValue, n: Nat, fvar_id: FVarId) -> LetValue {
    match e.view() {
        LetValueView::Reset { n: old_n, var } if *old_n == n && var.key_eq(&fvar_id) => e.clone(),
        LetValueView::Reset { .. } => LetValue::reset(n, fvar_id),
        _ => unreachable!("LetValue.updateReset!: not a `reset`"),
    }
}

/// `LetValue.updateReuse!` (`LetValue.updateReuseImp`).
pub(crate) fn let_value_update_reuse(
    e: &LetValue,
    var: FVarId,
    i: CtorInfo,
    update_header: bool,
    args: LArray<Arg>,
) -> LetValue {
    match e.view() {
        LetValueView::Reuse {
            var: old_var,
            i: old_i,
            update_header: old_header,
            args: old_args,
        } if old_var.key_eq(&var)
            && same(old_i, &i)
            && old_header == update_header
            && same(old_args, &args) =>
        {
            e.clone()
        }
        LetValueView::Reuse { .. } => LetValue::reuse(var, i, update_header, args),
        _ => unreachable!("LetValue.updateReuse!: not a `reuse`"),
    }
}

/// `LetValue.updateBox!` (`LetValue.updateBoxImp`).
pub(crate) fn let_value_update_box(e: &LetValue, ty: Expr, fvar_id: FVarId) -> LetValue {
    match e.view() {
        LetValueView::Box {
            ty: old_ty,
            fvar_id: old,
        } if same(old_ty, &ty) && old.key_eq(&fvar_id) => e.clone(),
        LetValueView::Box { .. } => LetValue::r#box(ty, fvar_id),
        _ => unreachable!("LetValue.updateBox!: not a `box`"),
    }
}

/// `LetValue.updateUnbox!` (`LetValue.updateUnboxImp`).
pub(crate) fn let_value_update_unbox(e: &LetValue, fvar_id: FVarId) -> LetValue {
    match e.view() {
        LetValueView::Unbox { fvar_id: old } if old.key_eq(&fvar_id) => e.clone(),
        LetValueView::Unbox { .. } => LetValue::unbox(fvar_id),
        _ => unreachable!("LetValue.updateUnbox!: not an `unbox`"),
    }
}

/// `LetValue.updateIsShared!` (`LetValue.updateIsSharedImp`).
pub(crate) fn let_value_update_is_shared(e: &LetValue, fvar_id: FVarId) -> LetValue {
    match e.view() {
        LetValueView::IsShared { fvar_id: old } if old.key_eq(&fvar_id) => e.clone(),
        LetValueView::IsShared { .. } => LetValue::is_shared(fvar_id),
        _ => unreachable!("LetValue.updateIsShared!: not an `isShared`"),
    }
}

/// `LetValue.updateFVar!` (`LetValue.updateFVarImp`).
pub(crate) fn let_value_update_fvar(e: &LetValue, fvar_id: FVarId, args: LArray<Arg>) -> LetValue {
    match e.view() {
        LetValueView::Fvar {
            fvar_id: old,
            args: old_args,
        } if old.key_eq(&fvar_id) && same(old_args, &args) => e.clone(),
        _ => LetValue::fvar(fvar_id, args),
    }
}

/// `LetValue.updateArgs!` (`LetValue.updateArgsImp`).
pub(crate) fn let_value_update_args(e: &LetValue, args: LArray<Arg>) -> LetValue {
    match e.view() {
        LetValueView::Const {
            decl_name,
            us,
            args: old,
        } => {
            if same(old, &args) {
                e.clone()
            } else {
                LetValue::r#const(decl_name.clone(), us.clone(), args)
            }
        }
        LetValueView::Fvar { fvar_id, args: old } => {
            if same(old, &args) {
                e.clone()
            } else {
                LetValue::fvar(fvar_id.clone(), args)
            }
        }
        LetValueView::Pap { r#fn, args: old } => {
            if same(old, &args) {
                e.clone()
            } else {
                LetValue::pap(r#fn.clone(), args)
            }
        }
        LetValueView::Fap { r#fn, args: old } => {
            if same(old, &args) {
                e.clone()
            } else {
                LetValue::fap(r#fn.clone(), args)
            }
        }
        LetValueView::Ctor { i, args: old } => {
            if same(old, &args) {
                e.clone()
            } else {
                LetValue::ctor(i.clone(), args)
            }
        }
        LetValueView::Reuse {
            var,
            i,
            update_header,
            args: old,
        } => {
            if same(old, &args) {
                e.clone()
            } else {
                LetValue::reuse(var.clone(), i.clone(), update_header, args)
            }
        }
        _ => unreachable!("LetValue.updateArgs!: a value without arguments"),
    }
}

/// `Code.updateLet!` (`updateLetImp`).
pub(crate) fn code_update_let(c: &Code, decl: LetDecl, k: Code) -> Code {
    match c.view() {
        CodeView::Let {
            decl: old,
            k: old_k,
        } if old_k.ptr_eq(&k) && old.ptr_eq(&decl) => c.clone(),
        CodeView::Let { .. } => Code::r#let(decl, k),
        _ => unreachable!("Code.updateLet!: not a `let`"),
    }
}

/// `Code.updateFun!` (`updateFunImp`), for `fun` and `jp`.
pub(crate) fn code_update_fun(c: &Code, decl: FunDecl, k: Code) -> Code {
    match c.view() {
        CodeView::Fun {
            decl: old,
            k: old_k,
        }
        | CodeView::Jp {
            decl: old,
            k: old_k,
        } if old_k.ptr_eq(&k) && old.ptr_eq(&decl) => c.clone(),
        CodeView::Fun { .. } => Code::fun(decl, k),
        CodeView::Jp { .. } => Code::jp(decl, k),
        _ => unreachable!("Code.updateFun!: not a `fun` or `jp`"),
    }
}

/// `Code.updateJmp!` (`updateJmpImp`).
pub(crate) fn code_update_jmp(c: &Code, fvar_id: FVarId, args: LArray<Arg>) -> Code {
    match c.view() {
        CodeView::Jmp {
            fvar_id: old,
            args: old_args,
        } if old.key_eq(&fvar_id) && same(old_args, &args) => c.clone(),
        CodeView::Jmp { .. } => Code::jmp(fvar_id, args),
        _ => unreachable!("Code.updateJmp!: not a `jmp`"),
    }
}

/// `Code.updateCases!` (`updateCasesImp`).
pub(crate) fn code_update_cases(
    c: &Code,
    result_type: Expr,
    discr: FVarId,
    alts: LArray<Alt>,
) -> Code {
    match c.view() {
        CodeView::Cases { cases } => {
            if same(cases.alts(), &alts)
                && cases.result_type().ptr_eq(&result_type)
                && cases.discr().key_eq(&discr)
            {
                c.clone()
            } else {
                Code::cases(Cases::mk(
                    cases.type_name().clone(),
                    result_type,
                    discr,
                    alts,
                ))
            }
        }
        _ => unreachable!("Code.updateCases!: not a `cases`"),
    }
}

/// `Code.updateReturn!` (`updateReturnImp`).
pub(crate) fn code_update_return(c: &Code, fvar_id: FVarId) -> Code {
    match c.view() {
        CodeView::Return { fvar_id: old } if old.key_eq(&fvar_id) => c.clone(),
        CodeView::Return { .. } => Code::r#return(fvar_id),
        _ => unreachable!("Code.updateReturn!: not a `return`"),
    }
}

/// `Code.updateCont!` (`updateContImp`): `c` itself when the continuation is the same object.
pub(crate) fn code_update_cont(c: &Code, k2: Code) -> Code {
    match c.view() {
        CodeView::Let { k, .. }
        | CodeView::Oset { k, .. }
        | CodeView::Uset { k, .. }
        | CodeView::Sset { k, .. }
        | CodeView::SetTag { k, .. }
        | CodeView::Inc { k, .. }
        | CodeView::Dec { k, .. }
        | CodeView::Del { k, .. }
            if same(k, &k2) =>
        {
            c.clone()
        }
        CodeView::Let { decl, .. } => Code::r#let(decl.clone(), k2),
        CodeView::Oset { fvar_id, i, y, .. } => {
            Code::oset(fvar_id.clone(), i.clone(), y.clone(), k2)
        }
        CodeView::Uset { fvar_id, i, y, .. } => {
            Code::uset(fvar_id.clone(), i.clone(), y.clone(), k2)
        }
        CodeView::Sset {
            fvar_id,
            i,
            offset,
            y,
            ty,
            ..
        } => Code::sset(
            fvar_id.clone(),
            i.clone(),
            offset.clone(),
            y.clone(),
            ty.clone(),
            k2,
        ),
        CodeView::SetTag { fvar_id, cidx, .. } => Code::set_tag(fvar_id.clone(), cidx.clone(), k2),
        CodeView::Inc {
            fvar_id,
            n,
            check,
            persistent,
            ..
        } => Code::inc(fvar_id.clone(), n.clone(), check, persistent, k2),
        CodeView::Dec {
            fvar_id,
            n,
            check,
            persistent,
            objs_q,
            ..
        } => Code::dec(
            fvar_id.clone(),
            n.clone(),
            check,
            persistent,
            objs_q.clone(),
            k2,
        ),
        CodeView::Del { fvar_id, .. } => Code::del(fvar_id.clone(), k2),
        _ => unreachable!("Code.updateCont!: no continuation"),
    }
}

/// `Code.updateUnreach!` (`updateUnreachImp`): `c` itself when the type is the same object.
pub(crate) fn code_update_unreach(c: &Code, ty: Expr) -> Code {
    match c.view() {
        CodeView::Unreach { r#type } if same(r#type, &ty) => c.clone(),
        CodeView::Unreach { .. } => Code::unreach(ty),
        _ => unreachable!("Code.updateUnreach!: not an `unreach`"),
    }
}

/// `Alt.updateAlt!` (`updateAltImp`): `alt` itself when the parameters and the code are the same
/// objects.
pub(crate) fn alt_update_alt(alt: &Alt, params: LArray<Param>, k: Code) -> Alt {
    match alt.view() {
        AltView::Alt {
            ctor_name,
            params: ps,
            code,
        } => {
            if same(code, &k) && same(ps, &params) {
                alt.clone()
            } else {
                Alt::alt(ctor_name.clone(), params, k)
            }
        }
        _ => unreachable!("Alt.updateAlt!: not an `alt`"),
    }
}

/// `Code.updateAlts!` (`updateAltsImp`): a new `Cases.mk` unless `alts` is the array itself.
pub(crate) fn code_update_alts(c: &Code, alts: LArray<Alt>) -> Code {
    match c.view() {
        CodeView::Cases { cases } if same(cases.alts(), &alts) => c.clone(),
        CodeView::Cases { cases } => Code::cases(cases.clone().with_alts(alts)),
        _ => unreachable!("Code.updateAlts!: not a `cases`"),
    }
}

/// `Lean.Compiler.LCNF.Arg.toExpr`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Arg.toExpr", boxed, red_arg(x1), repr(x0 = u8))]
pub fn arg_to_expr(_pu: Purity, arg: Arg) -> Expr {
    arg_expr(&arg)
}

fn arg_expr(arg: &Arg) -> Expr {
    match arg.view() {
        ArgView::Erased => crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
            .get()
            .clone(),
        ArgView::Fvar { fvar_id } => Expr::fvar(fvar_id.clone()),
        ArgView::Type { expr } => expr.clone(),
    }
}

const MODULE: &str = "Lean.Compiler.LCNF.Basic";

/// `collectType` (private): adds the free variables of the LCNF type `e` to `s`. The last call of
/// each branch is a tail call in Lean: the spine is a loop here.
pub(crate) fn collect_type(mut e: &Expr, mut s: FVarIdHashSet) -> FVarIdHashSet {
    loop {
        if !e.has_fvar() {
            return s;
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                s = collect_type(binder_type, s);
                e = body;
            }
            ExprView::App { r#fn, arg } => {
                s = collect_type(arg, s);
                e = r#fn;
            }
            ExprView::Fvar { fvar_id } => return s.insert(fvar_id.clone()),
            ExprView::Mdata { expr, .. } => e = expr,
            // `unreachable!` of type `FVarIdHashSet → FVarIdHashSet`, whose default is
            // `fun _ => {}`.
            ExprView::Proj { .. } | ExprView::LetE { .. } => {
                return crate::compiler::panic_at(
                    FVarIdHashSet::empty(),
                    "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.collectType",
                    MODULE,
                    1134,
                    29,
                    "unreachable code has been reached",
                );
            }
            _ => return s,
        }
    }
}

/// `collectArg` (private).
pub(crate) fn collect_arg(arg: &Arg, s: FVarIdHashSet) -> FVarIdHashSet {
    match arg.view() {
        ArgView::Erased => s,
        ArgView::Fvar { fvar_id } => s.insert(fvar_id.clone()),
        ArgView::Type { expr } => collect_type(expr, s),
    }
}

/// `collectArgs` (private).
pub(crate) fn collect_args(args: &LArray<Arg>, s: FVarIdHashSet) -> FVarIdHashSet {
    args.iter().fold(s, |s, a| collect_arg(a, s))
}

/// `collectLetValue` (private).
pub(crate) fn collect_let_value(e: &LetValue, s: FVarIdHashSet) -> FVarIdHashSet {
    match e.view() {
        LetValueView::Fvar { fvar_id, args } => collect_args(args, s.insert(fvar_id.clone())),
        LetValueView::Const { args, .. }
        | LetValueView::Pap { args, .. }
        | LetValueView::Fap { args, .. }
        | LetValueView::Ctor { args, .. } => collect_args(args, s),
        LetValueView::Proj {
            r#struct: fvar_id, ..
        }
        | LetValueView::Sproj { var: fvar_id, .. }
        | LetValueView::Uproj { var: fvar_id, .. }
        | LetValueView::Oproj { var: fvar_id, .. }
        | LetValueView::Reset { var: fvar_id, .. }
        | LetValueView::Box { fvar_id, .. }
        | LetValueView::Unbox { fvar_id }
        | LetValueView::IsShared { fvar_id } => s.insert(fvar_id.clone()),
        LetValueView::Lit { .. } | LetValueView::Erased => s,
        LetValueView::Reuse { var, args, .. } => collect_args(args, s.insert(var.clone())),
    }
}

/// `collectParams` (private).
pub(crate) fn collect_params(ps: &LArray<Param>, s: FVarIdHashSet) -> FVarIdHashSet {
    ps.iter().fold(s, |s, p| collect_type(p.r#type(), s))
}

pub(crate) fn fun_decl_used(decl: &FunDecl, s: FVarIdHashSet) -> FVarIdHashSet {
    code_used(
        decl.value(),
        collect_params(decl.params(), collect_type(decl.r#type(), s)),
    )
}

/// `Code.collectUsed`'s body: each case's last call is a tail call, so the continuation spine is
/// a loop here.
pub(crate) fn code_used(mut code: &Code, mut s: FVarIdHashSet) -> FVarIdHashSet {
    loop {
        match code.view() {
            CodeView::Let { decl, k } => {
                s = collect_let_value(decl.value(), collect_type(decl.r#type(), s));
                code = k;
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                s = fun_decl_used(decl, s);
                code = k;
            }
            CodeView::Cases { cases } => {
                let s = s.insert(cases.discr().clone());
                let s = collect_type(cases.result_type(), s);
                return cases.alts().iter().fold(s, |s, alt| match alt.view() {
                    AltView::Default { code: k } | AltView::CtorAlt { code: k, .. } => {
                        code_used(k, s)
                    }
                    AltView::Alt {
                        params, code: k, ..
                    } => code_used(k, collect_params(params, s)),
                });
            }
            CodeView::Return { fvar_id } => return s.insert(fvar_id.clone()),
            CodeView::Unreach { r#type } => return collect_type(r#type, s),
            CodeView::Jmp { fvar_id, args } => {
                return collect_args(args, s.insert(fvar_id.clone()));
            }
            CodeView::Sset { fvar_id, y, k, .. } | CodeView::Uset { fvar_id, y, k, .. } => {
                s = s.insert(fvar_id.clone()).insert(y.clone());
                code = k;
            }
            CodeView::Oset { fvar_id, y, k, .. } => {
                s = s.insert(fvar_id.clone());
                if let ArgView::Fvar { fvar_id: y } = y.view() {
                    s = s.insert(y.clone());
                }
                code = k;
            }
            CodeView::Inc { fvar_id, k, .. }
            | CodeView::Dec { fvar_id, k, .. }
            | CodeView::Del { fvar_id, k }
            | CodeView::SetTag { fvar_id, k, .. } => {
                s = s.insert(fvar_id.clone());
                code = k;
            }
        }
    }
}

/// `Lean.Compiler.LCNF.FunDecl.collectUsed`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.collectUsed", boxed, repr(x0 = u8))]
pub fn fun_decl_collect_used(_pu: Purity, decl: FunDecl, s: FVarIdHashSet) -> FVarIdHashSet {
    fun_decl_used(&decl, s)
}

/// `Lean.Compiler.LCNF.Code.collectUsed`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Code.collectUsed", boxed, repr(x0 = u8))]
pub fn code_collect_used(_pu: Purity, code: Code, s: FVarIdHashSet) -> FVarIdHashSet {
    code_used(&code, s)
}

/// `Lean.Compiler.LCNF.collectUsedAtExpr`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.collectUsedAtExpr")]
pub fn collect_used_at_expr(s: FVarIdHashSet, e: Expr) -> FVarIdHashSet {
    collect_type(&e, s)
}

/// `Lean.Compiler.LCNF.CodeDecl.collectUsed`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.CodeDecl.collectUsed", boxed, repr(x0 = u8))]
pub fn code_decl_collect_used(_pu: Purity, code_decl: CodeDecl, s: FVarIdHashSet) -> FVarIdHashSet {
    code_decl_used(&code_decl, s)
}

pub(crate) fn code_decl_used(code_decl: &CodeDecl, s: FVarIdHashSet) -> FVarIdHashSet {
    match code_decl.view() {
        CodeDeclView::Let { decl } => {
            collect_let_value(decl.value(), collect_type(decl.r#type(), s))
        }
        CodeDeclView::Jp { decl } | CodeDeclView::Fun { decl } => fun_decl_used(decl, s),
        CodeDeclView::Sset { fvar_id, y, .. } | CodeDeclView::Uset { fvar_id, y, .. } => {
            s.insert(fvar_id.clone()).insert(y.clone())
        }
        CodeDeclView::Oset { fvar_id, y, .. } => {
            let s = s.insert(fvar_id.clone());
            if let ArgView::Fvar { fvar_id: y } = y.view() {
                s.insert(y.clone())
            } else {
                s
            }
        }
        CodeDeclView::Inc { fvar_id, .. }
        | CodeDeclView::Dec { fvar_id, .. }
        | CodeDeclView::SetTag { fvar_id, .. }
        | CodeDeclView::Del { fvar_id } => s.insert(fvar_id.clone()),
    }
}

/// `Lean.Compiler.LCNF.markRecDecls`: marks `recursive` the declarations of the block that an
/// application in it names. Lean's `NameSet` is only queried for the block's own names, so it is
/// one flag per declaration here (pass-internal state, spec 023 FR71).
#[lean_obj::lean_export("Lean.Compiler.LCNF.markRecDecls", boxed, repr(x0 = u8))]
pub fn mark_rec_decls(_pu: Purity, decls: LArray<Decl>) -> LArray<Decl> {
    let mut is_rec = vec![false; decls.len()];
    // `visit`: the last call of each case is a tail call.
    fn visit(decls: &LArray<Decl>, is_rec: &mut [bool], mut code: &Code) {
        loop {
            match code.view() {
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    visit(decls, is_rec, decl.value());
                    code = k;
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        visit(decls, is_rec, alt_code(alt));
                    }
                    return;
                }
                CodeView::Unreach { .. } | CodeView::Jmp { .. } | CodeView::Return { .. } => {
                    return;
                }
                CodeView::Let { decl, k } => {
                    if let LetValueView::Const { decl_name, .. }
                    | LetValueView::Fap {
                        r#fn: decl_name, ..
                    }
                    | LetValueView::Pap {
                        r#fn: decl_name, ..
                    } = decl.value().view()
                    {
                        // `isRec.insert declName`, queried later by name: every declaration of
                        // the block with that name.
                        for (i, d) in decls.iter().enumerate() {
                            if d.to_signature().name().key_eq(decl_name) {
                                is_rec[i] = true;
                            }
                        }
                    }
                    code = k;
                }
                CodeView::Oset { k, .. }
                | CodeView::Uset { k, .. }
                | CodeView::Sset { k, .. }
                | CodeView::Inc { k, .. }
                | CodeView::Dec { k, .. }
                | CodeView::Del { k, .. }
                | CodeView::SetTag { k, .. } => code = k,
            }
        }
    }
    for d in decls.iter() {
        if let DeclValueView::Code { code } = d.value().view() {
            visit(&decls, &mut is_rec, code);
        }
    }
    // `decls.map` (`Array.mapMUnsafe`): the array itself when empty.
    if decls.is_empty() {
        return decls;
    }
    decls
        .iter()
        .zip(is_rec)
        .map(|(d, rec)| {
            if rec {
                d.clone().with_recursive(true)
            } else {
                d.clone()
            }
        })
        .collect()
}

/// `Lean.Compiler.LCNF.instantiateRangeArgs`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.instantiateRangeArgs", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4), red_arg_boxed, repr(x0 = u8))]
pub fn instantiate_range_args(
    _pu: Purity,
    e: &Expr,
    begin_idx: &Nat,
    end_idx: &Nat,
    args: LArray<Arg>,
) -> Expr {
    if e.loose_bvar_range() == 0 {
        e.clone()
    } else {
        let subst: LArray<Expr> = args.iter().map(arg_expr).collect();
        slean_leanobj::instantiate::instantiate_range(e, begin_idx, end_idx, &subst)
    }
}

/// `Lean.Compiler.LCNF.instantiateRevRangeArgs`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.instantiateRevRangeArgs", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4), red_arg_boxed, repr(x0 = u8))]
pub fn instantiate_rev_range_args(
    _pu: Purity,
    e: &Expr,
    begin_idx: &Nat,
    end_idx: &Nat,
    args: LArray<Arg>,
) -> Expr {
    if e.loose_bvar_range() == 0 {
        e.clone()
    } else {
        let subst: LArray<Expr> = args.iter().map(arg_expr).collect();
        slean_leanobj::instantiate::instantiate_rev_range(e, begin_idx, end_idx, &subst)
    }
}

/// An auto-param's tactic as `declareTacticSyntax` stores it (Lean/Elab/Binders.lean,
/// `quoteAutoTactic`: no source information, atoms by `mkAtom`): `binderTactic`'s tactic sequence,
/// `Tactic.tacticSeq (Tactic.tacticSeq1Indented [tac])` for a single tactic `tac`.
pub fn auto_tactic_seq(
    tac: lean_types::init::prelude::Syntax,
) -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{SourceInfo, Syntax};
    let null = Syntax::node(
        SourceInfo::none(),
        auto_kind(&["null"]),
        LArray::from_vec(vec![tac]),
    );
    let seq1 = Syntax::node(
        SourceInfo::none(),
        auto_kind(&["Lean", "Parser", "Tactic", "tacticSeq1Indented"]),
        LArray::from_vec(vec![null]),
    );
    Syntax::node(
        SourceInfo::none(),
        auto_kind(&["Lean", "Parser", "Tactic", "tacticSeq"]),
        LArray::from_vec(vec![seq1]),
    )
}

/// The name with components `cs`.
pub fn auto_kind(cs: &[&str]) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::Name;
    cs.iter().fold(Name::anonymous(), |n, c| {
        Name::str(n, lean_obj::LString::new(c))
    })
}

/// The value of the 32 `_auto_N` constants of LCNF/Basic.lean: the tactic of its `(h : pu = …
/// := by purity_tac)` constructor fields. `purity_tac` is `scoped macro "purity_tac" : tactic` in
/// `Lean.Compiler.LCNF`, so its node kind is `Lean.Compiler.LCNF.tacticPurity_tac`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_15",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_13",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_11",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_9",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_7",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_5",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_3",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.CodeDecl._auto_1",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_19", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_17", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_15", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_13", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_11", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_9", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_7", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_5", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_3", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Alt._auto_1", module = "Lean.Compiler.LCNF.Basic")]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_25",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_23",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_21",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_19",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_17",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_15",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_13",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_11",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_9",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_7",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_5",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_3",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.LetValue._auto_1",
    module = "Lean.Compiler.LCNF.Basic"
)]
#[lean_obj::lean_export("Lean.Compiler.LCNF.Arg._auto_1", module = "Lean.Compiler.LCNF.Basic")]
pub fn purity_tac_auto() -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{SourceInfo, Syntax};
    let atom = Syntax::atom(SourceInfo::none(), lean_obj::LString::new("purity_tac"));
    auto_tactic_seq(Syntax::node(
        SourceInfo::none(),
        auto_kind(&["Lean", "Compiler", "LCNF", "tacticPurity_tac"]),
        LArray::from_vec(vec![atom]),
    ))
}

/// `tacticPurity_tac` (LCNF/Basic.lean), the parser descriptor that `scoped macro "purity_tac" :
/// tactic` declares: `ParserDescr.node `Lean.Compiler.LCNF.tacticPurity_tac 1024
/// (ParserDescr.nonReservedSymbol "purity_tac" false)`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.tacticPurity_tac",
    module = "Lean.Compiler.LCNF.Basic"
)]
pub fn tactic_purity_tac() -> lean_types::init::prelude::ParserDescr {
    use lean_types::init::prelude::{ParserDescr, ParserDescrApi};
    ParserDescr::node(
        auto_kind(&["Lean", "Compiler", "LCNF", "tacticPurity_tac"]),
        Nat::small(1024),
        ParserDescr::non_reserved_symbol(lean_obj::LString::new("purity_tac"), false),
    )
}
