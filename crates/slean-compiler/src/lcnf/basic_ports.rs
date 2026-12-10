//! Ported from Lean/Compiler/LCNF/Basic.lean: the `implemented_by` targets of the `update*!`
//! functions (`Arg.updateTypeImp` … `updateFunDeclCoreImp`), exported for the compiled callers.
//! Each mirrors its Lean definition: `==` is the type's `BEq` (`FVarId`s and `Name`s compare by
//! name, `Nat`s by value), `ptrEq` compares objects, and a value of the wrong constructor takes
//! Lean's `unreachable!`: the panic message at its line and column, then the type's default.

pub mod entries {
    use crate::lcnf::basic::same;
    use lean_calls::lean::compiler::lcnf::basic as lb;
    use lean_containers::key::Key;
    use lean_obj::{LArray, Nat};
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::lcnf::basic::{
        Alt, AltView, Arg, ArgView, Cases, Code, CodeView, CtorInfo, FunDecl, LetDecl, LetValue,
        LetValueView, Param, Purity,
    };
    use lean_types::lean::expr::{Expr, FVarId};
    use lean_types::lean::level::Level;
    use lean_types::prelude::*;

    const MODULE: &str = "Lean.Compiler.LCNF.Basic";

    /// Lean's `unreachable!` in the private definition `decl` of Basic.lean, at `line` and column 9
    /// (every one of these is `  | _ => unreachable!`): the panic message, then `default`.
    fn unreachable<T: lean_obj::Value>(default: T, decl: &str, line: u32) -> T {
        crate::panic_at(
            default,
            &format!("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.{decl}"),
            MODULE,
            line,
            9,
            "unreachable code has been reached",
        )
    }

    fn default_code(pu: Purity) -> Code {
        lb::inst_inhabited_code(pu as u8).default().clone()
    }

    fn default_let_value(pu: Purity) -> LetValue {
        lb::inst_inhabited_let_value(pu as u8).default().clone()
    }

    fn default_arg(pu: Purity) -> Arg {
        lb::inst_inhabited_arg(pu as u8).default().clone()
    }

    fn default_alt(pu: Purity) -> Alt {
        lb::inst_inhabited_alt(pu as u8).default().clone()
    }

    /// `Arg.updateTypeImp` (lines 120–123).
    pub fn arg_update_type_imp(pu: Purity, arg: Arg, ty2: Expr) -> Arg {
        match arg.view() {
            ArgView::Type { expr } => {
                if same(expr, &ty2) {
                    arg
                } else {
                    Arg::r#type(ty2)
                }
            }
            _ => unreachable(default_arg(pu), "Arg.updateTypeImp", 123),
        }
    }

    /// `Arg.updateFVarImp` (lines 127–130).
    pub fn arg_update_fvar_imp(pu: Purity, arg: Arg, fvar_id2: FVarId) -> Arg {
        match arg.view() {
            ArgView::Fvar { fvar_id } => {
                if fvar_id2.key_eq(fvar_id) {
                    arg
                } else {
                    Arg::fvar(fvar_id2)
                }
            }
            _ => unreachable(default_arg(pu), "Arg.updateFVarImp", 130),
        }
    }

    /// `LetValue.updateProjImp` (lines 242–248).
    pub fn let_value_update_proj_imp(pu: Purity, e: LetValue, fvar_id2: FVarId) -> LetValue {
        match e.view() {
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                if r#struct.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::proj(type_name.clone(), idx.clone(), fvar_id2)
                }
            }
            LetValueView::Sproj { n, offset, var } => {
                if var.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::sproj(n.clone(), offset.clone(), fvar_id2)
                }
            }
            LetValueView::Uproj { i, var } => {
                if var.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::uproj(i.clone(), fvar_id2)
                }
            }
            LetValueView::Oproj { i, var } => {
                if var.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::oproj(i.clone(), fvar_id2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateProjImp", 248),
        }
    }

    /// `LetValue.updateConstImp` (lines 252–255).
    pub fn let_value_update_const_imp(
        pu: Purity,
        e: LetValue,
        decl_name2: Name,
        us2: lean_types::List<Level>,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => {
                if decl_name.key_eq(&decl_name2) && same(us, &us2) && same(args, &args2) {
                    e
                } else {
                    LetValue::r#const(decl_name2, us2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateConstImp", 255),
        }
    }

    /// `LetValue.updateFVarImp` (lines 259–262).
    pub fn let_value_update_fvar_imp(
        pu: Purity,
        e: LetValue,
        fvar_id2: FVarId,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Fvar { fvar_id, args } => {
                if fvar_id.key_eq(&fvar_id2) && same(args, &args2) {
                    e
                } else {
                    LetValue::fvar(fvar_id2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateFVarImp", 262),
        }
    }

    /// `LetValue.updateResetImp` (lines 266–269).
    pub fn let_value_update_reset_imp(
        pu: Purity,
        e: LetValue,
        n2: Nat,
        fvar_id2: FVarId,
    ) -> LetValue {
        match e.view() {
            LetValueView::Reset { n, var } => {
                if *n == n2 && var.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::reset(n2, fvar_id2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateResetImp", 269),
        }
    }

    /// `LetValue.updateReuseImp` (lines 273–281).
    pub fn let_value_update_reuse_imp(
        pu: Purity,
        e: LetValue,
        var2: FVarId,
        i2: CtorInfo,
        update_header2: bool,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Reuse {
                var,
                i,
                update_header,
                args,
            } => {
                if var.key_eq(&var2)
                    && same(i, &i2)
                    && update_header == update_header2
                    && same(args, &args2)
                {
                    e
                } else {
                    LetValue::reuse(var2, i2, update_header2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateReuseImp", 281),
        }
    }

    /// `LetValue.updateFapImp` (lines 286–289).
    pub fn let_value_update_fap_imp(
        pu: Purity,
        e: LetValue,
        decl_name2: Name,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Fap { r#fn, args } => {
                if r#fn.key_eq(&decl_name2) && same(args, &args2) {
                    e
                } else {
                    LetValue::fap(decl_name2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateFapImp", 289),
        }
    }

    /// `LetValue.updatePapImp` (lines 293–296).
    pub fn let_value_update_pap_imp(
        pu: Purity,
        e: LetValue,
        decl_name2: Name,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Pap { r#fn, args } => {
                if r#fn.key_eq(&decl_name2) && same(args, &args2) {
                    e
                } else {
                    LetValue::pap(decl_name2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updatePapImp", 296),
        }
    }

    /// `LetValue.updateBoxImp` (lines 300–303).
    pub fn let_value_update_box_imp(
        pu: Purity,
        e: LetValue,
        ty2: Expr,
        fvar_id2: FVarId,
    ) -> LetValue {
        match e.view() {
            LetValueView::Box { ty, fvar_id } => {
                if same(ty, &ty2) && fvar_id.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::r#box(ty2, fvar_id2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateBoxImp", 303),
        }
    }

    /// `LetValue.updateUnboxImp` (lines 307–310).
    pub fn let_value_update_unbox_imp(pu: Purity, e: LetValue, fvar_id2: FVarId) -> LetValue {
        match e.view() {
            LetValueView::Unbox { fvar_id } => {
                if fvar_id.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::unbox(fvar_id2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateUnboxImp", 310),
        }
    }

    /// `LetValue.updateIsSharedImp` (lines 314–317).
    pub fn let_value_update_is_shared_imp(pu: Purity, e: LetValue, fvar_id2: FVarId) -> LetValue {
        match e.view() {
            LetValueView::IsShared { fvar_id } => {
                if fvar_id.key_eq(&fvar_id2) {
                    e
                } else {
                    LetValue::is_shared(fvar_id2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateIsSharedImp", 317),
        }
    }

    /// `LetValue.updateArgsImp` (lines 321–330).
    pub fn let_value_update_args_imp(pu: Purity, e: LetValue, args2: LArray<Arg>) -> LetValue {
        let v = match e.view() {
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => (!same(args, &args2))
                .then(|| LetValue::r#const(decl_name.clone(), us.clone(), args2)),
            LetValueView::Fvar { fvar_id, args } => {
                (!same(args, &args2)).then(|| LetValue::fvar(fvar_id.clone(), args2))
            }
            LetValueView::Pap { r#fn, args } => {
                (!same(args, &args2)).then(|| LetValue::pap(r#fn.clone(), args2))
            }
            LetValueView::Fap { r#fn, args } => {
                (!same(args, &args2)).then(|| LetValue::fap(r#fn.clone(), args2))
            }
            LetValueView::Ctor { i, args } => {
                (!same(args, &args2)).then(|| LetValue::ctor(i.clone(), args2))
            }
            LetValueView::Reuse {
                var,
                i,
                update_header,
                args,
            } => (!same(args, &args2))
                .then(|| LetValue::reuse(var.clone(), i.clone(), update_header, args2)),
            _ => return unreachable(default_let_value(pu), "LetValue.updateArgsImp", 330),
        };
        v.unwrap_or(e)
    }

    /// `updateAltCodeImp` (lines 589–593): no `unreachable!`, every alternative has code.
    pub fn update_alt_code_imp(_pu: Purity, alt: Alt, k2: Code) -> Alt {
        crate::lcnf::basic::alt_update_code(&alt, k2)
    }

    /// `updateAltImp` (lines 597–600).
    pub fn update_alt_imp(pu: Purity, alt: Alt, ps2: LArray<Param>, k2: Code) -> Alt {
        match alt.view() {
            AltView::Alt {
                ctor_name,
                params,
                code,
            } => {
                if same(code, &k2) && same(params, &ps2) {
                    alt
                } else {
                    Alt::alt(ctor_name.clone(), ps2, k2)
                }
            }
            _ => unreachable(default_alt(pu), "updateAltImp", 600),
        }
    }

    /// `updateAltsImp` (lines 604–607).
    pub fn update_alts_imp(pu: Purity, c: Code, alts: LArray<Alt>) -> Code {
        match c.view() {
            CodeView::Cases { cases } => {
                if same(cases.alts(), &alts) {
                    c
                } else {
                    Code::cases(cases.clone().with_alts(alts))
                }
            }
            _ => unreachable(default_code(pu), "updateAltsImp", 607),
        }
    }

    /// `updateCasesImp` (lines 611–618).
    pub fn update_cases_imp(
        pu: Purity,
        c: Code,
        result_type: Expr,
        discr: FVarId,
        alts: LArray<Alt>,
    ) -> Code {
        match c.view() {
            CodeView::Cases { cases } => {
                if same(cases.alts(), &alts)
                    && same(cases.result_type(), &result_type)
                    && cases.discr().key_eq(&discr)
                {
                    c
                } else {
                    Code::cases(Cases::mk(
                        cases.type_name().clone(),
                        result_type,
                        discr,
                        alts,
                    ))
                }
            }
            _ => unreachable(default_code(pu), "updateCasesImp", 618),
        }
    }

    /// `updateLetImp` (lines 622–625).
    pub fn update_let_imp(pu: Purity, c: Code, decl2: LetDecl, k2: Code) -> Code {
        match c.view() {
            CodeView::Let { decl, k } => {
                if same(k, &k2) && same(decl, &decl2) {
                    c
                } else {
                    Code::r#let(decl2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateLetImp", 625),
        }
    }

    /// `updateContImp` (lines 629–642): every constructor with a continuation, `fun` and `jp`
    /// included.
    pub fn update_cont_imp(pu: Purity, c: Code, k2: Code) -> Code {
        match c.view() {
            CodeView::Let { k, .. }
            | CodeView::Fun { k, .. }
            | CodeView::Jp { k, .. }
            | CodeView::Oset { k, .. }
            | CodeView::Sset { k, .. }
            | CodeView::Uset { k, .. }
            | CodeView::SetTag { k, .. }
            | CodeView::Inc { k, .. }
            | CodeView::Dec { k, .. }
            | CodeView::Del { k, .. }
                if same(k, &k2) =>
            {
                c
            }
            CodeView::Fun { decl, .. } => Code::fun(decl.clone(), k2),
            CodeView::Jp { decl, .. } => Code::jp(decl.clone(), k2),
            CodeView::Let { .. }
            | CodeView::Oset { .. }
            | CodeView::Sset { .. }
            | CodeView::Uset { .. }
            | CodeView::SetTag { .. }
            | CodeView::Inc { .. }
            | CodeView::Dec { .. }
            | CodeView::Del { .. } => crate::lcnf::basic::code_update_cont(&c, k2),
            _ => unreachable(default_code(pu), "updateContImp", 642),
        }
    }

    /// `updateFunImp` (lines 646–650).
    pub fn update_fun_imp(pu: Purity, c: Code, decl2: FunDecl, k2: Code) -> Code {
        match c.view() {
            CodeView::Fun { decl, k } => {
                if same(k, &k2) && same(decl, &decl2) {
                    c
                } else {
                    Code::fun(decl2, k2)
                }
            }
            CodeView::Jp { decl, k } => {
                if same(k, &k2) && same(decl, &decl2) {
                    c
                } else {
                    Code::jp(decl2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateFunImp", 650),
        }
    }

    /// `updateReturnImp` (lines 654–657).
    pub fn update_return_imp(pu: Purity, c: Code, fvar_id2: FVarId) -> Code {
        match c.view() {
            CodeView::Return { fvar_id } => {
                if fvar_id.key_eq(&fvar_id2) {
                    c
                } else {
                    Code::r#return(fvar_id2)
                }
            }
            _ => unreachable(default_code(pu), "updateReturnImp", 657),
        }
    }

    /// `updateJmpImp` (lines 661–664).
    pub fn update_jmp_imp(pu: Purity, c: Code, fvar_id2: FVarId, args2: LArray<Arg>) -> Code {
        match c.view() {
            CodeView::Jmp { fvar_id, args } => {
                if fvar_id.key_eq(&fvar_id2) && same(args, &args2) {
                    c
                } else {
                    Code::jmp(fvar_id2, args2)
                }
            }
            _ => unreachable(default_code(pu), "updateJmpImp", 664),
        }
    }

    /// `updateUnreachImp` (lines 668–671).
    pub fn update_unreach_imp(pu: Purity, c: Code, ty2: Expr) -> Code {
        match c.view() {
            CodeView::Unreach { r#type } => {
                if same(r#type, &ty2) {
                    c
                } else {
                    Code::unreach(ty2)
                }
            }
            _ => unreachable(default_code(pu), "updateUnreachImp", 671),
        }
    }

    /// `updateSsetImp` (lines 675–683): the variables compare as objects (`ptrEq`).
    pub fn update_sset_imp(
        pu: Purity,
        c: Code,
        fvar_id2: FVarId,
        i2: Nat,
        offset2: Nat,
        y2: FVarId,
        ty2: Expr,
        k2: Code,
    ) -> Code {
        match c.view() {
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty,
                k,
            } => {
                if same(fvar_id, &fvar_id2)
                    && *i == i2
                    && *offset == offset2
                    && same(y, &y2)
                    && same(ty, &ty2)
                    && same(k, &k2)
                {
                    c
                } else {
                    Code::sset(fvar_id2, i2, offset2, y2, ty2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateSsetImp", 683),
        }
    }

    /// `updateOsetImp` (lines 685–693).
    pub fn update_oset_imp(
        pu: Purity,
        c: Code,
        fvar_id2: FVarId,
        i2: Nat,
        y2: Arg,
        k2: Code,
    ) -> Code {
        match c.view() {
            CodeView::Oset { fvar_id, i, y, k } => {
                if same(fvar_id, &fvar_id2) && *i == i2 && same(y, &y2) && same(k, &k2) {
                    c
                } else {
                    Code::oset(fvar_id2, i2, y2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateOsetImp", 693),
        }
    }

    /// `updateUsetImp` (lines 701–709).
    pub fn update_uset_imp(
        pu: Purity,
        c: Code,
        fvar_id2: FVarId,
        i2: Nat,
        y2: FVarId,
        k2: Code,
    ) -> Code {
        match c.view() {
            CodeView::Uset { fvar_id, i, y, k } => {
                if same(fvar_id, &fvar_id2) && *i == i2 && same(y, &y2) && same(k, &k2) {
                    c
                } else {
                    Code::uset(fvar_id2, i2, y2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateUsetImp", 709),
        }
    }

    /// `updateSetTagImp` (lines 714–722).
    pub fn update_set_tag_imp(pu: Purity, c: Code, fvar_id2: FVarId, cidx2: Nat, k2: Code) -> Code {
        match c.view() {
            CodeView::SetTag { fvar_id, cidx, k } => {
                if same(fvar_id, &fvar_id2) && *cidx == cidx2 && same(k, &k2) {
                    c
                } else {
                    Code::set_tag(fvar_id2, cidx2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateSetTagImp", 722),
        }
    }

    /// `updateIncImp` (lines 727–739).
    pub fn update_inc_imp(
        pu: Purity,
        c: Code,
        fvar_id2: FVarId,
        n2: Nat,
        check2: bool,
        persistent2: bool,
        k2: Code,
    ) -> Code {
        match c.view() {
            CodeView::Inc {
                fvar_id,
                n,
                check,
                persistent,
                k,
            } => {
                if same(fvar_id, &fvar_id2)
                    && *n == n2
                    && check == check2
                    && persistent == persistent2
                    && same(k, &k2)
                {
                    c
                } else {
                    Code::inc(fvar_id2, n2, check2, persistent2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateIncImp", 739),
        }
    }

    /// `updateDecImp` (lines 744–757).
    pub fn update_dec_imp(
        pu: Purity,
        c: Code,
        fvar_id2: FVarId,
        n2: Nat,
        check2: bool,
        persistent2: bool,
        objs2: lean_types::Option<Nat>,
        k2: Code,
    ) -> Code {
        match c.view() {
            CodeView::Dec {
                fvar_id,
                n,
                check,
                persistent,
                objs_q,
                k,
            } => {
                if same(fvar_id, &fvar_id2)
                    && *n == n2
                    && check == check2
                    && persistent == persistent2
                    && same(objs_q, &objs2)
                    && same(k, &k2)
                {
                    c
                } else {
                    Code::dec(fvar_id2, n2, check2, persistent2, objs2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateDecImp", 757),
        }
    }

    /// `updateDelImp` (lines 762–770).
    pub fn update_del_imp(pu: Purity, c: Code, fvar_id2: FVarId, k2: Code) -> Code {
        match c.view() {
            CodeView::Del { fvar_id, k } => {
                if same(fvar_id, &fvar_id2) && same(k, &k2) {
                    c
                } else {
                    Code::del(fvar_id2, k2)
                }
            }
            _ => unreachable(default_code(pu), "updateDelImp", 770),
        }
    }

    /// `updateParamCoreImp` (lines 775–779).
    pub fn update_param_core_imp(_pu: Purity, p: Param, ty: Expr) -> Param {
        if same(&ty, p.r#type()) {
            p
        } else {
            p.with_type(ty)
        }
    }

    /// `updateLetDeclCoreImp` (lines 788–792).
    pub fn update_let_decl_core_imp(
        _pu: Purity,
        decl: LetDecl,
        ty: Expr,
        value: LetValue,
    ) -> LetDecl {
        if same(&ty, decl.r#type()) && same(&value, decl.value()) {
            decl
        } else {
            decl.with_type(ty).with_value(value)
        }
    }

    /// `updateFunDeclCoreImp` (lines 801–805): a new declaration, `⟨fvarId, binderName, params,
    /// type, value⟩`.
    pub fn update_fun_decl_core_imp(
        _pu: Purity,
        decl: FunDecl,
        ty: Expr,
        params: LArray<Param>,
        value: Code,
    ) -> FunDecl {
        if same(&ty, decl.r#type()) && same(&params, decl.params()) && same(&value, decl.value()) {
            decl
        } else {
            FunDecl::mk(
                decl.fvar_id().clone(),
                decl.binder_name().clone(),
                params,
                ty,
                value,
            )
        }
    }
}
