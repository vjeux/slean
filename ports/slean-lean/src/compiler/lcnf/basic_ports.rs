//! Ported from Lean/Compiler/LCNF/Basic.lean: the `implemented_by` targets of the `update*!`
//! functions (`Arg.updateTypeImp` … `updateFunDeclCoreImp`), exported for the compiled callers.
//! Each mirrors its Lean definition: `==` is the type's `BEq` (`FVarId`s and `Name`s compare by
//! name, `Nat`s by value), `ptrEq` compares objects, and a value of the wrong constructor takes
//! Lean's `unreachable!`: the panic message at its line and column, then the type's default.

pub mod entries {
    use crate::compiler::lcnf::basic::same;
    use crate::core::rt::core_m::CoreOps;
    use lean_obj::{LArray, Nat, Obj};
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
    use lean_types::lean::compiler::lcnf::basic::{
        Alt, AltView, Arg, ArgView, Cases, Code, CodeDecl, CodeDeclView, CodeView, CtorInfo, Decl,
        DeclValue, DeclValueView, FunDecl, LetDecl, LetValue, LetValueView, LitValue, Param,
        Purity,
    };
    use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
    use lean_types::lean::level::Level;
    use lean_types::prelude::*;
    use slean_rt::containers::key::Key;

    use crate::compiler::lcnf::basic::FVarIdHashSet;

    /// The `default` of a derived `Inhabited` instance (Lean represents `Inhabited` by its field).
    fn inhabited<T: lean_obj::Value>(inst: Obj) -> T {
        T::from_obj(inst)
    }

    const MODULE: &str = "Lean.Compiler.LCNF.Basic";

    /// Lean's `unreachable!` in the private definition `decl` of Basic.lean, at `line` and column 9
    /// (every one of these is `  | _ => unreachable!`): the panic message, then `default`.
    fn unreachable<T: lean_obj::Value>(default: T, decl: &str, line: u32) -> T {
        crate::compiler::panic_at(
            default,
            &format!("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.{decl}"),
            MODULE,
            line,
            9,
            "unreachable code has been reached",
        )
    }

    fn default_code(pu: Purity) -> Code {
        inhabited(
            crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_code(
                pu as u8,
            ),
        )
    }

    fn default_let_value(pu: Purity) -> LetValue {
        inhabited(crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_let_value(
            pu as u8,
        ))
    }

    fn default_arg(pu: Purity) -> Arg {
        inhabited(
            crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_arg(
                pu as u8,
            ),
        )
    }

    fn default_alt(pu: Purity) -> Alt {
        inhabited(
            crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_alt(
                pu as u8,
            ),
        )
    }

    /// `Arg.updateTypeImp` (lines 120–123).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Arg.updateTypeImp", boxed, repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Arg.updateFVarImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateProjImp", boxed, repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateConstImp", boxed, red_arg(x1, x2, x3, x4), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateFVarImp", boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed, repr(x0 = u8))]
    pub fn let_value_update_fvar_imp(
        pu: Purity,
        e: &LetValue,
        fvar_id2: FVarId,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Fvar { fvar_id, args } => {
                if fvar_id.key_eq(&fvar_id2) && same(args, &args2) {
                    e.clone()
                } else {
                    LetValue::fvar(fvar_id2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateFVarImp", 262),
        }
    }

    /// `LetValue.updateResetImp` (lines 266–269).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateResetImp", boxed, red_arg(x1, x2, x3), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateReuseImp", boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed, repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateFapImp", boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed, repr(x0 = u8))]
    pub fn let_value_update_fap_imp(
        pu: Purity,
        e: &LetValue,
        decl_name2: Name,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Fap { r#fn, args } => {
                if r#fn.key_eq(&decl_name2) && same(args, &args2) {
                    e.clone()
                } else {
                    LetValue::fap(decl_name2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updateFapImp", 289),
        }
    }

    /// `LetValue.updatePapImp` (lines 293–296).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updatePapImp", boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed, repr(x0 = u8))]
    pub fn let_value_update_pap_imp(
        pu: Purity,
        e: &LetValue,
        decl_name2: Name,
        args2: LArray<Arg>,
    ) -> LetValue {
        match e.view() {
            LetValueView::Pap { r#fn, args } => {
                if r#fn.key_eq(&decl_name2) && same(args, &args2) {
                    e.clone()
                } else {
                    LetValue::pap(decl_name2, args2)
                }
            }
            _ => unreachable(default_let_value(pu), "LetValue.updatePapImp", 296),
        }
    }

    /// `LetValue.updateBoxImp` (lines 300–303).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateBoxImp", boxed, red_arg(x1, x2, x3), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateUnboxImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateIsSharedImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.LetValue.updateArgsImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltCodeImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
    pub fn update_alt_code_imp(_pu: Purity, alt: Alt, k2: Code) -> Alt {
        crate::compiler::lcnf::basic::alt_update_code(&alt, k2)
    }

    /// `updateAltImp` (lines 597–600).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltImp", boxed, repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateAltsImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateCasesImp", boxed, red_arg(x1, x2, x3, x4), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetImp", boxed, red_arg(x1, x2, x3), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateContImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
            | CodeView::Del { .. } => crate::compiler::lcnf::basic::code_update_cont(&c, k2),
            _ => unreachable(default_code(pu), "updateContImp", 642),
        }
    }

    /// `updateFunImp` (lines 646–650).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunImp", boxed, red_arg(x1, x2, x3), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateReturnImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateJmpImp", boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed, repr(x0 = u8))]
    pub fn update_jmp_imp(pu: Purity, c: &Code, fvar_id2: FVarId, args2: LArray<Arg>) -> Code {
        match c.view() {
            CodeView::Jmp { fvar_id, args } => {
                if fvar_id.key_eq(&fvar_id2) && same(args, &args2) {
                    c.clone()
                } else {
                    Code::jmp(fvar_id2, args2)
                }
            }
            _ => unreachable(default_code(pu), "updateJmpImp", 664),
        }
    }

    /// `updateUnreachImp` (lines 668–671).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateUnreachImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateSsetImp", boxed, red_arg(x1, x2, x3, x4, x5, x6, x7), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateOsetImp", boxed, red_arg(x1, x2, x3, x4, x5), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateUsetImp", boxed, red_arg(x1, x2, x3, x4, x5), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateSetTagImp", boxed, red_arg(x1, x2, x3, x4), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateIncImp", boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed, repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateDecImp", boxed, red_arg(x1, x2, x3, x4, x5, x6, x7), red_arg_boxed, repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateDelImp", boxed, red_arg(x1, x2, x3), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateParamCoreImp", boxed, red_arg(x1, x2), repr(x0 = u8))]
    pub fn update_param_core_imp(_pu: Purity, p: Param, ty: Expr) -> Param {
        if same(&ty, p.r#type()) {
            p
        } else {
            p.with_type(ty)
        }
    }

    /// `updateLetDeclCoreImp` (lines 788–792).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateLetDeclCoreImp", boxed, red_arg(x1, x2, x3), repr(x0 = u8))]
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
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.updateFunDeclCoreImp", boxed, red_arg(x1, x2, x3, x4), repr(x0 = u8))]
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

    /// `Param.toExpr` (line 72).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Param.toExpr", boxed, red_arg(x1), repr(x0 = u8))]
    pub fn param_to_expr(_pu: Purity, p: Param) -> Expr {
        Expr::fvar(p.fvar_id().clone())
    }

    /// `Param.toArg` (line 111).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Param.toArg", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn param_to_arg(_pu: Purity, p: &Param) -> Arg {
        Arg::fvar(p.fvar_id().clone())
    }

    /// `CtorInfo.isRef` (line 153): `size > 0 || usize > 0 || ssize > 0`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CtorInfo.isRef", boxed)]
    pub fn ctor_info_is_ref(info: &CtorInfo) -> bool {
        let zero = Nat::from_u64(0);
        *info.size() > zero || *info.usize() > zero || *info.ssize() > zero
    }

    /// `CtorInfo.isScalar` (line 156).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CtorInfo.isScalar", boxed)]
    pub fn ctor_info_is_scalar(info: &CtorInfo) -> bool {
        !ctor_info_is_ref(info)
    }

    /// `CtorInfo.type` (line 159): `ImpureType.object` or `ImpureType.tagged`, Lean's constants.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CtorInfo.type", boxed)]
    pub fn ctor_info_type(info: &CtorInfo) -> Expr {
        if ctor_info_is_ref(info) {
            crate::lean_globals::lean::compiler::lcnf::types::OBJECT
                .get()
                .clone()
        } else {
            crate::lean_globals::lean::compiler::lcnf::types::TAGGED
                .get()
                .clone()
        }
    }

    /// `Arg.toLetValue` (line 237). The `#[]` is the module's closed term, shared by every result.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Arg.toLetValue", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn arg_to_let_value(_pu: Purity, arg: &Arg) -> LetValue {
        match arg.view() {
            ArgView::Fvar { fvar_id } => LetValue::fvar(
                fvar_id.clone(),
                crate::compiler::closed!(LArray<Arg>, LArray::new()),
            ),
            ArgView::Erased | ArgView::Type { .. } => LetValue::erased(),
        }
    }

    /// `FunDecl.fvarId` (line 400).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.fvarId", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_fvar_id(_pu: Purity, d: &FunDecl) -> FVarId {
        d.fvar_id().clone()
    }

    /// `FunDecl.binderName` (line 404).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.binderName", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_binder_name(_pu: Purity, d: &FunDecl) -> Name {
        d.binder_name().clone()
    }

    /// `FunDecl.params` (line 408).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.params", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_params(_pu: Purity, d: &FunDecl) -> LArray<Param> {
        d.params().clone()
    }

    /// `FunDecl.type` (line 412).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.type", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_type(_pu: Purity, d: &FunDecl) -> Expr {
        d.r#type().clone()
    }

    /// `FunDecl.value` (line 416).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.value", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_value(_pu: Purity, d: &FunDecl) -> Code {
        d.value().clone()
    }

    /// `FunDecl.updateBinderName` (line 420): a new declaration.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.updateBinderName", boxed, red_arg(x1, x2), repr(x0 = u8))]
    pub fn fun_decl_update_binder_name(_pu: Purity, d: FunDecl, new: Name) -> FunDecl {
        FunDecl::mk(
            d.fvar_id().clone(),
            new,
            d.params().clone(),
            d.r#type().clone(),
            d.value().clone(),
        )
    }

    /// `FunDecl.toParam` (line 425).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.toParam", boxed, red_arg(x1 borrowed, x2), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_to_param(_pu: Purity, d: &FunDecl, borrow: bool) -> Param {
        Param::mk(
            d.fvar_id().clone(),
            d.binder_name().clone(),
            d.r#type().clone(),
            borrow,
        )
    }

    /// `Cases.typeName` (line 430).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Cases.typeName", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn cases_type_name(_pu: Purity, c: &Cases) -> Name {
        c.type_name().clone()
    }

    /// `Cases.resultType` (line 434).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Cases.resultType", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn cases_result_type(_pu: Purity, c: &Cases) -> Expr {
        c.result_type().clone()
    }

    /// `Cases.discr` (line 438).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Cases.discr", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn cases_discr(_pu: Purity, c: &Cases) -> FVarId {
        c.discr().clone()
    }

    /// `Cases.alts` (line 442).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Cases.alts", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn cases_alts(_pu: Purity, c: &Cases) -> LArray<Alt> {
        c.alts().clone()
    }

    /// `Cases.updateAlts` (line 446): a new `Cases.mk`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Cases.updateAlts", boxed, red_arg(x1, x2), repr(x0 = u8))]
    pub fn cases_update_alts(_pu: Purity, c: Cases, new: LArray<Alt>) -> Cases {
        Cases::mk(
            c.type_name().clone(),
            c.result_type().clone(),
            c.discr().clone(),
            new,
        )
    }

    /// `FunDecl.getArity` (line 453).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.FunDecl.getArity", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn fun_decl_get_arity(_pu: Purity, d: &FunDecl) -> Nat {
        Nat::from_u64(d.params().len() as u64)
    }

    /// `CodeDecl.fvarId` (line 479).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CodeDecl.fvarId", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn code_decl_fvar_id(_pu: Purity, d: &CodeDecl) -> FVarId {
        match d.view() {
            CodeDeclView::Let { decl } => decl.fvar_id().clone(),
            CodeDeclView::Fun { decl } | CodeDeclView::Jp { decl } => decl.fvar_id().clone(),
            CodeDeclView::Uset { fvar_id, .. }
            | CodeDeclView::Sset { fvar_id, .. }
            | CodeDeclView::Inc { fvar_id, .. }
            | CodeDeclView::Dec { fvar_id, .. }
            | CodeDeclView::Del { fvar_id, .. }
            | CodeDeclView::Oset { fvar_id, .. }
            | CodeDeclView::SetTag { fvar_id, .. } => fvar_id.clone(),
        }
    }

    /// `Alt.getCode` (line 574).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Alt.getCode", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn alt_get_code(_pu: Purity, alt: &Alt) -> Code {
        crate::compiler::lcnf::basic::alt_code(alt).clone()
    }

    /// `Code.isDecl` (line 826).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.isDecl", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn code_is_decl(_pu: Purity, c: &Code) -> bool {
        matches!(
            c.view(),
            CodeView::Let { .. } | CodeView::Fun { .. } | CodeView::Jp { .. }
        )
    }

    /// `Code.isFun` (line 830).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.isFun", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn code_is_fun(_pu: Purity, c: &Code) -> bool {
        matches!(c.view(), CodeView::Fun { .. })
    }

    /// `Code.isReturnOf` (line 834).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.isReturnOf", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn code_is_return_of(_pu: Purity, c: &Code, fvar_id2: &FVarId) -> bool {
        matches!(c.view(), CodeView::Return { fvar_id } if fvar_id.key_eq(fvar_id2))
    }

    /// `DeclValue.size` (line 931).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.DeclValue.size", boxed, repr(x0 = u8))]
    pub fn decl_value_size(pu: Purity, v: &DeclValue) -> Nat {
        match v.view() {
            DeclValueView::Code { code } => crate::compiler::lcnf::basic::code_size(pu, code),
            DeclValueView::Extern { .. } => Nat::from_u64(0),
        }
    }

    /// `Decl.size` (line 1032).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.size", boxed, repr(x0 = u8))]
    pub fn decl_size(pu: Purity, d: &Decl) -> Nat {
        decl_value_size(pu, d.value())
    }

    /// `Decl.getArity` (line 1035).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.getArity", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_get_arity(_pu: Purity, d: &Decl) -> Nat {
        Nat::from_u64(d.to_signature().params().len() as u64)
    }

    /// The declaration's `inlineAttr?`.
    fn inline_kind(d: &Decl) -> Option<InlineAttributeKind> {
        d.inline_attr_q().get().map(|k| k.get())
    }

    /// `Decl.inlineAttr` (line 1038).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.inlineAttr", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_inline_attr(_pu: Purity, d: &Decl) -> bool {
        inline_kind(d) == Some(InlineAttributeKind::Inline)
    }

    /// `Decl.noinlineAttr` (line 1041).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.noinlineAttr", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_noinline_attr(_pu: Purity, d: &Decl) -> bool {
        inline_kind(d) == Some(InlineAttributeKind::Noinline)
    }

    /// `Decl.inlineIfReduceAttr` (line 1044).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.inlineIfReduceAttr", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_inline_if_reduce_attr(_pu: Purity, d: &Decl) -> bool {
        inline_kind(d) == Some(InlineAttributeKind::InlineIfReduce)
    }

    /// `Decl.alwaysInlineAttr` (line 1047).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.alwaysInlineAttr", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_always_inline_attr(_pu: Purity, d: &Decl) -> bool {
        inline_kind(d) == Some(InlineAttributeKind::AlwaysInline)
    }

    /// `Decl.inlineable` (line 1051): any inline attribute but `noinline`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.inlineable", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_inlineable(_pu: Purity, d: &Decl) -> bool {
        matches!(inline_kind(d), Some(k) if k != InlineAttributeKind::Noinline)
    }

    /// `Code.toCodeDecl!` (lines 484–495): the declaration a code's head binds, else Lean's
    /// `unreachable!` under the definition's public name.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.toCodeDecl!", boxed, repr(x0 = u8))]
    pub fn code_to_code_decl_x21(pu: Purity, c: &Code) -> CodeDecl {
        match c.view() {
            CodeView::Let { decl, .. } => CodeDecl::r#let(decl.clone()),
            CodeView::Fun { decl, .. } => CodeDecl::fun(decl.clone()),
            CodeView::Jp { decl, .. } => CodeDecl::jp(decl.clone()),
            CodeView::Oset { fvar_id, i, y, .. } => {
                CodeDecl::oset(fvar_id.clone(), i.clone(), y.clone())
            }
            CodeView::Uset { fvar_id, i, y, .. } => {
                CodeDecl::uset(fvar_id.clone(), i.clone(), y.clone())
            }
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty,
                ..
            } => CodeDecl::sset(
                fvar_id.clone(),
                i.clone(),
                offset.clone(),
                y.clone(),
                ty.clone(),
            ),
            CodeView::SetTag { fvar_id, cidx, .. } => {
                CodeDecl::set_tag(fvar_id.clone(), cidx.clone())
            }
            CodeView::Inc {
                fvar_id,
                n,
                check,
                persistent,
                ..
            } => CodeDecl::inc(fvar_id.clone(), n.clone(), check, persistent),
            CodeView::Dec {
                fvar_id,
                n,
                check,
                persistent,
                objs_q,
                ..
            } => CodeDecl::dec(
                fvar_id.clone(),
                n.clone(),
                check,
                persistent,
                objs_q.clone(),
            ),
            CodeView::Del { fvar_id, .. } => CodeDecl::del(fvar_id.clone()),
            _ => crate::compiler::panic_at(
                inhabited(crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_code_decl(
                    pu as u8,
                )),
                "Lean.Compiler.LCNF.Code.toCodeDecl!",
                MODULE,
                495,
                9,
                "unreachable code has been reached",
            ),
        }
    }

    /// `Code.size.go` (lines 841–848): `n` plus the code's weight.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.size.go", boxed, repr(x0 = u8))]
    pub fn code_size_go(_pu: Purity, c: &Code, n: Nat) -> Nat {
        let n = n.to_u64().unwrap_or(u64::MAX);
        Nat::from_u64(crate::compiler::lcnf::basic::size_go(c, n))
    }

    type SizeLeResult = lean_types::init::prelude::Result<lean_obj::Obj, Nat, lean_obj::Obj>;

    /// `Code.sizeLe.inc` (lines 856–858): the count plus one, an `EStateM` error (with that count)
    /// once it passes `n`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.sizeLe.inc",
        boxed
    )]
    pub fn code_size_le_inc(n: &Nat, s: &Nat) -> SizeLeResult {
        let s = s.add(&Nat::from_u64(1));
        if s <= *n {
            SizeLeResult::ok(lean_obj::Obj::boxed(0), s)
        } else {
            SizeLeResult::error(lean_obj::Obj::boxed(0), s)
        }
    }

    /// `Code.sizeLe.go` (lines 860–867), from the count `s`: the final count, or an error with the
    /// count that passed `n`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.sizeLe.go", boxed, repr(x0 = u8))]
    pub fn code_size_le_go(_pu: Purity, n: &Nat, c: &Code, s: Nat) -> SizeLeResult {
        let mut count = s.to_u64().unwrap_or(u64::MAX);
        let limit = n.to_u64().unwrap_or(u64::MAX);
        match crate::compiler::lcnf::basic::size_le_go(c, &mut count, limit) {
            Ok(()) => SizeLeResult::ok(lean_obj::Obj::boxed(0), Nat::from_u64(count)),
            Err(()) => SizeLeResult::error(lean_obj::Obj::boxed(0), Nat::from_u64(count)),
        }
    }

    /// `Decl.isCasesOnParam?` (lines 1076–1085): the index of the parameter a code made of
    /// declarations then `cases` cases on.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.isCasesOnParam?", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_is_cases_on_param_q(_pu: Purity, d: &Decl) -> lean_types::Option<Nat> {
        let DeclValueView::Code { code } = d.value().view() else {
            return lean_types::Option::none();
        };
        let mut c = code;
        loop {
            match c.view() {
                CodeView::Let { k, .. } | CodeView::Jp { k, .. } | CodeView::Fun { k, .. } => c = k,
                CodeView::Cases { cases } => {
                    let params = d.to_signature().params();
                    return match params
                        .iter()
                        .position(|p| p.fvar_id().key_eq(cases.discr()))
                    {
                        Some(i) => lean_types::Option::some(Nat::from_u64(i as u64)),
                        None => lean_types::Option::none(),
                    };
                }
                _ => return lean_types::Option::none(),
            }
        }
    }

    /// `hasLocalInst` (lines 1096–1102): whether the arrow type has an instance-implicit binder,
    /// or an implicit one whose type is an arrow to a class. `isArrowClass? d` runs first in each
    /// binder: Lean hoists the nested action out of the disjunction.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.hasLocalInst", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn has_local_inst(
        m: &mut lean_types::monad::CoreM<'_>,
        ty: Expr,
    ) -> Result<bool, lean_types::lean::exception::Exception> {
        let mut ty = ty;
        loop {
            let ExprView::ForallE {
                binder_type,
                body,
                binder_info,
                ..
            } = ty.view()
            else {
                return Ok(false);
            };
            let arrow =
                crate::compiler::lcnf::types::entries::is_arrow_class_q(m, binder_type.clone())?;
            if binder_info == BinderInfo::InstImplicit
                || (binder_info == BinderInfo::Implicit && arrow.get().is_some())
            {
                return Ok(true);
            }
            let next = body.clone();
            ty = next;
        }
    }

    /// `Decl.isTemplateLike` (lines 1107–1116), in Lean's order. `hasLocalInst decl.type` runs
    /// first (the first condition's nested action is hoisted), `isInstanceReducible` only when
    /// the first condition fails.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.isTemplateLike", boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn decl_is_template_like(
        m: &mut lean_types::monad::CoreM<'_>,
        pu: Purity,
        d: Decl,
    ) -> Result<bool, lean_types::lean::exception::Exception> {
        let name = d.to_signature().name().clone();
        let env = m.env().clone();
        let local_inst = has_local_inst(m, d.to_signature().r#type().clone())?;
        if !crate::compiler_ir::compiler::specialize::has_nospecialize_attribute(
            env.clone(),
            name.clone(),
        ) && local_inst
        {
            return Ok(true);
        }
        if crate::env::reducibility_attrs::is_instance_reducible_core(m.env().clone(), name.clone())
        {
            return Ok(true);
        }
        Ok(decl_inlineable(pu, &d)
            || crate::compiler_ir::compiler::specialize::has_specialize_attribute(env, name))
    }

    /// `collectType` (lines 1118–1129).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.collectType")]
    pub fn collect_type(e: Expr, s: FVarIdHashSet) -> FVarIdHashSet {
        crate::compiler::lcnf::basic::collect_type(&e, s)
    }

    /// `collectArg`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.collectArg", boxed, red_arg(x1, x2), repr(x0 = u8))]
    pub fn collect_arg(_pu: Purity, arg: Arg, s: FVarIdHashSet) -> FVarIdHashSet {
        crate::compiler::lcnf::basic::collect_arg(&arg, s)
    }

    /// `collectArgs`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.collectArgs", boxed, repr(x0 = u8))]
    pub fn collect_args(_pu: Purity, args: &LArray<Arg>, s: FVarIdHashSet) -> FVarIdHashSet {
        crate::compiler::lcnf::basic::collect_args(args, s)
    }

    /// `collectLetValue`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.collectLetValue", boxed, repr(x0 = u8))]
    pub fn collect_let_value(_pu: Purity, e: LetValue, s: FVarIdHashSet) -> FVarIdHashSet {
        crate::compiler::lcnf::basic::collect_let_value(&e, s)
    }

    /// `collectParams`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.collectParams", boxed, red_arg(x1 borrowed, x2), red_arg_boxed, repr(x0 = u8))]
    pub fn collect_params(_pu: Purity, ps: &LArray<Param>, s: FVarIdHashSet) -> FVarIdHashSet {
        crate::compiler::lcnf::basic::collect_params(ps, s)
    }

    /// `.const n []` for a constant name of one string component: the module's closed term.
    fn const0(n: &'static str) -> Expr {
        Expr::r#const(
            Name::str(Name::anonymous(), lean_obj::LString::new(n)),
            lean_types::List::nil(),
        )
    }

    /// `LitValue.impureTypeScalarNumLit e n` (lines 96–103): `n` as a literal of the scalar impure
    /// type `e` (`ImpureType.uint8` … `.usize`, each `.const T []`), truncated as `Nat.toUIntN`
    /// does; any other type panics with Lean's message and gives `default` (`.nat 0`).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LitValue.impureTypeScalarNumLit", boxed)]
    pub fn lit_value_impure_type_scalar_num_lit(e: &Expr, n: &Nat) -> LitValue {
        use crate::compiler::lcnf::constant_fold::nat_to_u64_wrapping;
        use lean_types::init::prelude::NameView;
        use lean_types::lean::expr::ExprView;
        if let ExprView::Const { decl_name, us } = e.view() {
            if us.is_nil() {
                if let NameView::Str { pre, str } = decl_name.view() {
                    if matches!(pre.view(), NameView::Anonymous) {
                        let v = || nat_to_u64_wrapping(n);
                        match str.as_str() {
                            "UInt8" => return LitValue::uint8(v() as u8),
                            "UInt16" => return LitValue::uint16(v() as u16),
                            "UInt32" => return LitValue::uint32(v() as u32),
                            "UInt64" => return LitValue::uint64(v()),
                            "USize" => return LitValue::usize(v()),
                            _ => {}
                        }
                    }
                }
            }
        }
        let shown = slean_leanobj::print::dbg_to_string(e);
        crate::compiler::panic_at(
            LitValue::nat(Nat::small(0)),
            "Lean.Compiler.LCNF.LitValue.impureTypeScalarNumLit",
            "Lean.Compiler.LCNF.Basic",
            103,
            9,
            &format!(
                "Provided invalid type to impureTypeScalarNumLit: {}",
                shown.as_str()
            ),
        )
    }

    /// `LitValue.toExpr` (lines 87–94): the fixed-width literals as `<T>.ofNat` applications.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LitValue.toExpr")]
    pub fn lit_value_to_expr(v: LitValue) -> Expr {
        use lean_types::lean::compiler::lcnf::basic::LitValueView;
        use lean_types::lean::expr::Literal;
        let of_nat = |c: Expr, n: Nat| Expr::app(c, Expr::lit(Literal::nat_val(n)));
        let ty_of_nat = |t: &'static str| -> Expr {
            Expr::r#const(
                Name::str(
                    Name::str(Name::anonymous(), lean_obj::LString::new(t)),
                    lean_obj::LString::new("ofNat"),
                ),
                lean_types::List::nil(),
            )
        };
        match v.view() {
            LitValueView::Nat { val } => Expr::lit(Literal::nat_val(val.clone())),
            LitValueView::Str { val } => Expr::lit(Literal::str_val(val.clone())),
            LitValueView::Uint8 { val } => of_nat(
                crate::compiler::closed!(Expr, ty_of_nat("UInt8")),
                Nat::from_u64(val as u64),
            ),
            LitValueView::Uint16 { val } => of_nat(
                crate::compiler::closed!(Expr, ty_of_nat("UInt16")),
                Nat::from_u64(val as u64),
            ),
            LitValueView::Uint32 { val } => of_nat(
                crate::compiler::closed!(Expr, ty_of_nat("UInt32")),
                Nat::from_u64(val as u64),
            ),
            LitValueView::Uint64 { val } => of_nat(
                crate::compiler::closed!(Expr, ty_of_nat("UInt64")),
                Nat::from_u64(val),
            ),
            LitValueView::Usize { val } => of_nat(
                crate::compiler::closed!(Expr, ty_of_nat("USize")),
                Nat::from_u64(val),
            ),
        }
    }

    /// `as.map Arg.toExpr`.
    fn args_to_exprs(args: &LArray<Arg>) -> LArray<Expr> {
        LArray::from_vec(
            args.iter()
                .map(|a| crate::compiler::lcnf::basic::arg_to_expr(Purity::Pure, a.clone()))
                .collect(),
        )
    }

    /// `LetValue.toExpr` (lines 334–352). The heads (`oproj`, `Bool.true`, …) are the module's
    /// closed terms; `ToExpr Nat` is `mkNatLit`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetValue.toExpr", boxed, repr(x0 = u8))]
    pub fn let_value_to_expr(_pu: Purity, e: LetValue) -> Expr {
        let app2 = |f: Expr, a: Expr, b: Expr| Expr::app(Expr::app(f, a), b);
        match e.view() {
            LetValueView::Lit { value } => lit_value_to_expr(value.clone()),
            LetValueView::Erased => crate::lean_globals::lean::compiler::lcnf::types::ERASED_EXPR
                .get()
                .clone(),
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => Expr::proj(type_name.clone(), idx.clone(), Expr::fvar(r#struct.clone())),
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => crate::data::vocab::expr::mk_app_n(
                Expr::r#const(decl_name.clone(), us.clone()),
                &args_to_exprs(args),
            ),
            LetValueView::Fvar { fvar_id, args } => crate::data::vocab::expr::mk_app_n(
                Expr::fvar(fvar_id.clone()),
                &args_to_exprs(args),
            ),
            LetValueView::Ctor { i, args } => crate::data::vocab::expr::mk_app_n(
                Expr::r#const(i.name().clone(), lean_types::List::nil()),
                &args_to_exprs(args),
            ),
            LetValueView::Fap { r#fn, args } | LetValueView::Pap { r#fn, args } => {
                crate::data::vocab::expr::mk_app_n(
                    Expr::r#const(r#fn.clone(), lean_types::List::nil()),
                    &args_to_exprs(args),
                )
            }
            LetValueView::Oproj { i, var } => app2(
                crate::compiler::closed!(Expr, const0("oproj")),
                crate::data::vocab::expr::mk_nat_lit(i.clone()),
                Expr::fvar(var.clone()),
            ),
            LetValueView::Uproj { i, var } => app2(
                crate::compiler::closed!(Expr, const0("uproj")),
                crate::data::vocab::expr::mk_nat_lit(i.clone()),
                Expr::fvar(var.clone()),
            ),
            LetValueView::Sproj { n, offset, var } => Expr::app(
                app2(
                    crate::compiler::closed!(Expr, const0("sproj")),
                    crate::data::vocab::expr::mk_nat_lit(n.clone()),
                    crate::data::vocab::expr::mk_nat_lit(offset.clone()),
                ),
                Expr::fvar(var.clone()),
            ),
            LetValueView::Reset { n, var } => app2(
                crate::compiler::closed!(Expr, const0("reset")),
                crate::data::vocab::expr::mk_nat_lit(n.clone()),
                Expr::fvar(var.clone()),
            ),
            LetValueView::Reuse {
                var,
                i,
                update_header,
                args,
            } => {
                let header = if update_header {
                    crate::compiler::closed!(Expr, bool_const("true"))
                } else {
                    crate::compiler::closed!(Expr, bool_const("false"))
                };
                let mut all = vec![
                    Expr::fvar(var.clone()),
                    Expr::r#const(i.name().clone(), lean_types::List::nil()),
                    header,
                ];
                all.extend(args_to_exprs(args).iter().cloned());
                crate::data::vocab::expr::mk_app_n(
                    crate::compiler::closed!(Expr, const0("reuse")),
                    &LArray::from_vec(all),
                )
            }
            LetValueView::Box { ty, fvar_id } => app2(
                crate::compiler::closed!(Expr, const0("box")),
                ty.clone(),
                Expr::fvar(fvar_id.clone()),
            ),
            LetValueView::Unbox { fvar_id } => Expr::app(
                crate::compiler::closed!(Expr, const0("unbox")),
                Expr::fvar(fvar_id.clone()),
            ),
            LetValueView::IsShared { fvar_id } => Expr::app(
                crate::compiler::closed!(Expr, const0("isShared")),
                Expr::fvar(fvar_id.clone()),
            ),
        }
    }

    /// `mkConst ``Bool.<b>`.
    fn bool_const(b: &'static str) -> Expr {
        Expr::r#const(
            Name::str(
                Name::str(Name::anonymous(), lean_obj::LString::new("Bool")),
                lean_obj::LString::new(b),
            ),
            lean_types::List::nil(),
        )
    }

    /// `Cases.getCtorNames` (lines 459–464): the constructors with an explicit alternative, by
    /// Lean's `NameSet.insert` from `{}`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Cases.getCtorNames", boxed, red_arg(x1 borrowed), red_arg_boxed, repr(x0 = u8))]
    pub fn cases_get_ctor_names(
        _pu: Purity,
        c: &Cases,
    ) -> lean_types::lean_std::data::tree_set::basic::TreeSet<Name> {
        c.alts().iter().fold(
            crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
                .get()
                .clone(),
            |s, alt| match alt.view() {
                AltView::Default { .. } => s,
                AltView::Alt { ctor_name, .. } => {
                    crate::data::data::name_map::basic::name_set_insert(s, ctor_name.clone())
                }
                AltView::CtorAlt { info, .. } => {
                    crate::data::data::name_map::basic::name_set_insert(s, info.name().clone())
                }
            },
        )
    }

    /// `Decl.castPurity!` (lines 1057–1061): the declaration itself when the purities agree, else
    /// Lean's panic (its message formats both) and `Decl`'s default at the other purity.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.castPurity!", boxed, repr(x0 = u8, x2 = u8))]
    pub fn decl_cast_purity_x21(pu1: Purity, d: &Decl, pu2: Purity) -> Decl {
        if pu1 == pu2 {
            return d.clone();
        }
        let name = |p: Purity| if p == Purity::Pure { "pure" } else { "impure" };
        crate::compiler::panic_at(
            inhabited(
                crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_decl(
                    pu2 as u8,
                ),
            ),
            "Lean.Compiler.LCNF.Decl.castPurity!",
            MODULE,
            1061,
            4,
            &format!(
                "Purity {} does not match {}, this is a bug",
                name(pu1),
                name(pu2)
            ),
        )
    }

    /// `Decl.instantiateTypeLevelParams` (line 1087).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.instantiateTypeLevelParams", boxed, red_arg(x1, x2), repr(x0 = u8))]
    pub fn decl_instantiate_type_level_params(
        _pu: Purity,
        d: Decl,
        us: lean_types::List<Level>,
    ) -> Expr {
        let s = d.to_signature();
        crate::meta::level_params::exports::instantiate_level_params_no_cache(
            s.r#type().clone(),
            s.level_params().clone(),
            us,
        )
    }

    /// `Decl.instantiateParamsLevelParams` (lines 1090–1091): `params.mapMono` of each parameter's
    /// `updateCore` with its type instantiated.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Decl.instantiateParamsLevelParams", boxed, repr(x0 = u8))]
    pub fn decl_instantiate_params_level_params(
        pu: Purity,
        d: Decl,
        us: lean_types::List<Level>,
    ) -> LArray<Param> {
        let s = d.to_signature();
        let r: Result<LArray<Param>, std::convert::Infallible> =
            crate::compiler::lcnf::basic::map_mono_m(s.params(), |p| {
                let ty = crate::meta::level_params::exports::instantiate_level_params_no_cache(
                    p.r#type().clone(),
                    s.level_params().clone(),
                    us.clone(),
                );
                Ok(update_param_core_imp(pu, p.clone(), ty))
            });
        match r {
            Ok(ps) => ps,
            Err(e) => match e {},
        }
    }

    /// `List.mapMono` (`mapMonoMImp`, Init/Data/List/BasicAux.lean): the very list when `f`
    /// returns the head and the tail comes back the same, else a new cons over the new tail.
    fn list_map_mono<T: lean_obj::Value>(
        l: &lean_types::List<T>,
        f: &impl Fn(&T) -> T,
    ) -> lean_types::List<T> {
        use lean_types::containers::ListView;
        match l.view() {
            ListView::Nil => l.clone(),
            ListView::Cons { head, tail } => {
                let b = f(head);
                let bs = list_map_mono(tail, f);
                if same(&b, head) && same(&bs, tail) {
                    l.clone()
                } else {
                    lean_types::List::cons(b, bs)
                }
            }
        }
    }

    /// `Array.mapMono` over an infallible function.
    fn array_map_mono<T: lean_obj::Value>(a: &LArray<T>, f: impl Fn(&T) -> T) -> LArray<T> {
        let r: Result<LArray<T>, std::convert::Infallible> =
            crate::compiler::lcnf::basic::map_mono_m(a, |x| Ok(f(x)));
        match r {
            Ok(a) => a,
            Err(e) => match e {},
        }
    }

    /// `Code.instantiateValueLevelParams`' `where` functions (lines 883–924), over the level
    /// parameters and the universes they instantiate.
    struct InstLevels {
        params: lean_types::List<Name>,
        us: lean_types::List<Level>,
    }

    impl InstLevels {
        fn level(&self, u: &Level) -> Level {
            crate::data::vocab::level::instantiate_params(
                u.clone(),
                self.params.clone(),
                self.us.clone(),
            )
        }

        fn expr(&self, e: &Expr) -> Expr {
            crate::meta::level_params::exports::instantiate_level_params_no_cache(
                e.clone(),
                self.params.clone(),
                self.us.clone(),
            )
        }

        fn params(&self, ps: &LArray<Param>) -> LArray<Param> {
            array_map_mono(ps, |p| {
                update_param_core_imp(Purity::Pure, p.clone(), self.expr(p.r#type()))
            })
        }

        fn alt(&self, alt: &Alt) -> Alt {
            match alt.view() {
                AltView::Default { code } => {
                    update_alt_code_imp(Purity::Pure, alt.clone(), self.code(code))
                }
                AltView::Alt { params, code, .. } => update_alt_imp(
                    Purity::Pure,
                    alt.clone(),
                    self.params(params),
                    self.code(code),
                ),
                // `Alt .pure` has no `ctorAlt`.
                AltView::CtorAlt { .. } => alt.clone(),
            }
        }

        fn arg(&self, arg: &Arg) -> Arg {
            match arg.view() {
                ArgView::Type { expr } => {
                    arg_update_type_imp(Purity::Pure, arg.clone(), self.expr(expr))
                }
                ArgView::Fvar { .. } | ArgView::Erased => arg.clone(),
            }
        }

        fn let_value(&self, e: &LetValue) -> LetValue {
            match e.view() {
                LetValueView::Const {
                    decl_name,
                    us,
                    args,
                } => let_value_update_const_imp(
                    Purity::Pure,
                    e.clone(),
                    decl_name.clone(),
                    list_map_mono(us, &|u| self.level(u)),
                    array_map_mono(args, |a| self.arg(a)),
                ),
                LetValueView::Fvar { fvar_id, args } => let_value_update_fvar_imp(
                    Purity::Pure,
                    e,
                    fvar_id.clone(),
                    array_map_mono(args, |a| self.arg(a)),
                ),
                _ => e.clone(),
            }
        }

        fn let_decl(&self, d: &LetDecl) -> LetDecl {
            update_let_decl_core_imp(
                Purity::Pure,
                d.clone(),
                self.expr(d.r#type()),
                self.let_value(d.value()),
            )
        }

        fn fun_decl(&self, d: &FunDecl) -> FunDecl {
            update_fun_decl_core_imp(
                Purity::Pure,
                d.clone(),
                self.expr(d.r#type()),
                self.params(d.params()),
                self.code(d.value()),
            )
        }

        fn code(&self, c: &Code) -> Code {
            match c.view() {
                CodeView::Let { decl, k } => {
                    let d = self.let_decl(decl);
                    update_let_imp(Purity::Pure, c.clone(), d, self.code(k))
                }
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    let d = self.fun_decl(decl);
                    update_fun_imp(Purity::Pure, c.clone(), d, self.code(k))
                }
                CodeView::Cases { cases } => update_cases_imp(
                    Purity::Pure,
                    c.clone(),
                    self.expr(cases.result_type()),
                    cases.discr().clone(),
                    array_map_mono(cases.alts(), |a| self.alt(a)),
                ),
                CodeView::Jmp { fvar_id, args } => update_jmp_imp(
                    Purity::Pure,
                    c,
                    fvar_id.clone(),
                    array_map_mono(args, |a| self.arg(a)),
                ),
                CodeView::Unreach { r#type } => {
                    update_unreach_imp(Purity::Pure, c.clone(), self.expr(r#type))
                }
                // `return`, and the impure constructors `Code .pure` has none of.
                _ => c.clone(),
            }
        }
    }

    /// `Code.instantiateValueLevelParams` (line 883).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Code.instantiateValueLevelParams")]
    pub fn code_instantiate_value_level_params(
        code: Code,
        level_params: lean_types::List<Name>,
        us: lean_types::List<Level>,
    ) -> Code {
        InstLevels {
            params: level_params,
            us,
        }
        .code(&code)
    }

    /// Its `instLevel`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instLevel"
    )]
    pub fn ivlp_inst_level(
        ps: lean_types::List<Name>,
        us: lean_types::List<Level>,
        u: Level,
    ) -> Level {
        InstLevels { params: ps, us }.level(&u)
    }

    /// Its `instExpr`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instExpr"
    )]
    pub fn ivlp_inst_expr(
        ps: lean_types::List<Name>,
        us: lean_types::List<Level>,
        e: Expr,
    ) -> Expr {
        InstLevels { params: ps, us }.expr(&e)
    }

    /// Its `instParams`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instParams"
    )]
    pub fn ivlp_inst_params(
        ps: lean_types::List<Name>,
        us: lean_types::List<Level>,
        params: LArray<Param>,
    ) -> LArray<Param> {
        InstLevels { params: ps, us }.params(&params)
    }

    /// Its `instAlt`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instAlt"
    )]
    pub fn ivlp_inst_alt(ps: lean_types::List<Name>, us: lean_types::List<Level>, alt: Alt) -> Alt {
        InstLevels { params: ps, us }.alt(&alt)
    }

    /// Its `instArg`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instArg"
    )]
    pub fn ivlp_inst_arg(ps: lean_types::List<Name>, us: lean_types::List<Level>, arg: Arg) -> Arg {
        InstLevels { params: ps, us }.arg(&arg)
    }

    /// Its `instLetValue`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instLetValue"
    )]
    pub fn ivlp_inst_let_value(
        ps: lean_types::List<Name>,
        us: lean_types::List<Level>,
        e: LetValue,
    ) -> LetValue {
        InstLevels { params: ps, us }.let_value(&e)
    }

    /// Its `instLetDecl`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instLetDecl"
    )]
    pub fn ivlp_inst_let_decl(
        ps: lean_types::List<Name>,
        us: lean_types::List<Level>,
        d: LetDecl,
    ) -> LetDecl {
        InstLevels { params: ps, us }.let_decl(&d)
    }

    /// Its `instFunDecl`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instFunDecl"
    )]
    pub fn ivlp_inst_fun_decl(
        ps: lean_types::List<Name>,
        us: lean_types::List<Level>,
        d: FunDecl,
    ) -> FunDecl {
        InstLevels { params: ps, us }.fun_decl(&d)
    }

    /// Its `instCode`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Code.instantiateValueLevelParams.instCode"
    )]
    pub fn ivlp_inst_code(
        ps: lean_types::List<Name>,
        us: lean_types::List<Level>,
        c: Code,
    ) -> Code {
        InstLevels { params: ps, us }.code(&c)
    }

    // Batch 6: Purity.ofNat, LetValue.isPersistent, attachCodeDecls.go, Alt.getParams,
    // Cases.extractAlt!, Decl.isCasesOnParam?.go, markRecDecls' go/visit and Code's equality.

    /// `instToStringPurity`'s `toString` (`instToStringPurity._lam_0`, LCNF/Basic.lean): `pure` or
    /// `impure` (constructor 0 or 1).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instToStringPurity._lam_0", boxed)]
    pub fn inst_to_string_purity_lam_0(p: u8) -> lean_obj::Obj {
        lean_obj::Value::into_obj(lean_obj::LString::new(if p == 0 {
            "pure"
        } else {
            "impure"
        }))
    }

    /// `findExtEntry? env ext declName findAtSorted? findInState?` (Basic.lean): an imported
    /// declaration's entry from its module's IR entries, else from its module's entries
    /// (`getModuleEntries`' default level, `.exported`), else from the local state, which is
    /// always read (in `leanir` the current module has a module index). Each `<|>` evaluates its
    /// right side only when the left is `none`, as Lean's `OrElse Option` does.
    /// [`find_ext_entry_q`] generic over the views of its types
    /// (spec 016: its Rust callers call it directly; the export keeps the `Obj` signature).
    pub fn find_ext_entry_q_as<
        T0: lean_obj::Value,
        T1: lean_obj::Value,
        T2: lean_obj::Value,
        T3: lean_obj::Value,
    >(
        inst: lean_types::init::prelude::Inhabited<T0>,
        env: lean_types::lean::environment::LeanEnvironment,
        ext: &lean_types::lean::environment::PersistentEnvExtension<T1, T2, T0>,
        decl_name: Name,
        find_at_sorted: Obj,
        find_in_state: Obj,
    ) -> lean_types::Option<T3> {
        lean_obj::retype(find_ext_entry_q(
            lean_obj::retype(inst),
            env,
            lean_obj::retype_ref(ext),
            decl_name,
            find_at_sorted,
            find_in_state,
        ))
    }

    #[lean_obj::lean_export("Lean.Compiler.LCNF.findExtEntry?", erased = [0, 1, 2, 3], boxed, red_arg(x4, x5, x6 borrowed, x7, x8, x9), red_arg_boxed)]
    pub fn find_ext_entry_q(
        inst: lean_types::init::prelude::Inhabited<Obj>,
        env: lean_types::lean::environment::LeanEnvironment,
        ext: &lean_types::lean::environment::PersistentEnvExtension<Obj, Obj, Obj>,
        decl_name: Name,
        find_at_sorted: Obj,
        find_in_state: Obj,
    ) -> lean_types::Option<Obj> {
        use lean_obj::Value as _;
        use lean_types::containers::OptionApi as _;
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        let call = |f: &Obj, a: Obj| -> lean_types::Option<Obj> {
            lean_types::Option::from_obj(
                lean_obj::closure::Closure::from_obj(f.clone())
                    .apply(vec![a, decl_name.clone().into_obj()]),
            )
        };
        // A lookup of `declName` only: spec 043 FR13, sunk as a read of that key of the imports'
        // state (a frame records the state's read, as before).
        crate::env::environment::keyed_lookup(
            lean_types::lean::environment::EnvExtension::<Obj>::cast_ref(
                ext.to_env_extension().as_obj(),
            ),
            &decl_name,
        );
        slean_record::unrecorded(|| {
            if let Some(idx) = crate::env::environment::get_module_idx_for_q(&env, &decl_name).get()
            {
                let ir =
                    crate::env::environment::get_module_ir_entries(inst.clone(), ext, &env, idx);
                let r = call(&find_at_sorted, ir.into_obj());
                if r.get().is_some() {
                    return r;
                }
                let entries = crate::env::environment::get_module_entries(
                    inst.clone(),
                    ext,
                    &env,
                    idx,
                    lean_types::lean::environment::OLeanLevel::Exported,
                );
                let r = call(&find_at_sorted, entries.into_obj());
                if r.get().is_some() {
                    return r;
                }
            }
            let async_mode = ext.to_env_extension().async_mode().clone();
            let st = crate::env::environment::persistent_get_state(
                inst,
                ext,
                env,
                &async_mode,
                Name::anonymous(),
            );
            call(&find_in_state, st)
        })
    }

    /// `Purity.ofNat n`: `pure` at 0, `impure` (the last constructor) for any other index.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Purity.ofNat", boxed, ret_repr = u8)]
    pub fn purity_of_nat(n: &Nat) -> Purity {
        if n.to_u64() == Some(0) {
            Purity::Pure
        } else {
            Purity::Impure
        }
    }

    /// `LetValue.isPersistent`: a nullary full application (every global constant is persistent).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.LetValue.isPersistent", boxed)]
    pub fn let_value_is_persistent(v: &LetValue) -> bool {
        matches!(v.view(), LetValueView::Fap { args, .. } if args.is_empty())
    }

    /// `attachCodeDecls.go i code`: the first `i` declarations around `code`, the `i`-th innermost
    /// (callers pass `i ≤ decls.size`).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.attachCodeDecls.go", boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed, repr(x0 = u8))]
    pub fn attach_code_decls_go(_pu: Purity, decls: &LArray<CodeDecl>, i: Nat, code: Code) -> Code {
        let i = i
            .to_u64()
            .and_then(|i| usize::try_from(i).ok())
            .unwrap_or(usize::MAX);
        let ds: Vec<CodeDecl> = decls.iter().take(i).cloned().collect();
        crate::compiler::lcnf::basic::attach(&ds, code)
    }

    /// `Alt.getParams`: a constructor alternative's parameters, none for the default. `Alt .pure`
    /// has no `ctorAlt`; its case compiles to Lean's unreachable abort.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Alt.getParams", boxed)]
    pub fn alt_get_params(alt: &Alt) -> LArray<Param> {
        match alt.view() {
            AltView::Alt { params, .. } => params.clone(),
            AltView::Default { .. } => crate::compiler::closed!(LArray<Param>, LArray::new()),
            AltView::CtorAlt { .. } => unreachable!("Alt.getParams: `Alt .pure` has no ctorAlt"),
        }
    }

    /// `Cases.extractAlt! cases ctorName` (lines 814–821): the alternative for `ctorName`, else
    /// the default one, with the cases without it; Lean's panic and the pair's default otherwise.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Cases.extractAlt!", boxed, repr(x0 = u8))]
    pub fn cases_extract_alt_x21(
        pu: Purity,
        cases: Cases,
        ctor_name: Name,
    ) -> lean_types::Prod<Alt, Cases> {
        let alts = cases.alts().clone();
        let found = |i: usize| {
            let mut rest: Vec<Alt> = alts.iter().cloned().collect();
            let alt = rest.remove(i);
            lean_types::Prod::new(
                alt,
                cases_update_alts(pu, cases.clone(), LArray::from_vec(rest)),
            )
        };
        if let Some(i) = alts.iter().position(
            |a| matches!(a.view(), AltView::Alt { ctor_name: c, .. } if ctor_name.key_eq(c)),
        ) {
            return found(i);
        }
        if let Some(i) = alts
            .iter()
            .position(|a| matches!(a.view(), AltView::Default { .. }))
        {
            return found(i);
        }
        crate::compiler::panic_at(
            lean_types::Prod::new(
                inhabited(crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_alt(
                    pu as u8,
                )),
                inhabited(crate::compiler::lcnf::basic_ports::derived::lean_compiler_lcnf_inst_inhabited_cases(
                    pu as u8,
                )),
            ),
            "Lean.Compiler.LCNF.Cases.extractAlt!",
            MODULE,
            821,
            4,
            "unreachable code has been reached",
        )
    }

    /// `Decl.isCasesOnParam?.go code`: through lets and local functions to a `cases`, the index of
    /// the declaration's parameter it inspects.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.Decl.isCasesOnParam?.go", boxed, red_arg(x1 borrowed, x3 borrowed), red_arg_boxed, repr(x0 = u8, x2 = u8))]
    pub fn decl_is_cases_on_param_q_go(
        _pu: Purity,
        d: &Decl,
        _pu2: Purity,
        code: &Code,
    ) -> lean_types::Option<Nat> {
        let mut c = code;
        loop {
            match c.view() {
                CodeView::Let { k, .. } | CodeView::Jp { k, .. } | CodeView::Fun { k, .. } => c = k,
                CodeView::Cases { cases } => {
                    return match d
                        .to_signature()
                        .params()
                        .iter()
                        .position(|p| p.fvar_id().key_eq(cases.discr()))
                    {
                        Some(i) => lean_types::Option::some(Nat::from_u64(i as u64)),
                        None => lean_types::Option::none(),
                    };
                }
                _ => return lean_types::Option::none(),
            }
        }
    }

    type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

    /// `markRecDecls.visit code`: each block declaration a `let` applies, by `NameSet.insert`.
    fn mark_visit(decls: &LArray<Decl>, mut code: &Code, mut s: NameSet) -> NameSet {
        loop {
            match code.view() {
                CodeView::Jp { decl, k } | CodeView::Fun { decl, k } => {
                    s = mark_visit(decls, decl.value(), s);
                    code = k;
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        s = mark_visit(decls, crate::compiler::lcnf::basic::alt_code(alt), s);
                    }
                    return s;
                }
                CodeView::Unreach { .. } | CodeView::Jmp { .. } | CodeView::Return { .. } => {
                    return s;
                }
                CodeView::Let { decl, k } => {
                    if let LetValueView::Const { decl_name, .. }
                    | LetValueView::Fap {
                        r#fn: decl_name, ..
                    }
                    | LetValueView::Pap {
                        r#fn: decl_name, ..
                    } = decl.value().view()
                        && decls
                            .iter()
                            .any(|d| d.to_signature().name().key_eq(decl_name))
                    {
                        s = crate::data::data::name_map::basic::name_set_insert(
                            s,
                            decl_name.clone(),
                        );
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

    /// `StateM`'s `((), s)`.
    fn unit_state(s: NameSet) -> lean_obj::Obj {
        lean_types::Prod::<lean_obj::Obj, NameSet>::new(lean_obj::Obj::boxed(0), s).into_obj()
    }

    /// `markRecDecls.visit code`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.markRecDecls.visit", boxed, repr(x0 = u8, x2 = u8))]
    pub fn mark_rec_decls_visit(
        _pu: Purity,
        decls: &LArray<Decl>,
        _pu2: Purity,
        code: Code,
        s: NameSet,
    ) -> lean_obj::Obj {
        unit_state(mark_visit(decls, &code, s))
    }

    /// `markRecDecls.go`: `decls.forM (·.value.forCodeM visit)`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.markRecDecls.go", boxed, repr(x0 = u8))]
    pub fn mark_rec_decls_go(_pu: Purity, decls: LArray<Decl>, s: NameSet) -> lean_obj::Obj {
        let mut s = s;
        for d in decls.iter() {
            if let DeclValueView::Code { code } = d.value().view() {
                s = mark_visit(&decls, code, s);
            }
        }
        unit_state(s)
    }

    /// `Array.isEqv` of `==` elements: same sizes and pairwise equal.
    fn arrays_eq<T: lean_obj::Value>(
        a: &LArray<T>,
        b: &LArray<T>,
        eq: impl Fn(&T, &T) -> bool,
    ) -> bool {
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| eq(x, y))
    }

    /// `eqImp c₁ c₂` (`Code.beq`): pointer equality first, then structurally, with Lean's `==` on
    /// each field (`Expr.eqv` for expressions, the derived instances for declarations).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqImp", boxed, repr(x0 = u8))]
    pub fn eq_imp(pu: Purity, c1: &Code, c2: &Code) -> bool {
        if same(c1, c2) {
            return true;
        }
        let p = pu as u8;
        let args_eq = |a: &LArray<Arg>, b: &LArray<Arg>| {
            arrays_eq(a, b, |x, y| {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_arg_beq::<
                    crate::data::derive_rt::Rt,
                    _,
                >(p, x, y)
            })
        };
        match (c1.view(), c2.view()) {
            (CodeView::Let { decl: d1, k: k1 }, CodeView::Let { decl: d2, k: k2 }) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_let_decl_beq::<
                    crate::data::derive_rt::Rt,
                    _,
                >(p, d1, d2)
                    && eq_imp(pu, k1, k2)
            }
            (CodeView::Fun { decl: d1, k: k1 }, CodeView::Fun { decl: d2, k: k2 })
            | (CodeView::Jp { decl: d1, k: k1 }, CodeView::Jp { decl: d2, k: k2 }) => {
                eq_fun_decl(pu, d1, d2) && eq_imp(pu, k1, k2)
            }
            (CodeView::Cases { cases: a }, CodeView::Cases { cases: b }) => eq_cases(pu, a, b),
            (
                CodeView::Jmp {
                    fvar_id: j1,
                    args: as1,
                },
                CodeView::Jmp {
                    fvar_id: j2,
                    args: as2,
                },
            ) => j1.key_eq(j2) && args_eq(as1, as2),
            (CodeView::Return { fvar_id: r1 }, CodeView::Return { fvar_id: r2 }) => r1.key_eq(r2),
            (CodeView::Unreach { r#type: t1 }, CodeView::Unreach { r#type: t2 }) => {
                slean_leanobj::expr_eq::expr_eqv(t1, t2)
            }
            (
                CodeView::Oset {
                    fvar_id: v1,
                    i: i1,
                    y: y1,
                    k: k1,
                },
                CodeView::Oset {
                    fvar_id: v2,
                    i: i2,
                    y: y2,
                    k: k2,
                },
            ) => v1.key_eq(v2)
                && i1 == i2
                && ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_arg_beq::<
                    crate::data::derive_rt::Rt,
                    _,
                >(p, y1, y2)
                && eq_imp(pu, k1, k2),
            (
                CodeView::Uset {
                    fvar_id: v1,
                    i: i1,
                    y: y1,
                    k: k1,
                },
                CodeView::Uset {
                    fvar_id: v2,
                    i: i2,
                    y: y2,
                    k: k2,
                },
            ) => v1.key_eq(v2) && i1 == i2 && y1.key_eq(y2) && eq_imp(pu, k1, k2),
            (
                CodeView::Sset {
                    fvar_id: v1,
                    i: i1,
                    offset: o1,
                    y: y1,
                    ty: t1,
                    k: k1,
                },
                CodeView::Sset {
                    fvar_id: v2,
                    i: i2,
                    offset: o2,
                    y: y2,
                    ty: t2,
                    k: k2,
                },
            ) => {
                v1.key_eq(v2)
                    && i1 == i2
                    && o1 == o2
                    && y1.key_eq(y2)
                    && slean_leanobj::expr_eq::expr_eqv(t1, t2)
                    && eq_imp(pu, k1, k2)
            }
            (
                CodeView::SetTag {
                    fvar_id: v1,
                    cidx: c1,
                    k: k1,
                },
                CodeView::SetTag {
                    fvar_id: v2,
                    cidx: c2,
                    k: k2,
                },
            ) => v1.key_eq(v2) && c1 == c2 && eq_imp(pu, k1, k2),
            (
                CodeView::Inc {
                    fvar_id: v1,
                    n: n1,
                    check: c1,
                    persistent: q1,
                    k: k1,
                },
                CodeView::Inc {
                    fvar_id: v2,
                    n: n2,
                    check: c2,
                    persistent: q2,
                    k: k2,
                },
            ) => v1.key_eq(v2) && n1 == n2 && c1 == c2 && q1 == q2 && eq_imp(pu, k1, k2),
            (
                CodeView::Dec {
                    fvar_id: v1,
                    n: n1,
                    check: c1,
                    persistent: q1,
                    objs_q: o1,
                    k: k1,
                },
                CodeView::Dec {
                    fvar_id: v2,
                    n: n2,
                    check: c2,
                    persistent: q2,
                    objs_q: o2,
                    k: k2,
                },
            ) => {
                v1.key_eq(v2)
                    && n1 == n2
                    && c1 == c2
                    && q1 == q2
                    && o1.get() == o2.get()
                    && eq_imp(pu, k1, k2)
            }
            (CodeView::Del { fvar_id: v1, k: k1 }, CodeView::Del { fvar_id: v2, k: k2 }) => {
                v1.key_eq(v2) && eq_imp(pu, k1, k2)
            }
            _ => false,
        }
    }

    /// `eqFunDecl d₁ d₂`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqFunDecl", boxed, repr(x0 = u8))]
    pub fn eq_fun_decl(pu: Purity, d1: &FunDecl, d2: &FunDecl) -> bool {
        if same(d1, d2) {
            return true;
        }
        let p = pu as u8;
        d1.fvar_id().key_eq(d2.fvar_id())
            && d1.binder_name().key_eq(d2.binder_name())
            && arrays_eq(d1.params(), d2.params(), |x, y| {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_param_beq::<
                    crate::data::derive_rt::Rt,
                    _,
                >(p, x, y)
            })
            && slean_leanobj::expr_eq::expr_eqv(d1.r#type(), d2.r#type())
            && eq_imp(pu, d1.value(), d2.value())
    }

    /// `eqCases c₁ c₂`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqCases", boxed, repr(x0 = u8))]
    pub fn eq_cases(pu: Purity, c1: &Cases, c2: &Cases) -> bool {
        slean_leanobj::expr_eq::expr_eqv(c1.result_type(), c2.result_type())
            && c1.discr().key_eq(c2.discr())
            && c1.type_name().key_eq(c2.type_name())
            && arrays_eq(c1.alts(), c2.alts(), |a, b| eq_alt(pu, a, b))
    }

    /// `eqAlt a₁ a₂`.
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Basic.0.Lean.Compiler.LCNF.eqAlt", boxed, repr(x0 = u8))]
    pub fn eq_alt(pu: Purity, a1: &Alt, a2: &Alt) -> bool {
        let p = pu as u8;
        match (a1.view(), a2.view()) {
            (AltView::Default { code: k1 }, AltView::Default { code: k2 }) => eq_imp(pu, k1, k2),
            (
                AltView::Alt {
                    ctor_name: c1,
                    params: ps1,
                    code: k1,
                },
                AltView::Alt {
                    ctor_name: c2,
                    params: ps2,
                    code: k2,
                },
            ) => {
                c1.key_eq(c2)
                    && arrays_eq(ps1, ps2, |x, y| {
                        ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_param_beq::<crate::data::derive_rt::Rt, _>(p, x, y)
                    })
                    && eq_imp(pu, k1, k2)
            }
            (AltView::CtorAlt { info: i1, code: k1 }, AltView::CtorAlt { info: i2, code: k2 }) => {
                ::lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_beq_ctor_info_beq::<
                    crate::data::derive_rt::Rt,
                >(i1, i2)
                    && eq_imp(pu, k1, k2)
            }
            _ => false,
        }
    }

    /// `CtorInfo.checkValid info` (lines 162–168): the runtime's limits on a constructor's tag,
    /// fields and scalar bytes (`maxCtorTag`, `maxCtorFields`, `maxCtorScalarsSize`, read from
    /// their compiled globals).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.CtorInfo.checkValid", boxed)]
    pub fn ctor_info_check_valid(
        m: &mut lean_types::monad::CoreM<'_>,
        info: lean_types::lean::compiler::lcnf::basic::CtorInfo,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        // A value past u64 compares past every limit, as the Nat it is.
        let big = |n: &Nat| n.to_u64().map_or(u128::MAX, u128::from);
        let is_ref = !info.size().is_zero() || !info.usize().is_zero() || !info.ssize().is_zero();
        let name = || {
            slean_init::core_data::init::data::to_string::name::name_to_string(
                info.name().clone(),
                true,
            )
            .as_str()
            .to_string()
        };
        let problem = if big(info.cidx())
            > big(crate::lean_globals::lean::runtime::MAX_CTOR_TAG.get())
            && is_ref
        {
            Some(format!(
                "tag for constructor '{}' is too big, this is a limitation of the current runtime",
                name()
            ))
        } else if big(info.size()) >= big(crate::lean_globals::lean::runtime::MAX_CTOR_FIELDS.get())
        {
            // `!info.size < maxCtorFields`
            Some(format!("constructor '{}' has too many fields", name()))
        } else if big(info.ssize()).saturating_add(
            big(info.usize())
                .saturating_mul(big(crate::lean_globals::lean::runtime::USIZE_SIZE.get())),
        ) >= big(crate::lean_globals::lean::runtime::MAX_CTOR_SCALARS_SIZE.get())
        {
            // `!info.ssize + info.usize * usizeSize < maxCtorScalarsSize`
            Some(format!(
                "constructor '{}' has too many scalar fields",
                name()
            ))
        } else {
            None
        };
        match problem {
            None => Ok(()),
            Some(s) => {
                let msg = crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new(&s),
                );
                Err(crate::compiler::lcnf::types::throw_core_error(m, msg))
            }
        }
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_compiler_lcnf_insttostringpurity_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instToStringPurity___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.instToStringPurity", module = "Lean.Compiler.LCNF.Basic")] pub c_l_lean_compiler_lcnf_insttostringpurity "Lean.Compiler.LCNF.instToStringPurity" = { obj(p_l_lean_compiler_lcnf_insttostringpurity_lam_0_boxed_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic_ports/derived.rs"]
pub mod derived;
