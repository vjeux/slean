//! Port of `Lean.Compiler.LCNF.PrettyPrinter` (`src/Lean/Compiler/LCNF/PrettyPrinter.lean`,
//! Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: LCNF code, declarations and values as
//! `Format`, as the compiler's traces print them.

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::names::name;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, CasesApi as _, Code, CodeView, CtorInfo, CtorInfoApi as _, Decl,
    DeclApi as _, DeclValue, DeclValueView, FunDecl, FunDeclApi as _, LetDecl, LetDeclApi as _,
    LetValue, LetValueView, LitValue, LitValueView, Param, ParamApi as _, Purity,
    SignatureApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::monad::{CompilerM, MetaM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}

/// `f!` chunks: the formats appended left to right.
fn cat(parts: impl IntoIterator<Item = Format>) -> Format {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(Format::nil);
    it.fold(first, app)
}

lean_obj::import! {
    fn name_to_string(n: Name, escape: bool) -> LString = "l_Lean_Name_toString";
    fn get_binder_name(m: &mut CompilerM<'_>, f: FVarId) -> Result<Name, Exception> = "l_Lean_Compiler_LCNF_getBinderName"(f, m..4);
    fn lctx_to_local_context(lctx: &lean_types::lean::compiler::lcnf::l_ctx::LCtx, pu: u8) -> LocalContext =
        "l_Lean_Compiler_LCNF_LCtx_toLocalContext";
    fn meta_pp_expr(m: &mut MetaM<'_>, e: Expr) -> Result<Format, Exception> = "l_Lean_Meta_ppExpr"(e, m..4);
    fn string_quote(s: LString) -> LString = "l_String_quote";
}

/// `format n` for a `Name`.
fn fmt_name(n: &Name) -> Format {
    Format::text(name_to_string(n.clone(), true))
}

/// `format n` for a `Nat`.
fn fmt_nat(n: &Nat) -> Format {
    text(&n.to_string())
}

/// The `PP.M` context: the compiler monad and the local context the expressions print in.
struct PP<'m, 'a> {
    m: &'m mut CompilerM<'a>,
    lctx: LocalContext,
}

fn opt(m: &CompilerM<'_>, parts: &[&str]) -> bool {
    crate::core::rt::options::get_bool(m.inner().options(), &name(parts), false)
}

impl PP<'_, '_> {
    /// `ppFVar fvarId`.
    fn fvar(&mut self, f: &FVarId) -> Res<Format> {
        match get_binder_name(self.m, f.clone()) {
            Ok(n) => Ok(fmt_name(&n)),
            Err(e) if crate::compiler::lcnf::types::caught(&e) => Ok(fmt_name(f.name())),
            Err(e) => Err(e),
        }
    }

    /// `ppExpr e`: `Meta.ppExpr e |>.run' { lctx }`.
    fn expr(&mut self, e: &Expr) -> Res<Format> {
        use lean_obj::monad::MonadHandle as _;
        use lean_types::lean::meta::basic::ContextApi as _;
        let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
            .get()
            .clone()
            .with_lctx(self.lctx.clone());
        let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone();
        let e = e.clone();
        let core = self.m.inner_mut();
        let (r, _) = lean_obj::monad::Layer::run(&ctx, st, core.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            meta_pp_expr(&mut m3, e)
        });
        r
    }

    /// `ppArg e`.
    fn arg(&mut self, a: &Arg) -> Res<Format> {
        match a.view() {
            ArgView::Erased => Ok(text("◾")),
            ArgView::Fvar { fvar_id } => self.fvar(fvar_id),
            ArgView::Type { expr, .. } => {
                if opt(self.m, &["pp", "explicit"]) {
                    let simple = match expr.view() {
                        ExprView::Const { .. } | ExprView::Fvar { .. } => true,
                        ExprView::Sort { u } => {
                            // `e.isProp || e.isType0`.
                            use lean_types::lean::level::LevelView;
                            match u.view() {
                                LevelView::Zero => true,
                                LevelView::Succ { a0 } => matches!(a0.view(), LevelView::Zero),
                                _ => false,
                            }
                        }
                        _ => false,
                    };
                    let f = self.expr(expr)?;
                    Ok(if simple {
                        f
                    } else {
                        slean_init::core_data::init::data::format::basic::paren(f)
                    })
                } else {
                    Ok(text("_"))
                }
            }
        }
    }

    /// `ppArgs args`: `prefixJoin " " args ppArg`.
    fn args(&mut self, args: &LArray<Arg>) -> Res<Format> {
        let mut r = Format::nil();
        for a in args.iter() {
            let f = self.arg(a)?;
            r = cat([r, text(" "), f]);
        }
        Ok(r)
    }

    /// `ppLetValue e`.
    fn let_value(&mut self, e: &LetValue) -> Res<Format> {
        Ok(match e.view() {
            LetValueView::Erased => text("◾"),
            LetValueView::Lit { value } => lit_value(value),
            LetValueView::Proj { idx, r#struct, .. } => {
                let f = self.fvar(r#struct)?;
                cat([f, text(" # "), fmt_nat(idx)])
            }
            LetValueView::Fvar { fvar_id, args } => {
                let f = self.fvar(fvar_id)?;
                cat([f, self.args(args)?])
            }
            LetValueView::Const {
                decl_name,
                us,
                args,
                ..
            } => {
                let f = self.expr(&Expr::r#const(decl_name.clone(), us.clone()))?;
                cat([f, self.args(args)?])
            }
            LetValueView::Ctor { i, args } => cat([ctor_info(i), self.args(args)?]),
            LetValueView::Fap { r#fn, args, .. } => cat([fmt_name(r#fn), self.args(args)?]),
            LetValueView::Pap { r#fn, args, .. } => {
                cat([text("pap "), fmt_name(r#fn), self.args(args)?])
            }
            LetValueView::Oproj { i, var } => {
                cat([text("oproj["), fmt_nat(i), text("] "), self.fvar(var)?])
            }
            LetValueView::Uproj { i, var } => {
                cat([text("uproj["), fmt_nat(i), text("] "), self.fvar(var)?])
            }
            LetValueView::Sproj {
                n: idx,
                offset,
                var,
            } => cat([
                text("sproj["),
                fmt_nat(idx),
                text(", "),
                fmt_nat(offset),
                text("] "),
                self.fvar(var)?,
            ]),
            LetValueView::Reset { n, var } => {
                cat([text("reset["), fmt_nat(n), text("] "), self.fvar(var)?])
            }
            LetValueView::Reuse {
                var,
                i: info,
                update_header,
                args,
            } => {
                let bang = if update_header { text("!") } else { text("") };
                let tail = cat([
                    text(" "),
                    self.fvar(var)?,
                    text(" in "),
                    ctor_info(info),
                    self.args(args)?,
                ]);
                app(app(text("reuse"), bang), tail)
            }
            LetValueView::Box { fvar_id, .. } => cat([text("box "), self.fvar(fvar_id)?]),
            LetValueView::Unbox { fvar_id } => cat([text("unbox "), self.fvar(fvar_id)?]),
            LetValueView::IsShared { fvar_id } => cat([text("isShared "), self.fvar(fvar_id)?]),
        })
    }

    /// `ppParam param`.
    fn param(&mut self, p: &Param) -> Res<Format> {
        let borrow = if p.borrow() { "@&" } else { "" };
        if opt(self.m, &["pp", "funBinderTypes"]) {
            let ty = self.expr(p.r#type())?;
            Ok(slean_init::core_data::init::data::format::basic::paren(
                cat([fmt_name(p.binder_name()), text(" : "), text(borrow), ty]),
            ))
        } else {
            let s = format!(
                "{borrow}{}",
                name_to_string(p.binder_name().clone(), true).as_str()
            );
            Ok(text(&s))
        }
    }

    /// `ppParams params`.
    fn params(&mut self, ps: &LArray<Param>) -> Res<Format> {
        let mut r = Format::nil();
        for p in ps.iter() {
            let f = self.param(p)?;
            r = cat([r, text(" "), f]);
        }
        Ok(r)
    }

    /// `ppLetDecl letDecl`.
    fn let_decl(&mut self, d: &LetDecl) -> Res<Format> {
        if opt(self.m, &["pp", "letVarTypes"]) {
            let ty = self.expr(d.r#type())?;
            let v = self.let_value(d.value())?;
            Ok(cat([
                text("let "),
                fmt_name(d.binder_name()),
                text(" : "),
                ty,
                text(" := "),
                v,
            ]))
        } else {
            let v = self.let_value(d.value())?;
            Ok(cat([
                text("let "),
                fmt_name(d.binder_name()),
                text(" := "),
                v,
            ]))
        }
    }

    /// `getFunType ps type`.
    fn fun_type(&mut self, pu: Purity, ps: &LArray<Param>, ty: &Expr) -> Res<Expr> {
        if crate::compiler::lcnf::types::is_erased(ty) || pu == Purity::Impure {
            return Ok(ty.clone());
        }
        let fvars: Vec<Expr> = ps.iter().map(|p| Expr::fvar(p.fvar_id().clone())).collect();
        crate::compiler::lcnf::types::instantiate_forall(self.m.inner_mut(), ty, &fvars)
    }

    /// `ppFunDecl funDecl`.
    fn fun_decl(&mut self, pu: Purity, d: &FunDecl) -> Res<Format> {
        let ps = self.params(d.params())?;
        let ft = self.fun_type(pu, d.params(), d.r#type())?;
        let ty = self.expr(&ft)?;
        let body = self.code(pu, d.value())?;
        Ok(cat([
            fmt_name(d.binder_name()),
            ps,
            text(" : "),
            ty,
            text(" :="),
            slean_init::core_data::init::data::format::basic::indent_d(body),
        ]))
    }

    /// `ppAlt alt`.
    fn alt(&mut self, pu: Purity, alt: &Alt) -> Res<Format> {
        Ok(match alt.view() {
            AltView::Default { code } => {
                let body = self.code(pu, code)?;
                cat([
                    text("| _ =>"),
                    slean_init::core_data::init::data::format::basic::indent_d(body),
                ])
            }
            AltView::Alt {
                ctor_name,
                params,
                code,
                ..
            } => {
                let ps = self.params(params)?;
                let body = self.code(pu, code)?;
                cat([
                    text("| "),
                    fmt_name(ctor_name),
                    ps,
                    text(" =>"),
                    slean_init::core_data::init::data::format::basic::indent_d(body),
                ])
            }
            AltView::CtorAlt { info, code, .. } => {
                let body = self.code(pu, code)?;
                cat([
                    text("| "),
                    fmt_name(info.name()),
                    text(" =>"),
                    slean_init::core_data::init::data::format::basic::indent_d(body),
                ])
            }
        })
    }

    /// `ppCode c`.
    fn code(&mut self, pu: Purity, c: &Code) -> Res<Format> {
        match c.view() {
            CodeView::Let { decl, k } => {
                let d = self.let_decl(decl)?;
                let rest = self.code(pu, k)?;
                Ok(app(app(app(d, text(";")), Format::line()), rest))
            }
            CodeView::Fun { decl, k, .. } => {
                let d = self.fun_decl(pu, decl)?;
                let rest = self.code(pu, k)?;
                Ok(app(
                    app(app(app(text("fun "), d), text(";")), Format::line()),
                    rest,
                ))
            }
            CodeView::Jp { decl, k } => {
                let d = self.fun_decl(pu, decl)?;
                let rest = self.code(pu, k)?;
                Ok(app(
                    app(app(app(text("jp "), d), text(";")), Format::line()),
                    rest,
                ))
            }
            CodeView::Cases { cases } => {
                let discr = self.fvar(cases.discr())?;
                let rt = self.expr(cases.result_type())?;
                let mut alts = Format::nil();
                for a in cases.alts().iter() {
                    let f = self.alt(pu, a)?;
                    alts = cat([alts, Format::line(), f]);
                }
                Ok(cat([text("cases "), discr, text(" : "), rt, alts]))
            }
            CodeView::Return { fvar_id } => Ok(cat([text("return "), self.fvar(fvar_id)?])),
            CodeView::Jmp { fvar_id, args } => {
                let f = self.fvar(fvar_id)?;
                Ok(cat([text("goto "), f, self.args(args)?]))
            }
            CodeView::Unreach { r#type } => {
                if opt(self.m, &["pp", "all"]) {
                    Ok(cat([text("⊥ : "), self.expr(r#type)?]))
                } else {
                    Ok(text("⊥"))
                }
            }
            CodeView::Sset {
                fvar_id,
                i,
                offset,
                y,
                ty,
                k,
                ..
            } => {
                let x = self.fvar(fvar_id)?;
                let head = if opt(self.m, &["pp", "letVarTypes"]) {
                    let t = self.expr(ty)?;
                    let yv = self.fvar(y)?;
                    cat([
                        text("sset "),
                        x,
                        text("["),
                        fmt_nat(i),
                        text(", "),
                        fmt_nat(offset),
                        text("] : "),
                        t,
                        text(" := "),
                        yv,
                        text(";"),
                    ])
                } else {
                    let yv = self.fvar(y)?;
                    cat([
                        text("sset "),
                        x,
                        text("["),
                        fmt_nat(i),
                        text(", "),
                        fmt_nat(offset),
                        text("] := "),
                        yv,
                        text(";"),
                    ])
                };
                let rest = self.code(pu, k)?;
                Ok(app(app(head, Format::line()), rest))
            }
            CodeView::Uset {
                fvar_id, i, y, k, ..
            } => {
                let x = self.fvar(fvar_id)?;
                let yv = self.fvar(y)?;
                let head = cat([
                    text("uset "),
                    x,
                    text("["),
                    fmt_nat(i),
                    text("] := "),
                    yv,
                    text(";"),
                ]);
                let rest = self.code(pu, k)?;
                Ok(app(app(head, Format::line()), rest))
            }
            CodeView::Oset {
                fvar_id, i, y, k, ..
            } => {
                let x = self.fvar(fvar_id)?;
                let yv = self.arg(y)?;
                let head = cat([
                    text("oset "),
                    x,
                    text(" ["),
                    fmt_nat(i),
                    text("] := "),
                    yv,
                    text(";"),
                ]);
                let rest = self.code(pu, k)?;
                Ok(app(app(head, Format::line()), rest))
            }
            CodeView::SetTag {
                fvar_id, cidx, k, ..
            } => {
                let x = self.fvar(fvar_id)?;
                let head = cat([text("setTag "), x, text(" := "), fmt_nat(cidx), text(";")]);
                let rest = self.code(pu, k)?;
                Ok(app(app(head, Format::line()), rest))
            }
            CodeView::Inc {
                fvar_id,
                n,
                check,
                persistent,
                k,
                ..
            } => {
                let ann = format!(
                    "{}{}",
                    if persistent { "[persistent]" } else { "" },
                    if !check { "[ref]" } else { "" }
                );
                let x = self.fvar(fvar_id)?;
                let head = if *n != Nat::small(1) {
                    cat([
                        text("inc["),
                        fmt_nat(n),
                        text("]"),
                        text(&ann),
                        text(" "),
                        x,
                        text(";"),
                    ])
                } else {
                    cat([text("inc"), text(&ann), text(" "), x, text(";")])
                };
                let rest = self.code(pu, k)?;
                Ok(app(app(head, Format::line()), rest))
            }
            CodeView::Dec {
                fvar_id,
                n,
                check,
                persistent,
                objs_q,
                k,
                ..
            } => {
                let mut ann = String::new();
                if persistent {
                    ann.push_str("[persistent]");
                }
                if !check {
                    ann.push_str("[ref]");
                }
                if let Some(objs) = objs_q.get() {
                    ann.push_str(&format!("[{objs} objs]"));
                }
                let x = self.fvar(fvar_id)?;
                let head = if *n != Nat::small(1) {
                    cat([
                        text("dec["),
                        fmt_nat(n),
                        text("]"),
                        text(&ann),
                        text(" "),
                        x,
                        text(";"),
                    ])
                } else {
                    cat([text("dec"), text(&ann), text(" "), x, text(";")])
                };
                let rest = self.code(pu, k)?;
                Ok(app(app(head, Format::line()), rest))
            }
            CodeView::Del { fvar_id, k, .. } => {
                let x = self.fvar(fvar_id)?;
                let head = cat([text("del "), x, text(";")]);
                let rest = self.code(pu, k)?;
                Ok(app(app(head, Format::line()), rest))
            }
        }
    }

    /// `ppDeclValue b`.
    fn decl_value(&mut self, pu: Purity, v: &DeclValue) -> Res<Format> {
        match v.view() {
            DeclValueView::Code { code } => self.code(pu, code),
            DeclValueView::Extern { .. } => Ok(text("extern")),
        }
    }
}

/// `ppLitValue lit`.
fn lit_value(lit: &LitValue) -> Format {
    match lit.view() {
        LitValueView::Nat { val } => fmt_nat(val),
        LitValueView::Uint8 { val } => text(&val.to_string()),
        LitValueView::Uint16 { val } => text(&val.to_string()),
        LitValueView::Uint32 { val } => text(&val.to_string()),
        LitValueView::Uint64 { val } => text(&val.to_string()),
        LitValueView::Usize { val } => text(&val.to_string()),
        LitValueView::Str { val } => Format::text(string_quote(val.clone())),
        LitValueView::ByteArray { val } => {
            let ba = <lean_obj::LByteArray as lean_obj::Value>::from_obj(val.obj().clone());
            Format::text(lean_obj::LString::new(
                &crate::compiler_ir::compiler::ir::format::byte_array_quote(ba.as_slice()),
            ))
        }
    }
}

/// `formatCtorInfo info`.
fn ctor_info(info: &CtorInfo) -> Format {
    let mut r = cat([text("ctor_"), fmt_nat(info.cidx())]);
    if *info.usize() > Nat::small(0) || *info.ssize() > Nat::small(0) {
        r = cat([
            r,
            text("."),
            fmt_nat(info.usize()),
            text("."),
            fmt_nat(info.ssize()),
        ]);
    }
    if *info.name() != Name::anonymous() {
        r = cat([r, text("["), fmt_name(info.name()), text("]")]);
    }
    r
}

/// `PP.run x`: with `pp.sanitizeNames` off, in the compiler's local context.
fn run<T>(m: &mut CompilerM<'_>, x: impl FnOnce(&mut PP<'_, '_>) -> Res<T>) -> Res<T> {
    let sanitize = name(&["pp", "sanitizeNames"]);
    crate::compiler::lcnf::types::with_options_compiler(
        m,
        |opts| crate::data::data::options::set_bool(opts, sanitize.clone(), false),
        |m| {
            let pu = crate::compiler::lcnf::compiler_m::get_purity(m);
            let lctx = lctx_to_local_context(&crate::compiler::lcnf::lctx_store::lctx(m), pu as u8);
            let mut pp = PP { m, lctx };
            x(&mut pp)
        },
    )
}

/// `ppCode code`.
pub fn pp_code(m: &mut CompilerM<'_>, pu: Purity, code: &Code) -> Res<Format> {
    run(m, |pp| pp.code(pu, code))
}

/// `ppLetValue e`.
pub fn pp_let_value(m: &mut CompilerM<'_>, e: &LetValue) -> Res<Format> {
    run(m, |pp| pp.let_value(e))
}

/// `ppDecl decl`.
pub fn pp_decl(m: &mut CompilerM<'_>, pu: Purity, decl: &Decl) -> Res<Format> {
    run(m, |pp| {
        let sig = decl.to_signature();
        let ps = pp.params(sig.params())?;
        let ft = pp.fun_type(pu, sig.params(), sig.r#type())?;
        let ty = pp.expr(&ft)?;
        let body = pp.decl_value(pu, decl.value())?;
        Ok(cat([
            text("def "),
            fmt_name(sig.name()),
            ps,
            text(" : "),
            ty,
            text(" :="),
            slean_init::core_data::init::data::format::basic::indent_d(body),
        ]))
    })
}

/// `ppFunDecl decl`.
pub fn pp_fun_decl(m: &mut CompilerM<'_>, pu: Purity, decl: &FunDecl) -> Res<Format> {
    run(m, |pp| {
        let f = pp.fun_decl(pu, decl)?;
        Ok(cat([text("fun "), f]))
    })
}

/// Port entries of `Lean.Compiler.LCNF.PrettyPrinter`.
pub mod entries {
    use super::*;

    /// `ppCode`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ppCode", boxed, repr(x0 = u8))]
    pub fn pp_code(m: &mut CompilerM<'_>, pu: Purity, code: Code) -> Res<Format> {
        super::pp_code(m, pu, &code)
    }
    /// `ppLetValue`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ppLetValue", boxed, repr(x0 = u8))]
    pub fn pp_let_value(m: &mut CompilerM<'_>, _pu: Purity, e: LetValue) -> Res<Format> {
        super::pp_let_value(m, &e)
    }
    /// `ppDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ppDecl", boxed, repr(x0 = u8))]
    pub fn pp_decl(m: &mut CompilerM<'_>, pu: Purity, decl: Decl) -> Res<Format> {
        super::pp_decl(m, pu, &decl)
    }
    /// `ppFunDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.ppFunDecl", boxed, repr(x0 = u8))]
    pub fn pp_fun_decl(m: &mut CompilerM<'_>, pu: Purity, decl: FunDecl) -> Res<Format> {
        super::pp_fun_decl(m, pu, &decl)
    }
}

// ----- `runCompilerWithoutModifyingState`, `ppDecl'` and `ppCode'` (`CoreM`)

/// `CompilerM.State`'s `{}`: an empty local context, `nextIdx := 1`.
fn compiler_state_default() -> lean_types::lean::compiler::lcnf::compiler_m::State {
    use lean_types::lean::compiler::lcnf::compiler_m::{State, StateApi as _};
    use lean_types::lean::compiler::lcnf::l_ctx::{LCtx, LCtxApi as _};
    use slean_rt::containers::HashMapExt;
    let lctx = LCtx::mk(
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
        HashMapExt::empty(),
    );
    State::mk(lctx, Nat::small(1))
}

/// `runCompilerWithoutModifyingState phase x`: `x` run (`CompilerM.run`) from an empty compiler
/// state at `phase`, the core state restored afterwards (`finally set s`).
#[lean_obj::lean_export("Lean.Compiler.LCNF.runCompilerWithoutModifyingState", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed, repr(x1 = u8))]
pub fn run_compiler_without_modifying_state(
    m: &mut lean_types::monad::CoreM<'_>,
    phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
    x: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let s = m.get_state();
    let r = crate::compiler::lcnf::compiler_m_ports::m_entries::compiler_m_run(
        m,
        x,
        compiler_state_default(),
        phase,
    );
    m.state().update(|_| s);
    r
}

/// `ppDecl' decl phase` / `ppCode' code phase`: internalized (fresh identifiers kept) and printed
/// without modifying the state. The action's Lean values are its captures (spec 003 FR13).
fn pp_prime(
    m: &mut lean_types::monad::CoreM<'_>,
    pu: u8,
    value: lean_obj::Obj,
    phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
    is_decl: bool,
) -> Res<Format> {
    use lean_obj::Value as _;
    let caps = vec![lean_obj::Obj::boxed(pu as usize), value];
    let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CompilerFamily>(
        caps,
        0,
        move |m, caps, _| {
            let pu8 = caps[0].unbox().unwrap_or(0) as u8;
            let pu = if pu8 == 0 {
                Purity::Pure
            } else {
                Purity::Impure
            };
            let empty: lean_obj::Obj = {
                use slean_rt::containers::HashMapExt;
                let h: lean_types::lean_std::data::hash_map::basic::HashMap<FVarId, FVarId> =
                    HashMapExt::empty();
                h.into_obj()
            };
            let r = if is_decl {
                let d = crate::compiler::lcnf::internalize::decl_internalize(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu8),
                    Decl::cast_ref(&caps[1]).clone(),
                    empty,
                    false,
                )
                .and_then(|d| pp_decl(m, pu, &d));
                d
            } else {
                crate::compiler::lcnf::internalize::code_internalize(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(pu8),
                    Code::cast_ref(&caps[1]).clone(),
                    empty,
                    false,
                )
                .and_then(|c| pp_code(m, pu, &c))
            };
            r.map(|f| f.into_obj()).map_err(|e| e.into_obj())
        },
    );
    let r = run_compiler_without_modifying_state(m, phase, x.into_obj())?;
    Ok(Format::from_obj(r))
}

/// `ppDecl' decl phase`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ppDecl'", boxed, repr(x0 = u8, x2 = u8))]
pub fn pp_decl_prime(
    m: &mut lean_types::monad::CoreM<'_>,
    pu: Purity,
    decl: Decl,
    phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
) -> Res<Format> {
    pp_prime(m, pu as u8, decl.into_obj(), phase, true)
}

/// `ppCode' code phase`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.ppCode'", boxed, repr(x0 = u8, x2 = u8))]
pub fn pp_code_prime(
    m: &mut lean_types::monad::CoreM<'_>,
    pu: Purity,
    code: Code,
    phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
) -> Res<Format> {
    pp_prime(m, pu as u8, code.into_obj(), phase, false)
}

// ----- `PP.M` (`ReaderT LocalContext CompilerM`, lean-types' `LcnfPPM`) entries

/// The Rust printer over a `PP.M` handle: its reader's local context and its `CompilerM`.
fn with_pp<T>(
    h: &mut lean_types::monad::LcnfPPM<'_>,
    f: impl FnOnce(&mut PP<'_, '_>) -> Res<T>,
) -> Res<T> {
    let lctx = h.ctx().clone();
    let mut pp = PP {
        m: h.inner_mut(),
        lctx,
    };
    f(&mut pp)
}

/// Port entries of the `PP` namespace.
pub mod pp_entries {
    use super::*;
    type H<'a> = lean_types::monad::LcnfPPM<'a>;

    /// `PP.ppFVar fvarId`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppFVar", monad = LcnfPPM, boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn pp_fvar(h: &mut H<'_>, fvar_id: FVarId) -> Res<Format> {
        with_pp(h, |pp| pp.fvar(&fvar_id))
    }
    /// `PP.ppExpr e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppExpr", monad = LcnfPPM, boxed, red_arg(x0, x1 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn pp_expr(h: &mut H<'_>, e: Expr) -> Res<Format> {
        with_pp(h, |pp| pp.expr(&e))
    }
    /// `PP.ppArg e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppArg", monad = LcnfPPM, boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn pp_arg(h: &mut H<'_>, _pu: Purity, e: Arg) -> Res<Format> {
        with_pp(h, |pp| pp.arg(&e))
    }
    /// `PP.ppArgs args`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppArgs", monad = LcnfPPM, boxed, repr(x0 = u8))]
    pub fn pp_args(h: &mut H<'_>, _pu: Purity, args: &LArray<Arg>) -> Res<Format> {
        with_pp(h, |pp| pp.args(args))
    }
    /// `PP.ppLitValue lit`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppLitValue", monad = LcnfPPM, boxed, red_arg(x0, void), red_arg_boxed)]
    pub fn pp_lit_value(_h: &mut H<'_>, lit: LitValue) -> Res<Format> {
        Ok(lit_value(&lit))
    }
    /// `PP.ppLetValue e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppLetValue", monad = LcnfPPM, boxed, repr(x0 = u8))]
    pub fn pp_pp_let_value(h: &mut H<'_>, _pu: Purity, e: LetValue) -> Res<Format> {
        with_pp(h, |pp| pp.let_value(&e))
    }
    /// `PP.ppParam param`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppParam", monad = LcnfPPM, boxed, red_arg(x1, x2 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, repr(x0 = u8))]
    pub fn pp_param(h: &mut H<'_>, _pu: Purity, param: Param) -> Res<Format> {
        with_pp(h, |pp| pp.param(&param))
    }
    /// `PP.ppParams params`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppParams", monad = LcnfPPM, boxed, repr(x0 = u8))]
    pub fn pp_params(h: &mut H<'_>, _pu: Purity, params: &LArray<Param>) -> Res<Format> {
        with_pp(h, |pp| pp.params(params))
    }
    /// `PP.ppLetDecl letDecl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.ppLetDecl", monad = LcnfPPM, boxed, repr(x0 = u8))]
    pub fn pp_let_decl(h: &mut H<'_>, _pu: Purity, decl: LetDecl) -> Res<Format> {
        with_pp(h, |pp| pp.let_decl(&decl))
    }
    /// `PP.getFunType ps type` (`CoreM`).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.getFunType", boxed, repr(x0 = u8))]
    pub fn get_fun_type(
        m: &mut lean_types::monad::CoreM<'_>,
        pu: Purity,
        ps: LArray<Param>,
        ty: Expr,
    ) -> Res<Expr> {
        if crate::compiler::lcnf::types::is_erased(&ty) || pu == Purity::Impure {
            return Ok(ty);
        }
        let fvars: Vec<Expr> = ps.iter().map(|p| Expr::fvar(p.fvar_id().clone())).collect();
        crate::compiler::lcnf::types::instantiate_forall(m, &ty, &fvars)
    }
}

/// Port entries of the `PP` namespace's monad-generic definitions.
pub mod pp_generic_entries {
    use super::*;
    use lean_obj::Value as _;

    /// `PP.join as f`: the elements' printings separated by spaces (`f!"{result} {← f a}"`).
    #[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PrettyPrinter.0.Lean.Compiler.LCNF.PP.join", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn pp_join(
        h: &mut lean_types::monad::LcnfPPM<'_>,
        xs: LArray<lean_obj::Obj>,
        f: lean_obj::Obj,
    ) -> Res<Format> {
        use lean_types::init::data::format::basic::FormatApi as _;
        let f = lean_obj::closure::Closure::from_obj(f);
        let mut it = xs.iter();
        let Some(first) = it.next() else {
            return Ok(Format::nil());
        };
        let mut result = Format::from_obj(
            f.call(h, vec![first.clone()])
                .map_err(Exception::from_obj)?,
        );
        for a in it {
            let x = Format::from_obj(f.call(h, vec![a.clone()]).map_err(Exception::from_obj)?);
            result = Format::append(Format::append(result, text(" ")), x);
        }
        Ok(result)
    }

    /// `PP.run x`: `x` with sanitized names off, over the compiler state's local context.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.PP.run", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn pp_run(m: &mut CompilerM<'_>, x: lean_obj::Obj) -> Res<lean_obj::Obj> {
        use lean_obj::monad::MonadHandle as _;
        let sanitize = name(&["pp", "sanitizeNames"]);
        crate::compiler::lcnf::types::with_options_compiler(
            m,
            |opts| crate::data::data::options::set_bool(opts, sanitize.clone(), false),
            |m| {
                let pu = crate::compiler::lcnf::compiler_m::get_purity(m);
                let lctx =
                    lctx_to_local_context(&crate::compiler::lcnf::lctx_store::lctx(m), pu as u8);
                let mut h = lean_obj::monad::ReaderLayer::new(&lctx, m.reborrow());
                lean_obj::closure::Closure::from_obj(x)
                    .call(&mut h, Vec::new())
                    .map_err(Exception::from_obj)
            },
        )
    }
}

/// `PP.prefixJoin pre as f`: each element's printing after `pre` (`f!"{result}{pre}{← f a}"`).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PrettyPrinter.0.Lean.Compiler.LCNF.PP.prefixJoin", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn pp_prefix_join_entry(
    h: &mut lean_types::monad::LcnfPPM<'_>,
    pre: Format,
    xs: &LArray<lean_obj::Obj>,
    f: lean_obj::Obj,
) -> Res<Format> {
    use lean_obj::Value as _;
    use lean_types::init::data::format::basic::FormatApi as _;
    let f = lean_obj::closure::Closure::from_obj(f);
    let mut result = Format::nil();
    for a in xs.iter() {
        let x = Format::from_obj(f.call(h, vec![a.clone()]).map_err(Exception::from_obj)?);
        result = Format::append(Format::append(result, pre.clone()), x);
    }
    Ok(result)
}

/// `PP.formatCtorInfo info`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PrettyPrinter.0.Lean.Compiler.LCNF.PP.formatCtorInfo"
)]
pub fn format_ctor_info_entry(info: CtorInfo) -> Format {
    ctor_info(&info)
}

/// `instToFormatCtorInfo._private_1 info` (`formatCtorInfo` as the instance's function).
#[lean_obj::lean_export("Lean.Compiler.LCNF.PP.instToFormatCtorInfo._private_1")]
pub fn inst_to_format_ctor_info_private_1(info: CtorInfo) -> Format {
    ctor_info(&info)
}

lean_obj::import! {
    pap fn inst_to_format_ctor_info_pap() -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___private__1" / 1;
}

static INST_TO_FORMAT_CTOR_INFO: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(inst_to_format_ctor_info_pap()));

/// `instToFormatCtorInfo`: its function as a closure.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.PP.instToFormatCtorInfo",
    module = "Lean.Compiler.LCNF.PrettyPrinter"
)]
pub fn inst_to_format_ctor_info() -> lean_obj::Obj {
    INST_TO_FORMAT_CTOR_INFO.get().clone()
}

/// `indentD f` (the module's private abbreviation of `Std.Format.indentD`).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PrettyPrinter.0.Lean.Compiler.LCNF.indentD")]
pub fn indent_d_entry(f: Format) -> Format {
    slean_init::core_data::init::data::format::basic::indent_d(f)
}
