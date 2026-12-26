//! Port of `Lean.Compiler.LCNF.ToMono` (`src/Lean/Compiler/LCNF/ToMono.lean`): base phase code to
//! mono phase code. `ToMonoM`'s state (the type parameters, only inserted and queried) is a Rust
//! set. Every literal that reaches the saved declarations is one static per value, as ToMono.c's
//! closed terms are (names are not shared by the `.olean` writer, only strings).

use crate::compiler::lcnf::basic::{
    FKey, alt_update_alt, alt_update_code, code_update_cases, code_update_fun, code_update_jmp,
    code_update_let,
};

use crate::compiler::lcnf::basic_ports::entries::{default_alt, default_code, default_let_value};
use crate::compiler::lcnf::mono_types::{name_is1, to_mono_type};
use crate::core::rt::core_m::CoreOps;
use lean_obj::{LArray, LString, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeView, Decl, DeclValue, DeclValueView, FunDecl,
    LetDecl, LetValue, LetValueView, LitValue, Param, Purity,
};
use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfo;
use lean_types::lean::declaration::{ConstantInfoView, ConstructorVal};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashSet;

type Res<T> = Result<T, Exception>;

const PURE: u8 = Purity::Pure as u8;

// --- The module's closed terms (one object per value).

fn n1(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

fn n2(a: &str, b: &str) -> Name {
    Name::str(n1(a), LString::new(b))
}

macro_rules! name1 {
    ($f:ident, $s:literal) => {
        fn $f() -> Name {
            crate::compiler::closed!(Name, n1($s))
        }
    };
}

macro_rules! name2 {
    ($f:ident, $a:literal, $b:literal) => {
        fn $f() -> Name {
            crate::compiler::closed!(Name, n2($a, $b))
        }
    };
}

name1!(zero_name, "zero");
name1!(is_zero_name, "isZero");
name1!(one_name, "one");
name1!(nat_zero_name, "natZero");
name1!(int_zero_name, "intZero");
name1!(is_neg_name, "isNeg");
name1!(abs_name, "abs");
name1!(bool_name, "Bool");
name1!(x_name, "_x");
name1!(uint8_name, "UInt8");
name1!(uint16_name, "UInt16");
name1!(uint32_name, "UInt32");
name1!(uint64_name, "UInt64");
name1!(usize_name, "USize");
name1!(impl_name, "_impl");
name2!(nat_dec_eq_name, "Nat", "decEq");
name2!(nat_sub_name, "Nat", "sub");
name2!(nat_add_name, "Nat", "add");
name2!(bool_false_name, "Bool", "false");
name2!(bool_true_name, "Bool", "true");
name2!(int_of_nat_name, "Int", "ofNat");
name2!(int_dec_lt_name, "Int", "decLt");
name2!(int_nat_abs_name, "Int", "natAbs");
name2!(array_to_list_name, "Array", "toList");
name2!(byte_array_data_name, "ByteArray", "data");
name2!(float_array_data_name, "FloatArray", "data");
name2!(string_to_byte_array_name, "String", "toByteArray");
name2!(float_to_model_name, "Float", "toModel");
name2!(float32_to_model_name, "Float32", "toModel");
name2!(thunk_get_name, "Thunk", "get");
name2!(task_get_name, "Task", "get");

/// `mkConst ``Nat`.
fn nat_type() -> Expr {
    crate::compiler::closed!(Expr, Expr::r#const(n1("Nat"), List::nil()))
}

/// `mkConst ``Bool`.
fn bool_type() -> Expr {
    crate::compiler::closed!(Expr, Expr::r#const(n1("Bool"), List::nil()))
}

/// `mkConst ``Int`.
fn int_type() -> Expr {
    crate::compiler::closed!(Expr, Expr::r#const(n1("Int"), List::nil()))
}

/// `.const `PUnit []`.
fn punit_type() -> Expr {
    crate::compiler::closed!(Expr, Expr::r#const(n1("PUnit"), List::nil()))
}

/// `.lit (.nat 0)`.
fn lit_nat0() -> LetValue {
    crate::compiler::closed!(LetValue, LetValue::lit(LitValue::nat(Nat::small(0))))
}

/// `.lit (.nat 1)`.
fn lit_nat1() -> LetValue {
    crate::compiler::closed!(LetValue, LetValue::lit(LitValue::nat(Nat::small(1))))
}

/// `#[] : Array (Param .pure)` (the `Bool` alternatives' fields).
fn no_params() -> LArray<Param> {
    crate::compiler::closed!(LArray<Param>, LArray::new())
}

/// `#[] : Array (Arg .pure)` (`.fvar fvarId #[]`).
fn no_args() -> LArray<Arg> {
    crate::compiler::closed!(LArray<Arg>, LArray::new())
}

/// Whether `n` is `a.b`.
fn name_is2(n: &Name, a: &str, b: &str) -> bool {
    match n.view() {
        NameView::Str { pre, str } => str.as_str() == b && name_is1(pre, a),
        _ => false,
    }
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |x| x as usize)
}

/// Lean's `panic!`, `unreachable!` or `assert!` in the function `decl` of this module, at `line:col`: the report, then `default`, with which the
/// function goes on or ends (`instInhabitedOfMonad`: `pure default`).
fn panic<T: lean_obj::Value>(default: T, decl: &str, (line, col): (u32, u32), msg: &str) -> T {
    let decl = format!("Lean.Compiler.LCNF.{decl}");
    crate::compiler::panic_at(default, &decl, "Lean.Compiler.LCNF.ToMono", line, col, msg)
}

const UNREACHABLE: &str = "unreachable code has been reached";

/// `ps[i]!`.
fn param_at(ps: &LArray<Param>, i: usize) -> Param {
    crate::data::panic::elem(ps.as_slice(), i, || {
        lean_types::lean::compiler::lcnf::basic::lean_compiler_lcnf_inst_inhabited_param_default::<
            crate::data::derive_rt::Rt,
            _,
        >(Purity::Pure)
    })
}

/// `ToMonoM`'s state.
struct ToMono {
    type_params: FxHashSet<FKey>,
}

impl ToMono {
    /// `Param.toMono`.
    fn param(&mut self, m: &mut CompilerM<'_>, p: &Param) -> Res<Param> {
        let ty = to_mono_type(m.inner_mut(), p.r#type())?;
        self.param_with(m, p, ty)
    }

    /// `p` with this phase's type `ty`.
    fn param_with(&mut self, m: &mut CompilerM<'_>, p: &Param, ty: Expr) -> Res<Param> {
        if crate::compiler::lcnf::types::entries::is_type_former_type(p.r#type().clone()) {
            self.type_params.insert(FKey(p.fvar_id().clone()));
        }
        crate::compiler::lcnf::compiler_m_ports::entries::update_param_imp(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            p.clone(),
            ty,
        )
    }

    /// The variable of a field of a type with computed fields. Lean leaves it the type that it had in the phase before. spec 023 FR120: it gets
    /// this phase's type, as every other parameter does, unless a program holds the two in the same way. They differ where the older type
    /// has a type variable, or is a type's or a function's that gives one: nothing is left of such a value, and the older type says that
    /// it's an object.
    fn field(&mut self, m: &mut CompilerM<'_>, p: &Param) -> Res<Param> {
        use crate::compiler::lcnf::impure::to_impure_type::to_impure_type;
        use crate::compiler::lcnf::types::{caught, is_type_former_type};
        let before = p.r#type();
        let says_how_it_is_held = matches!(
            crate::data::vocab::expr::get_app_fn(before).view(),
            ExprView::Const { .. } | ExprView::ForallE { .. }
        ) && !crate::data::vocab::expr::has_fvar(before)
            && !is_type_former_type(before);
        // (Lean asks none of this, so the names that it takes aren't gone after it)
        let other = crate::compiler::lcnf::compiler_m::beside_leans(m, |m| {
            let m = m.inner_mut();
            let now = to_mono_type(m, before)?;
            let is_held_alike = says_how_it_is_held && {
                let (before, now) = (to_impure_type(m, before)?, to_impure_type(m, &now)?);
                crate::compiler::lcnf::infer_type::eqv_types(&before, &now)
            };
            Ok((!is_held_alike).then_some(now))
        });
        match other {
            Ok(Some(ty)) => self.param_with(m, p, ty),
            Err(e) if !caught(&e) => Err(e),
            // (a type that was never compiled is held in no way)
            _ => Ok(p.clone()),
        }
    }

    /// `decl.params.mapM (·.toMono)`: the same array when empty, a new one otherwise.
    fn params(&mut self, m: &mut CompilerM<'_>, ps: &LArray<Param>) -> Res<LArray<Param>> {
        if ps.is_empty() {
            return Ok(ps.clone());
        }
        let v: Vec<Param> = ps.iter().map(|p| self.param(m, p)).collect::<Res<_>>()?;
        Ok(LArray::from_vec(v))
    }

    /// `argToMono`.
    fn arg(&self, a: &Arg) -> Arg {
        match a.view() {
            ArgView::Erased | ArgView::Type { .. } => Arg::erased(),
            ArgView::Fvar { fvar_id } => {
                if self.type_params.contains(&FKey(fvar_id.clone())) {
                    Arg::erased()
                } else {
                    a.clone()
                }
            }
        }
    }

    /// `args.mapM argToMono`: the same array when empty, a new one otherwise.
    fn args(&self, args: &LArray<Arg>) -> LArray<Arg> {
        if args.is_empty() {
            return args.clone();
        }
        args.iter().map(|a| self.arg(a)).collect()
    }

    /// `argsToMonoWithFnType`.
    fn args_with_fn_type(&self, args: &LArray<Arg>, ty: &Expr) -> LArray<Arg> {
        let mut remaining: Option<Expr> = Some(ty.clone());
        let mut result = Vec::with_capacity(args.len());
        for a in args.iter() {
            let mono = match remaining.as_ref().map(|t| t.view()) {
                Some(ExprView::ForallE {
                    binder_type: d,
                    body: b,
                    ..
                }) => {
                    let is_erased = matches!(d.view(), ExprView::Const { decl_name, .. } if name_is1(decl_name, "lcErased"));
                    let b = b.clone();
                    remaining = Some(b);
                    if is_erased {
                        Arg::erased()
                    } else {
                        self.arg(a)
                    }
                }
                _ => {
                    remaining = None;
                    self.arg(a)
                }
            };
            result.push(mono);
        }
        LArray::from_vec(result)
    }

    /// `ctorAppToMono`.
    fn ctor_app(&self, ctor: &ConstructorVal, args: &LArray<Arg>) -> LetValue {
        let num_params = nat_usize(ctor.num_params());
        let mut args_new: Vec<Arg> = std::iter::repeat_n(Arg::erased(), num_params).collect();
        args_new.extend(args.iter().skip(num_params).map(|a| self.arg(a)));
        LetValue::r#const(
            ctor.to_constant_val().name().clone(),
            List::nil(),
            LArray::from_vec(args_new),
        )
    }

    /// `LetValue.toMono`.
    fn let_value(&mut self, m: &mut CompilerM<'_>, e: &LetValue) -> Res<LetValue> {
        match e.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => Ok(e.clone()),
            LetValueView::Const {
                decl_name, args, ..
            } => {
                let arg_at = |i: usize| args.get(i).cloned().unwrap_or_else(Arg::erased);
                // v4.34.1: `Decidable` is `Bool` at run time.
                if name_is2(decl_name, "Decidable", "isTrue") {
                    return Ok(LetValue::r#const(
                        Name::str(
                            Name::str(Name::anonymous(), LString::new("Bool")),
                            LString::new("true"),
                        ),
                        List::nil(),
                        no_args(),
                    ));
                }
                if name_is2(decl_name, "Decidable", "isFalse") {
                    return Ok(LetValue::r#const(
                        Name::str(
                            Name::str(Name::anonymous(), LString::new("Bool")),
                            LString::new("false"),
                        ),
                        List::nil(),
                        no_args(),
                    ));
                }
                if name_is2(decl_name, "Decidable", "decide") {
                    return Ok(arg_to_let_value(&arg_at(1)));
                }
                if name_is2(decl_name, "Quot", "mk") {
                    return Ok(arg_to_let_value(&arg_at(2)));
                }
                if name_is2(decl_name, "Quot", "lcInv") {
                    return Ok(match arg_at(2).view() {
                        ArgView::Fvar { fvar_id } => {
                            let extra: Vec<Arg> =
                                args.iter().skip(3).map(|a| self.arg(a)).collect();
                            LetValue::fvar(fvar_id.clone(), LArray::from_vec(extra))
                        }
                        _ => LetValue::erased(),
                    });
                }
                if name_is2(decl_name, "Nat", "zero") {
                    return Ok(lit_nat0());
                }
                if name_is2(decl_name, "Nat", "succ") {
                    return Ok(panic(
                        default_let_value(Purity::Pure),
                        "LetValue.toMono",
                        (109, 6),
                        UNREACHABLE,
                    ));
                }
                let info =
                    crate::env::environment::find_q(m.inner().env(), decl_name.clone(), false);
                if let Some(ConstantInfoView::CtorInfo { val }) = info.get().map(|i| i.view()) {
                    let val = val.clone();
                    if let Some(tinfo) = crate::compiler::lcnf::mono_types::has_trivial_structure_q(
                        m.inner_mut(),
                        val.induct().clone(),
                    )?
                    .get()
                    .cloned()
                    {
                        let idx = nat_usize(val.num_params()) + nat_usize(tinfo.field_idx());
                        let v = arg_to_let_value(&arg_at(idx));
                        return self.let_value(m, &v);
                    }
                    return Ok(self.ctor_app(&val, args));
                }
                let mono = crate::compiler::lcnf::phase_ext::get_mono_decl(
                    m.inner_mut(),
                    decl_name.clone(),
                )?
                .get()
                .cloned();
                // v4.34.1: a call of a declaration whose mono body is only
                // `let r := f._redArg ..; return r` calls `f._redArg` itself.
                if let Some(mono) = mono {
                    let sig = mono.to_signature();
                    let params = sig.params();
                    if args.len() >= params.len()
                        && let DeclValueView::Code { code } = mono.value().view()
                        && let CodeView::Let { decl: ld, k } = code.view()
                        && let LetValueView::Const {
                            decl_name: call_name,
                            args: call_args,
                            ..
                        } = ld.value().view()
                        && let CodeView::Return { fvar_id: ret_fv } = k.view()
                    {
                        let red_arg_name = slean_init::core_data::init::prelude::name_append(
                            decl_name.clone(),
                            Name::str(Name::anonymous(), LString::new("_redArg")),
                        );
                        if call_name == &red_arg_name && ret_fv == ld.fvar_id() {
                            let mut out = Vec::new();
                            let mut arg_idx = 0usize;
                            for red_arg in call_args.iter() {
                                if let ArgView::Fvar { fvar_id } = red_arg.view() {
                                    while let Some(p) = params.get(arg_idx) {
                                        if p.fvar_id() == fvar_id {
                                            break;
                                        }
                                        arg_idx += 1;
                                    }
                                    out.push(self.arg(&arg_at(arg_idx)));
                                    arg_idx += 1;
                                }
                            }
                            for a in args.iter().skip(params.len()) {
                                out.push(self.arg(a));
                            }
                            return Ok(LetValue::r#const(
                                red_arg_name,
                                List::nil(),
                                LArray::from_vec(out),
                            ));
                        }
                    }
                    let args2 = self.args_with_fn_type(args, sig.r#type());
                    return Ok(LetValue::r#const(decl_name.clone(), List::nil(), args2));
                }
                let args2 = self.args(args);
                Ok(LetValue::r#const(decl_name.clone(), List::nil(), args2))
            }
            LetValueView::Fvar { fvar_id, args } => {
                if self.type_params.contains(&FKey(fvar_id.clone())) {
                    return Ok(LetValue::erased());
                }
                Ok(LetValue::fvar(fvar_id.clone(), self.args(args)))
            }
            LetValueView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                if self.type_params.contains(&FKey(r#struct.clone())) {
                    return Ok(LetValue::erased());
                }
                if let Some(tinfo) = crate::compiler::lcnf::mono_types::has_trivial_structure_q(
                    m.inner_mut(),
                    type_name.clone(),
                )?
                .get()
                .cloned()
                {
                    return Ok(if tinfo.field_idx() == idx {
                        LetValue::fvar(r#struct.clone(), no_args())
                    } else {
                        LetValue::erased()
                    });
                }
                Ok(e.clone())
            }
            _ => unreachable!("ToMono: an impure value"),
        }
    }

    /// `LetDecl.toMono`.
    fn let_decl(&mut self, m: &mut CompilerM<'_>, d: &LetDecl) -> Res<LetDecl> {
        let ty = to_mono_type(m.inner_mut(), d.r#type())?;
        let value = self.let_value(m, d.value())?;
        crate::compiler::lcnf::compiler_m_ports::entries::update_let_decl_imp(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            d.clone(),
            ty,
            value,
        )
    }

    /// `mkFieldParamsForComputedFields`.
    fn field_params_for_computed_fields(
        &mut self,
        m: &mut CompilerM<'_>,
        ctor_type: &Expr,
        num_params: usize,
        num_new_fields: usize,
        old_fields: &LArray<Param>,
    ) -> Res<LArray<Param>> {
        let mut ty = ctor_type.clone();
        for _ in 0..num_params {
            let ExprView::ForallE { body, .. } = ty.view() else {
                let _: lean_obj::Obj = panic(
                    lean_obj::Obj::boxed(0),
                    "mkFieldParamsForComputedFields",
                    (158, 11),
                    UNREACHABLE,
                );
                continue;
            };
            let body = body.clone();
            ty = body;
        }
        let mut new_fields: Vec<Param> = Vec::with_capacity(old_fields.len() + num_new_fields);
        for _ in 0..num_new_fields {
            let ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                ..
            } = ty.view()
            else {
                let _: lean_obj::Obj = panic(
                    lean_obj::Obj::boxed(0),
                    "mkFieldParamsForComputedFields",
                    (166, 11),
                    UNREACHABLE,
                );
                continue;
            };
            let (name, field_ty, body) = (binder_name.clone(), binder_type.clone(), body.clone());
            let mono = to_mono_type(m.inner_mut(), &field_ty)?;
            new_fields.push(crate::compiler::lcnf::compiler_m_ports::entries::mk_param(
                m,
                lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                name,
                mono,
                false,
            )?);
            ty = body;
        }
        new_fields.extend(old_fields.iter().cloned());
        Ok(LArray::from_vec(new_fields))
    }

    /// `FunDecl.toMono`.
    fn fun_decl(&mut self, m: &mut CompilerM<'_>, d: &FunDecl) -> Res<FunDecl> {
        let ty = to_mono_type(m.inner_mut(), d.r#type())?;
        let params = self.params(m, d.params())?;
        let value = self.code(m, d.value())?;
        crate::compiler::lcnf::compiler_m_ports::entries::update_fun_decl_imp(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            d.clone(),
            ty,
            params,
            value,
        )
    }

    /// `mkLetDecl binderName type value`.
    fn mk_let_decl(m: &mut CompilerM<'_>, name: Name, ty: Expr, value: LetValue) -> Res<LetDecl> {
        crate::compiler::lcnf::compiler_m_ports::entries::mk_let_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            name,
            ty,
            value,
        )
    }

    /// `{ fvarId := p.fvarId, binderName := p.binderName, type, value }`, added to the local
    /// context (the parameter's variable is reused, so no substitution is needed).
    fn let_from_param(m: &mut CompilerM<'_>, p: &Param, ty: Expr, value: LetValue) -> LetDecl {
        let d = LetDecl::mk(p.fvar_id().clone(), p.binder_name().clone(), ty, value);
        let d2 = d.clone();
        crate::compiler::lcnf::lctx_store::add_let_decl(m, Purity::Pure, d2);
        d
    }

    /// `alt.updateCode (← k.toMono)` for a default alternative.
    fn default_alt(&mut self, m: &mut CompilerM<'_>, alt: &Alt, k: &Code) -> Res<Alt> {
        Ok(alt_update_code(alt, self.code(m, k)?))
    }

    /// `casesNatToMono`.
    fn cases_nat(&mut self, m: &mut CompilerM<'_>, c: &Cases) -> Res<Code> {
        let result_type = to_mono_type(m.inner_mut(), c.result_type())?;
        let zero_decl = Self::mk_let_decl(m, zero_name(), nat_type(), lit_nat0())?;
        let dec_args = LArray::from_vec(vec![
            Arg::fvar(c.discr().clone()),
            Arg::fvar(zero_decl.fvar_id().clone()),
        ]);
        let is_zero_decl = Self::mk_let_decl(
            m,
            is_zero_name(),
            bool_type(),
            LetValue::r#const(nat_dec_eq_name(), List::nil(), dec_args),
        )?;
        let mut alts = Vec::new();
        for alt in c.alts().iter() {
            alts.push(match alt.view() {
                AltView::Default { code: k } => self.default_alt(m, alt, k)?,
                AltView::Alt {
                    ctor_name,
                    params: ps,
                    code: k,
                } => {
                    crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        ps,
                    )?;
                    if name_is2(ctor_name, "Nat", "succ") {
                        let p = param_at(ps, 0);
                        let one_decl = Self::mk_let_decl(m, one_name(), nat_type(), lit_nat1())?;
                        let sub_args = LArray::from_vec(vec![
                            Arg::fvar(c.discr().clone()),
                            Arg::fvar(one_decl.fvar_id().clone()),
                        ]);
                        let sub_one = Self::let_from_param(
                            m,
                            &p,
                            nat_type(),
                            LetValue::r#const(nat_sub_name(), List::nil(), sub_args),
                        );
                        let k = self.code(m, k)?;
                        Alt::alt(
                            bool_false_name(),
                            no_params(),
                            Code::r#let(one_decl, Code::r#let(sub_one, k)),
                        )
                    } else {
                        Alt::alt(bool_true_name(), no_params(), self.code(m, k)?)
                    }
                }
                _ => unreachable!("ToMono: an impure alternative"),
            });
        }
        let cases = Cases::mk(
            bool_name(),
            result_type,
            is_zero_decl.fvar_id().clone(),
            LArray::from_vec(alts),
        );
        Ok(Code::r#let(
            zero_decl,
            Code::r#let(is_zero_decl, Code::cases(cases)),
        ))
    }

    /// `casesIntToMono`.
    fn cases_int(&mut self, m: &mut CompilerM<'_>, c: &Cases) -> Res<Code> {
        let result_type = to_mono_type(m.inner_mut(), c.result_type())?;
        let zero_nat = Self::mk_let_decl(m, nat_zero_name(), nat_type(), lit_nat0())?;
        let zero_int = Self::mk_let_decl(
            m,
            int_zero_name(),
            int_type(),
            LetValue::r#const(
                int_of_nat_name(),
                List::nil(),
                LArray::from_vec(vec![Arg::fvar(zero_nat.fvar_id().clone())]),
            ),
        )?;
        let lt_args = LArray::from_vec(vec![
            Arg::fvar(c.discr().clone()),
            Arg::fvar(zero_int.fvar_id().clone()),
        ]);
        let is_neg = Self::mk_let_decl(
            m,
            is_neg_name(),
            bool_type(),
            LetValue::r#const(int_dec_lt_name(), List::nil(), lt_args),
        )?;
        let mut alts = Vec::new();
        for alt in c.alts().iter() {
            alts.push(match alt.view() {
                AltView::Default { code: k } => self.default_alt(m, alt, k)?,
                AltView::Alt {
                    ctor_name,
                    params: ps,
                    code: k,
                } => {
                    crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        ps,
                    )?;
                    let p = param_at(ps, 0);
                    let abs_args = || LArray::from_vec(vec![Arg::fvar(c.discr().clone())]);
                    if name_is2(ctor_name, "Int", "negSucc") {
                        let abs_decl = Self::mk_let_decl(
                            m,
                            abs_name(),
                            nat_type(),
                            LetValue::r#const(int_nat_abs_name(), List::nil(), abs_args()),
                        )?;
                        let one_decl = Self::mk_let_decl(m, one_name(), nat_type(), lit_nat1())?;
                        let sub_args = LArray::from_vec(vec![
                            Arg::fvar(abs_decl.fvar_id().clone()),
                            Arg::fvar(one_decl.fvar_id().clone()),
                        ]);
                        let sub_one = Self::let_from_param(
                            m,
                            &p,
                            nat_type(),
                            LetValue::r#const(nat_sub_name(), List::nil(), sub_args),
                        );
                        let k = self.code(m, k)?;
                        Alt::alt(
                            bool_true_name(),
                            no_params(),
                            Code::r#let(abs_decl, Code::r#let(one_decl, Code::r#let(sub_one, k))),
                        )
                    } else {
                        let abs_decl = Self::let_from_param(
                            m,
                            &p,
                            nat_type(),
                            LetValue::r#const(int_nat_abs_name(), List::nil(), abs_args()),
                        );
                        let k = self.code(m, k)?;
                        Alt::alt(bool_false_name(), no_params(), Code::r#let(abs_decl, k))
                    }
                }
                _ => unreachable!("ToMono: an impure alternative"),
            });
        }
        let cases = Cases::mk(
            bool_name(),
            result_type,
            is_neg.fvar_id().clone(),
            LArray::from_vec(alts),
        );
        Ok(Code::r#let(
            zero_nat,
            Code::r#let(zero_int, Code::r#let(is_neg, Code::cases(cases))),
        ))
    }

    /// `assert! c.alts.size == 1` and `let .alt ctorName ps k := c.alts[0]! | unreachable!`, in `decl` at `line` and at the next one's `col`. Where
    /// either fails, `Err` has the code that the function ends with.
    fn single_alt(
        c: &Cases,
        decl: &str,
        line: u32,
        col: u32,
    ) -> Result<(Name, LArray<Param>, Code), Code> {
        let end = |at, msg| panic(default_code(Purity::Pure), decl, at, msg);
        let [alt] = c.alts().as_slice() else {
            return Err(end((line, 2), "assertion violation: c.alts.size == 1\n  "));
        };
        match alt.view() {
            AltView::Alt {
                ctor_name,
                params,
                code,
            } => Ok((ctor_name.clone(), params.clone(), code.clone())),
            _ => Err(end((line + 1, col), UNREACHABLE)),
        }
    }

    /// `casesUIntToMono`, `casesArrayToMono` and the other builtin types: the field is bound to
    /// `f discr`, of type `anyExpr`. `at` is Lean's function for the type and the line of its assertion.
    fn cases_builtin(
        &mut self,
        m: &mut CompilerM<'_>,
        c: &Cases,
        f: Name,
        erased_first: bool,
        at: (&str, u32),
    ) -> Res<Code> {
        let (_, ps, k) = match Self::single_alt(c, at.0, at.1, 34) {
            Ok(alt) => alt,
            Err(end) => return Ok(end),
        };
        crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &ps,
        )?;
        let p = param_at(&ps, 0);
        let args = if erased_first {
            vec![Arg::erased(), Arg::fvar(c.discr().clone())]
        } else {
            vec![Arg::fvar(c.discr().clone())]
        };
        let value = LetValue::r#const(f, List::nil(), LArray::from_vec(args));
        let decl = Self::let_from_param(
            m,
            &p,
            crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
                .get()
                .clone(),
            value,
        );
        let k = self.code(m, &k)?;
        Ok(Code::r#let(decl, k))
    }

    /// `casesThunkToMono`.
    fn cases_thunk(&mut self, m: &mut CompilerM<'_>, c: &Cases) -> Res<Code> {
        let (_, ps, k) = match Self::single_alt(c, "casesThunkToMono", 317, 34) {
            Ok(alt) => alt,
            Err(end) => return Ok(end),
        };
        crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &ps,
        )?;
        let p = param_at(&ps, 0);
        let let_value = LetValue::r#const(
            thunk_get_name(),
            List::nil(),
            LArray::from_vec(vec![Arg::erased(), Arg::fvar(c.discr().clone())]),
        );
        let binder =
            crate::compiler::lcnf::compiler_m_ports::entries::mk_fresh_binder_name(m, x_name())?;
        let let_decl = Self::mk_let_decl(
            m,
            binder,
            crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
                .get()
                .clone(),
            let_value,
        )?;
        let param_type = punit_type();
        let aux_param = crate::compiler::lcnf::compiler_m_ports::entries::mk_aux_param(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            param_type.clone(),
            false,
        )?;
        let arrow = crate::env::core_m_ops::mk_arrow(
            m.inner_mut(),
            param_type,
            crate::lean_globals::lean::compiler::lcnf::types::ANY_EXPR
                .get()
                .clone(),
        )?;
        let ret = Code::r#return(let_decl.fvar_id().clone());
        let decl = FunDecl::mk(
            p.fvar_id().clone(),
            p.binder_name().clone(),
            LArray::from_vec(vec![aux_param]),
            arrow,
            Code::r#let(let_decl, ret),
        );
        let d2 = decl.clone();
        crate::compiler::lcnf::lctx_store::add_fun_decl(m, Purity::Pure, d2);
        let k = self.code(m, &k)?;
        Ok(Code::fun(decl, k))
    }

    /// `trivialStructToMono`.
    fn trivial_struct(
        &mut self,
        m: &mut CompilerM<'_>,
        info: &TrivialStructureInfo,
        c: &Cases,
    ) -> Res<Code> {
        const DECL: &str = "trivialStructToMono";
        let (ctor_name, ps, k) = match Self::single_alt(c, DECL, 348, 41) {
            Ok(alt) => alt,
            Err(end) => return Ok(end),
        };
        let end = |line, msg| Ok(panic(default_code(Purity::Pure), DECL, (line, 2), msg));
        if ctor_name != *info.ctor_name() {
            return end(350, "assertion violation: ctorName == info.ctorName\n  ");
        }
        let field_idx = nat_usize(info.field_idx());
        if field_idx >= ps.len() {
            return end(351, "assertion violation: info.fieldIdx < ps.size\n  ");
        }
        let p = param_at(&ps, field_idx);
        crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
            &ps,
        )?;
        let ty = to_mono_type(m.inner_mut(), p.r#type())?;
        let decl = Self::let_from_param(m, &p, ty, LetValue::fvar(c.discr().clone(), no_args()));
        let k = self.code(m, &k)?;
        Ok(Code::r#let(decl, k))
    }

    /// `decToMono c`: convert `cases` on `Decidable` to `cases` on `Bool` (v4.34.1).
    fn cases_dec(&mut self, m: &mut CompilerM<'_>, c: &Cases) -> Res<Code> {
        let result_type = to_mono_type(m.inner_mut(), c.result_type())?;
        let mut alts = Vec::with_capacity(c.alts().len());
        for alt in c.alts().iter() {
            match alt.view() {
                AltView::Default { code } => {
                    let k = self.code(m, code)?;
                    alts.push(Alt::default(k));
                }
                AltView::Alt {
                    ctor_name,
                    params,
                    code,
                } => {
                    crate::compiler::lcnf::compiler_m_ports::entries::erase_params(
                        m,
                        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(PURE),
                        params,
                    )?;
                    let b = if name_is2(ctor_name, "Decidable", "isTrue") {
                        "true"
                    } else {
                        "false"
                    };
                    let ctor = Name::str(
                        Name::str(Name::anonymous(), LString::new("Bool")),
                        LString::new(b),
                    );
                    let k = self.code(m, code)?;
                    alts.push(Alt::alt(ctor, LArray::new(), k));
                }
                _ => unreachable!("ToMono: impure alt"),
            }
        }
        Ok(Code::cases(Cases::mk(
            Name::str(Name::anonymous(), LString::new("Bool")),
            result_type,
            c.discr().clone(),
            LArray::from_vec(alts),
        )))
    }

    /// `Code.toMono`'s `cases`.
    fn cases(&mut self, m: &mut CompilerM<'_>, code: &Code, c: &Cases) -> Res<Code> {
        let t = c.type_name();
        if name_is1(t, "Decidable") {
            return self.cases_dec(m, c);
        }
        if name_is1(t, "Nat") {
            return self.cases_nat(m, c);
        }
        if name_is1(t, "Int") {
            return self.cases_int(m, c);
        }
        for (s, n) in [
            ("UInt8", uint8_name as fn() -> Name),
            ("UInt16", uint16_name),
            ("UInt32", uint32_name),
            ("UInt64", uint64_name),
            // spec 023 FR120: Lean's `toMono` hasn't got it before 4.37 (lean4#16205).
            ("USize", usize_name),
        ] {
            if name_is1(t, s) {
                let f = Name::str(n(), LString::new("toBitVec"));
                return self.cases_builtin(m, c, f, false, ("casesUIntToMono", 238));
            }
        }
        if name_is1(t, "Array") {
            return self.cases_builtin(m, c, array_to_list_name(), true, ("casesArrayToMono", 249));
        }
        if name_is1(t, "ByteArray") {
            return self.cases_builtin(
                m,
                c,
                byte_array_data_name(),
                false,
                ("casesByteArrayToMono", 261),
            );
        }
        if name_is1(t, "FloatArray") {
            return self.cases_builtin(
                m,
                c,
                float_array_data_name(),
                false,
                ("casesFloatArrayToMono", 273),
            );
        }
        if name_is1(t, "String") {
            return self.cases_builtin(
                m,
                c,
                string_to_byte_array_name(),
                false,
                ("casesStringToMono", 284),
            );
        }
        if name_is1(t, "Float") {
            return self.cases_builtin(
                m,
                c,
                float_to_model_name(),
                false,
                ("casesFloatToMono", 295),
            );
        }
        if name_is1(t, "Float32") {
            return self.cases_builtin(
                m,
                c,
                float32_to_model_name(),
                false,
                ("casesFloat32ToMono", 306),
            );
        }
        if name_is1(t, "Thunk") {
            return self.cases_thunk(m, c);
        }
        if name_is1(t, "Task") {
            return self.cases_builtin(m, c, task_get_name(), true, ("casesTaskToMono", 337));
        }
        if let Some(info) =
            crate::compiler::lcnf::mono_types::has_trivial_structure_q(m.inner_mut(), t.clone())?
                .get()
                .cloned()
        {
            return self.trivial_struct(m, &info, c);
        }
        let result_type = to_mono_type(m.inner_mut(), c.result_type())?;
        let env = m.inner().env().clone();
        let induct_info = crate::env::environment::find_q(env.clone(), t.clone(), false);
        let Some(ConstantInfoView::InductInfo { val: induct }) =
            induct_info.get().map(|i| i.view())
        else {
            return Ok(panic(
                default_code(Purity::Pure),
                "Code.toMono",
                (411, 66),
                "expected inductive type",
            ));
        };
        let cases_on =
            crate::core::aux_recursor::mk_cases_on_name(induct.to_constant_val().name().clone());
        if crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
            env.clone(),
            cases_on,
        )
        .get()
        .is_some()
        {
            let type_name =
                slean_init::core_data::init::prelude::name_append(t.clone(), impl_name());
            let mut alts = Vec::new();
            for alt in c.alts().iter() {
                alts.push(match alt.view() {
                    AltView::Default { code: k } => self.default_alt(m, alt, k)?,
                    AltView::Alt {
                        ctor_name,
                        params: ps,
                        code: k,
                    } => {
                        let impl_ctor = slean_init::core_data::init::prelude::name_append(
                            ctor_name.clone(),
                            impl_name(),
                        );
                        let impl_info =
                            crate::env::environment::find_q(env.clone(), impl_ctor.clone(), false);
                        let Some(ConstantInfoView::CtorInfo { val: ctor }) =
                            impl_info.get().map(|i| i.view())
                        else {
                            // (this alternative is Lean's default one, and the next is looked at)
                            alts.push(panic(
                                default_alt(Purity::Pure),
                                "Code.toMono",
                                (421, 70),
                                "expected constructor",
                            ));
                            continue;
                        };
                        let ctor = ctor.clone();
                        let num_new = nat_usize(ctor.num_fields()).saturating_sub(ps.len());
                        let ps = ps.iter().map(|p| self.field(m, p));
                        let ps = LArray::from_vec(ps.collect::<Res<_>>()?);
                        let ps = self.field_params_for_computed_fields(
                            m,
                            ctor.to_constant_val().r#type(),
                            nat_usize(ctor.num_params()),
                            num_new,
                            &ps,
                        )?;
                        let k = self.code(m, k)?;
                        Alt::alt(impl_ctor, ps, k)
                    }
                    _ => unreachable!("ToMono: an impure alternative"),
                });
            }
            return Ok(Code::cases(Cases::mk(
                type_name,
                result_type,
                c.discr().clone(),
                LArray::from_vec(alts),
            )));
        }
        let mut alts = Vec::new();
        for alt in c.alts().iter() {
            alts.push(match alt.view() {
                AltView::Default { code: k } => self.default_alt(m, alt, k)?,
                AltView::Alt {
                    params: ps,
                    code: k,
                    ..
                } => {
                    let ps = self.params(m, ps)?;
                    let k = self.code(m, k)?;
                    alt_update_alt(alt, ps, k)
                }
                _ => unreachable!("ToMono: an impure alternative"),
            });
        }
        // `c.alts.mapM`: a new array (the alternatives are never empty here).
        Ok(code_update_cases(
            code,
            result_type,
            c.discr().clone(),
            LArray::from_vec(alts),
        ))
    }

    /// `Code.toMono`: a declaration is converted before its continuation.
    fn code(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        enum Pending {
            Let(Code, LetDecl),
            Succ(LetDecl, LetDecl),
            Fun(Code, FunDecl),
        }
        let mut pending = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    if let LetValueView::Const {
                        decl_name, args, ..
                    } = decl.value().view()
                    {
                        if name_is2(decl_name, "Nat", "succ") {
                            let [arg] = args.as_slice() else {
                                break panic(
                                    default_code(Purity::Pure),
                                    "Code.toMono",
                                    (365, 27),
                                    UNREACHABLE,
                                );
                            };
                            let arg = arg.clone();
                            let one_decl =
                                crate::compiler::lcnf::infer_type::entries::mk_aux_let_decl(
                                    m,
                                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                                        PURE,
                                    ),
                                    lit_nat1(),
                                    x_name(),
                                )?;
                            let add_args =
                                LArray::from_vec(vec![arg, Arg::fvar(one_decl.fvar_id().clone())]);
                            let ty = decl.r#type().clone();
                            let decl2 =
                                crate::compiler::lcnf::compiler_m_ports::entries::update_let_decl_imp(
                                    m,
                                    lean_types::lean::compiler::lcnf::basic::Purity::from_repr(
                                        PURE,
                                    ),
                                    decl.clone(),
                                    ty,
                                    LetValue::r#const(nat_add_name(), List::nil(), add_args),
                                )?;
                            pending.push(Pending::Succ(one_decl, decl2));
                            let k = k.clone();
                            c = k;
                            continue;
                        }
                    }
                    let decl2 = self.let_decl(m, decl)?;
                    pending.push(Pending::Let(c.clone(), decl2));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    let decl2 = self.fun_decl(m, decl)?;
                    pending.push(Pending::Fun(c.clone(), decl2));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Unreach { r#type } => {
                    break Code::unreach(to_mono_type(m.inner_mut(), r#type)?);
                }
                CodeView::Jmp { fvar_id, args } => {
                    break code_update_jmp(&c, fvar_id.clone(), self.args(args));
                }
                CodeView::Return { .. } => break c.clone(),
                CodeView::Cases { cases } => {
                    let cases = cases.clone();
                    break self.cases(m, &c, &cases)?;
                }
                _ => unreachable!("ToMono: impure code"),
            }
        };
        while let Some(p) = pending.pop() {
            k = match p {
                Pending::Let(node, decl) => code_update_let(&node, decl, k),
                Pending::Succ(one, decl) => Code::r#let(one, Code::r#let(decl, k)),
                Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            };
        }
        Ok(k)
    }
}

/// `Arg.toLetValue` (Lean's own: ToMono.c calls it, so its `#[]` is Basic's).
fn arg_to_let_value(a: &Arg) -> LetValue {
    crate::compiler::lcnf::basic_ports::entries::arg_to_let_value(
        lean_types::lean::compiler::lcnf::basic::Purity::Pure,
        a,
    )
}

/// `Lean.Compiler.LCNF.Decl.toMono`.
pub fn decl_to_mono(m: &mut CompilerM<'_>, decl: Decl) -> Res<Decl> {
    let mut s = ToMono {
        type_params: FxHashSet::default(),
    };
    let sig = decl.to_signature();
    let ty = to_mono_type(m.inner_mut(), sig.r#type())?;
    let params = s.params(m, sig.params())?;
    let value = match decl.value().view() {
        DeclValueView::Code { code } => DeclValue::code(s.code(m, code)?),
        DeclValueView::Extern { .. } => decl.value().clone(),
    };
    let sig = sig
        .clone()
        .with_type(ty)
        .with_params(params)
        .with_level_params(List::nil());
    let decl = decl.clone().with_to_signature(sig).with_value(value);
    crate::compiler::lcnf::phase_ext::decl_save_mono(m.inner_mut(), decl.clone())?;
    Ok(decl)
}

/// `toMono.run`, `(·.mapM (·.toMono))` (`toMono._lam_0`): each declaration brought to the mono
/// phase.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.toMono._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn to_mono_lam_0(m: &mut CompilerM<'_>, decls: lean_obj::Obj) -> Res<lean_obj::Obj> {
    use lean_obj::Value;
    let decls = LArray::<Decl>::from_obj(decls);
    let mut out = Vec::with_capacity(decls.len());
    for d in decls.iter() {
        out.push(decl_to_mono(m, d.clone())?);
    }
    Ok(LArray::from_vec(out).into_obj())
}

lean_obj::import! {
    /// `toMono._lam_0` as a closure over its exported entry (`toMono.run`).
    pub pap fn to_mono_run_closure() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_toMono___lam__0___boxed" / 6;
}

/// `toMono : Pass`: from the base phase to the mono phase, always checked after.
#[lean_obj::lean_export("Lean.Compiler.LCNF.toMono", module = "Lean.Compiler.LCNF.ToMono")]
pub fn to_mono() -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi};
    Pass::mk(
        Nat::small(0),
        Phase::Base,
        Phase::Mono,
        true,
        Name::str(Name::anonymous(), LString::new("toMono")),
        lean_obj::Value::into_obj(to_mono_run_closure()),
    )
}
