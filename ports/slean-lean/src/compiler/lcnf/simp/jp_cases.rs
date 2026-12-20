//! Port of `Lean.Compiler.LCNF.Simp.JpCases` (`src/Lean/Compiler/LCNF/Simp/JpCases.lean`): a jump
//! to a join point that cases on one of its parameters, with a constructor application as that
//! argument, goes straight to a new join point for the matching alternative. `JpCasesInfoMap`
//! and `Ctor2JpCasesAlt` are Rust maps, only looked up (Simp runs Lean's own `simpJpCases?` when
//! `trace.Compiler.simp.jpCases`, which lists them in order, is enabled).

use super::{CtorInfo, Discr, NameKey, config_options};
use crate::compiler::lcnf::basic::{
    FKey, alt_update_code, attach_code_decls, code_update_alts, code_update_fun, code_update_let,
    map_mono_m,
};
use crate::compiler::lcnf::compiler_m_ports::entries as compiler_m;
use crate::compiler::lcnf::depends_on::{FVarSet, code_decl_depends_on, code_depends_on};
use crate::compiler::lcnf::infer_type::entries as infer_type;
use crate::compiler::lcnf::internalize::Internalize;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{
    Alt, AltView, Arg, ArgView, Cases, Code, CodeDecl, CodeView, FunDecl, LetValue, LitValue,
    Param, Purity,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use rustc_hash::FxHashMap;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::key::Key;

type Res<T> = Result<T, Exception>;

/// `JpCasesInfo`: `ctor_names` is a set (`NameSet`).
#[derive(Clone)]
struct JpCasesInfo {
    param_idx: usize,
    ctor_names: Vec<Name>,
}

impl JpCasesInfo {
    fn contains(&self, n: &Name) -> bool {
        self.ctor_names.iter().any(|c| c.key_eq(n))
    }
}

/// `JpCasesAlt`.
#[derive(Clone)]
struct JpCasesAlt {
    decl: FunDecl,
    default: bool,
    depends_on_discr: bool,
}

/// `isJpCases?`: the index of the parameter the join point cases on after a small prefix.
fn is_jp_cases(m: &CompilerM<'_>, decl: &FunDecl) -> Option<usize> {
    if decl.params().is_empty() {
        return None;
    }
    let small = config_options(m).small_threshold().clone();
    is_jp_cases_go(decl, &small, decl.value(), 0)
}

/// `isJpCases?.go code prefixSize`: through at most `small` lets to a `cases` on a parameter.
fn is_jp_cases_go(decl: &FunDecl, small: &Nat, code: &Code, prefix_size: u64) -> Option<usize> {
    let mut code = code;
    let mut prefix_size = prefix_size;
    loop {
        if Nat::from_u64(prefix_size) > *small {
            return None;
        }
        match code.view() {
            CodeView::Let { k, .. } => {
                code = k;
                prefix_size = prefix_size.saturating_add(1);
            }
            CodeView::Cases { cases } => {
                return decl
                    .params()
                    .iter()
                    .position(|p| cases.discr().key_eq(p.fvar_id()));
            }
            _ => return None,
        }
    }
}

/// `collectJpCasesInfo.go` (`StateRefT JpCasesInfoMap DiscrM`, from a fresh context).
struct Collect {
    discr: Discr,
    map: FxHashMap<FKey, JpCasesInfo>,
}

impl Collect {
    fn go(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<()> {
        let mut c = code;
        loop {
            match c.view() {
                CodeView::Let { k, .. } => c = k,
                CodeView::Fun { decl, k } => {
                    self.go(m, decl.value())?;
                    c = k;
                }
                CodeView::Jp { decl, k } => {
                    if let Some(param_idx) = is_jp_cases(m, decl) {
                        let info = JpCasesInfo {
                            param_idx,
                            ctor_names: Vec::new(),
                        };
                        self.map.insert(FKey(decl.fvar_id().clone()), info);
                    }
                    self.go(m, decl.value())?;
                    c = k;
                }
                CodeView::Cases { cases } => {
                    for alt in cases.alts().iter() {
                        match alt.view() {
                            AltView::Default { code } => self.go(m, code)?,
                            AltView::Alt {
                                ctor_name,
                                params,
                                code,
                            } => {
                                let saved =
                                    self.discr.enter(m, cases.discr(), ctor_name, params)?;
                                let r = self.go(m, code);
                                self.discr.exit(saved);
                                r?;
                            }
                            _ => unreachable!("JpCases: an impure alternative"),
                        }
                    }
                    return Ok(());
                }
                CodeView::Return { .. } | CodeView::Unreach { .. } => return Ok(()),
                CodeView::Jmp { fvar_id, args } => {
                    let key = FKey(fvar_id.clone());
                    let Some(idx) = self.map.get(&key).map(|i| i.param_idx) else {
                        return Ok(());
                    };
                    let Some(ArgView::Fvar { fvar_id: arg }) = args.get(idx).map(|a| a.view())
                    else {
                        return Ok(());
                    };
                    // `findCtorName?`.
                    let Some(ctor_name) = self.discr.find_ctor(m, arg)?.map(|c| c.name()) else {
                        return Ok(());
                    };
                    let info = self.map.get_mut(&key).expect("the join point's entry");
                    if !info.contains(&ctor_name) {
                        info.ctor_names.push(ctor_name);
                    }
                    return Ok(());
                }
                _ => unreachable!("JpCases: impure code"),
            }
        }
    }
}

/// `extractJpCases`: the `let` prefix and the `cases` of a join point satisfying `isJpCases?`.
fn extract_jp_cases(code: &Code) -> (Vec<CodeDecl>, Cases) {
    let mut decls = Vec::new();
    let mut c = code;
    loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                decls.push(CodeDecl::r#let(decl.clone()));
                c = k;
            }
            CodeView::Cases { cases } => return (decls, cases.clone()),
            _ => unreachable!("extractJpCases: not the body of a join point satisfying isJpCases?"),
        }
    }
}

/// `mkJpAlt`: the auxiliary join point for one alternative.
fn mk_jp_alt(
    m: &mut CompilerM<'_>,
    decls: &[CodeDecl],
    params: &LArray<Param>,
    target: usize,
    fields: &[Param],
    k: &Code,
    default: bool,
) -> Res<JpCasesAlt> {
    let target_param = params.get(target).expect("the target parameter");
    let singleton: FVarSet = [FKey(target_param.fvar_id().clone())].into_iter().collect();
    let depends_on_discr =
        code_depends_on(&singleton, k) || decls.iter().any(|d| code_decl_depends_on(&singleton, d));
    let (params_new, value) = {
        let mut i = Internalize {
            m: &mut *m,
            pu: Purity::Pure,
            subst: HashMapExt::empty(),
            unique_idents: false,
            renumber: None,
        };
        let mut params_new: Vec<Param> = Vec::new();
        for (idx, param) in params.iter().enumerate() {
            if idx == target {
                if depends_on_discr {
                    params_new.push(i.internalize_param(param));
                }
                params_new.extend(fields.iter().map(|f| i.internalize_param(f)));
            } else {
                params_new.push(i.internalize_param(param));
            }
        }
        let decls: Vec<CodeDecl> = decls
            .iter()
            .map(|d| i.internalize_code_decl(d))
            .collect::<Res<_>>()?;
        let k = i.internalize_code(k)?;
        // `paramsNew` starts as the module's `#[]` and stays that object when nothing is added.
        let params_new = if params_new.is_empty() {
            crate::compiler::closed!(LArray<Param>, LArray::new())
        } else {
            LArray::from_vec(params_new)
        };
        (
            params_new,
            attach_code_decls(Purity::Pure, &LArray::from_vec(decls), k),
        )
    };
    let jp = crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_jp")));
    let decl = infer_type::mk_aux_jp_decl(m, Purity::Pure, params_new, value, jp)?;
    Ok(JpCasesAlt {
        decl,
        default,
        depends_on_discr,
    })
}

/// `mkJmpNewArgs`: the target argument replaced by `fields` (kept before them when the
/// alternative depends on it).
fn mk_jmp_new_args(
    args: &[Arg],
    target: usize,
    fields: Vec<Arg>,
    depends_on_target: bool,
) -> LArray<Arg> {
    let cut = if depends_on_target {
        target + 1
    } else {
        target
    };
    let mut v: Vec<Arg> = args.iter().take(cut).cloned().collect();
    v.extend(fields);
    v.extend(args.iter().skip(target + 1).cloned());
    LArray::from_vec(v)
}

/// `mkJmpArgsAtJp`.
fn mk_jmp_args_at_jp(
    params: &LArray<Param>,
    target: usize,
    fields: &[Param],
    depends_on_target: bool,
) -> LArray<Arg> {
    let args: Vec<Arg> = params
        .iter()
        .map(|p| Arg::fvar(p.fvar_id().clone()))
        .collect();
    let fields: Vec<Arg> = fields
        .iter()
        .map(|p| Arg::fvar(p.fvar_id().clone()))
        .collect();
    mk_jmp_new_args(&args, target, fields, depends_on_target)
}

/// `simpJpCases?.visit`'s reader (`JpCasesInfoMap`), state (`Ctor2JpCasesAlt`) and `DiscrM`.
struct Visit {
    map: FxHashMap<FKey, JpCasesInfo>,
    alts: FxHashMap<FKey, FxHashMap<NameKey, JpCasesAlt>>,
    discr: Discr,
}

impl Visit {
    /// `visit`.
    fn visit(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        enum Pending {
            Let(Code, lean_types::lean::compiler::lcnf::basic::LetDecl),
            Fun(Code, FunDecl),
        }
        let mut pending = Vec::new();
        let mut c = code.clone();
        let mut k = loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    pending.push(Pending::Let(c.clone(), decl.clone()));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Fun { decl, k } => {
                    let value = self.visit(m, decl.value())?;
                    let (ty, params) = (decl.r#type().clone(), decl.params().clone());
                    let d = compiler_m::update_fun_decl_imp(
                        m,
                        Purity::Pure,
                        decl.clone(),
                        ty,
                        params,
                        value,
                    )?;
                    pending.push(Pending::Fun(c.clone(), d));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Jp { decl, k } => {
                    if let Some(code) = self.visit_jp(m, decl, k)? {
                        break code;
                    }
                    let value = self.visit(m, decl.value())?;
                    let (ty, params) = (decl.r#type().clone(), decl.params().clone());
                    let d = compiler_m::update_fun_decl_imp(
                        m,
                        Purity::Pure,
                        decl.clone(),
                        ty,
                        params,
                        value,
                    )?;
                    pending.push(Pending::Fun(c.clone(), d));
                    let k = k.clone();
                    c = k;
                }
                CodeView::Cases { cases } => {
                    let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                        AltView::Alt {
                            ctor_name,
                            params,
                            code,
                        } => {
                            let saved = self.discr.enter(m, cases.discr(), ctor_name, params)?;
                            let r = self.visit(m, code);
                            self.discr.exit(saved);
                            Ok(alt_update_code(alt, r?))
                        }
                        AltView::Default { code } => Ok(alt_update_code(alt, self.visit(m, code)?)),
                        _ => unreachable!("JpCases: an impure alternative"),
                    })?;
                    break code_update_alts(&c, alts);
                }
                CodeView::Return { .. } | CodeView::Unreach { .. } => break c.clone(),
                CodeView::Jmp { fvar_id, args } => match self.visit_jmp(m, fvar_id, args)? {
                    Some(code) => break code,
                    None => break c.clone(),
                },
                _ => unreachable!("JpCases: impure code"),
            }
        };
        while let Some(p) = pending.pop() {
            k = match p {
                Pending::Let(node, decl) => code_update_let(&node, decl, k),
                Pending::Fun(node, decl) => code_update_fun(&node, decl, k),
            };
        }
        Ok(k)
    }

    /// `visitJp?`.
    fn visit_jp(&mut self, m: &mut CompilerM<'_>, decl: &FunDecl, k: &Code) -> Res<Option<Code>> {
        let Some(info) = self.map.get(&FKey(decl.fvar_id().clone())).cloned() else {
            return Ok(None);
        };
        if info.ctor_names.is_empty() {
            return Ok(None);
        }
        let (decls, cases) = extract_jp_cases(decl.value());
        // `cases.getCtorNames`.
        let explicit: Vec<Name> = cases
            .alts()
            .iter()
            .filter_map(|alt| match alt.view() {
                AltView::Alt { ctor_name, .. } => Some(ctor_name.clone()),
                _ => None,
            })
            .collect();
        let is_explicit = |n: &Name| explicit.iter().any(|e| e.key_eq(n));
        let mut jp_alt_map: FxHashMap<NameKey, JpCasesAlt> = FxHashMap::default();
        let mut jp_alt_decls: Vec<CodeDecl> = Vec::new();
        let mut alts_new: Vec<Alt> = Vec::new();
        for alt in cases.alts().iter() {
            match alt.view() {
                AltView::Default { code: k0 } => {
                    let k1 = self.visit(m, k0)?;
                    if info.ctor_names.iter().any(|n| !is_explicit(n)) {
                        let jp_alt =
                            mk_jp_alt(m, &decls, decl.params(), info.param_idx, &[], &k1, true)?;
                        jp_alt_decls.push(CodeDecl::jp(jp_alt.decl.clone()));
                        compiler_m::erase_code(m, Purity::Pure, &k1)?;
                        for n in &info.ctor_names {
                            if !is_explicit(n) {
                                jp_alt_map.insert(NameKey(n.clone()), jp_alt.clone());
                            }
                        }
                        let args = mk_jmp_args_at_jp(
                            decl.params(),
                            info.param_idx,
                            &[],
                            jp_alt.depends_on_discr,
                        );
                        alts_new.push(alt_update_code(
                            alt,
                            Code::jmp(jp_alt.decl.fvar_id().clone(), args),
                        ));
                    } else {
                        alts_new.push(alt_update_code(alt, k1));
                    }
                }
                AltView::Alt {
                    ctor_name,
                    params: fields,
                    code: k0,
                } => {
                    let saved = self.discr.enter(m, cases.discr(), ctor_name, fields)?;
                    let k1 = self.visit(m, k0);
                    self.discr.exit(saved);
                    let k1 = k1?;
                    if info.contains(ctor_name) {
                        let fields: Vec<Param> = fields.iter().cloned().collect();
                        let jp_alt = mk_jp_alt(
                            m,
                            &decls,
                            decl.params(),
                            info.param_idx,
                            &fields,
                            &k1,
                            false,
                        )?;
                        jp_alt_decls.push(CodeDecl::jp(jp_alt.decl.clone()));
                        jp_alt_map.insert(NameKey(ctor_name.clone()), jp_alt.clone());
                        let args = mk_jmp_args_at_jp(
                            decl.params(),
                            info.param_idx,
                            &fields,
                            jp_alt.depends_on_discr,
                        );
                        compiler_m::erase_code(m, Purity::Pure, &k1)?;
                        alts_new.push(alt_update_code(
                            alt,
                            Code::jmp(jp_alt.decl.fvar_id().clone(), args),
                        ));
                    } else {
                        alts_new.push(alt_update_code(alt, k1));
                    }
                }
                _ => unreachable!("JpCases: an impure alternative"),
            }
        }
        self.alts.insert(FKey(decl.fvar_id().clone()), jp_alt_map);
        // `cases.updateAlts altsNew`.
        let cases = cases.clone().with_alts(LArray::from_vec(alts_new));
        let value = attach_code_decls(Purity::Pure, &LArray::from_vec(decls), Code::cases(cases));
        let (ty, params) = (decl.r#type().clone(), decl.params().clone());
        let decl =
            compiler_m::update_fun_decl_imp(m, Purity::Pure, decl.clone(), ty, params, value)?;
        let code = Code::jp(decl, self.visit(m, k)?);
        Ok(Some(attach_code_decls(
            Purity::Pure,
            &LArray::from_vec(jp_alt_decls),
            code,
        )))
    }

    /// `visitJmp?`.
    fn visit_jmp(
        &mut self,
        m: &mut CompilerM<'_>,
        fvar_id: &FVarId,
        args: &LArray<Arg>,
    ) -> Res<Option<Code>> {
        let key = FKey(fvar_id.clone());
        let Some(ctor_jp_alt_map) = self.alts.get(&key) else {
            return Ok(None);
        };
        let Some(info) = self.map.get(&key) else {
            return Ok(None);
        };
        let idx = info.param_idx;
        let Some(ArgView::Fvar { fvar_id: arg }) = args.get(idx).map(|a| a.view()) else {
            return Ok(None);
        };
        let Some(ctor_info) = self.discr.find_ctor(m, arg)? else {
            return Ok(None);
        };
        let Some(jp_alt) = ctor_jp_alt_map.get(&NameKey(ctor_info.name())).cloned() else {
            return Ok(None);
        };
        let args: Vec<Arg> = args.iter().cloned().collect();
        let target = jp_alt.decl.fvar_id().clone();
        if jp_alt.default {
            let args_new = mk_jmp_new_args(&args, idx, Vec::new(), jp_alt.depends_on_discr);
            return Ok(Some(Code::jmp(target, args_new)));
        }
        Ok(Some(match ctor_info {
            CtorInfo::Ctor {
                val,
                args: ctor_args,
            } => {
                let num_params = val.num_params().to_u64().map_or(usize::MAX, |n| n as usize);
                let fields: Vec<Arg> = ctor_args.iter().skip(num_params).cloned().collect();
                Code::jmp(
                    target,
                    mk_jmp_new_args(&args, idx, fields, jp_alt.depends_on_discr),
                )
            }
            CtorInfo::NatVal(n) if n.is_zero() => Code::jmp(
                target,
                mk_jmp_new_args(&args, idx, Vec::new(), jp_alt.depends_on_discr),
            ),
            CtorInfo::NatVal(n) => {
                let x = crate::compiler::closed!(
                    Name,
                    Name::str(Name::anonymous(), LString::new("_x"))
                );
                let value = LetValue::lit(LitValue::nat(n.sub(&Nat::small(1))));
                let aux = infer_type::mk_aux_let_decl(m, Purity::Pure, value, x)?;
                let fields = vec![Arg::fvar(aux.fvar_id().clone())];
                let args_new = mk_jmp_new_args(&args, idx, fields, jp_alt.depends_on_discr);
                Code::r#let(aux, Code::jmp(target, args_new))
            }
        }))
    }
}

/// `simpJpCases?` (Simp/JpCases.lean).
pub(crate) fn simp_jp_cases(m: &mut CompilerM<'_>, code: &Code) -> Res<Option<Code>> {
    let mut c = Collect {
        discr: Discr::default(),
        map: FxHashMap::default(),
    };
    c.go(m, code)?;
    // `JpCasesInfoMap.isCandidate`.
    if !c.map.values().any(|i| !i.ctor_names.is_empty()) {
        return Ok(None);
    }
    // `traceM `Compiler.simp.jpCases`: "candidates", then each candidate's `x ↦ [ctors]`, in
    // `FVarIdMap.toList` and `NameSet.toList` order (`Name.quickCmp`).
    let c_jp = super::cls(&["Compiler", "simp", "jpCases"]);
    if super::tracing(m, &c_jp) {
        let order = |a: &Name, b: &Name| {
            if crate::data::data::name::quick_lt(a, b) {
                std::cmp::Ordering::Less
            } else if crate::data::data::name::quick_lt(b, a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        };
        let mut entries: Vec<(&FKey, &JpCasesInfo)> = c.map.iter().collect();
        entries.sort_by(|x, y| order(x.0.0.name(), y.0.0.name()));
        let mut msg = crate::m!("candidates");
        for (k, info) in entries {
            let mut ctors: Vec<&Name> = info.ctor_names.iter().collect();
            ctors.sort_by(|a, b| order(a, b));
            let list = ctors
                .into_iter()
                .rev()
                .fold(lean_types::List::nil(), |t, n| {
                    lean_types::List::cons(
                        crate::data::vocab::message::message_of_name(n.clone()),
                        t,
                    )
                });
            let item = crate::m!(
                crate::data::vocab::message_format::of_expr_port(
                    lean_types::lean::expr::Expr::fvar(k.0.clone())
                ),
                " ↦ ",
                crate::core::rt::message::of_list(list)
            );
            msg = crate::m!(msg, crate::core::rt::message::indent_d(item));
        }
        super::add_trace(m, &c_jp, msg)?;
    }
    let mut v = Visit {
        map: c.map,
        alts: FxHashMap::default(),
        discr: Discr::default(),
    };
    Ok(Some(v.visit(m, code)?))
}

/// `Simp.simpJpCases?` as exported: the code owned.
#[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.simpJpCases?", boxed)]
pub fn simp_jp_cases_entry(m: &mut CompilerM<'_>, code: Code) -> Res<lean_types::Option<Code>> {
    Ok(match simp_jp_cases(m, &code)? {
        Some(c) => lean_types::Option::some(c),
        None => lean_types::Option::none(),
    })
}

/// Port entries of JpCases' helpers on Lean's values. An index past an array is taken as its
/// size, which Lean's clamping slices make equivalent.
pub mod entries {
    use super::*;
    use lean_types::Prod;
    use lean_types::lean::compiler::lcnf::simp::jp_cases::JpCasesAlt as LJpCasesAlt;

    fn opt(o: Option<usize>) -> lean_types::Option<Nat> {
        match o {
            Some(i) => lean_types::Option::some(Nat::from_u64(i as u64)),
            None => lean_types::Option::none(),
        }
    }

    fn index(n: &Nat, len: usize) -> usize {
        n.to_u64()
            .and_then(|n| usize::try_from(n).ok())
            .map_or(len, |n| n.min(len))
    }

    /// `Simp.isJpCases? decl`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.isJpCases?", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn is_jp_cases_q(m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<lean_types::Option<Nat>> {
        Ok(opt(is_jp_cases(m, decl)))
    }

    /// `isJpCases?.go code prefixSize` (its `decl` and `small` captured).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.Simp.isJpCases?.go",
        boxed
    )]
    pub fn is_jp_cases_q_go(
        decl: &FunDecl,
        small: &Nat,
        code: &Code,
        prefix_size: Nat,
    ) -> lean_types::Option<Nat> {
        let prefix = prefix_size.to_u64().unwrap_or(u64::MAX);
        opt(is_jp_cases_go(decl, small, code, prefix))
    }

    /// `extractJpCases code`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.Simp.extractJpCases",
        boxed
    )]
    pub fn extract_jp_cases_entry(code: &Code) -> Prod<LArray<CodeDecl>, Cases> {
        let (decls, cases) = extract_jp_cases(code);
        Prod::new(LArray::from_vec(decls), cases)
    }

    /// `extractJpCases.go code decls`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.Simp.extractJpCases.go",
        boxed
    )]
    pub fn extract_jp_cases_go(
        code: &Code,
        decls: LArray<CodeDecl>,
    ) -> Prod<LArray<CodeDecl>, Cases> {
        let (more, cases) = extract_jp_cases(code);
        let mut v: Vec<CodeDecl> = decls.iter().cloned().collect();
        v.extend(more);
        Prod::new(LArray::from_vec(v), cases)
    }

    /// `mkJpAlt decls params targetParamIdx fields k default`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.Simp.mkJpAlt",
        boxed
    )]
    pub fn mk_jp_alt_entry(
        m: &mut CompilerM<'_>,
        decls: LArray<CodeDecl>,
        params: &LArray<Param>,
        target_param_idx: &Nat,
        fields: LArray<Param>,
        k: Code,
        default: bool,
    ) -> Res<LJpCasesAlt> {
        let decls: Vec<CodeDecl> = decls.iter().cloned().collect();
        let fields: Vec<Param> = fields.iter().cloned().collect();
        let target = index(target_param_idx, params.len());
        let a = mk_jp_alt(m, &decls, params, target, &fields, &k, default)?;
        Ok(LJpCasesAlt::mk(a.decl, a.default, a.depends_on_discr))
    }

    /// `mkJmpNewArgs args targetParamIdx fields dependsOnTarget`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.Simp.mkJmpNewArgs",
        boxed
    )]
    pub fn mk_jmp_new_args_entry(
        args: LArray<Arg>,
        target_param_idx: Nat,
        fields: &LArray<Arg>,
        depends_on_target: bool,
    ) -> LArray<Arg> {
        let args: Vec<Arg> = args.iter().cloned().collect();
        let target = index(&target_param_idx, args.len());
        mk_jmp_new_args(
            &args,
            target,
            fields.iter().cloned().collect(),
            depends_on_target,
        )
    }

    /// `mkJmpArgsAtJp params targetParamIdx fields dependsOnTarget`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.Simp.mkJmpArgsAtJp",
        boxed
    )]
    pub fn mk_jmp_args_at_jp_entry(
        params: LArray<Param>,
        target_param_idx: Nat,
        fields: LArray<Param>,
        depends_on_target: bool,
    ) -> LArray<Arg> {
        let fields: Vec<Param> = fields.iter().cloned().collect();
        let target = index(&target_param_idx, params.len());
        mk_jmp_args_at_jp(&params, target, &fields, depends_on_target)
    }

    type LInfo = lean_types::lean::compiler::lcnf::simp::jp_cases::JpCasesInfo;
    type InfoMap = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, LInfo>;

    /// `JpCasesInfoMap.isCandidate info`: some join point has a constructor jump.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.JpCasesInfoMap.isCandidate", boxed)]
    pub fn jp_cases_info_map_is_candidate(info: &lean_obj::Obj) -> bool {
        use lean_obj::Value;
        use slean_rt::containers::tree_map::TreeMapExt;
        use slean_rt::containers::tree_set::TreeSetExt;
        InfoMap::cast_ref(info).foldl(false, |any, _, i| any || !i.ctor_names().is_empty())
    }

    /// `Simp.collectJpCasesInfo code`: the native collection from a fresh state, as Lean's
    /// `FVarIdMap JpCasesInfo` (keys by `Name.quickCmp` of their names, constructor names in a
    /// `NameSet`).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.collectJpCasesInfo", boxed)]
    pub fn collect_jp_cases_info_entry(m: &mut CompilerM<'_>, code: Code) -> Res<lean_obj::Obj> {
        use slean_rt::containers::tree_map::TreeMapExt;
        use slean_rt::containers::tree_set::TreeSetExt;
        let mut c = Collect {
            discr: Discr::default(),
            map: FxHashMap::default(),
        };
        c.go(m, &code)?;
        let fvar_cmp =
            |a: &FVarId, b: &FVarId| slean_rt::containers::name::quick_cmp(a.name(), b.name());
        let mut out = InfoMap::empty();
        for (k, info) in c.map {
            let names = info.ctor_names.into_iter().fold(
                lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty(),
                |s, n| s.insert(slean_rt::containers::name::quick_cmp, n),
            );
            let linfo = LInfo::mk(Nat::from_u64(info.param_idx as u64), names);
            out = out.insert(fvar_cmp, k.0, linfo);
        }
        Ok(out.into_obj())
    }
}
