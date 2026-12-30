//! `simpJpCases?` (src/Lean/Compiler/LCNF/Simp/JpCases.lean) on arena code: a jump to a join point that cases on one of
//! its parameters, with a constructor application as that argument, goes straight to a new join point for the matching
//! alternative.

use super::simp::{ASimp, CtorInfo, Res, fsubst, name1};
use super::simp_main::alt_code;
use super::simp_ops::nat;
use super::{AltN, ArgN, C, CasesN, CodeN, Kind, Span, V, Val};
use crate::compiler::lcnf::simp::{add_trace, cls, tracing};
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::LitValue;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_rt::containers::key::Key;

/// `JpCasesInfo`: `ctor_names` is a set (`NameSet`), of constructors of the type that the join point cases on, `type_name`.
struct JpCasesInfo {
    param_idx: usize,
    type_name: Name,
    ctor_names: Vec<Name>,
}

/// `JpCasesAlt`.
#[derive(Clone, Copy)]
struct JpCasesAlt {
    decl: V,
    default: bool,
    depends_on_discr: bool,
}

/// A join point that `isJpCases?` holds of, apart (`extractJpCases`).
struct Parts {
    params: Span,
    /// Which parameter it cases on.
    target: usize,
    body: C,
    /// The nodes of the `let`s that the body starts with.
    lets: Vec<C>,
    cases: CasesN,
}

/// `JpCasesInfoMap` and `Ctor2JpCasesAlt`, by join point.
#[derive(Default)]
struct JpCases {
    infos: FxHashMap<V, JpCasesInfo>,
    alts: FxHashMap<V, FxHashMap<Name, JpCasesAlt>>,
}

fn has(names: &[Name], n: &Name) -> bool {
    names.iter().any(|m| m.key_eq(n))
}

/// `mkJmpNewArgs`: the target argument replaced by `fields`, or followed by them where the alternative depends on it.
fn jmp_args(args: &[ArgN], target: usize, fields: Vec<ArgN>, depends_on_target: bool) -> Vec<ArgN> {
    let (before, rest) = args.split_at(target);
    let (its, after) = rest.split_at(1);
    let its = if depends_on_target { its } else { &[] };
    [before, its, &fields, after].concat()
}

impl ASimp {
    /// `simpJpCases? code`.
    pub(super) fn simp_jp_cases(&mut self, m: &mut CompilerM<'_>, code: C) -> Res<Option<C>> {
        let small = crate::compiler::lcnf::simp::config_options(m)
            .small_threshold()
            .to_u64()
            .unwrap_or(u64::MAX);
        if !self.has_jp_cases(code, small) {
            return Ok(None);
        }
        let mut jps = JpCases::default();
        self.collect_jp_cases(m, &mut jps, code, small)?;
        // `JpCasesInfoMap.isCandidate`
        if jps.infos.values().all(|i| i.ctor_names.is_empty()) {
            return Ok(None);
        }
        self.trace_jp_cases(m, &jps)?;
        self.visit_jp_cases(m, &mut jps, code).map(Some)
    }

    /// Whether [`ASimp::collect_jp_cases`] would find a join point at all.
    fn has_jp_cases(&self, c: C, small: u64) -> bool {
        let mut c = c;
        loop {
            match self.a.code(c) {
                CodeN::Let(_, k) => c = *k,
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    let jp = matches!(self.a.code(c), CodeN::Jp(..));
                    if jp && self.is_jp_cases(*v, small).is_some() {
                        return true;
                    }
                    if self.has_jp_cases(self.fun_body(*v), small) {
                        return true;
                    }
                    c = *k;
                }
                CodeN::Cases(i) => {
                    let alts = self.a.alts_of(self.a.cases[*i as usize].alts);
                    return alts.iter().any(|a| self.has_jp_cases(alt_code(a), small));
                }
                _ => return false,
            }
        }
    }

    fn fun_body(&self, v: V) -> C {
        match self.a.var(v).kind {
            Kind::Fun { body, .. } => body,
            _ => unreachable!("a local function's variable"),
        }
    }

    /// `isJpCases?`: which parameter the join point `v` cases on after at most `small` `let`s, and on which type.
    fn is_jp_cases(&self, v: V, small: u64) -> Option<(usize, &Name)> {
        let Kind::Fun { params, body } = self.a.var(v).kind else {
            return None;
        };
        let (mut c, mut prefix) = (body, 0u64);
        while prefix <= small {
            match self.a.code(c) {
                CodeN::Let(_, k) => (c, prefix) = (*k, prefix + 1),
                CodeN::Cases(i) => {
                    let cases = &self.a.cases[*i as usize];
                    let mut params = self.a.params_of(params).iter();
                    let param_idx = params.position(|p| *p == cases.discr)?;
                    return Some((param_idx, &cases.type_name));
                }
                _ => return None,
            }
        }
        None
    }

    /// `collectJpCasesInfo.go`.
    fn collect_jp_cases(
        &mut self,
        m: &mut CompilerM<'_>,
        jps: &mut JpCases,
        c: C,
        small: u64,
    ) -> Res<()> {
        let mut c = c;
        loop {
            match self.a.code(c).clone() {
                CodeN::Let(_, k) => c = k,
                CodeN::Fun(v, k) => {
                    self.collect_jp_cases(m, jps, self.fun_body(v), small)?;
                    c = k;
                }
                CodeN::Jp(v, k) => {
                    if let Some((param_idx, type_name)) = self.is_jp_cases(v, small) {
                        let info = JpCasesInfo {
                            param_idx,
                            type_name: type_name.clone(),
                            ctor_names: Vec::new(),
                        };
                        jps.infos.insert(v, info);
                    }
                    self.collect_jp_cases(m, jps, self.fun_body(v), small)?;
                    c = k;
                }
                CodeN::Cases(i) => {
                    let CasesN { discr, alts, .. } = self.a.cases[i as usize].clone();
                    for a in alts.range() {
                        match self.a.alts[a].clone() {
                            AltN::Default(k) => self.collect_jp_cases(m, jps, k, small)?,
                            AltN::Alt(ctor, fields, k) => {
                                self.with_discr_ctor(m, discr, &ctor, fields, |s, m| {
                                    s.collect_jp_cases(m, jps, k, small)
                                })?;
                            }
                        }
                    }
                    return Ok(());
                }
                CodeN::Return(_) | CodeN::Unreach(_) => return Ok(()),
                CodeN::Jmp(j, args) => {
                    if let Some(info) = jps.infos.get_mut(&j)
                        && let Some(ArgN::Var(x)) = self.a.args_of(args).get(info.param_idx)
                        && let Some(ctor) = self.find_ctor(m, *x)
                        // spec 023 FR120: another type's isn't one of `cases`' alternatives, and neither is it for the default one. (A type
                        // with computed fields has an implementation with constructors of its own: lean4#16925, lean4#17150.)
                        && info.type_name.key_eq(&ctor.induct())
                        && !has(&info.ctor_names, &ctor.name())
                    {
                        info.ctor_names.push(ctor.name());
                    }
                    return Ok(());
                }
            }
        }
    }

    /// `withDiscrCtor discr ctorName fields x`.
    fn with_discr_ctor<T>(
        &mut self,
        m: &mut CompilerM<'_>,
        discr: V,
        ctor: &Name,
        fields: Span,
        x: impl FnOnce(&mut Self, &mut CompilerM<'_>) -> Res<T>,
    ) -> Res<T> {
        let before = self.discr_enter(m, discr, ctor, fields)?;
        let r = x(self, m);
        self.discr_exit(before);
        r
    }

    /// `traceM `Compiler.simp.jpCases`: "candidates", then each one's `x ↦ [ctors]`, in the order of `FVarIdMap.toList`
    /// and `NameSet.toList` (`Name.quickCmp`).
    fn trace_jp_cases(&mut self, m: &mut CompilerM<'_>, jps: &JpCases) -> Res<()> {
        use crate::core::rt::message::{indent_d, of_list};
        use crate::data::vocab::message::message_of_name;
        use slean_rt::containers::name::{fvar_cmp, quick_cmp};
        let c = cls(&["Compiler", "simp", "jpCases"]);
        if !tracing(m, &c) {
            return Ok(());
        }
        // (a message names its variables from the local context)
        self.a.sync_lctx(m);
        let id = |v: V| self.a.var(v).fvar.clone();
        let mut infos: Vec<_> = jps.infos.iter().map(|(v, info)| (id(*v), info)).collect();
        // order: a map's keys
        infos.sort_by(|(x, _), (y, _)| fvar_cmp(x, y));
        if infos.len() > 1 {
            lean_obj::numbers::show(infos.iter().map(|(x, _)| x.obj()));
        }
        let mut msg = crate::m!("candidates");
        for (x, info) in infos {
            let mut ctors = info.ctor_names.clone();
            // order: a set's names
            ctors.sort_by(quick_cmp);
            let ctors = ctors.into_iter().map(message_of_name).collect();
            let x = lean_types::lean::expr::Expr::fvar(x);
            let info = crate::m!(
                crate::data::vocab::message_format::of_expr_port(x),
                " ↦ ",
                of_list(lean_types::List::from_vec(ctors))
            );
            msg = crate::m!(msg, indent_d(info));
        }
        add_trace(m, &c, msg)
    }

    /// `simpJpCases?.visit`.
    fn visit_jp_cases(&mut self, m: &mut CompilerM<'_>, jps: &mut JpCases, c: C) -> Res<C> {
        let mut spine = Vec::new();
        let mut c = c;
        let tail = loop {
            match self.a.code(c).clone() {
                CodeN::Let(_, k) => {
                    spine.push(c);
                    c = k;
                }
                CodeN::Fun(v, k) | CodeN::Jp(v, k) => {
                    if let Some(code) = self.visit_jp(m, jps, v, k)? {
                        break code;
                    }
                    let Kind::Fun { params, body } = self.a.var(v).kind else {
                        unreachable!("a local function's variable")
                    };
                    let body = self.visit_jp_cases(m, jps, body)?;
                    self.a.set_fun(v, params, body);
                    spine.push(c);
                    c = k;
                }
                CodeN::Cases(i) => {
                    let cases = self.a.cases[i as usize].clone();
                    let mut alts = Vec::with_capacity(cases.alts.len as usize);
                    let mut same = true;
                    for a in cases.alts.range() {
                        let old = self.a.alts[a].clone();
                        let k = match &old {
                            AltN::Alt(ctor, fields, k) => {
                                self.with_discr_ctor(m, cases.discr, ctor, *fields, |s, m| {
                                    s.visit_jp_cases(m, jps, *k)
                                })?
                            }
                            AltN::Default(k) => self.visit_jp_cases(m, jps, *k)?,
                        };
                        same &= k == alt_code(&old);
                        alts.push(old.with_code(k));
                    }
                    if same {
                        break c;
                    }
                    let alts = self.a.mk_alts(alts);
                    break self.a.mk_cases(CasesN { alts, ..cases });
                }
                CodeN::Return(_) | CodeN::Unreach(_) => break c,
                CodeN::Jmp(j, args) => break self.visit_jmp(m, jps, j, args)?.unwrap_or(c),
            }
        };
        Ok(self.a.rebuild(spine, tail))
    }

    /// `simpJpCases?.visitJp?`.
    fn visit_jp(&mut self, m: &mut CompilerM<'_>, jps: &mut JpCases, v: V, k: C) -> Res<Option<C>> {
        let Some(info) = jps.infos.get(&v).filter(|i| !i.ctor_names.is_empty()) else {
            return Ok(None);
        };
        let (jp, in_jumps) = (
            self.extract_jp_cases(v, info.param_idx),
            info.ctor_names.clone(),
        );
        let its_alts = self.a.alts_of(jp.cases.alts).to_vec();
        // `cases.getCtorNames`
        let explicit: Vec<Name> = its_alts.iter().filter_map(|a| a.ctor().cloned()).collect();
        let others: Vec<&Name> = in_jumps.iter().filter(|n| !has(&explicit, n)).collect();
        let (mut jp_alts, mut jp_decls) = (FxHashMap::default(), Vec::new());
        let mut alts = Vec::with_capacity(its_alts.len());
        for alt in its_alts {
            let (k, fields, ctors) = match &alt {
                AltN::Default(k) => {
                    let k = self.visit_jp_cases(m, jps, *k)?;
                    (k, Span::default(), others.clone())
                }
                AltN::Alt(ctor, fields, k) => {
                    let k = self.with_discr_ctor(m, jp.cases.discr, ctor, *fields, |s, m| {
                        s.visit_jp_cases(m, jps, *k)
                    })?;
                    let its = has(&in_jumps, ctor).then_some(ctor);
                    (k, *fields, its.into_iter().collect())
                }
            };
            if ctors.is_empty() {
                alts.push(alt.with_code(k));
                continue;
            }
            let jp_alt = self.mk_jp_alt(m, &jp, fields, k, alt.ctor().is_none())?;
            jp_decls.push(jp_alt.decl);
            for n in ctors {
                jp_alts.insert(n.clone(), jp_alt);
            }
            self.a.erase_code(k);
            // `mkJmpArgsAtJp`
            let its = |ps| self.a.params_of(ps).iter().map(|&p| ArgN::Var(p));
            let (all, new): (Vec<_>, _) = (its(jp.params).collect(), its(fields).collect());
            let args = jmp_args(&all, jp.target, new, jp_alt.depends_on_discr);
            let args = self.a.mk_args(args);
            let jump = self.a.mk_code(CodeN::Jmp(jp_alt.decl, args));
            alts.push(alt.with_code(jump));
        }
        jps.alts.insert(v, jp_alts);
        let alts = self.a.mk_alts(alts);
        let cases = self.a.mk_cases(CasesN { alts, ..jp.cases });
        let body = self.a.rebuild(jp.lets, cases);
        self.a.set_fun(v, jp.params, body);
        let k = self.visit_jp_cases(m, jps, k)?;
        let mut code = self.a.mk_code(CodeN::Jp(v, k));
        for new in jp_decls.into_iter().rev() {
            code = self.a.mk_code(CodeN::Jp(new, code));
        }
        Ok(Some(code))
    }

    /// `extractJpCases`.
    fn extract_jp_cases(&self, v: V, target: usize) -> Parts {
        let Kind::Fun { params, body } = self.a.var(v).kind else {
            unreachable!("a join point's variable")
        };
        let (mut lets, mut c) = (Vec::new(), body);
        let cases = loop {
            match self.a.code(c) {
                CodeN::Let(_, k) => {
                    lets.push(c);
                    c = *k;
                }
                CodeN::Cases(i) => break self.a.cases[*i as usize].clone(),
                _ => unreachable!("extractJpCases: no `cases` behind the `let`s"),
            }
        };
        Parts {
            params,
            target,
            body,
            lets,
            cases,
        }
    }

    /// `mkJpAlt`: the auxiliary join point for the alternative of `jp` that has these fields and the code `k`.
    fn mk_jp_alt(
        &mut self,
        m: &mut CompilerM<'_>,
        jp: &Parts,
        fields: Span,
        k: C,
        default: bool,
    ) -> Res<JpCasesAlt> {
        let params = self.a.params_of(jp.params).to_vec();
        let discr = params[jp.target];
        let depends_on_discr = self.a.depends_on(discr, k) || self.a.lets_depend_on(discr, jp.body);
        let mut s = fsubst();
        let mut new = Vec::new();
        for (i, p) in params.into_iter().enumerate() {
            if i != jp.target || depends_on_discr {
                new.push(self.int_param(m, &mut s, p));
            }
            if i == jp.target {
                for f in self.a.params_of(fields).to_vec() {
                    new.push(self.int_param(m, &mut s, f));
                }
            }
        }
        let mut decls = Vec::with_capacity(jp.lets.len());
        for c in &jp.lets {
            if let CodeN::Let(x, _) = *self.a.code(*c) {
                decls.push(self.int_let(m, &mut s, x));
            }
        }
        let mut value = self.int_code(m, &mut s, k)?;
        for x in decls.into_iter().rev() {
            value = self.a.mk_code(CodeN::Let(x, value));
        }
        let params = self.a.mk_plist(new);
        let decl = self.mk_aux_fun_decl(m, params, value, name1("_jp"))?;
        Ok(JpCasesAlt {
            decl,
            default,
            depends_on_discr,
        })
    }

    /// `simpJpCases?.visitJmp?`.
    fn visit_jmp(
        &mut self,
        m: &mut CompilerM<'_>,
        jps: &JpCases,
        j: V,
        args: Span,
    ) -> Res<Option<C>> {
        let (Some(alts), Some(info)) = (jps.alts.get(&j), jps.infos.get(&j)) else {
            return Ok(None);
        };
        let args = self.a.args_of(args).to_vec();
        let Some(ArgN::Var(x)) = args.get(info.param_idx) else {
            return Ok(None);
        };
        let Some(ctor) = self.find_ctor(m, *x) else {
            return Ok(None);
        };
        let Some(&alt) = alts.get(&ctor.name()) else {
            return Ok(None);
        };
        let mut pred = None;
        let fields = match ctor {
            _ if alt.default => Vec::new(),
            CtorInfo::Ctor { val, args } => args.into_iter().skip(nat(val.num_params())).collect(),
            CtorInfo::NatVal(n) if n.is_zero() => Vec::new(),
            CtorInfo::NatVal(n) => {
                let n = Val::Lit(LitValue::nat(n.sub(&Nat::small(1))));
                let x = self.mk_aux_let_decl(m, n, name1("_x"))?;
                pred = Some(x);
                vec![ArgN::Var(x)]
            }
        };
        let args = jmp_args(&args, info.param_idx, fields, alt.depends_on_discr);
        let args = self.a.mk_args(args);
        let jump = self.a.mk_code(CodeN::Jmp(alt.decl, args));
        Ok(Some(match pred {
            Some(x) => self.a.mk_code(CodeN::Let(x, jump)),
            None => jump,
        }))
    }
}
