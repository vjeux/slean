//! Port of `Lean/Compiler/LCNF/Simp/{InlineCandidate, InlineProj, SimpValue, DefaultAlt,
//! Main}.lean` and of the driver in `Lean/Compiler/LCNF/Simp.lean`.

use super::*;
use lean_types::lean::level::Level;

impl Simp {
    // --- InlineCandidate.lean

    /// `inlineCandidate?`: what to inline for `e`, if anything.
    fn inline_candidate(
        &mut self,
        m: &mut CompilerM<'_>,
        e: &LetValue,
    ) -> Res<Option<InlineCandidateInfo>> {
        let mut e = e.clone();
        let mut must_inline = false;
        let inline_arg = match e.view() {
            LetValueView::Const {
                decl_name, args, ..
            } if decl_name.key_eq(&cls(&["inline"])) && args.len() == 2 => {
                match args.iter().nth(1).expect("two arguments").view() {
                    ArgView::Fvar { fvar_id } => Some(fvar_id.clone()),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(arg) = inline_arg {
            must_inline = true;
            if let Some(decl) = find_fun_decl_follow(m, &arg)? {
                e = LetValue::fvar(decl.fvar_id().clone(), LArray::new());
            } else if let Some(decl) = find_let_decl(m, &arg)? {
                e = decl.value().clone();
                if let LetValueView::Const { decl_name, .. } = e.view() {
                    if find_ctor_val(m, decl_name).is_some() {
                        let msg = crate::m!(
                            "`inline` applied to constructor '",
                            decl_name.clone(),
                            "' is invalid"
                        );
                        return throw_error(m, msg);
                    } else if crate::compiler::lcnf::phase_ext::get_local_decl_q(m, decl_name)?
                        .get()
                        .is_none()
                    {
                        let msg = crate::m!(
                            "`inline` applied to non-local declaration '",
                            decl_name.clone(),
                            "' is invalid"
                        );
                        return throw_error(m, msg);
                    }
                }
            } else {
                return throw_error(m, "`inline` applied to parameters is invalid");
            }
        }
        match e.view() {
            LetValueView::Const {
                decl_name,
                us,
                args,
            } => {
                if !self.config.inline_defs {
                    return Ok(None);
                }
                let Some(sig) = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
                    .get()
                    .cloned()
                else {
                    return Ok(None);
                };
                if sig.fst().get() as u8 != Purity::Pure as u8 {
                    return Ok(None);
                }
                let decl = <Decl as lean_obj::Value>::cast_ref(sig.snd()).clone();
                let DeclValueView::Code { code } = decl.value().view() else {
                    return Ok(None);
                };
                let code = code.clone();
                let inline_if_reduce = has_inline_attr(&decl, InlineAttributeKind::InlineIfReduce);
                // `shouldInline`.
                let should_inline = if !inline_if_reduce && decl.recursive() {
                    false
                } else if must_inline {
                    true
                } else {
                    let mut base_veto = false;
                    if compiler_m::in_base_phase(m)? {
                        // Instances' `[inline]` attributes are for their methods, lambda lifted in
                        // the base phase.
                        if crate::meta::instances::exports::is_instance(
                            m.inner_mut(),
                            decl.to_signature().name(),
                        )? {
                            // v4.33 and v4.34: `instDecidableEqBool` is exempt (a `Decidable` hack,
                            // `InlineCandidate.lean`; later versions make it `[macro_inline]`).
                            base_veto = slean_version::if_else_ge_4_35!({ true } else {
                                !decl
                                    .to_signature()
                                    .name()
                                    .key_eq(&cls(&["instDecidableEqBool"]))
                            });
                        } else if let lean_types::init::prelude::NameView::Str { str, .. } =
                            decl.to_signature().name().view()
                            && str.as_str() == "_override"
                        {
                            base_veto = true;
                        }
                    }
                    if base_veto {
                        false
                    } else if has_inline_attr(&decl, InlineAttributeKind::AlwaysInline) {
                        true
                    } else if has_inline_attr(&decl, InlineAttributeKind::Inline)
                        || inline_if_reduce
                    {
                        true
                    } else if has_inline_attr(&decl, InlineAttributeKind::Noinline) {
                        false
                    } else {
                        Self::is_small(m, &code)
                    }
                };
                if !should_inline {
                    return Ok(None);
                }
                let arity = decl.to_signature().params().len();
                if !must_inline && !self.config.inline_partial && args.len() < arity {
                    return Ok(None);
                }
                if inline_if_reduce {
                    let Some(param_idx) =
                        crate::compiler::lcnf::basic_ports::entries::decl_is_cases_on_param_q(
                            Purity::Pure,
                            &decl,
                        )
                        .get()
                        .cloned()
                    else {
                        return Ok(None);
                    };
                    let param_idx = nat(&param_idx);
                    if param_idx >= args.len() {
                        return Ok(None);
                    }
                    let arg = args.iter().nth(param_idx).expect("in range");
                    if !compiler_m::arg_is_constructor_app(m, Purity::Pure, arg)? {
                        return Ok(None);
                    }
                }
                let params =
                    crate::compiler::lcnf::basic_ports::entries::decl_instantiate_params_level_params(
                        Purity::Pure,
                        decl.clone(),
                        us.clone(),
                    );
                let value = crate::compiler::lcnf::basic_ports::entries::code_instantiate_value_level_params(
                    code,
                    decl.to_signature().level_params().clone(),
                    us.clone(),
                );
                let f_type =
                    crate::compiler::lcnf::basic_ports::entries::decl_instantiate_type_level_params(
                        Purity::Pure,
                        decl.clone(),
                        us.clone(),
                    );
                self.inline += 1;
                Ok(Some(InlineCandidateInfo {
                    params,
                    value,
                    f_type,
                    args: args.clone(),
                    recursive: decl.recursive(),
                }))
            }
            LetValueView::Fvar { fvar_id: f, args } => {
                let Some(decl) = find_fun_decl_follow(m, f)? else {
                    return Ok(None);
                };
                // A local function without arguments is not worth inlining.
                if !must_inline && args.is_empty() {
                    return Ok(None);
                }
                if !must_inline && !self.should_inline_local(m, &decl) {
                    return Ok(None);
                }
                // `incInlineLocal`, then the same counter again (as Lean's code does).
                self.inline_local += 2;
                let f_type = compiler_m::get_type(m, f.clone())?;
                Ok(Some(InlineCandidateInfo {
                    params: decl.params().clone(),
                    value: decl.value().clone(),
                    f_type,
                    args: args.clone(),
                    recursive: false,
                }))
            }
            _ => Ok(None),
        }
    }

    // --- InlineProj.lean

    /// `inlineProjInst?`: a projection out of a type class instance, expanded to the element it
    /// selects (when that element is not itself an instance).
    fn inline_proj_inst(
        &mut self,
        m: &mut CompilerM<'_>,
        e: &LetValue,
    ) -> Res<Option<(Vec<CodeDecl>, FVarId)>> {
        let LetValueView::Proj {
            idx: i,
            r#struct: s,
            ..
        } = e.view()
        else {
            return Ok(None);
        };
        // The lookups and type queries are this crate's, called in place (not through Lean's ABI).
        let s_type = crate::compiler::lcnf::compiler_m_ports::get_type(m, s)?;
        if crate::compiler::lcnf::types::is_class_q(m.inner_mut(), &s_type).is_none() {
            return Ok(None);
        }
        let e_type = crate::compiler::lcnf::infer_type::let_value_infer_type(m, e)?;
        if crate::compiler::lcnf::types::is_class_q(m.inner_mut(), &e_type).is_some() {
            return Ok(None);
        }
        let mut decls = Vec::new();
        // `projs`: the next projection last.
        let r = self.proj_visit(m, s.clone(), vec![nat(i)], &mut decls)?;
        match r {
            Some(f) => Ok(Some((decls, f))),
            None => {
                for d in &decls {
                    crate::compiler::lcnf::compiler_m_ports::erase_code_decl(m, Purity::Pure, d);
                }
                Ok(None)
            }
        }
    }

    /// `inlineProjInst?.visit`. A call of an instance is beta-reduced, but only the declarations
    /// the projections reach are internalized ([`Simp::proj_spine`]); when its code is not a plain
    /// spine of declarations, the whole of it is (`betaReduce` and `visitCode`).
    fn proj_visit(
        &mut self,
        m: &mut CompilerM<'_>,
        fvar_id: FVarId,
        mut projs: Vec<usize>,
        decls: &mut Vec<CodeDecl>,
    ) -> Res<Option<FVarId>> {
        let mut fvar_id = fvar_id;
        // A call the projections reached in an instance's code whose declaration was not
        // internalized (its value, internalized).
        let mut call: Option<(Name, List<Level>, LArray<Arg>)> = None;
        loop {
            let (decl_name, us, args) = match call.take() {
                Some(c) => c,
                None => {
                    let Some(let_decl) = find_let_decl(m, &fvar_id)? else {
                        return Ok(None);
                    };
                    match let_decl.value().view() {
                        LetValueView::Proj {
                            idx: i,
                            r#struct: s,
                            ..
                        } => {
                            projs.push(nat(i));
                            fvar_id = s.clone();
                            continue;
                        }
                        LetValueView::Const {
                            decl_name,
                            us,
                            args,
                        } => (decl_name.clone(), us.clone(), args.clone()),
                        _ => return Ok(None),
                    }
                }
            };
            if let Some(ctor_val) = find_ctor_val(m, &decl_name) {
                let i = projs.pop().expect("inlineProjInst?: a projection");
                let arg = args
                    .iter()
                    .nth(nat(ctor_val.num_params()) + i)
                    .cloned()
                    .unwrap_or_else(Arg::erased);
                let f = match arg.view() {
                    ArgView::Fvar { fvar_id } => fvar_id.clone(),
                    ArgView::Erased | ArgView::Type { .. } => {
                        let aux = crate::compiler::lcnf::compiler_m_ports::mk_let_decl_erased(
                            m,
                            Purity::Pure,
                        );
                        let f = aux.fvar_id().clone();
                        decls.push(CodeDecl::r#let(aux));
                        f
                    }
                };
                if projs.is_empty() {
                    return Ok(Some(f));
                }
                fvar_id = f;
                continue;
            }
            let Some(sig) = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            if sig.fst().get() as u8 != Purity::Pure as u8 {
                return Ok(None);
            }
            let decl = <Decl as lean_obj::Value>::cast_ref(sig.snd()).clone();
            let DeclValueView::Code { code } = decl.value().view() else {
                return Ok(None);
            };
            if decl.recursive() || decl.to_signature().params().len() != args.len() {
                return Ok(None);
            }
            let params =
                crate::compiler::lcnf::basic_ports::entries::decl_instantiate_params_level_params(
                    Purity::Pure,
                    decl.clone(),
                    us.clone(),
                );
            let code =
                crate::compiler::lcnf::basic_ports::entries::code_instantiate_value_level_params(
                    code.clone(),
                    decl.to_signature().level_params().clone(),
                    us.clone(),
                );
            let args: Vec<Arg> = args.iter().cloned().collect();
            match self.proj_spine(m, &params, &code, &args, &mut projs, decls)? {
                Some(SpineExit::Done(f)) => return Ok(Some(f)),
                Some(SpineExit::Var(f)) => {
                    fvar_id = f;
                    continue;
                }
                Some(SpineExit::Call(c)) => {
                    call = Some(c);
                    continue;
                }
                None => {}
            }
            let code = self.beta_reduce(m, &params, &code, &args, true)?;
            // `visitCode`.
            let mut c = code;
            loop {
                match c.view() {
                    CodeView::Let { decl, k } => {
                        decls.push(CodeDecl::r#let(decl.clone()));
                        let k = k.clone();
                        c = k;
                    }
                    CodeView::Fun { decl, k } => {
                        decls.push(CodeDecl::fun(decl.clone()));
                        let k = k.clone();
                        c = k;
                    }
                    CodeView::Return { fvar_id: f } => {
                        fvar_id = f.clone();
                        break;
                    }
                    _ => {
                        crate::compiler::lcnf::compiler_m_ports::entries::erase_code(
                            m,
                            Purity::Pure,
                            &c,
                        )?;
                        return Ok(None);
                    }
                }
            }
        }
    }

    /// `betaReduce params code args (mustInline := true)` followed by `visitCode` and the visit
    /// of the variable the code returns, for an instance whose code is a spine of `let`s and
    /// `fun`s ending in `return`, internalizing only the declarations the projections reach (the
    /// rest of an instance is erased by `attachCodeDecls` unused, and internalizing it was most of
    /// `inlineProjInst?`'s cost). Everything else is as the full internalization leaves it: the
    /// declarations internalized get the same fresh ids and binder names (the skipped ones advance
    /// the counters as their internalization would), `FunDeclInfoMap.update` counts the same
    /// occurrences of the caller's functions (the skipped declarations' through
    /// [`Internalize::skip_let_decl`]), and the declarations not internalized are ones
    /// `attachCodeDecls` erases (nothing the visit returns depends on them). `None`, before any
    /// effect, when the projections leave the spine in a way the full path must handle (an erased
    /// argument, a local function, a value `visit` fails on).
    fn proj_spine(
        &mut self,
        m: &mut CompilerM<'_>,
        params: &LArray<Param>,
        code: &Code,
        args: &[Arg],
        projs: &mut Vec<usize>,
        decls: &mut Vec<CodeDecl>,
    ) -> Res<Option<SpineExit>> {
        enum Spine<'c> {
            Let(&'c LetDecl),
            Fun(&'c FunDecl),
        }
        let mut spine: Vec<Spine<'_>> = Vec::new();
        let mut c = code;
        let ret = loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    spine.push(Spine::Let(decl));
                    c = k;
                }
                CodeView::Fun { decl, k } => {
                    spine.push(Spine::Fun(decl));
                    c = k;
                }
                CodeView::Return { fvar_id } => break fvar_id.clone(),
                _ => return Ok(None),
            }
        };
        let index: FxHashMap<FKey, usize> = spine
            .iter()
            .enumerate()
            .map(|(k, d)| {
                let f = match d {
                    Spine::Let(d) => d.fvar_id(),
                    Spine::Fun(d) => d.fvar_id(),
                };
                (FKey(f.clone()), k)
            })
            .collect();
        let mut subst =
            <crate::compiler::lcnf::internalize::Subst as HashMapExt<FVarId, Arg>>::empty();
        for (param, arg) in params.iter().zip(args.iter()) {
            subst.add(param.fvar_id().clone(), arg.clone());
        }
        let mut i = crate::compiler::lcnf::internalize::Internalize {
            m: &mut *m,
            pu: Purity::Pure,
            subst,
            unique_idents: false,
        };
        // `visit` from the variable the code returns, on the code before internalization.
        enum Exit {
            /// The projections end at this variable.
            Done(FVarId),
            /// The projections continue at this variable of the caller.
            Var(FVarId),
            /// The projections reach this declaration's call of another instance.
            Call(usize),
        }
        let mut ps = projs.clone();
        let mut cur = ret;
        let exit = loop {
            match index.get(&FKey(cur.clone())) {
                Some(&k) => {
                    let Spine::Let(d) = spine[k] else {
                        return Ok(None);
                    };
                    match d.value().view() {
                        LetValueView::Proj {
                            idx, r#struct: s, ..
                        } => {
                            if i.erased_ref(s) {
                                return Ok(None);
                            }
                            ps.push(nat(idx));
                            cur = s.clone();
                        }
                        LetValueView::Const {
                            decl_name,
                            args: cargs,
                            ..
                        } => {
                            let Some(ctor_val) = find_ctor_val(i.m, decl_name) else {
                                break Exit::Call(k);
                            };
                            let j = ps.pop().expect("inlineProjInst?: a projection");
                            let arg = cargs.iter().nth(nat(ctor_val.num_params()) + j);
                            match arg.map(|a| a.view()) {
                                Some(ArgView::Fvar { fvar_id: x }) if !i.erased_ref(x) => {
                                    if ps.is_empty() {
                                        break Exit::Done(x.clone());
                                    }
                                    cur = x.clone();
                                }
                                _ => return Ok(None),
                            }
                        }
                        _ => return Ok(None),
                    }
                }
                // A parameter (its argument, a variable of the caller), or a variable of the caller.
                None => match i.subst.find(&cur).map(|a| a.view()) {
                    Some(ArgView::Fvar { fvar_id: x }) => break Exit::Var(x.clone()),
                    Some(_) => return Ok(None),
                    None => break Exit::Var(cur),
                },
            }
        };
        // The declarations to internalize: what the exit reaches, closed under dependencies
        // (types included), which only point to earlier declarations.
        let mut needed = vec![false; spine.len()];
        {
            let mut mark = |f: &FVarId| {
                if let Some(&k) = index.get(&FKey(f.clone())) {
                    needed[k] = true;
                }
            };
            match &exit {
                Exit::Done(x) => mark(x),
                Exit::Call(k) => {
                    if let Spine::Let(d) = spine[*k] {
                        refs::let_value(d.value(), &mut mark);
                    }
                }
                Exit::Var(_) => {}
            }
        }
        for k in (0..spine.len()).rev() {
            if !needed[k] {
                continue;
            }
            let mut mark = |f: &FVarId| {
                if let Some(&j) = index.get(&FKey(f.clone())) {
                    needed[j] = true;
                }
            };
            match spine[k] {
                Spine::Let(d) => refs::let_decl(d, &mut mark),
                Spine::Fun(d) => refs::fun_decl(d, &mut mark),
            }
        }
        let mut skip = crate::compiler::lcnf::internalize::Skip::default();
        let mut out: Vec<CodeDecl> = Vec::new();
        for (k, d) in spine.iter().enumerate() {
            if needed[k] {
                i.take_skipped_counts(&mut skip);
                out.push(match d {
                    Spine::Let(d) => CodeDecl::r#let(i.internalize_let_decl(d)),
                    Spine::Fun(d) => CodeDecl::fun(i.internalize_fun_decl(d)?),
                });
            } else {
                match d {
                    Spine::Let(d) => i.skip_let_decl(d, &mut skip),
                    Spine::Fun(d) => i.skip_fun_decl(d, &mut skip),
                }
            }
        }
        i.take_skipped_counts(&mut skip);
        let exit = match exit {
            Exit::Done(x) => SpineExit::Done(match i.subst.find(&x).map(|a| a.view()) {
                Some(ArgView::Fvar { fvar_id }) => fvar_id.clone(),
                _ => x,
            }),
            Exit::Var(x) => SpineExit::Var(x),
            Exit::Call(k) => {
                let Spine::Let(d) = spine[k] else {
                    unreachable!("a call is a `let`")
                };
                let LetValueView::Const {
                    decl_name,
                    us,
                    args: cargs,
                } = d.value().view()
                else {
                    unreachable!("a call is a constant application")
                };
                SpineExit::Call((decl_name.clone(), us.clone(), i.internalize_args(cargs)))
            }
        };
        // `FunDeclInfoMap.update code (mustInline := true)`: the internalized declarations, then the
        // skipped ones' occurrences (counts commute; a skipped declaration's use of an internalized
        // local function comes after that function's `mustInline`, a no-op as in Lean).
        let mut chain = Code::unreach(crate::compiler::lcnf::types::erased_expr());
        for d in out.iter().rev() {
            chain = match d.view() {
                CodeDeclView::Let { decl } => Code::r#let(decl.clone(), chain),
                CodeDeclView::Fun { decl } => Code::fun(decl.clone(), chain),
                _ => unreachable!("a spine of `let`s and `fun`s"),
            };
        }
        self.update_fun_decl_info(m, &chain, true)?;
        for occ in skip.occs {
            match occ {
                crate::compiler::lcnf::internalize::Occ::Arg(t) => {
                    if let Some(fd) = find_fun_decl_follow(m, &t)? {
                        self.add_fun_ho_occ(fd.fvar_id());
                    }
                }
                crate::compiler::lcnf::internalize::Occ::App(head, ts) => {
                    let found = match head {
                        None => true,
                        Some(h) => match find_fun_decl_follow(m, &h)? {
                            Some(fd) => {
                                self.add_fun_occ(fd.fvar_id());
                                true
                            }
                            None => false,
                        },
                    };
                    if found {
                        for t in ts {
                            if let Some(fd) = find_fun_decl_follow(m, &t)? {
                                self.add_fun_ho_occ(fd.fvar_id());
                            }
                        }
                    }
                }
            }
        }
        decls.extend(out);
        *projs = ps;
        Ok(Some(exit))
    }

    // --- SimpValue.lean

    /// `simpValue?`: `simpProj? <|> simpAppApp? <|> simpCtorDiscr? <|> applyImplementedBy?`.
    fn simp_value(&mut self, m: &mut CompilerM<'_>, e: &LetValue) -> Res<Option<LetValue>> {
        // `simpProj?`.
        if let LetValueView::Proj {
            idx: i,
            r#struct: s,
            ..
        } = e.view()
            && let Some(CtorInfo::Ctor { val, args }) = self.find_ctor(m, s)?
        {
            let arg = args
                .iter()
                .nth(nat(val.num_params()) + nat(i))
                .cloned()
                .unwrap_or_else(Arg::erased);
            // `Arg.toLetValue`.
            return Ok(Some(match arg.view() {
                ArgView::Fvar { fvar_id } => LetValue::fvar(fvar_id.clone(), LArray::new()),
                _ => LetValue::erased(),
            }));
        }
        // `simpAppApp?`.
        if let LetValueView::Fvar { fvar_id: g, args } = e.view()
            && let Some(decl) = find_let_decl(m, g)?
        {
            match decl.value().view() {
                // With no arguments, `g` is an alias `elimVar?` removes.
                LetValueView::Fvar {
                    fvar_id: f,
                    args: args2,
                } if !args.is_empty() => {
                    let all: LArray<Arg> = args2.iter().chain(args.iter()).cloned().collect();
                    return Ok(Some(LetValue::fvar(f.clone(), all)));
                }
                LetValueView::Const {
                    decl_name,
                    us,
                    args: args2,
                } if !args.is_empty() => {
                    let all: LArray<Arg> = args2.iter().chain(args.iter()).cloned().collect();
                    return Ok(Some(LetValue::r#const(decl_name.clone(), us.clone(), all)));
                }
                LetValueView::Erased => return Ok(Some(LetValue::erased())),
                _ => {}
            }
        }
        // `simpCtorDiscr?`.
        if let LetValueView::Const { decl_name, .. } = e.view()
            && find_ctor_val(m, decl_name).is_some()
        {
            let ex = crate::compiler::lcnf::basic_ports::entries::let_value_to_expr(
                Purity::Pure,
                e.clone(),
            );
            if let Some(f) = self.simp_ctor_discr_core(m, &ex)? {
                return Ok(Some(LetValue::fvar(f, LArray::new())));
            }
        }
        // `applyImplementedBy?`.
        if self.config.implemented_by
            && let LetValueView::Const {
                decl_name,
                us,
                args,
            } = e.view()
            && let Some(new) =
                crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(
                    m.inner().env(),
                    decl_name.clone(),
                )
                .get()
        {
            return Ok(Some(LetValue::r#const(
                new.clone(),
                us.clone(),
                args.clone(),
            )));
        }
        Ok(None)
    }

    // --- DefaultAlt.lean

    /// `addDefaultAlt.hasNoUsedParams`.
    fn has_no_used_params(&self, alt: &Alt) -> bool {
        match alt.view() {
            AltView::Alt { params, .. } => params.iter().all(|p| !self.is_used(p.fvar_id())),
            _ => true,
        }
    }

    /// `addDefaultAlt`: the alternatives equivalent to a root one merged into a default.
    fn add_default_alt(&mut self, m: &mut CompilerM<'_>, alts: LArray<Alt>) -> Res<LArray<Alt>> {
        slean_version::if_lt_4_36! {
            if alts.len() <= 1
                || alts
                    .iter()
                    .any(|a| matches!(a.view(), AltView::Default { .. }))
            {
                return Ok(alts);
            }
            let alts_vec: Vec<Alt> = alts.iter().cloned().collect();
            let mut max_idx = 0usize;
            let mut max_occs = 0usize;
            for i in 0..alts_vec.len() {
                let mut n = 1usize;
                for j in (i + 1)..alts_vec.len() {
                    if crate::compiler::lcnf::alpha_eqv::code_alpha_eqv(
                        alt_code(&alts_vec[j]),
                        alt_code(&alts_vec[i]),
                    ) {
                        n += 1;
                    }
                }
                if i == 0 || n > max_occs {
                    max_idx = i;
                    max_occs = n;
                }
            }
            if max_occs == 1 {
                return Ok(alts);
            }
            self.mark_simplified();
            let max_code = alt_code(&alts_vec[max_idx]).clone();
            let mut alts_new = Vec::new();
            let mut first = true;
            for alt in &alts_vec {
                if crate::compiler::lcnf::alpha_eqv::code_alpha_eqv(alt_code(alt), &max_code) {
                    compiler_m::erase_params(m, Purity::Pure, &alt_params(alt))?;
                    if !first {
                        compiler_m::erase_code(m, Purity::Pure, alt_code(alt))?;
                    }
                    first = false;
                } else {
                    alts_new.push(alt.clone());
                }
            }
            alts_new.push(Alt::default(max_code));
            return Ok(LArray::from_vec(alts_new));
        }
        if alts.len() <= 1 {
            return Ok(alts);
        }
        // `chooseRootIdx`.
        let default_idx = alts
            .iter()
            .position(|a| matches!(a.view(), AltView::Default { .. }));
        let unused_idx = match default_idx {
            Some(_) => None,
            None => alts.iter().position(|a| self.has_no_used_params(a)),
        };
        let Some(root_idx) = default_idx.or(unused_idx) else {
            return Ok(alts);
        };
        let root = alts.iter().nth(root_idx).expect("in range").clone();
        let mut different = Vec::new();
        let mut eqv = Vec::new();
        for (idx, alt) in alts.iter().enumerate() {
            if idx == root_idx {
                continue;
            }
            if self.has_no_used_params(alt)
                && crate::compiler::lcnf::alpha_eqv::code_alpha_eqv(alt_code(alt), alt_code(&root))
            {
                eqv.push(alt.clone());
            } else {
                different.push(alt.clone());
            }
        }
        if eqv.is_empty() {
            return Ok(alts);
        }
        self.mark_simplified();
        compiler_m::erase_params(m, Purity::Pure, &alt_params(&root))?;
        for alt in &eqv {
            compiler_m::erase_params(m, Purity::Pure, &alt_params(alt))?;
            compiler_m::erase_code(m, Purity::Pure, alt_code(alt))?;
        }
        different.push(Alt::default(alt_code(&root).clone()));
        Ok(LArray::from_vec(different))
    }

    // --- Main.lean

    /// `specializePartialApp`: a local function for a partial application.
    pub(super) fn specialize_partial_app(
        &mut self,
        m: &mut CompilerM<'_>,
        info: &InlineCandidateInfo,
    ) -> Res<FunDecl> {
        let mut subst: HashMap<FVarId, Arg> = HashMapExt::empty();
        for (param, arg) in info.params.iter().zip(info.args.iter()) {
            subst = subst.insert(param.fvar_id().clone(), arg.clone());
        }
        let mut params_new = Vec::new();
        for param in info.params.iter().skip(info.args.len()) {
            let ty = norm_expr_imp(&subst, param.r#type(), true);
            let p = compiler_m::mk_aux_param(m, Purity::Pure, ty, false)?;
            subst = subst.insert(param.fvar_id().clone(), Arg::fvar(p.fvar_id().clone()));
            params_new.push(p);
        }
        let code = crate::compiler::lcnf::internalize::code_internalize(
            m,
            Purity::Pure,
            info.value.clone(),
            lean_obj::Value::into_obj(subst),
            false,
        )?;
        self.update_fun_decl_info(m, &code, false)?;
        infer_type::mk_aux_fun_decl(m, LArray::from_vec(params_new), code, fun_prefix())
    }

    /// `inlineJp?`.
    pub(super) fn inline_jp(
        &mut self,
        m: &mut CompilerM<'_>,
        f: &FVarId,
        args: &LArray<Arg>,
    ) -> Res<Option<Code>> {
        let Some(decl) = find_fun_decl(m, f)? else {
            return Ok(None);
        };
        if !self.should_inline_local(m, &decl) {
            return Ok(None);
        }
        self.mark_simplified();
        let args: Vec<Arg> = args.iter().cloned().collect();
        Ok(Some(self.beta_reduce(
            m,
            decl.params(),
            decl.value(),
            &args,
            false,
        )?))
    }

    /// `etaPolyApp?`: eta-expands a partial application of a function taking local instances.
    pub(super) fn eta_poly_app(
        &mut self,
        m: &mut CompilerM<'_>,
        let_decl: &LetDecl,
    ) -> Res<Option<FunDecl>> {
        if !self.config.eta_poly {
            return Ok(None);
        }
        let LetValueView::Const {
            decl_name,
            us,
            args,
        } = let_decl.value().view()
        else {
            return Ok(None);
        };
        let env = m.inner().env();
        let Some(info) = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let info_type = crate::data::vocab::declaration::ci_type(&info);
        if !crate::compiler::lcnf::basic_ports::entries::has_local_inst(m.inner_mut(), info_type)? {
            return Ok(None);
        }
        if crate::env::reducibility_attrs::is_instance_reducible_core(env, decl_name.clone()) {
            return Ok(None);
        }
        let Some(sig) = crate::compiler::lcnf::phase_ext::get_decl_q(m, decl_name.clone())?
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        if sig.fst().get() as u8 != Purity::Pure as u8 {
            return Ok(None);
        }
        let decl = <Decl as lean_obj::Value>::cast_ref(sig.snd()).clone();
        if decl.to_signature().params().len() <= args.len() {
            return Ok(None);
        }
        let params = mk_new_params(m, Purity::Pure, let_decl.r#type())?;
        let all: LArray<Arg> = args
            .iter()
            .cloned()
            .chain(params.iter().map(|p| Arg::fvar(p.fvar_id().clone())))
            .collect();
        let value = LetValue::r#const(decl_name.clone(), us.clone(), all);
        let aux = infer_type::mk_aux_let_decl(m, Purity::Pure, value, x_prefix())?;
        let body = Code::r#let(aux.clone(), Code::r#return(aux.fvar_id().clone()));
        let fun_decl =
            infer_type::mk_aux_fun_decl(m, LArray::from_vec(params), body, fun_prefix())?;
        self.add_fvar_subst(m, let_decl.fvar_id(), fun_decl.fvar_id())?;
        self.erase_let_decl(m, let_decl)?;
        Ok(Some(fun_decl))
    }

    /// `inlineApp?`: inlines `letDecl`'s application if it is a candidate, and simplifies the
    /// result with the continuation `k` (simplifying the inlined code first: fewer exit points).
    pub(super) fn inline_app(
        &mut self,
        m: &mut CompilerM<'_>,
        let_decl: &LetDecl,
        k: &Code,
    ) -> Res<Option<Code>> {
        let Some(info) = self.inline_candidate(m, let_decl.value())? else {
            return Ok(None);
        };
        let value = let_decl.value().clone();
        let recursive = info.recursive;
        self.with_inlining(m, &value, recursive, |this, m| {
            let num_args = info.args.len();
            let arity = info.params.len();
            let fvar_id = let_decl.fvar_id().clone();
            if num_args < arity {
                let fun_decl = this.specialize_partial_app(m, &info)?;
                this.add_fvar_subst(m, &fvar_id, fun_decl.fvar_id())?;
                this.mark_simplified();
                return Ok(Some(this.simp(m, &Code::fun(fun_decl, k.clone()))?));
            }
            let args: Vec<Arg> = info.args.iter().take(arity).cloned().collect();
            let code = this.beta_reduce(m, &info.params, &info.value, &args, false)?;
            if code_is_return_of(k, &fvar_id) && num_args == arity {
                // The continuation just returns the application's result.
                this.mark_simplified();
                return Ok(Some(this.simp(m, &code)?));
            }
            let code = this.simp(m, &code)?;
            this.mark_simplified();
            let rest: LArray<Arg> = info.args.iter().skip(arity).cloned().collect();
            // `simpK`: `result` holds the inlined code's result.
            let simp_k = |this: &mut Simp, m: &mut CompilerM<'_>, result: FVarId| -> Res<Code> {
                if num_args > arity {
                    let decl = infer_type::mk_aux_let_decl(
                        m,
                        Purity::Pure,
                        LetValue::fvar(result, rest.clone()),
                        x_prefix(),
                    )?;
                    this.add_fvar_subst(m, &fvar_id, decl.fvar_id())?;
                    this.simp(m, &Code::r#let(decl, k.clone()))
                } else {
                    this.add_fvar_subst(m, &fvar_id, &result)?;
                    this.simp(m, k)
                }
            };
            if one_exit_point_quick(&code) {
                return Ok(Some(code_bind(m, Purity::Pure, &code, &mut |m, f| {
                    this.mark_used_fvar(&f);
                    simp_k(this, m, f)
                })?));
            }
            let expected = infer_type::infer_app_type(
                m,
                Purity::Pure,
                info.f_type.clone(),
                LArray::from_vec(args),
            )?;
            if matches!(
                crate::data::vocab::expr2::head_beta(expected.clone()).view(),
                ExprView::ForallE { .. }
            ) {
                // A function result: a local function (eta-expanded) instead of a join point
                // taking a closure.
                let aux = infer_type::mk_aux_fun_decl(m, empty_params(), code, fun_prefix())?;
                let aux = fun_decl_eta_expand(m, aux)?;
                let k2 = simp_k(this, m, aux.fvar_id().clone())?;
                return Ok(Some(this.attach_code_decls(
                    m,
                    &[CodeDecl::fun(aux)],
                    k2,
                )?));
            }
            let jp_param = compiler_m::mk_aux_param(m, Purity::Pure, expected, false)?;
            let jp_value = simp_k(this, m, jp_param.fvar_id().clone())?;
            let jp_decl = infer_type::mk_aux_jp_decl(
                m,
                Purity::Pure,
                LArray::from_vec(vec![jp_param]),
                jp_value,
                jp_prefix(),
            )?;
            let jp = jp_decl.fvar_id().clone();
            let code = code_bind(m, Purity::Pure, &code, &mut |_, f| {
                Ok(Code::jmp(jp.clone(), LArray::from_vec(vec![Arg::fvar(f)])))
            })?;
            Ok(Some(Code::jp(jp_decl, code)))
        })
    }

    /// `simpFunDecl`.
    pub(super) fn simp_fun_decl(&mut self, m: &mut CompilerM<'_>, decl: &FunDecl) -> Res<FunDecl> {
        let ty = self.norm_expr(decl.r#type());
        let params = norm_params(m, &self.subst, decl.params(), false)?;
        let value = self.simp(m, decl.value())?;
        compiler_m::update_fun_decl_imp(m, Purity::Pure, decl.clone(), ty, params, value)
    }

    /// `simpCasesOnCtor?`: a `cases` on a known constructor.
    pub(super) fn simp_cases_on_ctor(
        &mut self,
        m: &mut CompilerM<'_>,
        cases: &Cases,
    ) -> Res<Option<Code>> {
        let discr = match self.norm_fvar(cases.discr()) {
            NormFVarResult::Erased => {
                return Ok(Some(crate::compiler::lcnf::compiler_m::mk_return_erased(
                    m,
                    Purity::Pure,
                )?));
            }
            NormFVarResult::Fvar(d) => d,
        };
        let Some(ctor_info) = self.find_ctor(m, &discr)? else {
            return Ok(None);
        };
        let Some(ctor_val) = find_ctor_val(m, &ctor_info.name()) else {
            return Ok(None);
        };
        if !cases.type_name().key_eq(ctor_val.induct()) {
            return Ok(None);
        }
        let (alt, rest) = cases_extract_alt(cases, &ctor_info.name());
        compiler_m::erase_code(m, Purity::Pure, &Code::cases(rest))?;
        self.mark_simplified();
        match alt.view() {
            AltView::Default { code: k } => Ok(Some(self.simp(m, k)?)),
            AltView::Alt {
                params, code: k, ..
            } => match &ctor_info {
                CtorInfo::Ctor { val, args } => {
                    for (param, field) in params.iter().zip(args.iter().skip(nat(val.num_params())))
                    {
                        self.add_subst(param.fvar_id(), field.clone());
                    }
                    let k = self.simp(m, k)?;
                    compiler_m::erase_params(m, Purity::Pure, params)?;
                    Ok(Some(k))
                }
                CtorInfo::NatVal(n) if n.to_u64() == Some(0) => Ok(Some(self.simp(m, k)?)),
                CtorInfo::NatVal(n) => {
                    // `n - 1`, as a Nat: the literal can exceed any fixed width (a curve order).
                    let pred = n.sub(&Nat::small(1));
                    let aux = infer_type::mk_aux_let_decl(
                        m,
                        Purity::Pure,
                        LetValue::lit(LitValue::nat(pred)),
                        x_prefix(),
                    )?;
                    let p0 = params.iter().next().expect("Nat.succ's field");
                    self.add_fvar_subst(m, p0.fvar_id(), aux.fvar_id())?;
                    let k = self.simp(m, k)?;
                    compiler_m::erase_params(m, Purity::Pure, params)?;
                    Ok(Some(Code::r#let(aux, k)))
                }
            },
            _ => unreachable!("simpCasesOnCtor?: an impure alternative"),
        }
    }

    /// `simp`, under `withIncRecDepth`: Lean code called meanwhile sees the new depth.
    pub(super) fn simp(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        let (curr, max) = rec_depth(m);
        if max != 0 && curr == max {
            return self.throw_max_rec_depth(m);
        }
        with_rec_depth(m, curr + 1, |m| self.simp_body(m, code))
    }

    fn simp_body(&mut self, m: &mut CompilerM<'_>, code: &Code) -> Res<Code> {
        self.visited += 1;
        if self.visited % 128 == 0 {
            m.inner_mut().check_system("LCNF simp")?;
        }
        match code.view() {
            CodeView::Let { decl: base, k } => {
                let mut decl = norm_let_decl(m, &self.subst, base, false)?;
                if !let_decl_beq(base, &decl) {
                    self.mark_simplified();
                }
                if let Some(value) = self.simp_value(m, decl.value())? {
                    self.mark_simplified();
                    decl = compiler_m::let_decl_update_value(m, Purity::Pure, decl, value)?;
                }
                // `.return` takes an `FVarId`: an erased value stays a declaration.
                if types::is_erased(decl.r#type())
                    && !matches!(decl.value().view(), LetValueView::Erased)
                {
                    self.add_subst(decl.fvar_id(), Arg::erased());
                    self.erase_let_decl(m, &decl)?;
                    return self.simp(m, k);
                }
                if let Some(decls) =
                    crate::compiler::lcnf::constant_fold::entries::fold_constants(m, decl.clone())?
                        .get()
                        .cloned()
                {
                    self.mark_simplified();
                    let k = self.simp(m, k)?;
                    let decls: Vec<CodeDecl> = decls.iter().cloned().collect();
                    return self.attach_code_decls(m, &decls, k);
                }
                if let Some(fun_decl) = self.eta_poly_app(m, &decl)? {
                    return self.simp(m, &Code::fun(fun_decl, k.clone()));
                }
                // `elimVar?`: `let _x.i := _x.j`.
                if let LetValueView::Fvar { fvar_id, args } = decl.value().view()
                    && args.is_empty()
                {
                    let f = fvar_id.clone();
                    self.add_fvar_subst(m, decl.fvar_id(), &f)?;
                    self.erase_let_decl(m, &decl)?;
                    return self.simp(m, k);
                }
                if let Some(code) = self.inline_app(m, &decl, k)? {
                    self.erase_let_decl(m, &decl)?;
                    return Ok(code);
                }
                if let Some((decls, f)) = self.inline_proj_inst(m, decl.value())? {
                    self.add_fvar_subst(m, decl.fvar_id(), &f)?;
                    self.erase_let_decl(m, &decl)?;
                    let k = self.simp(m, k)?;
                    return self.attach_code_decls(m, &decls, k);
                }
                let k = self.simp(m, k)?;
                if self.is_used(decl.fvar_id()) {
                    self.mark_used_let_decl(&decl);
                    Ok(code_update_let(code, decl, k))
                } else {
                    // Dead variable.
                    self.erase_let_decl(m, &decl)?;
                    Ok(k)
                }
            }
            CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                let mut decl = decl.clone();
                let to_be_inlined = self.is_once_or_must_inline(decl.fvar_id());
                if to_be_inlined {
                    // It will be inlined: only normalized here.
                    decl = norm_fun_decl(m, &self.subst, &decl, false)?;
                } else {
                    if matches!(code.view(), CodeView::Fun { .. })
                        && is_eta_expand_candidate(decl.r#type(), decl.params())
                    {
                        // Normalized first (`inferType` needs it), eta-expanded before it is
                        // simplified.
                        decl = norm_fun_decl(m, &self.subst, &decl, false)?;
                        decl = fun_decl_eta_expand(m, decl)?;
                        self.mark_simplified();
                    }
                    decl = self.simp_fun_decl(m, &decl)?;
                }
                let k = self.simp(m, k)?;
                if self.is_used(decl.fvar_id()) {
                    if to_be_inlined {
                        // Still referenced: its variables are used.
                        self.mark_used_fun_decl(&decl);
                    }
                    Ok(code_update_fun(code, decl, k))
                } else {
                    // Dead function.
                    self.erase_fun_decl(m, &decl)?;
                    Ok(k)
                }
            }
            CodeView::Return { fvar_id } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => {
                    self.mark_used_fvar(&f);
                    Ok(code_update_return(code, f))
                }
                NormFVarResult::Erased => {
                    crate::compiler::lcnf::compiler_m::mk_return_erased(m, Purity::Pure)
                }
            },
            CodeView::Unreach { r#type } => Ok(code_update_unreach(code, self.norm_expr(r#type))),
            CodeView::Jmp { fvar_id, args } => match self.norm_fvar(fvar_id) {
                NormFVarResult::Fvar(f) => {
                    let args = self.norm_args(args);
                    if let Some(c) = self.inline_jp(m, &f, &args)? {
                        return self.simp(m, &c);
                    }
                    self.mark_used_fvar(&f);
                    for a in args.iter() {
                        self.mark_used_arg(a);
                    }
                    Ok(code_update_jmp(code, f, args))
                }
                NormFVarResult::Erased => {
                    crate::compiler::lcnf::compiler_m::mk_return_erased(m, Purity::Pure)
                }
            },
            CodeView::Cases { cases } => {
                if let Some(k) = self.simp_cases_on_ctor(m, cases)? {
                    return Ok(k);
                }
                let discr = match self.norm_fvar(cases.discr()) {
                    NormFVarResult::Fvar(d) => d,
                    NormFVarResult::Erased => {
                        return crate::compiler::lcnf::compiler_m::mk_return_erased(
                            m,
                            Purity::Pure,
                        );
                    }
                };
                let result_type = self.norm_expr(cases.result_type());
                let alts = map_mono_m(cases.alts(), |alt| match alt.view() {
                    AltView::Alt {
                        ctor_name,
                        params,
                        code: k,
                    } => {
                        let unreach = matches!(k.view(), CodeView::Unreach { .. });
                        let mut no_ctors = false;
                        if !unreach {
                            for p in params.iter() {
                                if types::is_inductive_with_no_ctors(m.inner_mut(), p.r#type())? {
                                    no_ctors = true;
                                    break;
                                }
                            }
                        }
                        if !unreach && no_ctors {
                            let ty = infer_type::code_infer_type(m, Purity::Pure, k.clone())?;
                            compiler_m::erase_code(m, Purity::Pure, k)?;
                            self.mark_simplified();
                            Ok(alt_update_code(alt, Code::unreach(ty)))
                        } else {
                            self.with_discr_ctor(m, &discr, ctor_name, params, |this, m| {
                                Ok(alt_update_code(alt, this.simp(m, k)?))
                            })
                        }
                    }
                    AltView::Default { code: k } => Ok(alt_update_code(alt, self.simp(m, k)?)),
                    _ => unreachable!("simp: an impure alternative"),
                })?;
                let alts = self.add_default_alt(m, alts)?;
                if alts.len() == 1 {
                    let alt = alts.iter().next().expect("one alternative").clone();
                    match alt.view() {
                        AltView::Default { code: k } => return Ok(k.clone()),
                        AltView::Alt {
                            params, code: k, ..
                        } => {
                            if !params.iter().any(|p| self.is_used(p.fvar_id())) {
                                for p in params.iter() {
                                    compiler_m::erase_param(m, Purity::Pure, p)?;
                                }
                                self.mark_simplified();
                                return Ok(k.clone());
                            }
                        }
                        _ => {}
                    }
                }
                if alts
                    .iter()
                    .all(|a| matches!(alt_code(a).view(), CodeView::Unreach { .. }))
                {
                    for a in alts.iter() {
                        for p in alt_params(a).iter() {
                            compiler_m::erase_param(m, Purity::Pure, p)?;
                        }
                    }
                    self.mark_simplified();
                    return Ok(Code::unreach(result_type));
                }
                self.mark_used_fvar(&discr);
                Ok(code_update_cases(code, result_type, discr, alts))
            }
            _ => unreachable!("simp: impure code"),
        }
    }
}

/// `Alt.getParams`.
fn alt_params(alt: &Alt) -> LArray<Param> {
    match alt.view() {
        AltView::Alt { params, .. } => params.clone(),
        _ => LArray::new(),
    }
}

/// `Cases.extractAlt!`: the alternative for `ctor_name` (else the default), and `cases`
/// without it.
fn cases_extract_alt(cases: &Cases, ctor_name: &Name) -> (Alt, Cases) {
    let alts: Vec<Alt> = cases.alts().iter().cloned().collect();
    let i = alts
        .iter()
        .position(|a| matches!(a.view(), AltView::Alt { ctor_name: c, .. } if ctor_name.key_eq(c)))
        .or_else(|| {
            alts.iter()
                .position(|a| matches!(a.view(), AltView::Default { .. }))
        })
        .expect("Cases.extractAlt!: no alternative");
    let alt = alts[i].clone();
    let rest: LArray<Alt> = alts
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != i)
        .map(|(_, a)| a.clone())
        .collect();
    let cases2 = cases.clone().with_alts(rest);
    (alt, cases2)
}

/// `oneExitPointQuick`.
pub(super) fn one_exit_point_quick(mut c: &Code) -> bool {
    loop {
        match c.view() {
            CodeView::Let { k, .. } | CodeView::Fun { k, .. } => c = k,
            CodeView::Cases { cases } => {
                if cases.alts().len() != 1 {
                    return false;
                }
                c = alt_code(cases.alts().iter().next().expect("one alternative"));
            }
            CodeView::Return { .. } => return true,
            _ => return false,
        }
    }
}

/// Main's `_x` closed term: one object for the module's `mkAuxLetDecl` calls (the compiled
/// module shares equal closed terms).
fn x_prefix() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_x")))
}

/// `mkAuxFunDecl`'s default `_f` prefix: Main's one closed term for it.
fn fun_prefix() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_f")))
}

/// `mkAuxJpDecl`'s default `_jp` prefix: Main's one closed term for it.
fn jp_prefix() -> Name {
    crate::compiler::closed!(Name, Name::str(Name::anonymous(), LString::new("_jp")))
}

/// Main's `#[]` closed term: the one empty array object of the module (`mkAuxFunDecl #[] code`
/// keeps it as the parameters when eta-expansion does not apply).
fn empty_params() -> LArray<Param> {
    crate::compiler::closed!(LArray<Param>, LArray::new())
}

/// `Decl.simp?`: one simplification step; `none` when nothing changed.
fn decl_simp_step(m: &mut CompilerM<'_>, decl: &Decl, config: Config) -> Res<Option<Decl>> {
    let DeclValueView::Code { code } = decl.value().view() else {
        return Ok(None);
    };
    let mut s = Simp::new(config);
    s.update_fun_decl_info(m, code, false)?;
    let name = decl.to_signature().name().clone();
    let c_info = cls(&["Compiler", "simp", "inline", "info"]);
    if tracing(m, &c_info) {
        let map = FunDeclInfoMap::mk(s.fun_decl_info.to_lean());
        let fmt = crate::compiler::lcnf::simp::fun_decl_info::entries::format(m, &map)?;
        let nested =
            lean_types::init::data::format::basic::Format::nest(lean_obj::Int::from_i64(2), fmt);
        let msg = crate::m!(
            name.clone(),
            ":",
            crate::core::rt::message::of_format(nested)
        );
        add_trace(m, &c_info, msg)?;
    }
    let c_step = cls(&["Compiler", "simp", "step"]);
    if tracing(m, &c_step) {
        let fmt = crate::compiler::lcnf::pretty_printer::entries::pp_decl(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            decl.clone(),
        )?;
        add_trace(m, &c_step, crate::core::rt::message::of_format(fmt))?;
    }
    let code = s.simp(m, code)?;
    let code =
        crate::compiler::lcnf::renaming::code_apply(m, Purity::Pure, &code, &s.binder_renaming)?;
    let c_new = cls(&["Compiler", "simp", "step", "new"]);
    if tracing(m, &c_new) {
        let fmt = crate::compiler::lcnf::pretty_printer::entries::pp_code(
            m,
            lean_types::lean::compiler::lcnf::basic::Purity::Pure,
            code.clone(),
        )?;
        let msg = crate::m!(
            name.clone(),
            " :=\n",
            crate::core::rt::message::of_format(fmt)
        );
        add_trace(m, &c_new, msg)?;
    }
    let c_stat = cls(&["Compiler", "simp", "stat"]);
    if tracing(m, &c_stat) {
        let size = nat(&crate::compiler::lcnf::basic::code_size(
            Purity::Pure,
            &code,
        ));
        let msg = crate::m!(
            name.clone(),
            ", size: ",
            size,
            ", # visited: ",
            s.visited,
            ", # inline: ",
            s.inline,
            ", # inline local: ",
            s.inline_local
        );
        add_trace(m, &c_stat, msg)?;
    }
    // `simpJpCases?`, traces included.
    let jp_cases = super::jp_cases::simp_jp_cases(m, &code)?;
    if let Some(code) = jp_cases {
        let decl = decl.clone().with_value(DeclValue::code(code));
        return Ok(Some(
            crate::compiler::lcnf::reduce_jp_arity::decl_reduce_jp_arity(m, decl)?,
        ));
    }
    if s.simplified {
        return Ok(Some(decl.clone().with_value(DeclValue::code(code))));
    }
    Ok(None)
}

/// `Lean.Compiler.LCNF.Decl.simp`: simplification steps until one changes nothing.
pub fn decl_simp(
    m: &mut CompilerM<'_>,
    decl: Decl,
    config: lean_types::lean::compiler::lcnf::simp::config::Config,
) -> Res<Decl> {
    let mut config = config_of(&config);
    // No eta-expansion or partial inlining in template-like code, which gets no code.
    if crate::compiler::lcnf::basic_ports::entries::decl_is_template_like(
        m.inner_mut(),
        Purity::Pure,
        decl.clone(),
    )? {
        config.eta_poly = false;
        config.inline_partial = false;
    }
    simp_loop(m, decl, config)
}

/// The simplifier's flags of Lean's `Simp.Config`.
fn config_of(config: &lean_types::lean::compiler::lcnf::simp::config::Config) -> Config {
    use lean_types::lean::compiler::lcnf::simp::config::ConfigApi as _;
    Config {
        eta_poly: config.eta_poly(),
        inline_partial: config.inline_partial(),
        implemented_by: config.implemented_by(),
        inline_defs: config.inline_defs(),
    }
}

/// `Decl.simp.go`'s loop: `Decl.simp?` steps from a fresh state until one changes nothing.
fn simp_loop(m: &mut CompilerM<'_>, decl: Decl, config: Config) -> Res<Decl> {
    let mut decl = decl;
    while let Some(d) = decl_simp_step(m, &decl, config)? {
        decl = d;
    }
    Ok(decl)
}

/// `Decl.simp.go decl config` (Simp.lean; the config already adjusted for template-like code),
/// exported.
pub fn decl_simp_go(
    m: &mut CompilerM<'_>,
    decl: Decl,
    config: lean_types::lean::compiler::lcnf::simp::config::Config,
) -> Res<Decl> {
    simp_loop(m, decl, config_of(&config))
}

/// Where a call of an instance leaves `inlineProjInst?.visit` ([`Simp::proj_spine`]).
enum SpineExit {
    /// The projections end at this variable.
    Done(FVarId),
    /// The projections continue at this variable.
    Var(FVarId),
    /// The projections reach a call of another instance (internalized).
    Call((Name, List<Level>, LArray<Arg>)),
}

/// The variables a declaration refers to (in its types too), for the declarations
/// [`Simp::proj_spine`] must internalize.
mod refs {
    use super::*;

    pub(super) fn expr(e: &Expr, f: &mut impl FnMut(&FVarId)) {
        if !e.has_fvar() {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => f(fvar_id),
            ExprView::App { r#fn, arg } => {
                expr(r#fn, f);
                expr(arg, f);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                expr(binder_type, f);
                expr(body, f);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                expr(r#type, f);
                expr(value, f);
                expr(body, f);
            }
            ExprView::Mdata { expr: e, .. } | ExprView::Proj { r#struct: e, .. } => expr(e, f),
            _ => {}
        }
    }

    fn arg(a: &Arg, f: &mut impl FnMut(&FVarId)) {
        match a.view() {
            ArgView::Fvar { fvar_id } => f(fvar_id),
            ArgView::Type { expr: e } => expr(e, f),
            ArgView::Erased => {}
        }
    }

    pub(super) fn let_value(v: &LetValue, f: &mut impl FnMut(&FVarId)) {
        match v.view() {
            LetValueView::Erased | LetValueView::Lit { .. } => {}
            LetValueView::Proj { r#struct, .. } => f(r#struct),
            LetValueView::Const { args, .. } => args.iter().for_each(|a| arg(a, f)),
            LetValueView::Fvar { fvar_id, args } => {
                f(fvar_id);
                args.iter().for_each(|a| arg(a, f));
            }
            _ => unreachable!("an impure value in the base phase"),
        }
    }

    pub(super) fn let_decl(d: &LetDecl, f: &mut impl FnMut(&FVarId)) {
        expr(d.r#type(), f);
        let_value(d.value(), f);
    }

    fn params(ps: &LArray<Param>, f: &mut impl FnMut(&FVarId)) {
        ps.iter().for_each(|p| expr(p.r#type(), f));
    }

    pub(super) fn fun_decl(d: &FunDecl, f: &mut impl FnMut(&FVarId)) {
        expr(d.r#type(), f);
        params(d.params(), f);
        code(d.value(), f);
    }

    fn code(c: &Code, f: &mut impl FnMut(&FVarId)) {
        let mut c = c;
        loop {
            match c.view() {
                CodeView::Let { decl, k } => {
                    let_decl(decl, f);
                    c = k;
                }
                CodeView::Fun { decl, k } | CodeView::Jp { decl, k } => {
                    fun_decl(decl, f);
                    c = k;
                }
                CodeView::Return { fvar_id } => return f(fvar_id),
                CodeView::Jmp { fvar_id, args } => {
                    f(fvar_id);
                    return args.iter().for_each(|a| arg(a, f));
                }
                CodeView::Unreach { r#type } => return expr(r#type, f),
                CodeView::Cases { cases } => {
                    f(cases.discr());
                    expr(cases.result_type(), f);
                    for alt in cases.alts().iter() {
                        if let AltView::Alt { params: ps, .. } = alt.view() {
                            params(ps, f);
                        }
                        code(alt_code(alt), f);
                    }
                    return;
                }
                _ => unreachable!("impure code in the base phase"),
            }
        }
    }
}
