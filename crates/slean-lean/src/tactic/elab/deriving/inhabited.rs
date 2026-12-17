//! Port of Lean v4.36.0's `Lean.Elab.Deriving.Inhabited` (Lean/Elab/Deriving/Inhabited.lean): the
//! `Inhabited` deriving handler. A constructor (or, for structures, the structure instance
//! elaborator's defaults) gives the default value, with local `Inhabited` instances for the
//! parameters when needed; the value becomes an auxiliary definition and the instance a command.

use super::util::{K_APP, K_EXPLICIT, K_TYPE_SPEC};
use super::util::{
    K_DECL_ID, K_DECL_MODIFIERS, K_DECL_VAL_SIMPLE, K_DECLARATION, K_TERMINATION_SUFFIX,
};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::quote::{Q, decl, mk_c_ident, mk_ident};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
use lean_types::lean::declaration::{ConstantValApi, InductiveVal, InductiveValApi};
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId, MVarId};
use lean_types::monad::{CommandM, MetaM, TermFamily, TermM};
use lean_types::prelude::*;
use std::collections::BTreeSet;

macro_rules! names {
    ($($s:ident = [$($p:literal),*];)*) => {
        $(static $s: LeanStatic<Name> = LeanStatic::new();)*
        /// The module's closed terms, built once at initialization.
        pub fn init() {
            $($s.set(crate::tactic::elab::deriving::dotted(&[$($p),*]));)*
        }
    };
}

names! {
    N_INHABITED = ["Inhabited"];
    N_INST = ["inst"];
    N_A = ["a"];
    N_DEFAULT = ["default"];
    N_TRACE = ["Elab", "Deriving", "inhabited"];
    K_STRUCT_INST_DEFAULT = ["Lean", "Parser", "Term", "structInstDefault"];
    K_IMPLICIT_BINDER = ["Lean", "Parser", "Term", "implicitBinder"];
    K_INST_BINDER = ["Lean", "Parser", "Term", "instBinder"];
    K_INSTANCE = ["Lean", "Parser", "Command", "instance"];
    K_ATTR_KIND = ["Lean", "Parser", "Term", "attrKind"];
    K_DECL_SIG = ["Lean", "Parser", "Command", "declSig"];
    K_ANONYMOUS_CTOR = ["Lean", "Parser", "Term", "anonymousCtor"];
}

lean_obj::import! {
    // `Lean.addDecl decl forceExpose`.
    #[slot]
    fn add_decl(m: &mut lean_types::monad::CoreM<'_>, d: lean_types::lean::declaration::Declaration, force_expose: bool) -> core::result::Result<Obj, lean_types::lean::exception::Exception> = "l_Lean_addDecl"(d, force_expose, m..2);
    // `Lean.compileDecls decls logErrors`.
    #[slot]
    fn compile_decls(m: &mut lean_types::monad::CoreM<'_>, decls: LArray<Name>, log_errors: bool) -> core::result::Result<Obj, lean_types::lean::exception::Exception> = "l_Lean_compileDecls"(decls, log_errors, m..2);
    // `Lean.enableRealizationsForConst n`.
    #[slot]
    fn enable_realizations_for_const(m: &mut lean_types::monad::CoreM<'_>, n: Name) -> core::result::Result<Obj, lean_types::lean::exception::Exception> = "l_Lean_enableRealizationsForConst"(n, m..2);
    // `Term.withDeclName name x`.
    #[slot]
    fn with_decl_name(m: &mut TermM<'_>, name: Name, x: Obj) -> core::result::Result<Obj, lean_types::lean::exception::Exception> = "l_Lean_Elab_Term_withDeclName___redArg"(name, x, m..6);
}

type IndexSet = BTreeSet<usize>;
type LocalInst2Index = Vec<(FVarId, usize)>;

fn fvar_eq(a: &FVarId, b: &FVarId) -> bool {
    use lean_types::lean::expr::FVarIdApi;
    calls::name_beq(a.name(), b.name())
}

fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
    t.inner_mut()
}

fn mkq(t: &TermM<'_>) -> Q {
    Q::new(t.inner().inner().ctx())
}

fn fvar_id(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a local declaration's free variable"),
    }
}

/// The `Meta.Context` of a handle, to run a `TermElabM` continuation in the context a `MetaM`
/// scope opened.
fn meta_ctx(m: &MetaM<'_>) -> lean_types::lean::meta::basic::Context {
    m.ctx().clone()
}

fn with_meta_ctx<R>(
    t: &mut TermM<'_>,
    ctx: &lean_types::lean::meta::basic::Context,
    k: impl FnOnce(&mut TermM<'_>) -> R,
) -> R {
    t.with_inner(|m| m.rebind(ctx), k)
}

fn trace_on(t: &mut TermM<'_>) -> bool {
    crate::core::rt::trace::is_tracing_enabled_for(meta(t).inner(), N_TRACE.get())
}

fn trace(
    t: &mut TermM<'_>,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> MetaResult<()> {
    crate::core::rt::trace::trace(meta(t), N_TRACE.get(), msg)
}

/// The parameters of the `where` block of `mkInhabitedInstanceUsing`.
#[derive(Clone)]
struct Using {
    inductive_type_name: Name,
    ctor_name: Name,
    add_hypotheses: bool,
}

impl Using {
    /// The Lean values of `self` as a closure's captures, and back (`add_hypotheses` travels
    /// as a plain `bool`).
    fn caps(&self) -> Vec<Obj> {
        vec![
            self.inductive_type_name.clone().into_obj(),
            self.ctor_name.clone().into_obj(),
        ]
    }

    fn of_caps(c: &[Obj], add_hypotheses: bool) -> Using {
        Using {
            inductive_type_name: Name::cast_ref(&c[0]).clone(),
            ctor_name: Name::cast_ref(&c[1]).clone(),
            add_hypotheses,
        }
    }

    /// `addLocalInstancesForParamsAux k xs i insts map`: a local `Inhabited x` instance for each
    /// parameter that has one (a parameter whose instance fails, here or in the rest of the
    /// computation, is retried without it).
    fn add_local_instances_for_params_aux<R>(
        &self,
        t: &mut TermM<'_>,
        k: &dyn Fn(&mut TermM<'_>, &[Expr], &LocalInst2Index) -> MetaResult<R>,
        xs: &[Expr],
        i: usize,
        insts: Vec<Expr>,
        map: LocalInst2Index,
    ) -> MetaResult<R> {
        let Some((x, rest)) = xs.split_first() else {
            return k(t, &insts, &map);
        };
        let insts2 = insts.clone();
        let map2 = map.clone();
        lean_obj::except::try_catch(
            t,
            |t| {
                let inst_type = crate::meta::app_builder::exports::mk_app_m(
                    meta(t),
                    N_INHABITED.get().clone(),
                    LArray::from_vec(vec![x.clone()]),
                )?;
                crate::meta::check::exports::check(
                    meta(t),
                    inst_type.clone(),
                    lean_types::init::meta_types::TransparencyMode::from_repr(0),
                )?;
                let n = crate::env::core_m_ops::mk_fresh_user_name(
                    meta(t).inner_mut(),
                    N_INST.get().clone(),
                )?;
                let (ctx, inst) = meta(t).with_local_decl(
                    n,
                    BinderInfo::InstImplicit,
                    inst_type.clone(),
                    |m, inst| Ok((meta_ctx(m), inst)),
                )?;
                with_meta_ctx(t, &ctx, |t| {
                    trace(t, || {
                        m!(
                            "adding local instance ",
                            crate::core::rt::message::of_expr(&inst_type)
                        )
                    })?;
                    let mut insts = insts.clone();
                    insts.push(inst.clone());
                    let mut map = map.clone();
                    map.push((fvar_id(&inst), i));
                    self.add_local_instances_for_params_aux(t, k, rest, i + 1, insts, map)
                })
            },
            |t, _| self.add_local_instances_for_params_aux(t, k, rest, i + 1, insts2, map2),
        )
    }

    /// `addLocalInstancesForParams xs k`.
    fn add_local_instances_for_params<R>(
        &self,
        t: &mut TermM<'_>,
        xs: &[Expr],
        k: &dyn Fn(&mut TermM<'_>, &[Expr], &LocalInst2Index) -> MetaResult<R>,
    ) -> MetaResult<R> {
        if self.add_hypotheses {
            self.add_local_instances_for_params_aux(t, k, xs, 0, Vec::new(), Vec::new())
        } else {
            k(t, &[], &Vec::new())
        }
    }

    /// `mkInstanceCmdWith instId usedInstIdxs auxFunId`: `instance instId {a…} [Inhabited a]… :
    /// Inhabited (@T a…) := ⟨auxFunId⟩`.
    fn mk_instance_cmd_with(
        &self,
        t: &mut TermM<'_>,
        inst_id: Syntax,
        used: &IndexSet,
        aux_fun_id: Syntax,
    ) -> MetaResult<Syntax> {
        let ind_val = get_const_info_induct(meta(t), &self.inductive_type_name)?;
        let mut ind_args = Vec::new();
        let mut binders = Vec::new();
        let n =
            calls::nat_to_usize(ind_val.num_params()) + calls::nat_to_usize(ind_val.num_indices());
        for i in 0..n {
            let arg = mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(
                meta(t).inner_mut(),
                N_A.get().clone(),
            )?);
            ind_args.push(arg.clone());
            let q = mkq(t);
            binders.push(q.node(
                &K_IMPLICIT_BINDER,
                vec![
                    q.atom("{"),
                    q.null(vec![arg.clone()]),
                    q.null(vec![]),
                    q.atom("}"),
                ],
            ));
            if used.contains(&i) {
                binders.push(q.node(
                    &K_INST_BINDER,
                    vec![
                        q.atom("["),
                        q.null(vec![]),
                        app(&q, inhabited_ident(&q), vec![arg.clone()]),
                        q.atom("]"),
                    ],
                ));
            }
        }
        let q = mkq(t);
        let ty = app(
            &q,
            q.node(
                &K_EXPLICIT,
                vec![q.atom("@"), mk_c_ident(&self.inductive_type_name)],
            ),
            ind_args,
        );
        let modifiers: Vec<Syntax> = (0..7).map(|_| q.null(vec![])).collect();
        Ok(q.node(
            &K_DECLARATION,
            vec![
                q.node(&K_DECL_MODIFIERS, modifiers),
                q.node(
                    &K_INSTANCE,
                    vec![
                        q.node(&K_ATTR_KIND, vec![q.null(vec![])]),
                        q.atom("instance"),
                        q.null(vec![]),
                        q.null(vec![q.node(&K_DECL_ID, vec![inst_id, q.null(vec![])])]),
                        q.node(
                            &K_DECL_SIG,
                            vec![
                                q.null(binders),
                                q.node(
                                    &K_TYPE_SPEC,
                                    vec![q.atom(":"), app(&q, inhabited_ident(&q), vec![ty])],
                                ),
                            ],
                        ),
                        q.node(
                            &K_DECL_VAL_SIMPLE,
                            vec![
                                q.atom(":="),
                                q.node(
                                    &K_ANONYMOUS_CTOR,
                                    vec![q.atom("⟨"), q.null(vec![aux_fun_id]), q.atom("⟩")],
                                ),
                                q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
                                q.null(vec![]),
                            ],
                        ),
                    ],
                ),
            ],
        ))
    }

    /// `mkDefaultValue indVal`: the auxiliary definition's type and value (over the parameters,
    /// indices and the local instances the value uses) and the indices of those instances.
    fn mk_default_value(
        &self,
        t: &mut TermM<'_>,
        ind_val: &InductiveVal,
    ) -> MetaResult<(Expr, Expr, IndexSet)> {
        let us: Vec<lean_types::lean::level::Level> = ind_val
            .to_constant_val()
            .level_params()
            .iter()
            .map(|u| lean_types::lean::level::Level::param(u.clone()))
            .collect();
        let ty = ind_val.to_constant_val().r#type().clone();
        let (ctx, xs) = meta(t).forall_telescope_reducing(ty, false, false, |m, xs, _| {
            Ok((meta_ctx(m), xs.to_vec()))
        })?;
        let num_params = calls::nat_to_usize(ind_val.num_params());
        with_meta_ctx(t, &ctx, |t| {
            // withImplicitBinderInfos xs
            let mut lctx = meta(t).lctx().clone();
            for x in &xs {
                lctx = crate::data::vocab::local_context::lctx_set_binder_info(
                    lctx,
                    fvar_id(x),
                    BinderInfo::Implicit,
                );
            }
            let ctx2 = meta(t).ctx().clone();
            let ctx2 = {
                use lean_types::lean::meta::basic::ContextApi;
                ctx2.with_lctx(lctx)
            };
            with_meta_ctx(t, &ctx2, |t| {
                let params: Vec<Expr> = xs.iter().take(num_params).cloned().collect();
                let this = self.clone();
                let xs2 = xs.clone();
                let us2 = us.clone();
                self.add_local_instances_for_params(t, &params, &move |t, insts, map| {
                    this.mk_default_value_body(t, &xs2, &us2, num_params, insts, map)
                })
            })
        })
    }

    fn mk_default_value_body(
        &self,
        t: &mut TermM<'_>,
        xs: &[Expr],
        us: &[lean_types::lean::level::Level],
        num_params: usize,
        insts: &[Expr],
        map: &LocalInst2Index,
    ) -> MetaResult<(Expr, Expr, IndexSet)> {
        let levels = List::from_vec(us.to_vec());
        let ty = crate::tactic::expr_util::mk_app_n(
            Expr::r#const(self.inductive_type_name.clone(), levels.clone()),
            xs.to_vec(),
        );
        let is_structure =
            crate::env::structure::is_structure(meta(t).env(), self.inductive_type_name.clone());
        let val = if is_structure {
            let ty2 = ty.clone();
            crate::core::rt::trace::with_trace_node(
                t,
                N_TRACE.get(),
                crate::core::rt::trace::default_trace_result,
                |_, _| Ok(m!("using structure instance elaborator")),
                move |t| {
                    let q = mkq(t);
                    let stx = q.node(&K_STRUCT_INST_DEFAULT, vec![q.atom("struct_inst_default%")]);
                    without_err_to_sorry(t, |t| {
                        crate::elab::synthetic_m_vars::elab_term_and_synthesize(
                            t,
                            stx,
                            lean_types::Option::some(ty2.clone()),
                        )
                    })
                },
                true,
                "",
            )?
        } else {
            let ctor = self.ctor_name.clone();
            let ty2 = ty.clone();
            let levels2 = levels.clone();
            let params: Vec<Expr> = xs.iter().take(num_params).cloned().collect();
            crate::core::rt::trace::with_trace_node(
                t,
                N_TRACE.get(),
                crate::core::rt::trace::default_trace_result,
                |_, _| {
                    Ok(m!(
                        "using constructor `",
                        crate::data::vocab::message_format::of_const_name_port(
                            self.ctor_name.clone(),
                            false
                        ),
                        "`"
                    ))
                },
                move |t| {
                    let val = crate::tactic::expr_util::mk_app_n(
                        Expr::r#const(ctor.clone(), levels2.clone()),
                        params.clone(),
                    );
                    let vty = meta(t).infer_type(val.clone())?;
                    let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
                        meta(t),
                        vty,
                        lean_types::Option::none(),
                        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                    )?;
                    let mvars: Vec<Expr> = r.fst().iter().cloned().collect();
                    let ty_ctor = r.snd().snd().clone();
                    if !meta(t).is_def_eq(ty2.clone(), ty_ctor.clone())? {
                        return crate::tactic::meta::tactic::util::throw_error(
                            meta(t),
                            m!(
                                "cannot unify",
                                crate::core::rt::message::indent_expr(&ty2),
                                "\nand type of constructor",
                                crate::core::rt::message::indent_expr(&ty_ctor)
                            ),
                        );
                    }
                    Ok(crate::tactic::expr_util::mk_app_n(val, mvars))
                },
                true,
                "",
            )?
        };
        self.solve_mvars_with_default(t, &val)?;
        let val = meta(t).instantiate_mvars(val);
        if crate::data::vocab::expr::has_mvar(&val) {
            return crate::tactic::meta::tactic::util::throw_error(
                meta(t),
                m!(
                    "default value contains metavariables",
                    crate::data::vocab::message_inline::inline_expr_trailing(
                        val.clone(),
                        Nat::small(30)
                    )
                ),
            );
        }
        let used_fvars = collect_fvars(&val);
        let insts2: Vec<Expr> = insts
            .iter()
            .filter(|i| used_fvars.iter().any(|f| fvar_eq(f, &fvar_id(i))))
            .cloned()
            .collect();
        let used = collect_used_locals_insts(IndexSet::new(), map, &val);
        if insts2.len() != used.len() {
            calls::lean_panic("assertion violation: insts'.size == usedInstIdxs.size");
        }
        if trace_on(t) {
            let tail = if insts2.is_empty() {
                m!("")
            } else {
                m!(
                    "(assuming parameters ",
                    crate::core::rt::message::of_array_expr(&LArray::from_vec(insts2.clone())),
                    " are inhabited)"
                )
            };
            let val2 = val.clone();
            trace(t, || {
                m!(
                    "inhabited instance using",
                    crate::data::vocab::message_inline::inline_expr(val2.clone(), Nat::small(30)),
                    tail
                )
            })?;
        }
        let mut xs2: Vec<Expr> = xs.to_vec();
        xs2.extend(insts2);
        let aux_type = calls::mk_forall_fvars(meta(t), &xs2, ty)?;
        let aux_val = calls::mk_lambda_fvars(meta(t), &xs2, val)?;
        Ok((aux_type, aux_val, used))
    }

    /// `solveMVarsWithDefault e`: each unassigned metavariable of `e` assigned `default` of its
    /// type.
    fn solve_mvars_with_default(&self, t: &mut TermM<'_>, e: &Expr) -> MetaResult<()> {
        solve_mvars_with_default(t, e)
    }

    /// `mkInstanceCmd?`: the auxiliary definition added and compiled, then the instance command;
    /// `none` when no default value could be built.
    fn mk_instance_cmd_q(&self, t: &mut TermM<'_>) -> MetaResult<Option<Syntax>> {
        let is_exporting = !crate::core::private_name::is_private_name(&self.ctor_name);
        with_exporting_term(t, is_exporting, |t| self.mk_instance_cmd_q_body(t))
    }

    fn mk_instance_cmd_q_body(&self, t: &mut TermM<'_>) -> MetaResult<Option<Syntax>> {
        use lean_types::lean::declaration::{
            ConstantVal, DefinitionSafety, DefinitionVal, DefinitionValApi, ReducibilityHints,
            ReducibilityHintsApi,
        };
        use lean_types::lean::declaration::{Declaration, DeclarationApi};
        use lean_types::lean::elab::deriving::util::ContextApi;
        use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
        let ctx = super::util::mk_context(
            t,
            N_INHABITED.get(),
            "default",
            &self.inductive_type_name,
            true,
        )?;
        let aux0 = ctx
            .aux_fun_names()
            .iter()
            .next()
            .cloned()
            .unwrap_or_else(|| {
                calls::lean_panic("index out of bounds");
                crate::tactic::names::anonymous()
            });
        let curr_ns = {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            meta(t).inner().ctx().to_cold().curr_namespace().clone()
        };
        let aux_fun_name = slean_init::core_data::init::prelude::name_append(curr_ns, aux0);
        let ind_val = get_const_info_induct(meta(t), &self.inductive_type_name)?;
        let add = self.add_hypotheses;
        let mut caps = self.caps();
        caps.push(ind_val.clone().into_obj());
        let body = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, move |t, c, _| {
            let ind_val2 = lean_types::lean::declaration::InductiveVal::cast_ref(&c[2]);
            Using::of_caps(c, add)
                .mk_default_value(t, ind_val2)
                .map(|(a, b, used)| {
                    let used: Vec<Nat> = used.into_iter().map(Nat::small).collect();
                    lean_types::Prod::new(a, lean_types::Prod::new(b, LArray::from_vec(used)))
                        .into_obj()
                })
                .map_err(|e| e.into_obj())
        });
        let aux_name2 = aux_fun_name.clone();
        let r = lean_obj::except::try_catch(
            t,
            |t| with_decl_name(t, aux_name2.clone(), body.into_obj()).map(Some),
            |t, e| {
                if trace_on(t) {
                    let msg = crate::env::exception::to_message_data(e);
                    trace(t, || m!("error: ", msg))?;
                }
                Ok(None)
            },
        )?;
        let Some(r) = r else { return Ok(None) };
        let r = lean_types::Prod::<Expr, lean_types::Prod<Expr, LArray<Nat>>>::from_obj(r);
        let (aux_type, aux_val) = (r.fst().clone(), r.snd().fst().clone());
        let used: IndexSet = r.snd().snd().iter().map(calls::nat_to_usize).collect();
        // mkDefinitionValInferringUnsafe
        let env = meta(t).env();
        let safety = if crate::env::environment::has_unsafe(env.clone(), &aux_type)
            || crate::env::environment::has_unsafe(env.clone(), &aux_val)
        {
            DefinitionSafety::Unsafe
        } else {
            DefinitionSafety::Safe
        };
        let height = crate::env::environment::get_max_height(env, aux_val.clone());
        let level_params = ind_val.to_constant_val().level_params().clone();
        let cval =
            <ConstantVal as ConstantValApi>::mk(aux_fun_name.clone(), level_params, aux_type);
        let dval = DefinitionVal::mk(
            cval,
            aux_val,
            ReducibilityHints::regular(height.wrapping_add(1)),
            safety,
            List::cons(aux_fun_name.clone(), List::nil()),
        );
        add_decl(meta(t).inner_mut(), Declaration::defn_decl(dval), false)?;
        if crate::compiler_ir::compiler::meta_attr::is_marked_meta(
            meta(t).env(),
            self.inductive_type_name.clone(),
        ) {
            let n = aux_fun_name.clone();
            crate::meta::imports::meta_modify_env(meta(t), |env| {
                crate::compiler_ir::compiler::meta_attr::mark_meta(env, n)
            });
        }
        let noncomputable = t.ctx().is_noncomputable_section();
        let log_errors = !noncomputable
            || crate::compiler_ir::compiler::meta_attr::is_marked_meta(
                meta(t).env(),
                aux_fun_name.clone(),
            );
        compile_decls(
            meta(t).inner_mut(),
            LArray::from_vec(vec![aux_fun_name.clone()]),
            log_errors,
        )?;
        enable_realizations_for_const(meta(t).inner_mut(), aux_fun_name.clone())?;
        let n = aux_fun_name.clone();
        trace(t, || {
            m!(
                "defined ",
                crate::data::vocab::message_format::of_const_name_port(n, false)
            )
        })?;
        let cmd = self.mk_instance_cmd_with(
            t,
            mk_ident(ctx.inst_name()),
            &used,
            mk_c_ident(&aux_fun_name),
        )?;
        let cmd2 = cmd.clone();
        trace(t, || m!("\n", crate::core::rt::message::of_syntax(&cmd2)))?;
        Ok(Some(cmd))
    }
}

fn app(q: &Q, f: Syntax, args: Vec<Syntax>) -> Syntax {
    q.node(&K_APP, vec![f, q.null(args)])
}

/// `Inhabited`, as the quotations resolve it.
fn inhabited_ident(q: &Q) -> Syntax {
    q.ident(
        "Inhabited",
        N_INHABITED.get(),
        vec![
            decl(N_INHABITED.get()),
            Preresolved::namespace(N_INHABITED.get().clone()),
        ],
    )
}

fn get_const_info_induct(m: &mut MetaM<'_>, n: &Name) -> MetaResult<InductiveVal> {
    super::util::get_const_info_induct(m, n)
}

/// `withoutErrToSorry x`.
fn without_err_to_sorry<R>(t: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R) -> R {
    use lean_types::lean::elab::term::term_elab_m::ContextApi;
    let ctx = t.ctx().clone().with_err_to_sorry(false);
    t.with_ctx(&ctx, x)
}

/// The free variables of `e` (`collectFVars`), by key.
fn collect_fvars(e: &Expr) -> Vec<FVarId> {
    let mut out = Vec::new();
    fn go(e: &Expr, out: &mut Vec<FVarId>) {
        if !e.has_fvar() {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                if !out.iter().any(|f| fvar_eq(f, fvar_id)) {
                    out.push(fvar_id.clone());
                }
            }
            ExprView::App { r#fn, arg } => {
                go(r#fn, out);
                go(arg, out);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                go(binder_type, out);
                go(body, out);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                go(r#type, out);
                go(value, out);
                go(body, out);
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => go(expr, out),
            _ => {}
        }
    }
    go(e, &mut out);
    out
}

/// `collectUsedLocalsInsts usedInstIdxs localInst2Index e`: the indices of the local instances
/// occurring in `e`.
fn collect_used_locals_insts(mut used: IndexSet, map: &LocalInst2Index, e: &Expr) -> IndexSet {
    if map.is_empty() {
        return used;
    }
    for f in collect_fvars(e) {
        if let Some((_, i)) = map.iter().find(|(g, _)| fvar_eq(g, &f)) {
            used.insert(*i);
        }
    }
    used
}

/// `solveMVarsWithDefault e`.
pub fn solve_mvars_with_default(t: &mut TermM<'_>, e: &Expr) -> MetaResult<()> {
    let mvars = crate::meta::collect_mvars::exports::get_mvars_no_delayed(meta(t), e.clone())?;
    for g in mvars.iter() {
        let g: MVarId = g.clone();
        let decl_ctx = meta(t).get_mvar_decl(&g)?;
        let ctx = {
            use lean_types::lean::meta::basic::ContextApi;
            use lean_types::lean::metavar_context::MetavarDeclApi;
            meta(t)
                .ctx()
                .clone()
                .with_lctx(decl_ctx.lctx().clone())
                .with_local_instances(decl_ctx.local_instances().clone())
        };
        with_meta_ctx(t, &ctx, |t| {
            if crate::tactic::meta::tactic::util::is_assigned(meta(t), &g) {
                return Ok(());
            }
            let ty = crate::tactic::meta::tactic::util::get_type(meta(t), &g)?;
            let ty2 = ty.clone();
            crate::core::rt::trace::with_trace_node(
                t,
                N_TRACE.get(),
                crate::core::rt::trace::default_trace_result,
                move |_, _| {
                    Ok(m!(
                        "synthesizing Inhabited instance for",
                        crate::data::vocab::message_inline::inline_expr_trailing(
                            ty2.clone(),
                            Nat::small(30)
                        )
                    ))
                },
                |t| {
                    let val = crate::meta::app_builder::exports::mk_default(meta(t), ty.clone())?;
                    calls::assign(meta(t), &g, val.clone());
                    trace(t, || {
                        m!(
                            "value:",
                            crate::data::vocab::message_inline::inline_expr_trailing(
                                val.clone(),
                                Nat::small(30)
                            )
                        )
                    })
                },
                true,
                "",
            )
        })?;
    }
    Ok(())
}

/// `mkInhabitedInstanceUsing inductiveTypeName ctorName addHypotheses`.
pub fn mk_inhabited_instance_using(
    c: &mut CommandM<'_>,
    inductive_type_name: &Name,
    ctor_name: &Name,
    add_hypotheses: bool,
) -> MetaResult<bool> {
    // v4.37 holds this port together with every Rust caller (ports-compat.txt), so it is not
    // reached there and needs no `if_ge_4_37!` dispatch.
    let u = Using {
        inductive_type_name: inductive_type_name.clone(),
        ctor_name: ctor_name.clone(),
        add_hypotheses,
    };
    let cmd = super::util::cmd::lift_term(c, u.caps(), move |t, caps| {
        Using::of_caps(caps, add_hypotheses)
            .mk_instance_cmd_q(t)
            .map(lean_types::Option::from_option)
    })?;
    match cmd.get() {
        Some(cmd) => {
            crate::elab::command::elab_command(c, cmd.clone())?;
            Ok(true)
        }
        None => Ok(false),
    }
}

/// `mkInhabitedInstance declName`: the first constructor that gives an instance, first without,
/// then with local instances for the parameters.
pub fn mk_inhabited_instance(c: &mut CommandM<'_>, decl_name: &Name) -> MetaResult<()> {
    let n = decl_name.clone();
    super::util::cmd::without_expose_from_ctors(c, decl_name, move |c| {
        let ind_val = super::util::get_const_info_induct_cmd(c, &n)?;
        let ctors: Vec<Name> = ind_val.ctors().iter().cloned().collect();
        let do_it = |c: &mut CommandM<'_>, add: bool| -> MetaResult<bool> {
            for ctor in &ctors {
                if mk_inhabited_instance_using(c, &n, ctor, add)? {
                    return Ok(true);
                }
            }
            Ok(false)
        };
        let ok = do_it(c, false)? || do_it(c, true)?;
        if !ok {
            let e = crate::elab::command::throw_error_spec(
                c,
                m!(
                    "failed to generate `Inhabited` instance for `",
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                    "`"
                ),
            )
            .err()
            .expect("throwError throws");
            return Err(e);
        }
        Ok(super::util::cmd::unit())
    })
    .map(drop)
}

/// `mkInhabitedInstanceHandler declNames`.
pub fn mk_inhabited_instance_handler(
    c: &mut CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    if super::util::cmd::all_inductive(c, decl_names) {
        for n in decl_names {
            mk_inhabited_instance(c, n)?;
        }
        Ok(true)
    } else {
        Ok(false)
    }
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Inhabited.0.Lean.Elab.Deriving.mkInhabitedInstanceUsing",
        boxed
    )]
    pub fn mk_inhabited_instance_using(
        c: &mut CommandM<'_>,
        inductive_type_name: Name,
        ctor_name: Name,
        add_hypotheses: bool,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::mk_inhabited_instance_using(c, &inductive_type_name, &ctor_name, add_hypotheses)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Inhabited.0.Lean.Elab.Deriving.mkInhabitedInstance",
        boxed
    )]
    pub fn mk_inhabited_instance(c: &mut CommandM<'_>, decl_name: Name) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_inhabited_instance(c, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkInhabitedInstanceHandler", boxed)]
    pub fn mk_inhabited_instance_handler(
        c: &mut CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_inhabited_instance_handler(c, &names)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Inhabited.0.Lean.Elab.Deriving.mkInhabitedInstanceUsing.solveMVarsWithDefault",
        boxed
    )]
    pub fn solve_mvars_with_default(t: &mut TermM<'_>, e: Expr) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::solve_mvars_with_default(t, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Inhabited.0.Lean.Elab.Deriving.mkInhabitedInstanceUsing.mkInstanceCmd?",
        boxed
    )]
    pub fn mk_instance_cmd_q(
        t: &mut TermM<'_>,
        inductive_type_name: Name,
        ctor_name: Name,
        add_hypotheses: bool,
    ) -> MetaResult<lean_types::Option<Syntax>> {
        crate::tactic::init_ports();
        let u = Using {
            inductive_type_name,
            ctor_name,
            add_hypotheses,
        };
        u.mk_instance_cmd_q(t).map(lean_types::Option::from_option)
    }
}

/// `withExporting x isExporting` at `TermElabM`: `x` with the environment's exporting flag set
/// (restored after `x`, error or not), or plainly when the flag already has the value or the
/// module is not a `module` (no `modifyEnv`, which resets `Meta.State.cache`).
fn with_exporting_term<T>(
    t: &mut TermM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut TermM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = t.inner().env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || old == is_exporting {
        return x(t);
    }
    crate::meta::imports::meta_modify_env(t.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, is_exporting)
    });
    let r = x(t);
    crate::meta::imports::meta_modify_env(t.inner_mut(), |env| {
        crate::env::environment::set_exporting(env, old)
    });
    r
}
