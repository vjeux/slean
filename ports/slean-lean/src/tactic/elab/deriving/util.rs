//! Port of Lean v4.36.0's `Lean.Elab.Deriving.Util` (Lean/Elab/Deriving/Util.lean): the
//! helpers the deriving handlers share.
//!
//! Not ported yet (the compiled original runs): `withoutExposeFromCtors` (CommandElabM).

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, mk_c_ident, mk_ident};
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::declaration::{ConstantValApi, InductiveVal, InductiveValApi};
use lean_types::lean::elab::deriving::util::{Context, ContextApi as _, Header, HeaderApi};
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;

macro_rules! names {
    ($($s:ident = [$($p:literal),*];)*) => {
        $(pub(crate) static $s: LeanStatic<Name> = LeanStatic::new();)*
        /// The module's closed terms, built once at initialization.
        pub fn init() {
            $($s.set(crate::tactic::elab::deriving::dotted(&[$($p),*]));)*
        }
    };
}

names! {
    K_APP = ["Lean", "Parser", "Term", "app"];
    K_EXPLICIT = ["Lean", "Parser", "Term", "explicit"];
    K_IMPLICIT_BINDER = ["Lean", "Parser", "Term", "implicitBinder"];
    K_INST_BINDER = ["Lean", "Parser", "Term", "instBinder"];
    K_ANONYMOUS_CTOR = ["Lean", "Parser", "Term", "anonymousCtor"];
    K_LET_DECL = ["Lean", "Parser", "Term", "letDecl"];
    K_LET_ID_DECL = ["Lean", "Parser", "Term", "letIdDecl"];
    K_LET_ID = ["Lean", "Parser", "Term", "letId"];
    K_TYPE_SPEC = ["Lean", "Parser", "Term", "typeSpec"];
    K_LET = ["Lean", "Parser", "Term", "let"];
    K_LET_CONFIG = ["Lean", "Parser", "Term", "letConfig"];
    K_MATCH_DISCR = ["Lean", "Parser", "Term", "matchDiscr"];
    K_EXPLICIT_BINDER = ["Lean", "Parser", "Term", "explicitBinder"];
    K_ATTR_KIND = ["Lean", "Parser", "Term", "attrKind"];
    K_DECLARATION = ["Lean", "Parser", "Command", "declaration"];
    K_DECL_MODIFIERS = ["Lean", "Parser", "Command", "declModifiers"];
    K_INSTANCE = ["Lean", "Parser", "Command", "instance"];
    K_DECL_ID = ["Lean", "Parser", "Command", "declId"];
    K_DECL_SIG = ["Lean", "Parser", "Command", "declSig"];
    K_DECL_VAL_SIMPLE = ["Lean", "Parser", "Command", "declValSimple"];
    K_TERMINATION_SUFFIX = ["Lean", "Parser", "Termination", "suffix"];
    N_LOCALINST = ["localinst"];
    N_X = ["x"];
    N_TRACE_DERIVING = ["Elab", "Deriving"];
}

fn q(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

fn meta<'m, 'a>(t: &'m mut TermM<'a>) -> &'m mut MetaM<'a> {
    t.inner_mut()
}

/// `getConstInfoInduct n`.
pub fn get_const_info_induct(m: &mut MetaM<'_>, n: &Name) -> MetaResult<InductiveVal> {
    match crate::env::monad_env::is_inductive_core_q(m.env(), n.clone()).get() {
        Some(val) => Ok(val.clone()),
        None => crate::tactic::meta::tactic::util::throw_error(m, not_inductive_msg(n)),
    }
}

/// `getConstInfoInduct`'s error: `` `n` is not an inductive type``.
fn not_inductive_msg(n: &Name) -> lean_types::lean::message::MessageData {
    crate::m!(
        "`",
        crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
        "` is not an inductive type"
    )
}

/// `getConstInfoInduct n` at `CommandElabM` (`isInductiveCore?`, the environment's
/// asynchronous constants included).
pub fn get_const_info_induct_cmd(
    c: &mut lean_types::monad::CommandM<'_>,
    n: &Name,
) -> Result<InductiveVal, lean_types::lean::exception::Exception> {
    use lean_types::lean::elab::command::StateApi as _;
    let env = c.with_state(|s| s.env().clone());
    match crate::env::monad_env::is_inductive_core_q(env, n.clone()).get() {
        Some(val) => Ok(val.clone()),
        None => crate::elab::syntax::throw_error_cmd(c, not_inductive_msg(n)),
    }
}

fn ind_type(v: &InductiveVal) -> Expr {
    v.to_constant_val().r#type().clone()
}

fn ind_name(v: &InductiveVal) -> Name {
    v.to_constant_val().name().clone()
}

fn nat(n: &Nat) -> usize {
    crate::tactic::calls::nat_to_usize(n)
}

/// `mkInductArgNames indVal`: fresh names for the inductive type's parameters and indices.
pub fn mk_induct_arg_names(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<Vec<Name>> {
    m.forall_telescope_reducing(ind_type(ind_val), false, false, |m, xs, _| {
        let mut arg_names = Vec::with_capacity(xs.len());
        for x in xs {
            let decl = m.get_fvar_local_decl(x)?;
            let user = crate::data::vocab::local_context::user_name(&decl);
            let base = slean_init::core_data::init::prelude::name_erase_macro_scopes(&user);
            arg_names.push(crate::env::core_m_ops::mk_fresh_user_name(
                m.inner_mut(),
                base,
            )?);
        }
        Ok(arg_names)
    })
}

/// `mkInductiveApp indVal argNames`: `` `(@$f $args*) ``.
pub fn mk_inductive_app(m: &MetaM<'_>, ind_val: &InductiveVal, arg_names: &[Name]) -> Syntax {
    let q = q(m);
    let f = mk_c_ident(&ind_name(ind_val));
    let args = arg_names.iter().map(mk_ident).collect();
    q.node(
        &K_APP,
        vec![q.node(&K_EXPLICIT, vec![q.atom("@"), f]), q.null(args)],
    )
}

/// `mkImplicitBinders argNames`: `` `(implicitBinderF| { $(mkIdent argName) }) `` each.
pub fn mk_implicit_binders(m: &MetaM<'_>, arg_names: &[Name]) -> Vec<Syntax> {
    arg_names
        .iter()
        .map(|n| {
            let q = q(m);
            q.node(
                &K_IMPLICIT_BINDER,
                vec![
                    q.atom("{"),
                    q.null(vec![mk_ident(n)]),
                    q.null(vec![]),
                    q.atom("}"),
                ],
            )
        })
        .collect()
}

/// `mkInstImplicitBinders className indVal argNames`: `[className a]` for each parameter `a`
/// where that is type-correct.
pub fn mk_inst_implicit_binders(
    m: &mut MetaM<'_>,
    class_name: &Name,
    ind_val: &InductiveVal,
    arg_names: &[Name],
) -> MetaResult<Vec<Syntax>> {
    let num_params = nat(ind_val.num_params());
    m.forall_telescope_reducing_aux(
        ind_type(ind_val),
        Some(num_params),
        false,
        false,
        |m, xs, _| {
            let mut binders = Vec::new();
            for (i, x) in xs.iter().enumerate() {
                // `try … catch _ => pure ()`.
                let r: MetaResult<Option<Syntax>> = lean_obj::except::try_catch(
                    m,
                    |m| {
                        let c = crate::tactic::calls::mk_app_m(m, class_name, &[x.clone()])?;
                        if crate::tactic::calls::is_type_correct(m, c)? {
                            let arg_name = arg_names.get(i).cloned().unwrap_or_else(|| {
                                crate::tactic::calls::lean_panic("index out of bounds");
                                crate::tactic::names::anonymous()
                            });
                            let q = q(m);
                            let app = q.node(
                                &K_APP,
                                vec![mk_c_ident(class_name), q.null(vec![mk_ident(&arg_name)])],
                            );
                            Ok(Some(q.node(
                                &K_INST_BINDER,
                                vec![q.atom("["), q.null(vec![]), app, q.atom("]")],
                            )))
                        } else {
                            Ok(None)
                        }
                    },
                    |_, _| Ok(None),
                );
                if let Some(b) = r? {
                    binders.push(b);
                }
            }
            Ok(binders)
        },
    )
}

/// `` `($(mkCIdent className) $indType) ``.
fn class_app(m: &MetaM<'_>, class_name: &Name, ind_type: Syntax) -> Syntax {
    let q = q(m);
    q.node(&K_APP, vec![mk_c_ident(class_name), q.null(vec![ind_type])])
}

/// `` `(⟨$val⟩) ``.
fn anonymous_ctor(m: &MetaM<'_>, val: Syntax) -> Syntax {
    let q = q(m);
    q.node(
        &K_ANONYMOUS_CTOR,
        vec![q.atom("⟨"), q.null(vec![val]), q.atom("⟩")],
    )
}

/// `mkInstName className indName`: the default name of the derived instance.
pub fn mk_inst_name(t: &mut TermM<'_>, class_name: &Name, ind_name: &Name) -> MetaResult<Name> {
    let ind_val = get_const_info_induct(meta(t), ind_name)?;
    let arg_names = mk_induct_arg_names(meta(t), &ind_val)?;
    let binders = mk_implicit_binders(meta(t), &arg_names);
    let ind_type = mk_inductive_app(meta(t), &ind_val, &arg_names);
    let ty = class_app(meta(t), class_name, ind_type);
    crate::elab::decl_name_gen::mk_base_name_with_suffix_prime(
        t,
        lean_obj::LString::new("inst"),
        LArray::from_vec(binders),
        ty,
    )
}

/// `mkContext className fnPrefix typeName supportsRec`.
pub fn mk_context(
    t: &mut TermM<'_>,
    class_name: &Name,
    fn_prefix: &str,
    type_name: &Name,
    supports_rec: bool,
) -> MetaResult<Context> {
    let ind_val = get_const_info_induct(meta(t), type_name)?;
    let mut type_infos = Vec::new();
    for n in ind_val.all().iter() {
        type_infos.push(get_const_info_induct(meta(t), n)?);
    }
    let inst_name = mk_inst_name(t, class_name, type_name)?;
    let all_len = ind_val.all().iter().count();
    let mut aux_fun_names = Vec::new();
    if all_len == 1 {
        aux_fun_names.push(crate::tactic::calls::name_append(
            &inst_name,
            &Name::str(
                crate::tactic::names::anonymous(),
                lean_obj::LString::new(fn_prefix),
            ),
        ));
    } else {
        for i in 0..all_len {
            let s = format!("{fn_prefix}_{}", i + 1);
            aux_fun_names.push(crate::tactic::calls::name_append(
                &inst_name,
                &Name::str(
                    crate::tactic::names::anonymous(),
                    lean_obj::LString::new(&s),
                ),
            ));
        }
    }
    crate::core::rt::trace::trace(meta(t), N_TRACE_DERIVING.get(), || {
        crate::m!(
            "instName: ",
            inst_name.clone(),
            " auxFunNames: ",
            crate::core::rt::message::of_list(List::from_vec(
                aux_fun_names
                    .iter()
                    .map(crate::core::rt::message::of_name)
                    .collect(),
            ))
        )
    })?;
    let use_partial = crate::data::vocab::declaration::is_nested(&ind_val)
        || type_infos.len() > 1
        || (ind_val.is_rec() && !supports_rec);
    Ok(Context::mk(
        inst_name,
        LArray::from_vec(type_infos),
        LArray::from_vec(aux_fun_names),
        use_partial,
    ))
}

/// `mkLocalInstanceLetDecls ctx className argNames`: a local instance per mutual type, through
/// its auxiliary function.
pub fn mk_local_instance_let_decls(
    m: &mut MetaM<'_>,
    ctx: &Context,
    class_name: &Name,
    arg_names: &[Name],
) -> MetaResult<Vec<Syntax>> {
    let mut let_decls = Vec::new();
    for (i, ind_val) in ctx.type_infos().iter().enumerate() {
        let aux_fun_name = ctx
            .aux_fun_names()
            .get(i)
            .cloned()
            .unwrap_or_else(crate::tactic::names::anonymous);
        let curr_arg_names = mk_induct_arg_names(m, ind_val)?;
        let num_params = nat(ind_val.num_params());
        let curr_indices: Vec<Name> = curr_arg_names.iter().skip(num_params).cloned().collect();
        let binders = mk_implicit_binders(m, &curr_indices);
        let mut arg_names_new: Vec<Name> = arg_names.iter().take(num_params).cloned().collect();
        arg_names_new.extend(curr_indices);
        let ind_type = mk_inductive_app(m, ind_val, &arg_names_new);
        let ty = class_app(m, class_name, ind_type);
        let val = anonymous_ctor(m, mk_ident(&aux_fun_name));
        let inst_name =
            crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), N_LOCALINST.get().clone())?;
        let q = q(m);
        let decl = q.node(
            &K_LET_DECL,
            vec![q.node(
                &K_LET_ID_DECL,
                vec![
                    q.node(&K_LET_ID, vec![mk_ident(&inst_name)]),
                    q.null(binders),
                    q.null(vec![q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])]),
                    q.atom(":="),
                    val,
                ],
            )],
        );
        let_decls.push(decl);
    }
    Ok(let_decls)
}

/// `mkLet letDecls body`: `` `(let $letDecl:letDecl; $body) `` for each, the last innermost.
pub fn mk_let(m: &MetaM<'_>, let_decls: &[Syntax], body: Syntax) -> Syntax {
    let_decls.iter().rev().fold(body, |body, d| {
        let q = q(m);
        q.node(
            &K_LET,
            vec![
                q.atom("let"),
                q.node(&K_LET_CONFIG, vec![q.null(vec![])]),
                d.clone(),
                q.atom(";"),
                body,
            ],
        )
    })
}

/// `mkInstanceCmds ctx className typeNames useAnonCtor`: the `instance` commands, each instance
/// named after its own type (`mkInstName`).
pub fn mk_instance_cmds(
    t: &mut TermM<'_>,
    ctx: &Context,
    class_name: &Name,
    type_names: &[Name],
    use_anon_ctor: bool,
) -> MetaResult<Vec<Syntax>> {
    let mut instances = Vec::new();
    for (i, ind_val) in ctx.type_infos().iter().enumerate() {
        let name = ind_name(ind_val);
        if !type_names
            .iter()
            .any(|n| crate::tactic::calls::name_beq(n, &name))
        {
            continue;
        }
        let aux_fun_name = ctx
            .aux_fun_names()
            .get(i)
            .cloned()
            .unwrap_or_else(crate::tactic::names::anonymous);
        let arg_names = mk_induct_arg_names(meta(t), ind_val)?;
        let mut binders = mk_implicit_binders(meta(t), &arg_names);
        binders.extend(mk_inst_implicit_binders(
            meta(t),
            class_name,
            ind_val,
            &arg_names,
        )?);
        let ind_type = mk_inductive_app(meta(t), ind_val, &arg_names);
        let ty = class_app(meta(t), class_name, ind_type);
        let mut val = mk_ident(&aux_fun_name);
        if use_anon_ctor {
            val = anonymous_ctor(meta(t), val);
        }
        let inst_name = mk_inst_name(t, class_name, &name)?;
        let m = meta(t);
        let q = q(m);
        let nulls = |n: usize| (0..n).map(|_| q.null(vec![])).collect::<Vec<_>>();
        let cmd = q.node(
            &K_DECLARATION,
            vec![
                q.node(&K_DECL_MODIFIERS, nulls(7)),
                q.node(
                    &K_INSTANCE,
                    vec![
                        q.node(&K_ATTR_KIND, vec![q.null(vec![])]),
                        q.atom("instance"),
                        q.null(vec![]),
                        q.null(vec![
                            q.node(&K_DECL_ID, vec![mk_ident(&inst_name), q.null(vec![])]),
                        ]),
                        q.node(
                            &K_DECL_SIG,
                            vec![q.null(binders), q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])],
                        ),
                        q.node(
                            &K_DECL_VAL_SIMPLE,
                            vec![
                                q.atom(":="),
                                val,
                                q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
                                q.null(vec![]),
                            ],
                        ),
                    ],
                ),
            ],
        );
        instances.push(cmd);
    }
    Ok(instances)
}

/// `mkDiscr varName`: `` `(Parser.Term.matchDiscr| $(mkIdent varName):term) ``.
pub fn mk_discr(m: &MetaM<'_>, var_name: &Name) -> Syntax {
    let q = q(m);
    q.node(&K_MATCH_DISCR, vec![q.null(vec![]), mk_ident(var_name)])
}

/// `mkHeader className arity indVal`: the binders, argument names, targets and target type of a
/// derived function.
pub fn mk_header(
    m: &mut MetaM<'_>,
    class_name: &Name,
    arity: usize,
    ind_val: &InductiveVal,
) -> MetaResult<Header> {
    let arg_names = mk_induct_arg_names(m, ind_val)?;
    let mut binders = mk_implicit_binders(m, &arg_names);
    let target_type = mk_inductive_app(m, ind_val, &arg_names);
    let mut target_names = Vec::with_capacity(arity);
    for _ in 0..arity {
        target_names.push(crate::env::core_m_ops::mk_fresh_user_name(
            m.inner_mut(),
            N_X.get().clone(),
        )?);
    }
    binders.extend(mk_inst_implicit_binders(
        m, class_name, ind_val, &arg_names,
    )?);
    for target_name in &target_names {
        let q = q(m);
        binders.push(q.node(
            &K_EXPLICIT_BINDER,
            vec![
                q.atom("("),
                q.null(vec![mk_ident(target_name)]),
                q.null(vec![q.atom(":"), target_type.clone()]),
                q.null(vec![]),
                q.atom(")"),
            ],
        ));
    }
    let tsyntax =
        |s: Syntax| lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(s));
    Ok(Header::mk(
        LArray::from_vec(binders.into_iter().map(tsyntax).collect()),
        LArray::from_vec(arg_names),
        LArray::from_vec(target_names),
        tsyntax(target_type),
    ))
}

/// `mkDiscrs header indVal`: the discriminants of the derived function's `match`: the indices,
/// then the targets.
pub fn mk_discrs(m: &MetaM<'_>, header: &Header, ind_val: &InductiveVal) -> Vec<Syntax> {
    let num_params = nat(ind_val.num_params());
    let mut discrs: Vec<Syntax> = header
        .arg_names()
        .iter()
        .skip(num_params)
        .map(|n| mk_discr(m, n))
        .collect();
    discrs.extend(header.target_names().iter().map(|n| mk_discr(m, n)));
    discrs
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
/// `implicitBinderF`: `Parser.Term.implicitBinder` (its `requireType := false` default).
#[lean_obj::lean_export(
    "Lean.Elab.Deriving.implicitBinderF",
    module = "Lean.Elab.Deriving.Util"
)]
pub fn implicit_binder_f() -> lean_types::lean::parser::types::Parser {
    crate::grammar::term_basic::term_implicit_binder(false)
}

/// `instBinderF`: `Parser.Term.instBinder`.
#[lean_obj::lean_export("Lean.Elab.Deriving.instBinderF", module = "Lean.Elab.Deriving.Util")]
pub fn inst_binder_f() -> lean_types::lean::parser::types::Parser {
    crate::lean_globals::lean::parser::term::basic::INST_BINDER
        .get()
        .clone()
}

/// `explicitBinderF`: `Parser.Term.explicitBinder` (its `requireType := false` default).
#[lean_obj::lean_export(
    "Lean.Elab.Deriving.explicitBinderF",
    module = "Lean.Elab.Deriving.Util"
)]
pub fn explicit_binder_f() -> lean_types::lean::parser::types::Parser {
    crate::grammar::term_basic::term_explicit_binder(false)
}

pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Deriving.withoutExposeFromCtors", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn without_expose_from_ctors(
        c: &mut lean_types::monad::CommandM<'_>,
        type_name: Name,
        cont: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        use lean_obj::Value;
        crate::tactic::init_ports();
        let cont = lean_obj::closure::Closure::from_obj(cont);
        super::cmd::without_expose_from_ctors(c, &type_name, move |c| {
            cont.call(c, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    fn arr<T: lean_obj::Value>(v: Vec<T>) -> LArray<T> {
        LArray::from_vec(v)
    }

    fn names(a: &LArray<Name>) -> Vec<Name> {
        a.iter().cloned().collect()
    }

    fn stx(v: Vec<Syntax>) -> LArray<lean_types::init::prelude::TSyntax> {
        LArray::from_vec(
            v.into_iter()
                .map(|s| lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(s)))
                .collect(),
        )
    }

    fn tstx(s: Syntax) -> lean_types::init::prelude::TSyntax {
        lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(s))
    }

    fn raw(s: lean_types::init::prelude::TSyntax) -> Syntax {
        Syntax::from_obj(lean_obj::Value::into_obj(s))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkInductArgNames", boxed)]
    pub fn mk_induct_arg_names(
        t: &mut TermM<'_>,
        ind_val: InductiveVal,
    ) -> MetaResult<LArray<Name>> {
        crate::tactic::init_ports();
        Ok(arr(super::mk_induct_arg_names(meta(t), &ind_val)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkInductiveApp", boxed, red_arg(x0, x1, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_inductive_app(
        t: &mut TermM<'_>,
        ind_val: InductiveVal,
        arg_names: LArray<Name>,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_inductive_app(
            meta(t),
            &ind_val,
            &names(&arg_names),
        )))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkImplicitBinders", boxed)]
    pub fn mk_implicit_binders(
        t: &mut TermM<'_>,
        arg_names: LArray<Name>,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        Ok(stx(super::mk_implicit_binders(meta(t), &names(&arg_names))))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkInstImplicitBinders", boxed)]
    pub fn mk_inst_implicit_binders(
        t: &mut TermM<'_>,
        class_name: Name,
        ind_val: InductiveVal,
        arg_names: LArray<Name>,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(arr(super::mk_inst_implicit_binders(
            meta(t),
            &class_name,
            &ind_val,
            &names(&arg_names),
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkInstName", boxed)]
    pub fn mk_inst_name(t: &mut TermM<'_>, class_name: Name, ind_name: Name) -> MetaResult<Name> {
        crate::tactic::init_ports();
        super::mk_inst_name(t, &class_name, &ind_name)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkContext", boxed)]
    pub fn mk_context(
        t: &mut TermM<'_>,
        class_name: Name,
        fn_prefix: lean_obj::LString,
        type_name: Name,
        supports_rec: bool,
    ) -> MetaResult<Context> {
        crate::tactic::init_ports();
        super::mk_context(t, &class_name, fn_prefix.as_str(), &type_name, supports_rec)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkLocalInstanceLetDecls", boxed)]
    pub fn mk_local_instance_let_decls(
        t: &mut TermM<'_>,
        ctx: &Context,
        class_name: Name,
        arg_names: LArray<Name>,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        Ok(stx(super::mk_local_instance_let_decls(
            meta(t),
            ctx,
            &class_name,
            &names(&arg_names),
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkLet", boxed)]
    pub fn mk_let(
        t: &mut TermM<'_>,
        let_decls: &LArray<lean_types::init::prelude::TSyntax>,
        body: lean_types::init::prelude::TSyntax,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let decls: Vec<Syntax> = let_decls.iter().cloned().map(raw).collect();
        Ok(tstx(super::mk_let(meta(t), &decls, raw(body))))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkInstanceCmds", boxed)]
    pub fn mk_instance_cmds(
        t: &mut TermM<'_>,
        ctx: &Context,
        class_name: Name,
        type_names: &LArray<Name>,
        use_anon_ctor: bool,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        Ok(stx(super::mk_instance_cmds(
            t,
            ctx,
            &class_name,
            &names(type_names),
            use_anon_ctor,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkDiscr", boxed, red_arg(x0, x5 borrowed, void), red_arg_boxed)]
    pub fn mk_discr(
        t: &mut TermM<'_>,
        var_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        Ok(tstx(super::mk_discr(meta(t), &var_name)))
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkHeader", boxed)]
    pub fn mk_header(
        t: &mut TermM<'_>,
        class_name: Name,
        arity: &lean_obj::Nat,
        ind_val: InductiveVal,
    ) -> MetaResult<Header> {
        crate::tactic::init_ports();
        super::mk_header(meta(t), &class_name, nat(arity), &ind_val)
    }

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkDiscrs", boxed)]
    pub fn mk_discrs(
        t: &mut TermM<'_>,
        header: Header,
        ind_val: InductiveVal,
    ) -> MetaResult<LArray<lean_types::init::prelude::TSyntax>> {
        crate::tactic::init_ports();
        Ok(stx(super::mk_discrs(meta(t), &header, &ind_val)))
    }
}

/// `CommandElabM` steps of the deriving handlers.
pub(crate) mod cmd {
    use crate::meta::imports::MetaResult;
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Obj, Value};
    use lean_types::init::prelude::{Name, Syntax};
    use lean_types::lean::elab::command::StateApi;
    use lean_types::monad::{CommandM, TermFamily, TermM};

    fn env(c: &CommandM<'_>) -> lean_types::lean::environment::LeanEnvironment {
        c.with_state(|s| s.env().clone())
    }

    /// `declNames.allM isInductive`.
    pub fn all_inductive(c: &CommandM<'_>, names: &[Name]) -> bool {
        let env = env(c);
        names
            .iter()
            .all(|n| crate::env::monad_env::is_inductive_core(env.clone(), n.clone()))
    }

    /// `liftTermElabM x`: `x` gets the Lean values `caps` (the closure's captures, spec 003 FR13).
    pub fn lift_term<R: Value>(
        c: &mut lean_types::monad::CommandM<'_>,
        caps: Vec<lean_obj::Obj>,
        x: impl Fn(&mut TermM<'_>, &[lean_obj::Obj]) -> MetaResult<R> + Send + Sync + 'static,
    ) -> MetaResult<R> {
        let k = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, move |t, c, _| {
            x(t, c).map(|r| r.into_obj()).map_err(|e| e.into_obj())
        });
        crate::elab::command::lift_term_elab_m(c, k.into_obj()).map(R::from_obj)
    }

    /// `· matches `(Parser.Term.attrInstance| expose)`.
    fn is_expose_attr(a: &Syntax) -> bool {
        use crate::tactic::syntax;
        use lean_types::init::prelude::SyntaxView;
        let kinds = super::expose_kinds();
        if !syntax::is_node_of(a, &kinds.0, 2) {
            return false;
        }
        let k = syntax::arg(a, 0);
        if !syntax::is_node_of(&k, &kinds.1, 1)
            || !syntax::is_node_of(&syntax::arg(&k, 0), syntax::null_kind(), 0)
        {
            return false;
        }
        let s = syntax::arg(a, 1);
        if !syntax::is_node_of(&s, &kinds.2, 2)
            || !syntax::is_node_of(&syntax::arg(&s, 1), syntax::null_kind(), 0)
        {
            return false;
        }
        match syntax::arg(&s, 0).view() {
            SyntaxView::Ident { val, .. } => crate::tactic::calls::name_beq(
                &slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
                &kinds.3,
            ),
            _ => false,
        }
    }

    /// `withoutExposeFromCtors typeName cont` (Lean/Elab/Deriving/Util.lean): `cont` without the
    /// scope's `[expose]` attributes when the type has private constructors (an error when the
    /// type itself is public and `@[expose]` was asked for).
    pub fn without_expose_from_ctors<R: Value>(
        c: &mut lean_types::monad::CommandM<'_>,
        type_name: &Name,
        cont: impl Fn(&mut CommandM<'_>) -> MetaResult<R> + 'static,
    ) -> MetaResult<R> {
        use lean_types::lean::declaration::InductiveValApi;
        use lean_types::lean::elab::command::scope::ScopeApi;
        use lean_types::prelude::*;
        let ind_val = super::get_const_info_induct_cmd(c, &type_name)?;
        let mut type_infos = Vec::new();
        for n in ind_val.all().iter() {
            type_infos.push(super::get_const_info_induct_cmd(c, n)?);
        }
        let private_ctors = type_infos.iter().any(|i| {
            i.ctors()
                .iter()
                .any(crate::core::private_name::is_private_name)
        });
        if !private_ctors {
            return cont(c);
        }
        let scopes = c.with_state(|s| s.scopes().clone());
        if !crate::core::private_name::is_private_name(type_name) {
            // `getScope`: `scopes.head!`
            // (The default scope of an empty list has no attributes.)
            let has_expose = match scopes.iter().next() {
                Some(sc) => sc
                    .attrs()
                    .iter()
                    .any(|a| is_expose_attr(&Syntax::from_obj(a.clone().into_obj()))),
                None => {
                    crate::tactic::calls::lean_panic(
                        "PANIC at List.head! Init.Data.List.BasicAux:80:12: empty list",
                    );
                    false
                }
            };
            if has_expose {
                let e = crate::elab::command::throw_error_spec(
                    c,
                    crate::m!(
                        "cannot use `deriving ... @[expose]` with `",
                        crate::data::vocab::message_format::of_const_name_port(
                            type_name.clone(),
                            false
                        ),
                        "` as it has one or more private constructors"
                    ),
                )
                .err()
                .expect("throwError throws");
                return Err(e);
            }
        }
        // `withScope (fun sc => { sc with attrs := sc.attrs.filter (!· matches ...) }) cont`
        let lean_types::containers::ListView::Cons { head: h, tail: t } = scopes.view() else {
            return cont(c);
        };
        let attrs: Vec<lean_types::init::prelude::TSyntax> = h
            .attrs()
            .iter()
            .filter(|a| !is_expose_attr(&Syntax::from_obj((*a).clone().into_obj())))
            .cloned()
            .collect();
        let h2 = h.clone().with_attrs(lean_types::List::from_vec(attrs));
        let (h, t) = (h.clone(), t.clone());
        c.state()
            .update(|s| s.with_scopes(lean_types::List::cons(h2, t.clone())));
        let r = cont(c);
        c.state()
            .update(|s| s.with_scopes(lean_types::List::cons(h, t)));
        r
    }

    /// `withExporting x isExporting` at `CommandElabM` (Lean/Environment.lean): `x` with the
    /// environment's exporting flag set, restored afterwards; nothing changes outside a module
    /// or when the flag already has that value.
    pub fn with_exporting<R>(
        c: &mut lean_types::monad::CommandM<'_>,
        is_exporting: bool,
        x: impl FnOnce(&mut CommandM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        use lean_types::lean::environment::{EnvironmentHeaderApi, LeanEnvironmentApi};
        let e = env(c);
        let old = e.is_exporting();
        if !crate::env::environment::header(&e).is_module() || old == is_exporting {
            return x(c);
        }
        let set = |c: &mut CommandM<'_>, b: bool| {
            c.state().update(|s| {
                let e = s.env().clone();
                s.with_env(crate::env::environment::set_exporting(e, b))
            })
        };
        set(c, is_exporting);
        let r = x(c);
        set(c, old);
        r
    }

    /// `cmds.forM elabCommand`.
    pub fn elab_commands(c: &mut CommandM<'_>, cmds: &LArray<Syntax>) -> MetaResult<()> {
        for cmd in cmds.iter() {
            crate::elab::command::elab_command(c, cmd.clone())?;
        }
        Ok(())
    }

    /// `()` as a closure result.
    pub fn unit() -> Obj {
        Obj::boxed(0)
    }

    /// `withoutExposeFromCtors declName do let cmds ← liftTermElabM (mk declName); cmds.forM elabCommand`.
    pub fn derive_each(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_name: &Name,
        mk: fn(&mut TermM<'_>, &Name) -> MetaResult<Vec<Syntax>>,
    ) -> MetaResult<()> {
        let n = decl_name.clone();
        without_expose_from_ctors(c, decl_name, move |c| {
            let cmds = lift_term(c, vec![n.clone().into_obj()], move |t, caps| {
                Ok(LArray::from_vec(mk(t, Name::cast_ref(&caps[0]))?))
            })?;
            elab_commands(c, &cmds)?;
            Ok(unit())
        })
        .map(drop)
    }

    /// `withoutExposeFromCtorsAll typeNames cont`: `cont` under `withoutExposeFromCtors` for each of
    /// `typeNames` (`typeNames.foldr withoutExposeFromCtors cont`).
    pub fn without_expose_from_ctors_all<R: Value>(
        c: &mut lean_types::monad::CommandM<'_>,
        type_names: &[Name],
        cont: std::rc::Rc<dyn Fn(&mut CommandM<'_>) -> MetaResult<R>>,
    ) -> MetaResult<R> {
        match type_names.split_first() {
            None => cont(c),
            Some((n, rest)) => {
                let rest = rest.to_vec();
                without_expose_from_ctors(c, n, move |c| {
                    without_expose_from_ctors_all(c, &rest, cont.clone())
                })
            }
        }
    }

    /// `groupByMutualBlock declNames`: the inductive type names grouped by mutual block, in the
    /// given order.
    pub fn group_by_mutual_block(
        c: &mut CommandM<'_>,
        decl_names: &[Name],
    ) -> MetaResult<Vec<Vec<Name>>> {
        use lean_types::lean::declaration::InductiveValApi as _;
        use lean_types::prelude::*;
        let mut blocks: Vec<Vec<Name>> = Vec::new();
        // `idxOfBlock`: the index in `blocks` of each block's first type.
        let mut idx_of_block: Vec<(Name, usize)> = Vec::new();
        for n in decl_names {
            let ind_val = super::get_const_info_induct_cmd(c, n)?;
            let head = match ind_val.all().iter().next() {
                Some(h) => h.clone(),
                None => {
                    crate::tactic::calls::lean_panic("head of empty list");
                    crate::tactic::names::anonymous()
                }
            };
            match idx_of_block
                .iter()
                .find(|(h, _)| crate::tactic::calls::name_beq(h, &head))
            {
                Some(&(_, i)) => blocks[i].push(n.clone()),
                None => {
                    idx_of_block.push((head, blocks.len()));
                    blocks.push(vec![n.clone()]);
                }
            }
        }
        Ok(blocks)
    }

    /// `for block in ← liftCoreM <| groupByMutualBlock declNames do withoutExposeFromCtorsAll block
    /// do let cmds ← liftTermElabM (mk block); cmds.forM elabCommand`.
    pub fn derive_blocks(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &[Name],
        mk: fn(&mut TermM<'_>, &[Name]) -> MetaResult<Vec<Syntax>>,
    ) -> MetaResult<()> {
        for block in group_by_mutual_block(c, decl_names)? {
            let names = LArray::from_vec(block.clone());
            let cont: std::rc::Rc<dyn Fn(&mut CommandM<'_>) -> MetaResult<Obj>> =
                std::rc::Rc::new(move |c| {
                    let cmds = lift_term(c, vec![names.clone().into_obj()], move |t, caps| {
                        let names: Vec<Name> =
                            LArray::<Name>::cast_ref(&caps[0]).iter().cloned().collect();
                        Ok(LArray::from_vec(mk(t, &names)?))
                    })?;
                    elab_commands(c, &cmds)?;
                    Ok(unit())
                });
            without_expose_from_ctors_all(c, &block, cont)?;
        }
        Ok(())
    }

    /// `isEnumType declName` (Lean/MonadEnv.lean): an inductive type without parameters or
    /// indices whose constructors have no fields.
    pub fn is_enum_type(c: &CommandM<'_>, decl_name: &Name) -> bool {
        use lean_types::lean::declaration::{
            ConstantInfoView, ConstantValApi, ConstructorValApi, InductiveValApi,
        };
        use lean_types::prelude::*;
        let env = env(c);
        let find = |n: &Name| crate::env::environment::find_q(env.clone(), n.clone(), false);
        let Some(info) = find(decl_name).get().cloned() else {
            return false;
        };
        let ConstantInfoView::InductInfo { val } = info.view() else {
            return false;
        };
        let ty = val.to_constant_val().r#type().clone();
        let is_prop = matches!(crate::data::vocab::expr::is_prop(&ty), true);
        let num_type_formers =
            val.all().iter().count() + crate::tactic::calls::nat_to_usize(val.num_nested());
        if is_prop
            || num_type_formers != 1
            || crate::tactic::calls::nat_to_usize(val.num_indices()) != 0
            || crate::tactic::calls::nat_to_usize(val.num_params()) != 0
            || val.ctors().iter().next().is_none()
            || val.is_rec()
            || val.is_unsafe()
        {
            return false;
        }
        val.ctors()
            .iter()
            .all(|ctor| match find(ctor).get().map(|i| i.view()) {
                Some(ConstantInfoView::CtorInfo { val }) => {
                    crate::tactic::calls::nat_to_usize(val.num_fields()) == 0
                }
                _ => false,
            })
    }
}

/// The kinds `withoutExposeFromCtors` matches (`attrInstance`, `attrKind`, `Attr.simple`) and
/// `expose`.
fn expose_kinds() -> (Name, Name, Name, Name) {
    (
        super::dotted(&["Lean", "Parser", "Term", "attrInstance"]),
        super::dotted(&["Lean", "Parser", "Term", "attrKind"]),
        super::dotted(&["Lean", "Parser", "Attr", "simple"]),
        super::dotted(&["expose"]),
    )
}
