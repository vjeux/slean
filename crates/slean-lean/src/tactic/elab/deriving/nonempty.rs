//! Port of Lean v4.36.0's `Lean.Elab.Deriving.Nonempty` (Lean/Elab/Deriving/Nonempty.lean): the
//! `Nonempty` deriving handler's instance command.
//!
//! Not ported yet (the compiled original runs): `mkNonemptyInstanceHandler` (CommandElabM).

use super::util::{self as u, K_APP, K_ATTR_KIND, K_DECL_MODIFIERS, K_DECL_SIG, K_DECLARATION};
use super::util::{K_DECL_VAL_SIMPLE, K_EXPLICIT, K_IMPLICIT_BINDER, K_INST_BINDER, K_INSTANCE};
use super::util::{K_TERMINATION_SUFFIX, K_TYPE_SPEC};
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl, mk_c_ident, mk_ident};
use lean_obj::LeanStatic;
use lean_obj::Value as _;
use lean_types::init::prelude::{Name, Preresolved, PreresolvedApi, Syntax};
use lean_types::lean::declaration::{ConstantValApi, InductiveValApi};
use lean_types::lean::expr::ExprView;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;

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
    K_SEQ_FOCUS = ["Lean", "Parser", "Tactic", "tactic_<;>_"];
    K_APPLY = ["Lean", "Parser", "Tactic", "apply"];
    K_EXACT = ["Lean", "Parser", "Tactic", "exact"];
    K_CONSTRUCTOR = ["Lean", "Parser", "Tactic", "constructor"];
    K_OPT_CONFIG = ["Lean", "Parser", "Tactic", "optConfig"];
    K_FIRST = ["Lean", "Parser", "Tactic", "first"];
    K_TACTIC_SEQ = ["Lean", "Parser", "Tactic", "tacticSeq"];
    K_TACTIC_SEQ1_INDENTED = ["Lean", "Parser", "Tactic", "tacticSeq1Indented"];
    K_GROUP = ["group"];
    K_BY_TACTIC = ["Lean", "Parser", "Term", "byTactic"];
    K_IN = ["Lean", "Parser", "Command", "in"];
    K_VARIABLE = ["Lean", "Parser", "Command", "variable"];
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    N_NONEMPTY = ["Nonempty"];
    N_CLASSICAL_OF_NONEMPTY = ["Classical", "ofNonempty"];
    NS_DERIVING = ["Lean", "Elab", "Deriving"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    NS_ELAB_TERM = ["Lean", "Elab", "Term"];
    NS_PARSER = ["Lean", "Parser"];
    NS_META = ["Lean", "Meta"];
    NS_ELAB_COMMAND = ["Lean", "Elab", "Command"];
}

fn mkq(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

fn nonempty_ident(q: &Q) -> Syntax {
    q.ident(
        "Nonempty",
        N_NONEMPTY.get(),
        vec![
            decl(N_NONEMPTY.get()),
            Preresolved::namespace(N_NONEMPTY.get().clone()),
        ],
    )
}

/// `mkNonemptyInstance declName`: `variable {params}… [Nonempty α]… in instance : Nonempty (@T
/// params) := by constructor; first | apply @C <;> exact Classical.ofNonempty …`.
pub fn mk_nonempty_instance(t: &mut TermM<'_>, decl_name: &Name) -> MetaResult<Syntax> {
    let m: &mut MetaM<'_> = t.inner_mut();
    let ind_val = u::get_const_info_induct(m, decl_name)?;
    let ty = ind_val.to_constant_val().r#type().clone();
    let ctors: Vec<Name> = ind_val.ctors().iter().cloned().collect();
    m.forall_telescope_reducing(ty, false, false, |m, params_indices, _| {
        let mut ind_args = Vec::new();
        let mut binders = Vec::new();
        for x in params_indices {
            let decl = m.get_fvar_local_decl(x)?;
            let user = crate::data::vocab::local_context::user_name(&decl);
            let base = slean_init::core_data::init::prelude::name_erase_macro_scopes(&user);
            let arg = mk_ident(&crate::env::core_m_ops::mk_fresh_user_name(
                m.inner_mut(),
                base,
            )?);
            ind_args.push(arg.clone());
            let q = mkq(m);
            binders.push(q.node(
                &K_IMPLICIT_BINDER,
                vec![
                    q.atom("{"),
                    q.null(vec![arg.clone()]),
                    q.null(vec![]),
                    q.atom("}"),
                ],
            ));
            let x_ty = m.infer_type(x.clone())?;
            let x_ty = m.whnf(x_ty)?;
            if let ExprView::Sort { u } = x_ty.view() {
                let u = u.clone();
                if crate::meta::dec_level::exports::dec_level_q(m, u)?
                    .get()
                    .is_some()
                {
                    let q = mkq(m);
                    let app = q.node(&K_APP, vec![nonempty_ident(&q), q.null(vec![arg.clone()])]);
                    binders.push(q.node(
                        &K_INST_BINDER,
                        vec![q.atom("["), q.null(vec![]), app, q.atom("]")],
                    ));
                }
            }
        }
        let ctor_tacs: Vec<Syntax> = ctors
            .iter()
            .map(|c| {
                let q = mkq(m);
                q.node(
                    &K_SEQ_FOCUS,
                    vec![
                        q.node(
                            &K_APPLY,
                            vec![
                                q.atom("apply"),
                                q.node(&K_EXPLICIT, vec![q.atom("@"), mk_c_ident(c)]),
                            ],
                        ),
                        q.atom("<;>"),
                        q.node(
                            &K_EXACT,
                            vec![
                                q.atom("exact"),
                                q.ident(
                                    "Classical.ofNonempty",
                                    N_CLASSICAL_OF_NONEMPTY.get(),
                                    vec![decl(N_CLASSICAL_OF_NONEMPTY.get())],
                                ),
                            ],
                        ),
                    ],
                )
            })
            .collect();
        let q = mkq(m);
        let seq = |tac: Syntax| {
            q.node(
                &K_TACTIC_SEQ,
                vec![q.node(&K_TACTIC_SEQ1_INDENTED, vec![q.null(vec![tac])])],
            )
        };
        let alts: Vec<Syntax> = ctor_tacs
            .into_iter()
            .map(|tac| q.node(&K_GROUP, vec![q.atom("|"), seq(tac)]))
            .collect();
        let lparen = q.node(
            &K_HYGIENIC_LPAREN,
            vec![
                q.atom("("),
                q.hygiene_info(
                    &K_HYGIENE_INFO,
                    &[
                        NS_DERIVING.get().clone(),
                        NS_PARSER_TERM.get().clone(),
                        NS_ELAB_TERM.get().clone(),
                        NS_PARSER.get().clone(),
                        NS_META.get().clone(),
                        NS_ELAB_COMMAND.get().clone(),
                    ],
                ),
            ],
        );
        let ind_app = q.node(
            &K_APP,
            vec![
                q.node(&K_EXPLICIT, vec![q.atom("@"), mk_c_ident(decl_name)]),
                q.null(ind_args),
            ],
        );
        let ty = q.node(
            &K_APP,
            vec![
                nonempty_ident(&q),
                q.null(vec![q.node(&K_PAREN, vec![lparen, ind_app, q.atom(")")])]),
            ],
        );
        let by = q.node(
            &K_BY_TACTIC,
            vec![
                q.atom("by"),
                q.node(
                    &K_TACTIC_SEQ,
                    vec![q.node(
                        &K_TACTIC_SEQ1_INDENTED,
                        vec![q.null(vec![
                            q.node(
                                &K_CONSTRUCTOR,
                                vec![
                                    q.atom("constructor"),
                                    q.node(&K_OPT_CONFIG, vec![q.null(vec![])]),
                                ],
                            ),
                            q.atom(";"),
                            q.node(&K_FIRST, vec![q.atom("first"), q.null(alts)]),
                        ])],
                    )],
                ),
            ],
        );
        let nulls = |n: usize| (0..n).map(|_| q.null(vec![])).collect::<Vec<_>>();
        let instance = q.node(
            &K_DECLARATION,
            vec![
                q.node(&K_DECL_MODIFIERS, nulls(7)),
                q.node(
                    &K_INSTANCE,
                    vec![
                        q.node(&K_ATTR_KIND, vec![q.null(vec![])]),
                        q.atom("instance"),
                        q.null(vec![]),
                        q.null(vec![]),
                        q.node(
                            &K_DECL_SIG,
                            vec![q.null(vec![]), q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])],
                        ),
                        q.node(
                            &K_DECL_VAL_SIMPLE,
                            vec![
                                q.atom(":="),
                                by,
                                q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
                                q.null(vec![]),
                            ],
                        ),
                    ],
                ),
            ],
        );
        Ok(q.node(
            &K_IN,
            vec![
                q.node(
                    &K_VARIABLE,
                    vec![q.null(vec![]), q.atom("variable"), q.null(binders)],
                ),
                q.atom("in"),
                instance,
            ],
        ))
    })
}

/// `mkNonemptyInstanceHandler declNames`.
pub fn mk_nonempty_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    for n in decl_names {
        let n1 = n.clone();
        super::util::cmd::without_expose_from_ctors(c, n, move |c| {
            let cmd = super::util::cmd::lift_term(c, vec![n1.clone().into_obj()], |t, caps| {
                mk_nonempty_instance(t, Name::cast_ref(&caps[0]))
            })?;
            crate::elab::command::elab_command(c, cmd)?;
            Ok(super::util::cmd::unit())
        })?;
    }
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Deriving.mkNonemptyInstanceHandler", boxed)]
    pub fn mk_nonempty_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &lean_obj::LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_nonempty_instance_handler(c, &names)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.Nonempty.0.Lean.Elab.Deriving.mkNonemptyInstance",
        boxed
    )]
    pub fn mk_nonempty_instance(
        t: &mut TermM<'_>,
        decl_name: Name,
    ) -> MetaResult<lean_types::init::prelude::TSyntax> {
        crate::tactic::init_ports();
        let s = super::mk_nonempty_instance(t, &decl_name)?;
        Ok(lean_types::init::prelude::TSyntax::from_obj(
            lean_obj::Value::into_obj(s),
        ))
    }
}
