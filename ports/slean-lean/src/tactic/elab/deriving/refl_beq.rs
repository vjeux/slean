//! Port of Lean v4.36.0's `Lean.Elab.Deriving.ReflBEq` (Lean/Elab/Deriving/ReflBEq.lean): the
//! `ReflBEq` deriving handler's instance command.
//!
//! Not ported yet (the compiled originals run): `mkReflBEqInstance` and
//! `mkReflBEqInstanceHandler` (CommandElabM).

use super::util::{self as u, K_ATTR_KIND, K_DECL_MODIFIERS, K_DECL_SIG, K_DECLARATION};
use super::util::{K_INSTANCE, K_TYPE_SPEC};
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl, mk_c_ident};
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::declaration::InductiveValApi;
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
    K_WHERE_STRUCT_INST = ["Lean", "Parser", "Command", "whereStructInst"];
    K_STRUCT_INST_FIELDS = ["Lean", "Parser", "Term", "structInstFields"];
    K_STRUCT_INST_FIELD = ["Lean", "Parser", "Term", "structInstField"];
    K_STRUCT_INST_LVAL = ["Lean", "Parser", "Term", "structInstLVal"];
    K_STRUCT_INST_FIELD_DEF = ["Lean", "Parser", "Term", "structInstFieldDef"];
    K_BY_TACTIC = ["Lean", "Parser", "Term", "byTactic"];
    K_TACTIC_SEQ = ["Lean", "Parser", "Tactic", "tacticSeq"];
    K_TACTIC_SEQ1_INDENTED = ["Lean", "Parser", "Tactic", "tacticSeq1Indented"];
    K_DERIVING_REFL_EQ = ["DerivingHelpers", "tacticDeriving_ReflEq_tactic"];
    N_BEQ = ["BEq"];
    N_REFL_BEQ = ["ReflBEq"];
    N_RFL = ["rfl"];
    N_TRACE_REFL_BEQ = ["Elab", "Deriving", "reflBEq"];
}

fn mkq(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

/// `by $tac` for a tactic without arguments.
pub(crate) fn by_tactic(q: &Q, kind: &Name, atom: &str) -> Syntax {
    q.node(
        &K_BY_TACTIC,
        vec![
            q.atom("by"),
            q.node(
                &K_TACTIC_SEQ,
                vec![q.node(
                    &K_TACTIC_SEQ1_INDENTED,
                    vec![q.null(vec![q.node_of(kind, vec![q.atom(atom)])])],
                )],
            ),
        ],
    )
}

/// The checks and binders `mk{Refl,Lawful}BEqInstanceCmds` share: the instance's binders and
/// type `$(mkCIdent class) (@T args)`.
pub(crate) fn beq_instance_header(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    class: &Name,
    label: &str,
) -> MetaResult<(Vec<Syntax>, Syntax)> {
    let ind_val = u::get_const_info_induct(m, decl_name)?;
    if ind_val.all().iter().count() > 1 {
        return crate::tactic::meta::tactic::util::throw_error(
            m,
            crate::tactic::calls::string_to_message_data(&format!(
                "Deriving `{label}` for mutual inductives is not supported"
            )),
        );
    }
    if crate::data::vocab::declaration::is_nested(&ind_val) {
        return crate::tactic::meta::tactic::util::throw_error(
            m,
            crate::tactic::calls::string_to_message_data(&format!(
                "Deriving `{label}` for nested inductives is not supported"
            )),
        );
    }
    let arg_names = u::mk_induct_arg_names(m, &ind_val)?;
    let mut binders = u::mk_implicit_binders(m, &arg_names);
    binders.extend(u::mk_inst_implicit_binders(
        m,
        N_BEQ.get(),
        &ind_val,
        &arg_names,
    )?);
    binders.extend(u::mk_inst_implicit_binders(m, class, &ind_val, &arg_names)?);
    let ind_type = u::mk_inductive_app(m, &ind_val, &arg_names);
    let q = mkq(m);
    let ty = q.node(&u::K_APP, vec![mk_c_ident(class), q.null(vec![ind_type])]);
    Ok((binders, ty))
}

/// `instance $binders:implicitBinder* : $type` followed by `rest`.
pub(crate) fn instance_cmd(q: &Q, binders: Vec<Syntax>, ty: Syntax, rest: Syntax) -> Syntax {
    let nulls = |n: usize| (0..n).map(|_| q.null(vec![])).collect::<Vec<_>>();
    q.node(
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
                        vec![q.null(binders), q.node(&K_TYPE_SPEC, vec![q.atom(":"), ty])],
                    ),
                    rest,
                ],
            ),
        ],
    )
}

/// `trace[cls] "\n{cmds}"`.
pub(crate) fn trace_cmds(m: &mut MetaM<'_>, cls: &Name, cmds: &[Syntax]) -> MetaResult<()> {
    crate::core::rt::trace::trace(m, cls, || {
        let items = cmds
            .iter()
            .map(crate::core::rt::message::of_syntax)
            .collect();
        crate::m!(
            "\n",
            crate::core::rt::message::of_list(lean_types::List::from_vec(items))
        )
    })
}

/// `mkReflBEqInstanceCmds declName`: `instance … : ReflBEq (@T …) where rfl := by
/// deriving_ReflEq_tactic`.
pub fn mk_refl_beq_instance_cmds(t: &mut TermM<'_>, decl_name: &Name) -> MetaResult<Vec<Syntax>> {
    let m: &mut MetaM<'_> = t.inner_mut();
    let (binders, ty) = beq_instance_header(m, decl_name, N_REFL_BEQ.get(), "ReflBEq")?;
    let q = mkq(m);
    let field = q.node(
        &K_STRUCT_INST_FIELD,
        vec![
            q.node(
                &K_STRUCT_INST_LVAL,
                vec![
                    q.ident("rfl", N_RFL.get(), vec![decl(N_RFL.get())]),
                    q.null(vec![]),
                ],
            ),
            q.null(vec![
                q.null(vec![]),
                q.null(vec![]),
                q.node(
                    &K_STRUCT_INST_FIELD_DEF,
                    vec![
                        q.atom(":="),
                        q.null(vec![]),
                        by_tactic(&q, K_DERIVING_REFL_EQ.get(), "deriving_ReflEq_tactic"),
                    ],
                ),
            ]),
        ],
    );
    let rest = q.node(
        &K_WHERE_STRUCT_INST,
        vec![
            q.atom("where"),
            q.node(&K_STRUCT_INST_FIELDS, vec![q.null(vec![field])]),
            q.null(vec![]),
        ],
    );
    let cmds = vec![instance_cmd(&q, binders, ty, rest)];
    trace_cmds(m, N_TRACE_REFL_BEQ.get(), &cmds)?;
    Ok(cmds)
}

/// `mkReflBEqInstance declName`.
pub fn mk_refl_beq_instance(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_name: &Name,
) -> MetaResult<()> {
    super::util::cmd::derive_each(c, decl_name, mk_refl_beq_instance_cmds)
}

/// `mkReflBEqInstanceHandler declNames`.
pub fn mk_refl_beq_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    for n in decl_names {
        mk_refl_beq_instance(c, n)?;
    }
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ReflBEq.0.Lean.Elab.Deriving.ReflBEq.mkReflBEqInstanceHandler",
        boxed
    )]
    pub fn mk_refl_beq_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_refl_beq_instance_handler(c, &names)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ReflBEq.0.Lean.Elab.Deriving.ReflBEq.mkReflBEqInstance",
        boxed
    )]
    pub fn mk_refl_beq_instance(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_name: Name,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_refl_beq_instance(c, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.ReflBEq.0.Lean.Elab.Deriving.ReflBEq.mkReflBEqInstanceCmds",
        boxed
    )]
    pub fn mk_refl_beq_instance_cmds(
        t: &mut TermM<'_>,
        decl_name: Name,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_refl_beq_instance_cmds(
            t, &decl_name,
        )?))
    }
}
