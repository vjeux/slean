//! Port of Lean v4.36.0's `Lean.Elab.Deriving.LawfulBEq` (Lean/Elab/Deriving/LawfulBEq.lean):
//! the `LawfulBEq` deriving handler's instance command.
//!
//! Not ported yet (the compiled originals run): `mkLawfulBEqInstance` and
//! `mkLawfulBEqInstanceHandler` (CommandElabM).

use super::refl_beq::{beq_instance_header, by_tactic, instance_cmd, trace_cmds};
use super::util::{K_APP, K_DECL_VAL_SIMPLE, K_TERMINATION_SUFFIX};
use crate::meta::imports::MetaResult;
use crate::tactic::quote::{Q, decl};
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::monad::{MetaM, TermM};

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
    K_PAREN = ["Lean", "Parser", "Term", "paren"];
    K_HYGIENIC_LPAREN = ["Lean", "Parser", "Term", "hygienicLParen"];
    K_HYGIENE_INFO = ["hygieneInfo"];
    K_DERIVING_LAWFUL_EQ = ["tacticDeriving_LawfulEq_tactic"];
    N_LAWFUL_BEQ = ["LawfulBEq"];
    N_LAWFUL_BEQ_MK = ["LawfulBEq", "mk"];
    NS_LAWFUL_BEQ = ["Lean", "Elab", "Deriving", "LawfulBEq"];
    NS_PARSER_TACTIC = ["Lean", "Parser", "Tactic"];
    NS_COMPAT = ["Lean", "TSyntax", "Compat"];
    NS_META = ["Lean", "Meta"];
    NS_PARSER_TERM = ["Lean", "Parser", "Term"];
    N_TRACE_LAWFUL_BEQ = ["Elab", "Deriving", "lawfulBEq"];
}

fn mkq(m: &MetaM<'_>) -> Q {
    Q::new(m.inner().ctx())
}

/// `mkLawfulBEqInstanceCmds declName`: `instance … : LawfulBEq (@T …) := LawfulBEq.mk (by
/// deriving_LawfulEq_tactic)`.
pub fn mk_lawful_beq_instance_cmds(t: &mut TermM<'_>, decl_name: &Name) -> MetaResult<Vec<Syntax>> {
    let m: &mut MetaM<'_> = t.inner_mut();
    let (binders, ty) = beq_instance_header(m, decl_name, N_LAWFUL_BEQ.get(), "LawfulBEq")?;
    let q = mkq(m);
    let lparen = q.node(
        &K_HYGIENIC_LPAREN,
        vec![
            q.atom("("),
            q.hygiene_info(
                &K_HYGIENE_INFO,
                &[
                    NS_LAWFUL_BEQ.get().clone(),
                    NS_PARSER_TACTIC.get().clone(),
                    NS_COMPAT.get().clone(),
                    NS_META.get().clone(),
                    NS_PARSER_TERM.get().clone(),
                ],
            ),
        ],
    );
    let by = by_tactic(&q, K_DERIVING_LAWFUL_EQ.get(), "deriving_LawfulEq_tactic");
    let val = q.node(
        &K_APP,
        vec![
            q.ident(
                "LawfulBEq.mk",
                N_LAWFUL_BEQ_MK.get(),
                vec![decl(N_LAWFUL_BEQ_MK.get())],
            ),
            q.null(vec![q.node(&K_PAREN, vec![lparen, by, q.atom(")")])]),
        ],
    );
    let rest = q.node(
        &K_DECL_VAL_SIMPLE,
        vec![
            q.atom(":="),
            val,
            q.node(&K_TERMINATION_SUFFIX, vec![q.null(vec![]), q.null(vec![])]),
            q.null(vec![]),
        ],
    );
    let cmds = vec![instance_cmd(&q, binders, ty, rest)];
    trace_cmds(m, N_TRACE_LAWFUL_BEQ.get(), &cmds)?;
    Ok(cmds)
}

/// `mkLawfulBEqInstance declName`.
pub fn mk_lawful_beq_instance(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_name: &Name,
) -> MetaResult<()> {
    super::util::cmd::derive_each(c, decl_name, mk_lawful_beq_instance_cmds)
}

/// `mkLawfulBEqInstanceHandler declNames`.
pub fn mk_lawful_beq_instance_handler(
    c: &mut lean_types::monad::CommandM<'_>,
    decl_names: &[Name],
) -> MetaResult<bool> {
    if !super::util::cmd::all_inductive(c, decl_names) {
        return Ok(false);
    }
    for n in decl_names {
        mk_lawful_beq_instance(c, n)?;
    }
    Ok(true)
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.LawfulBEq.0.Lean.Elab.Deriving.LawfulBEq.mkLawfulBEqInstanceHandler",
        boxed
    )]
    pub fn mk_lawful_beq_instance_handler(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_names: &LArray<Name>,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let names: Vec<Name> = decl_names.iter().cloned().collect();
        super::mk_lawful_beq_instance_handler(c, &names)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.LawfulBEq.0.Lean.Elab.Deriving.LawfulBEq.mkLawfulBEqInstance",
        boxed
    )]
    pub fn mk_lawful_beq_instance(
        c: &mut lean_types::monad::CommandM<'_>,
        decl_name: Name,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::mk_lawful_beq_instance(c, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Deriving.LawfulBEq.0.Lean.Elab.Deriving.LawfulBEq.mkLawfulBEqInstanceCmds",
        boxed
    )]
    pub fn mk_lawful_beq_instance_cmds(
        t: &mut TermM<'_>,
        decl_name: Name,
    ) -> MetaResult<LArray<Syntax>> {
        crate::tactic::init_ports();
        Ok(LArray::from_vec(super::mk_lawful_beq_instance_cmds(
            t, &decl_name,
        )?))
    }
}
