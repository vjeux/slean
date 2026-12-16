//! Port of Lean v4.36.0's `src/Lean/Elab/AuxDef.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the `aux_def` command, a `meta def` under a generated unique name built from the
//! suggested identifiers and the main module. Its syntax quotation is rebuilt node by node as the
//! compiled quotation builds it (atoms and nodes at the command's synthetic position, the
//! antiquoted user syntax as is). Module handed to meta-match by frontend (Dec 11).

use crate::elab::quot::{Quot, name};
use lean_obj::{LString, LeanLazy, Nat};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::command::scope::ScopeApi;
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type CommandResult<T> = Result<T, Exception>;

macro_rules! names {
    ($($id:ident = [$($p:literal),*];)*) => {$(
        static $id: LeanLazy<Name> = LeanLazy::new(|| name(&[$($p),*]));
    )*};
}
names! {
    AUX_DEF = ["Lean", "Elab", "Command", "aux_def"];
    DOC_COMMENT = ["Lean", "Parser", "Command", "docComment"];
    ATTRIBUTES = ["Lean", "Parser", "Term", "attributes"];
    DECLARATION = ["Lean", "Parser", "Command", "declaration"];
    DECL_MODIFIERS = ["Lean", "Parser", "Command", "declModifiers"];
    META = ["Lean", "Parser", "Command", "meta"];
    DEFINITION = ["Lean", "Parser", "Command", "definition"];
    DECL_ID = ["Lean", "Parser", "Command", "declId"];
    OPT_DECL_SIG = ["Lean", "Parser", "Command", "optDeclSig"];
    TYPE_SPEC = ["Lean", "Parser", "Term", "typeSpec"];
    DECL_VAL_SIMPLE = ["Lean", "Parser", "Command", "declValSimple"];
    TERMINATION_SUFFIX = ["Lean", "Parser", "Termination", "suffix"];
    AUX_PREFIX = ["_aux"];
    UNDERSCORE = ["_"];
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

/// `$[$x:kind]?`: none for an absent optional, the child when it is of `kind`, else the
/// pattern fails.
fn optional_of_kind(stx: &Syntax, kind: &Name) -> Option<Option<Syntax>> {
    if crate::elab::quot::is_none(stx) {
        return Some(None);
    }
    if !slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(1)) {
        return None;
    }
    let x = arg(stx, 0);
    if slean_init::core_data::init::prelude::syntax_is_of_kind(x.clone(), kind) {
        Some(Some(x))
    } else {
        None
    }
}

/// `elabAuxDef stx`.
pub fn elab_aux_def(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    // version-diff 4.36..4.37 (V4_37): v4.37 moves the name into mkAuxDefName, the same name.
    let unsupported = || Err(crate::elab::exception::unsupported_syntax_exception());
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), AUX_DEF.get()) {
        return unsupported();
    }
    let Some(doc_q) = optional_of_kind(&arg(&stx, 0), DOC_COMMENT.get()) else {
        return unsupported();
    };
    let Some(attrs_q) = optional_of_kind(&arg(&stx, 1), ATTRIBUTES.get()) else {
        return unsupported();
    };
    let vis = arg(&stx, 2);
    let suggestion = slean_init::core_data::init::prelude::syntax_get_args(&arg(&stx, 4));
    let ty = arg(&stx, 6);
    let body = arg(&stx, 8);
    // `suggestion.map (·.getId.eraseMacroScopes) |>.foldl (· ++ ·) Name.anonymous`
    let id = suggestion
        .iter()
        .map(|s| {
            slean_init::core_data::init::prelude::name_erase_macro_scopes(
                &slean_init::core_data::init::prelude::syntax_get_id(s),
            )
        })
        .fold(Name::anonymous(), |a, b| {
            slean_init::core_data::init::prelude::name_append(a, b)
        });
    let main_module = crate::elab::command::get_main_module(m)?;
    let id = slean_init::core_data::init::prelude::name_append(
        slean_init::core_data::init::prelude::name_append(
            slean_init::core_data::init::prelude::name_append(
                AUX_PREFIX.get().clone(),
                main_module.clone(),
            ),
            UNDERSCORE.get().clone(),
        ),
        id,
    );
    // `String.intercalate "_" <| id.components.map (·.toString (escape := false))`
    let parts: Vec<String> = crate::data::data::name::components(id)
        .iter()
        .map(|c| {
            slean_init::core_data::init::data::to_string::name::name_to_string(c.clone(), false)
                .as_str()
                .to_owned()
        })
        .collect();
    let id = parts.join("_");
    let ns = crate::elab::command::get_scope(m)?.curr_namespace().clone();
    let env = m.with_state(|s| {
        use lean_types::lean::elab::command::StateApi;
        s.env().clone()
    });
    let env = crate::env::environment::set_exporting(env, true);
    let generated = crate::env::core_m_ops::mk_unique_name(
        env,
        crate::env::core_m::decl_name_gen_of_prefix(ns.clone()),
        Name::str(Name::anonymous(), LString::new(&id)),
    );
    let id = slean_init::core_data::init::meta::defs::name_replace_prefix(
        generated.fst().clone(),
        &ns,
        &Name::anonymous(),
    );
    // The quotation, at the command's synthetic position.
    let r = crate::elab::command::get_ref(m)?;
    let scp = crate::elab::command::get_curr_macro_scope(m)?;
    let q = Quot::new(&r, main_module, scp);
    let ident = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(
            &slean_init::core_data::init::prelude::mk_null_node(suggestion),
            id,
            true,
        )
        .into_obj(),
    );
    let modifiers = q.node(
        DECL_MODIFIERS.get().clone(),
        vec![
            q.null(doc_q.into_iter().collect()),
            q.null(attrs_q.into_iter().collect()),
            q.null(vec![vis]),
            q.null(vec![]),
            q.null(vec![q.node(META.get().clone(), vec![q.atom("meta")])]),
            q.null(vec![]),
            q.null(vec![]),
        ],
    );
    let definition = q.node(
        DEFINITION.get().clone(),
        vec![
            q.atom("def"),
            q.node(DECL_ID.get().clone(), vec![ident, q.null(vec![])]),
            q.node(
                OPT_DECL_SIG.get().clone(),
                vec![
                    q.null(vec![]),
                    q.null(vec![q.node(TYPE_SPEC.get().clone(), vec![q.atom(":"), ty])]),
                ],
            ),
            q.node(
                DECL_VAL_SIMPLE.get().clone(),
                vec![
                    q.atom(":="),
                    body,
                    q.node(
                        TERMINATION_SUFFIX.get().clone(),
                        vec![q.null(vec![]), q.null(vec![])],
                    ),
                    q.null(vec![]),
                ],
            ),
            q.null(vec![]),
        ],
    );
    let decl = q.node(DECLARATION.get().clone(), vec![modifiers, definition]);
    crate::elab::command::elab_command(m, decl)
}

/// The entries at their compiled signatures.
pub mod entries {
    use super::*;

    /// `elabAuxDef stx` (a `CommandElab`).
    #[lean_obj::builtin_command_elab(
        "Lean.Elab.Command.aux_def",
        decl = "Lean.Elab.Command.elabAuxDef",
        lean_src = "Lean/Elab/AuxDef.lean:21",
        range = "21:0-33:31",
        selection = "21:4-21:14"
    )]
    pub fn elab_aux_def(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
        super::elab_aux_def(m, stx)
    }
}
