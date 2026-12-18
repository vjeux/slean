//! Port of Lean v4.37.0's `src/Lean/Elab/AuxDef.lean` (Copyright Microsoft Corporation, Apache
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

/// `mkAuxDefName suggestion`: the name of an auxiliary definition based on `suggestion`, as
/// `aux_def` uses: public and relative to the current namespace.
pub fn mk_aux_def_name(m: &mut CommandM<'_>, suggestion: Name) -> CommandResult<Name> {
    let main_module = crate::elab::command::get_main_module(m)?;
    let id = slean_init::core_data::init::prelude::name_append(
        slean_init::core_data::init::prelude::name_append(
            slean_init::core_data::init::prelude::name_append(
                AUX_PREFIX.get().clone(),
                main_module,
            ),
            UNDERSCORE.get().clone(),
        ),
        suggestion,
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
    // We use a new generator here because we want more control over the name; the default would
    // create a private name that then breaks the `def` declared with it.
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
    Ok(
        slean_init::core_data::init::meta::defs::name_replace_prefix(
            generated.fst().clone(),
            &ns,
            &Name::anonymous(),
        ),
    )
}

/// `elabAuxDef stx`.
pub fn elab_aux_def(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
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
    let id = mk_aux_def_name(m, id)?;
    let main_module = crate::elab::command::get_main_module(m)?;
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
    #[lean_obj::lean_export("Lean.Elab.Command.elabAuxDef", boxed)]
    pub fn elab_aux_def(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
        super::elab_aux_def(m, stx)
    }

    /// `mkAuxDefName suggestion`.
    #[lean_obj::lean_export("Lean.Elab.Command.mkAuxDefName", boxed)]
    pub fn mk_aux_def_name(m: &mut CommandM<'_>, suggestion: Name) -> CommandResult<Name> {
        super::mk_aux_def_name(m, suggestion)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.aux_def", module = "Lean.Elab.AuxDef")] pub c_l_lean_elab_command_aux_def "Lean.Elab.Command.aux_def" = {
        let v221_x_1 = c_l_lean_elab_command_aux_def_closed_38();
        let v219_x_1 = s(":=");
        let v220_x_1 = ctor(5, [v219_x_1.clone()], 0).finish();
        let v216_x_1 = c_l_lean_elab_command_aux_def_closed_38();
        let v212_x_1 = s(":");
        let v213_x_1 = ctor(5, [v212_x_1.clone()], 0).finish();
        let v207_x_1 = s("ident");
        let v207_x_2 = c_l_lean_elab_command_aux_def_closed_14();
        let v207_x_3 = c_l_lean_elab_command_aux_def_closed_13();
        let v207_x_4 = c_l_lean_elab_command_aux_def_closed_0();
        let v208_x_1 = f_l_lean_name_mkstr4(v207_x_4.clone(), v207_x_3.clone(), v207_x_2.clone(), v207_x_1.clone());
        let v209_x_1 = ctor(8, [v208_x_1.clone()], 0).finish();
        let v205_x_1 = s("many1");
        let v209_x_2 = f_l_lean_name_mkstr1(v205_x_1.clone());
        let v210_x_1 = ctor(1, [v209_x_2.clone(), v209_x_1.clone()], 0).finish();
        let v202_x_1 = c_l_lean_elab_command_aux_def_closed_3();
        let v203_x_1 = ctor(5, [v202_x_1.clone()], 0).finish();
        let v199_x_1 = s("visibility");
        let v200_x_1 = f_l_lean_name_mkstr1(v199_x_1.clone());
        let v201_x_1 = ctor(0, [v200_x_1.clone()], 0).finish();
        let v193_x_1 = s("attributes");
        let v193_x_2 = c_l_lean_elab_command_aux_def_closed_14();
        let v193_x_3 = c_l_lean_elab_command_aux_def_closed_13();
        let v193_x_4 = c_l_lean_elab_command_aux_def_closed_0();
        let v194_x_1 = f_l_lean_name_mkstr4(v193_x_4.clone(), v193_x_3.clone(), v193_x_2.clone(), v193_x_1.clone());
        let v195_x_1 = ctor(8, [v194_x_1.clone()], 0).finish();
        let v195_x_2 = c_l_lean_elab_command_aux_def_closed_8();
        let v196_x_1 = ctor(1, [v195_x_2.clone(), v195_x_1.clone()], 0).finish();
        let v189_x_1 = s("docComment");
        let v190_x_1 = f_l_lean_name_mkstr1(v189_x_1.clone());
        let v191_x_1 = ctor(0, [v190_x_1.clone()], 0).finish();
        let v191_x_2 = c_l_lean_elab_command_aux_def_closed_8();
        let v196_x_2 = ctor(1, [v191_x_2.clone(), v191_x_1.clone()], 0).finish();
        let v196_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v201_x_2 = ctor(2, [v196_x_3.clone(), v196_x_2.clone(), v196_x_1.clone()], 0).finish();
        let v201_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v203_x_2 = ctor(2, [v201_x_3.clone(), v201_x_2.clone(), v201_x_1.clone()], 0).finish();
        let v203_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v210_x_2 = ctor(2, [v203_x_3.clone(), v203_x_2.clone(), v203_x_1.clone()], 0).finish();
        let v210_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v213_x_2 = ctor(2, [v210_x_3.clone(), v210_x_2.clone(), v210_x_1.clone()], 0).finish();
        let v213_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v216_x_2 = ctor(2, [v213_x_3.clone(), v213_x_2.clone(), v213_x_1.clone()], 0).finish();
        let v216_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v220_x_2 = ctor(2, [v216_x_3.clone(), v216_x_2.clone(), v216_x_1.clone()], 0).finish();
        let v220_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v221_x_2 = ctor(2, [v220_x_3.clone(), v220_x_2.clone(), v220_x_1.clone()], 0).finish();
        let v221_x_3 = c_l_lean_elab_command_aux_def_closed_6();
        let v222_x_1 = ctor(2, [v221_x_3.clone(), v221_x_2.clone(), v221_x_1.clone()], 0).finish();
        let v222_x_2 = nat(1022);
        let v217_x_1 = c_l_lean_elab_command_aux_def_closed_3();
        let v217_x_2 = s("Command");
        let v217_x_3 = s("Elab");
        let v217_x_4 = c_l_lean_elab_command_aux_def_closed_0();
        let v222_x_3 = f_l_lean_name_mkstr4(v217_x_4.clone(), v217_x_3.clone(), v217_x_2.clone(), v217_x_1.clone());
        ctor(3, [v222_x_3.clone(), v222_x_2.clone(), v222_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_aux_def_closed_0 "Lean.Elab.Command.aux_def._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_aux_def_closed_13 "Lean.Elab.Command.aux_def._closed_13" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_aux_def_closed_14 "Lean.Elab.Command.aux_def._closed_14" = { s("Term") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_aux_def_closed_3 "Lean.Elab.Command.aux_def._closed_3" = { s("aux_def") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_aux_def_closed_38 "Lean.Elab.Command.aux_def._closed_38" = {
        let x_1 = nat(0);
        let v215_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v215_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_aux_def_closed_6 "Lean.Elab.Command.aux_def._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_aux_def_closed_8 "Lean.Elab.Command.aux_def._closed_8" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
