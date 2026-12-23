//! Port of Lean v4.36.0's `Lean.Elab.ConfigEval.Commands` (src/Lean/Elab/ConfigEval/Commands.lean):
//! its `syntax` declarations, as the parser descriptions they define (each `syntax` command's
//! `ParserDescr` constant, as Lean prints it). Elaborators and macros for them live in
//! `ConfigEval.Builtins`.

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi as _, ParserDescr, ParserDescrApi as _};
use slean_base::names::NameLit;

fn konst(s: NameLit) -> ParserDescr {
    ParserDescr::r#const(crate::data::names::of(s))
}
fn unary(f: NameLit, p: ParserDescr) -> ParserDescr {
    ParserDescr::unary(crate::data::names::of(f), p)
}
fn and_then(a: ParserDescr, b: ParserDescr) -> ParserDescr {
    ParserDescr::binary(lean_name!("andthen"), a, b)
}
fn or_else(a: ParserDescr, b: ParserDescr) -> ParserDescr {
    ParserDescr::binary(lean_name!("orelse"), a, b)
}
fn sym(s: &str) -> ParserDescr {
    ParserDescr::symbol(LString::new(s))
}
fn term() -> ParserDescr {
    ParserDescr::cat(lean_name!("term"), Nat::small(0))
}
fn node(kind: &str, p: ParserDescr) -> ParserDescr {
    ParserDescr::node(
        Name::str(lean_name!("Lean.Elab.ConfigEval"), LString::new(kind)),
        Nat::small(1022),
        p,
    )
}
fn antiquot_node(kind: &str, p: ParserDescr) -> ParserDescr {
    ParserDescr::node_with_antiquot(
        LString::new(kind),
        Name::str(lean_name!("Lean.Elab.ConfigEval"), LString::new(kind)),
        p,
    )
}

/// `(visibility)? attrKind "<kw>" term`, the `ensure_eval_*` commands' shape.
fn ensure_command(kind: &str, kw: &str) -> ParserDescr {
    node(
        kind,
        and_then(
            and_then(
                and_then(
                    unary(name!("optional"), konst(name!("visibility"))),
                    konst(name!("attrKind")),
                ),
                sym(kw),
            ),
            term(),
        ),
    )
}

/// `(docComment)? (visibility)? "<kw>" ident ident bracketedBinder* (configEntries)?`, the
/// `declare_*config_elab` commands' shape.
fn declare_command(kind: &str, kw: &str) -> ParserDescr {
    node(
        kind,
        and_then(
            and_then(
                and_then(
                    and_then(
                        and_then(
                            and_then(
                                unary(name!("optional"), konst(name!("docComment"))),
                                unary(name!("optional"), konst(name!("visibility"))),
                            ),
                            sym(kw),
                        ),
                        konst(name!("ident")),
                    ),
                    konst(name!("ident")),
                ),
                unary(name!("many"), konst(name!("bracketedBinder"))),
            ),
            unary(name!("optional"), config_entries()),
        ),
    )
}

/// `ensureEvalTermInstance`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.ensureEvalTermInstance",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn ensure_eval_term_instance() -> ParserDescr {
    ensure_command("ensureEvalTermInstance", "ensure_eval_term_instance ")
}
/// `ensureEvalExprInstance`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.ensureEvalExprInstance",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn ensure_eval_expr_instance() -> ParserDescr {
    ensure_command("ensureEvalExprInstance", "ensure_eval_expr_instance ")
}
/// `ensureEvalTermExprInstances`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.ensureEvalTermExprInstances",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn ensure_eval_term_expr_instances() -> ParserDescr {
    ensure_command(
        "ensureEvalTermExprInstances",
        "ensure_eval_term_expr_instances ",
    )
}
/// `deriveEvalExprUsingMeta`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.deriveEvalExprUsingMeta",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn derive_eval_expr_using_meta() -> ParserDescr {
    ensure_command(
        "deriveEvalExprUsingMeta",
        "derive_eval_expr_instance_using_meta_eval ",
    )
}
/// `configEntryOmit`: `&"omit " ident,+,?`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.configEntryOmit",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn config_entry_omit() -> ParserDescr {
    antiquot_node(
        "configEntryOmit",
        and_then(
            ParserDescr::non_reserved_symbol(LString::new("omit "), false),
            ParserDescr::sep_by1(konst(name!("ident")), LString::new(","), sym(", "), true),
        ),
    )
}
/// `configEntryHandlerKeyPrefix`: `ident (noWs "." noWs "*")?`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.configEntryHandlerKeyPrefix",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn config_entry_handler_key_prefix() -> ParserDescr {
    antiquot_node(
        "configEntryHandlerKeyPrefix",
        and_then(
            konst(name!("ident")),
            unary(
                name!("optional"),
                and_then(
                    and_then(
                        and_then(konst(name!("noWs")), sym(".")),
                        konst(name!("noWs")),
                    ),
                    sym("*"),
                ),
            ),
        ),
    )
}
/// `configEntryHandlerKeyWildcard`: `"*"`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.configEntryHandlerKeyWildcard",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn config_entry_handler_key_wildcard() -> ParserDescr {
    antiquot_node("configEntryHandlerKeyWildcard", sym("*"))
}
/// `configEntryHandlerKey`: `configEntryHandlerKeyPrefix <|> configEntryHandlerKeyWildcard`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.configEntryHandlerKey",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn config_entry_handler_key() -> ParserDescr {
    antiquot_node(
        "configEntryHandlerKey",
        or_else(
            config_entry_handler_key_prefix(),
            config_entry_handler_key_wildcard(),
        ),
    )
}
/// `configEntryHandler`: `&"option " configEntryHandlerKey " := " term`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.configEntryHandler",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn config_entry_handler() -> ParserDescr {
    antiquot_node(
        "configEntryHandler",
        and_then(
            and_then(
                and_then(
                    ParserDescr::non_reserved_symbol(LString::new("option "), false),
                    config_entry_handler_key(),
                ),
                sym(" := "),
            ),
            term(),
        ),
    )
}
/// `configEntry`: `ppGroup(configEntryOmit <|> configEntryHandler)`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.configEntry",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn config_entry() -> ParserDescr {
    antiquot_node(
        "configEntry",
        unary(
            name!("ppGroup"),
            or_else(config_entry_omit(), config_entry_handler()),
        ),
    )
}
/// `configEntries`: `" where" sepByIndentSemicolon(configEntry)`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.configEntries",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn config_entries() -> ParserDescr {
    antiquot_node(
        "configEntries",
        and_then(
            sym(" where"),
            unary(name!("sepByIndentSemicolon"), config_entry()),
        ),
    )
}
/// `defEvalConfigItemCmd`: `(docComment)? (visibility)? attrKind "def_eval_config_item " ident
/// bracketedBinder* " for " ident (configEntries)?`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.defEvalConfigItemCmd",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn def_eval_config_item_cmd() -> ParserDescr {
    node(
        "defEvalConfigItemCmd",
        and_then(
            and_then(
                and_then(
                    and_then(
                        and_then(
                            and_then(
                                and_then(
                                    and_then(
                                        unary(name!("optional"), konst(name!("docComment"))),
                                        unary(name!("optional"), konst(name!("visibility"))),
                                    ),
                                    konst(name!("attrKind")),
                                ),
                                sym("def_eval_config_item "),
                            ),
                            konst(name!("ident")),
                        ),
                        unary(name!("many"), konst(name!("bracketedBinder"))),
                    ),
                    sym(" for "),
                ),
                konst(name!("ident")),
            ),
            unary(name!("optional"), config_entries()),
        ),
    )
}
/// `declareCoreConfigElab`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.declareCoreConfigElab",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn declare_core_config_elab() -> ParserDescr {
    declare_command("declareCoreConfigElab", "declare_core_config_elab")
}
/// `declareTermConfigElab`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.declareTermConfigElab",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn declare_term_config_elab() -> ParserDescr {
    declare_command("declareTermConfigElab", "declare_term_config_elab")
}
/// `declareTacticConfig`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.declareTacticConfig",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn declare_tactic_config() -> ParserDescr {
    declare_command("declareTacticConfig", "declare_config_elab")
}
/// `declareCommandConfig`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.declareCommandConfig",
    module = "Lean.Elab.ConfigEval.Commands"
)]
pub fn declare_command_config() -> ParserDescr {
    declare_command("declareCommandConfig", "declare_command_config_elab")
}
