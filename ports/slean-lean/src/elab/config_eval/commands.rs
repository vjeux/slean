//! Port of Lean v4.37.0's `Lean.Elab.ConfigEval.Commands` (src/Lean/Elab/ConfigEval/Commands.lean):
//! its `syntax` declarations, as the parser descriptions they define (each `syntax` command's
//! `ParserDescr` constant, as Lean prints it). Elaborators and macros for them live in
//! `ConfigEval.Builtins`.

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi as _, ParserDescr, ParserDescrApi as _};

fn n(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |p, c| Name::str(p, LString::new(c)))
}
fn konst(s: &str) -> ParserDescr {
    ParserDescr::r#const(n(s))
}
fn unary(f: &str, p: ParserDescr) -> ParserDescr {
    ParserDescr::unary(n(f), p)
}
fn and_then(a: ParserDescr, b: ParserDescr) -> ParserDescr {
    ParserDescr::binary(n("andthen"), a, b)
}
fn or_else(a: ParserDescr, b: ParserDescr) -> ParserDescr {
    ParserDescr::binary(n("orelse"), a, b)
}
fn sym(s: &str) -> ParserDescr {
    ParserDescr::symbol(LString::new(s))
}
fn term() -> ParserDescr {
    ParserDescr::cat(n("term"), Nat::small(0))
}
fn node(kind: &str, p: ParserDescr) -> ParserDescr {
    ParserDescr::node(
        n(&format!("Lean.Elab.ConfigEval.{kind}")),
        Nat::small(1022),
        p,
    )
}
fn antiquot_node(kind: &str, p: ParserDescr) -> ParserDescr {
    ParserDescr::node_with_antiquot(
        LString::new(kind),
        n(&format!("Lean.Elab.ConfigEval.{kind}")),
        p,
    )
}

/// `(visibility)? attrKind "<kw>" term`, the `ensure_eval_*` commands' shape.
fn ensure_command(kind: &str, kw: &str) -> ParserDescr {
    node(
        kind,
        and_then(
            and_then(
                and_then(unary("optional", konst("visibility")), konst("attrKind")),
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
                                unary("optional", konst("docComment")),
                                unary("optional", konst("visibility")),
                            ),
                            sym(kw),
                        ),
                        konst("ident"),
                    ),
                    konst("ident"),
                ),
                unary("many", konst("bracketedBinder")),
            ),
            unary("optional", config_entries()),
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
            ParserDescr::sep_by1(konst("ident"), LString::new(","), sym(", "), true),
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
            konst("ident"),
            unary(
                "optional",
                and_then(
                    and_then(and_then(konst("noWs"), sym(".")), konst("noWs")),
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
            "ppGroup",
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
        and_then(sym(" where"), unary("sepByIndentSemicolon", config_entry())),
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
                                        unary("optional", konst("docComment")),
                                        unary("optional", konst("visibility")),
                                    ),
                                    konst("attrKind"),
                                ),
                                sym("def_eval_config_item "),
                            ),
                            konst("ident"),
                        ),
                        unary("many", konst("bracketedBinder")),
                    ),
                    sym(" for "),
                ),
                konst("ident"),
            ),
            unary("optional", config_entries()),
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
