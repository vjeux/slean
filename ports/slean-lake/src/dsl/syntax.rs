//! Port of Lake's `Lake.DSL.Syntax` (`src/lake/Lake/DSL/Syntax.lean`): the syntax of
//! `lakefile.lean` declarations, its `syntax` declarations as parser descriptions (from the
//! compiled closed constants, `cargo xtask abi-gen --ir-resolve Lake.DSL.Syntax "" --rust`).
//! The `Coe` instances into `Command` stay the original's. Lake code is not under a heartbeat
//! budget.

#![forbid(unsafe_code)]

use super::decl_util::pd;
use super::decl_util::{decl_val_do, ident_or_str, opt_config, simple_binder};
use lean_types::init::prelude::ParserDescr;

/// `Lake.DSL.depSpec`.
#[lean_obj::lean_export("Lake.DSL.depSpec", module = "Lake.DSL.Syntax")]
pub fn dep_spec() -> ParserDescr {
    pd::node_aq(
        "depSpec",
        name!("Lake.DSL.depSpec"),
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::node_aq(
                        "depName",
                        name!("Lake.DSL.depName"),
                        pd::and_then(
                            pd::optional(pd::unary(
                                name!("atomic"),
                                pd::and_then(pd::constant(name!("str")), pd::symbol(" / ")),
                            )),
                            ident_or_str(),
                        ),
                    ),
                    pd::optional(pd::node_aq(
                        "verClause",
                        name!("Lake.DSL.verClause"),
                        pd::and_then(
                            pd::symbol(" @ "),
                            pd::node_aq(
                                "verSpec",
                                name!("Lake.DSL.verSpec"),
                                pd::and_then(
                                    pd::optional(pd::non_reserved_symbol("git ", false)),
                                    pd::cat(name!("term"), 1024),
                                ),
                            ),
                        ),
                    )),
                ),
                pd::optional(pd::node_aq(
                    "fromClause",
                    name!("Lake.DSL.fromClause"),
                    pd::and_then(
                        pd::symbol(" from "),
                        pd::node_aq(
                            "fromSource",
                            name!("Lake.DSL.fromSource"),
                            pd::or_else(
                                pd::node_aq(
                                    "fromGit",
                                    name!("Lake.DSL.fromGit"),
                                    pd::and_then(
                                        pd::and_then(
                                            pd::and_then(
                                                pd::non_reserved_symbol("git ", false),
                                                pd::cat(name!("term"), 1024),
                                            ),
                                            pd::optional(pd::and_then(
                                                pd::symbol("@"),
                                                pd::cat(name!("term"), 1024),
                                            )),
                                        ),
                                        pd::optional(pd::and_then(
                                            pd::symbol("/"),
                                            pd::cat(name!("term"), 0),
                                        )),
                                    ),
                                ),
                                pd::node_aq(
                                    "fromPath",
                                    name!("Lake.DSL.fromPath"),
                                    pd::and_then(
                                        pd::optional(pd::non_reserved_symbol("copy ", false)),
                                        pd::cat(name!("term"), 0),
                                    ),
                                ),
                            ),
                        ),
                    ),
                )),
            ),
            pd::optional(pd::node_aq(
                "withClause",
                name!("Lake.DSL.withClause"),
                pd::and_then(pd::symbol(" with "), pd::cat(name!("term"), 0)),
            )),
        ),
    )
}

/// `Lake.DSL.fromClause`.
#[lean_obj::lean_export("Lake.DSL.fromClause", module = "Lake.DSL.Syntax")]
pub fn from_clause() -> ParserDescr {
    pd::node_aq(
        "fromClause",
        name!("Lake.DSL.fromClause"),
        pd::and_then(
            pd::symbol(" from "),
            pd::node_aq(
                "fromSource",
                name!("Lake.DSL.fromSource"),
                pd::or_else(
                    pd::node_aq(
                        "fromGit",
                        name!("Lake.DSL.fromGit"),
                        pd::and_then(
                            pd::and_then(
                                pd::and_then(
                                    pd::non_reserved_symbol("git ", false),
                                    pd::cat(name!("term"), 1024),
                                ),
                                pd::optional(pd::and_then(
                                    pd::symbol("@"),
                                    pd::cat(name!("term"), 1024),
                                )),
                            ),
                            pd::optional(pd::and_then(pd::symbol("/"), pd::cat(name!("term"), 0))),
                        ),
                    ),
                    pd::node_aq(
                        "fromPath",
                        name!("Lake.DSL.fromPath"),
                        pd::and_then(
                            pd::optional(pd::non_reserved_symbol("copy ", false)),
                            pd::cat(name!("term"), 0),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.runIO`.
#[lean_obj::lean_export("Lake.DSL.runIO", module = "Lake.DSL.Syntax")]
pub fn run_io() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.runIO"),
        1022,
        pd::and_then(pd::symbol("run_io "), pd::constant(name!("doSeq"))),
    )
}

/// `Lake.DSL.leanExeCommand`.
#[lean_obj::lean_export("Lake.DSL.leanExeCommand", module = "Lake.DSL.Syntax")]
pub fn lean_exe_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.leanExeCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::optional(pd::constant(name!("docComment"))),
                        pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                    ),
                    pd::symbol("lean_exe "),
                ),
                pd::optional(ident_or_str()),
            ),
            opt_config(),
        ),
    )
}

/// `Lake.DSL.requireDecl`.
#[lean_obj::lean_export("Lake.DSL.requireDecl", module = "Lake.DSL.Syntax")]
pub fn require_decl() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.requireDecl"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::optional(pd::constant(name!("docComment"))),
                pd::symbol("require "),
            ),
            pd::node_aq(
                "depSpec",
                name!("Lake.DSL.depSpec"),
                pd::and_then(
                    pd::and_then(
                        pd::and_then(
                            pd::node_aq(
                                "depName",
                                name!("Lake.DSL.depName"),
                                pd::and_then(
                                    pd::optional(pd::unary(
                                        name!("atomic"),
                                        pd::and_then(pd::constant(name!("str")), pd::symbol(" / ")),
                                    )),
                                    ident_or_str(),
                                ),
                            ),
                            pd::optional(pd::node_aq(
                                "verClause",
                                name!("Lake.DSL.verClause"),
                                pd::and_then(
                                    pd::symbol(" @ "),
                                    pd::node_aq(
                                        "verSpec",
                                        name!("Lake.DSL.verSpec"),
                                        pd::and_then(
                                            pd::optional(pd::non_reserved_symbol("git ", false)),
                                            pd::cat(name!("term"), 1024),
                                        ),
                                    ),
                                ),
                            )),
                        ),
                        pd::optional(pd::node_aq(
                            "fromClause",
                            name!("Lake.DSL.fromClause"),
                            pd::and_then(
                                pd::symbol(" from "),
                                pd::node_aq(
                                    "fromSource",
                                    name!("Lake.DSL.fromSource"),
                                    pd::or_else(
                                        pd::node_aq(
                                            "fromGit",
                                            name!("Lake.DSL.fromGit"),
                                            pd::and_then(
                                                pd::and_then(
                                                    pd::and_then(
                                                        pd::non_reserved_symbol("git ", false),
                                                        pd::cat(name!("term"), 1024),
                                                    ),
                                                    pd::optional(pd::and_then(
                                                        pd::symbol("@"),
                                                        pd::cat(name!("term"), 1024),
                                                    )),
                                                ),
                                                pd::optional(pd::and_then(
                                                    pd::symbol("/"),
                                                    pd::cat(name!("term"), 0),
                                                )),
                                            ),
                                        ),
                                        pd::node_aq(
                                            "fromPath",
                                            name!("Lake.DSL.fromPath"),
                                            pd::and_then(
                                                pd::optional(pd::non_reserved_symbol(
                                                    "copy ", false,
                                                )),
                                                pd::cat(name!("term"), 0),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        )),
                    ),
                    pd::optional(pd::node_aq(
                        "withClause",
                        name!("Lake.DSL.withClause"),
                        pd::and_then(pd::symbol(" with "), pd::cat(name!("term"), 0)),
                    )),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.verSpec`.
#[lean_obj::lean_export("Lake.DSL.verSpec", module = "Lake.DSL.Syntax")]
pub fn ver_spec() -> ParserDescr {
    pd::node_aq(
        "verSpec",
        name!("Lake.DSL.verSpec"),
        pd::and_then(
            pd::optional(pd::non_reserved_symbol("git ", false)),
            pd::cat(name!("term"), 1024),
        ),
    )
}

/// `Lake.DSL.packageCommand`.
#[lean_obj::lean_export("Lake.DSL.packageCommand", module = "Lake.DSL.Syntax")]
pub fn package_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.packageCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::optional(pd::constant(name!("docComment"))),
                        pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                    ),
                    pd::symbol("package "),
                ),
                pd::optional(ident_or_str()),
            ),
            opt_config(),
        ),
    )
}

/// `Lake.DSL.moduleTargetKeyLit`.
#[lean_obj::lean_export("Lake.DSL.moduleTargetKeyLit", module = "Lake.DSL.Syntax")]
pub fn module_target_key_lit() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.moduleTargetKeyLit"),
        1024,
        pd::and_then(
            pd::and_then(
                pd::and_then(pd::symbol("`+"), pd::constant(name!("noWs"))),
                pd::constant(name!("ident")),
            ),
            pd::unary(
                name!("many"),
                pd::node_aq(
                    "facetSuffix",
                    name!("Lake.DSL.facetSuffix"),
                    pd::and_then(
                        pd::unary(
                            name!("atomic"),
                            pd::and_then(pd::symbol(":"), pd::constant(name!("noWs"))),
                        ),
                        pd::constant(name!("ident")),
                    ),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.cmdDo`.
#[lean_obj::lean_export("Lake.DSL.cmdDo", module = "Lake.DSL.Syntax")]
pub fn cmd_do() -> ParserDescr {
    pd::node_aq(
        "cmdDo",
        name!("Lake.DSL.cmdDo"),
        pd::or_else(
            pd::unary(
                name!("group"),
                pd::and_then(
                    pd::symbol("do"),
                    pd::unary(name!("many1Indent"), pd::cat(name!("command"), 0)),
                ),
            ),
            pd::cat(name!("command"), 0),
        ),
    )
}

/// `Lake.DSL.packageTargetLit`.
#[lean_obj::lean_export("Lake.DSL.packageTargetLit", module = "Lake.DSL.Syntax")]
pub fn package_target_lit() -> ParserDescr {
    pd::node_aq(
        "packageTargetLit",
        name!("Lake.DSL.packageTargetLit"),
        pd::and_then(
            pd::optional(pd::unary(
                name!("atomic"),
                pd::and_then(pd::symbol("+"), pd::constant(name!("noWs"))),
            )),
            pd::constant(name!("ident")),
        ),
    )
}

/// `Lake.DSL.getConfig`.
#[lean_obj::lean_export("Lake.DSL.getConfig", module = "Lake.DSL.Syntax")]
pub fn get_config() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.getConfig"),
        1022,
        pd::and_then(pd::symbol("get_config? "), pd::constant(name!("ident"))),
    )
}

/// `Lake.DSL.packageFacetDecl`.
#[lean_obj::lean_export("Lake.DSL.packageFacetDecl", module = "Lake.DSL.Syntax")]
pub fn package_facet_decl() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.packageFacetDecl"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::optional(pd::constant(name!("docComment"))),
                    pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                ),
                pd::symbol("package_facet "),
            ),
            pd::node_aq(
                "buildDeclSig",
                name!("Lake.DSL.buildDeclSig"),
                pd::and_then(
                    pd::and_then(
                        pd::and_then(
                            ident_or_str(),
                            pd::optional(pd::and_then(
                                pd::constant(name!("ppSpace")),
                                simple_binder(),
                            )),
                        ),
                        pd::parser(name!("Lean.Parser.Term.typeSpec")),
                    ),
                    pd::parser(name!("Lean.Parser.Command.declValSimple")),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.postUpdateDecl`.
#[lean_obj::lean_export("Lake.DSL.postUpdateDecl", module = "Lake.DSL.Syntax")]
pub fn post_update_decl() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.postUpdateDecl"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::optional(pd::constant(name!("docComment"))),
                        pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                    ),
                    pd::symbol("post_update "),
                ),
                pd::optional(pd::and_then(
                    pd::constant(name!("ppSpace")),
                    simple_binder(),
                )),
            ),
            pd::or_else(
                pd::parser(name!("Lean.Parser.Command.declValSimple")),
                decl_val_do(),
            ),
        ),
    )
}

/// `Lake.DSL.facetSuffix`.
#[lean_obj::lean_export("Lake.DSL.facetSuffix", module = "Lake.DSL.Syntax")]
pub fn facet_suffix() -> ParserDescr {
    pd::node_aq(
        "facetSuffix",
        name!("Lake.DSL.facetSuffix"),
        pd::and_then(
            pd::unary(
                name!("atomic"),
                pd::and_then(pd::symbol(":"), pd::constant(name!("noWs"))),
            ),
            pd::constant(name!("ident")),
        ),
    )
}

/// `Lake.DSL.scriptDeclSpec`.
#[lean_obj::lean_export("Lake.DSL.scriptDeclSpec", module = "Lake.DSL.Syntax")]
pub fn script_decl_spec() -> ParserDescr {
    pd::node_aq(
        "scriptDeclSpec",
        name!("Lake.DSL.scriptDeclSpec"),
        pd::and_then(
            pd::and_then(
                ident_or_str(),
                pd::optional(pd::and_then(
                    pd::constant(name!("ppSpace")),
                    simple_binder(),
                )),
            ),
            pd::or_else(
                pd::parser(name!("Lean.Parser.Command.declValSimple")),
                decl_val_do(),
            ),
        ),
    )
}

/// `Lake.DSL.inputDirCommand`.
#[lean_obj::lean_export("Lake.DSL.inputDirCommand", module = "Lake.DSL.Syntax")]
pub fn input_dir_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.inputDirCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::optional(pd::constant(name!("docComment"))),
                        pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                    ),
                    pd::symbol("input_dir "),
                ),
                pd::optional(ident_or_str()),
            ),
            opt_config(),
        ),
    )
}

/// `Lake.DSL.fromGit`.
#[lean_obj::lean_export("Lake.DSL.fromGit", module = "Lake.DSL.Syntax")]
pub fn from_git() -> ParserDescr {
    pd::node_aq(
        "fromGit",
        name!("Lake.DSL.fromGit"),
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::non_reserved_symbol("git ", false),
                    pd::cat(name!("term"), 1024),
                ),
                pd::optional(pd::and_then(pd::symbol("@"), pd::cat(name!("term"), 1024))),
            ),
            pd::optional(pd::and_then(pd::symbol("/"), pd::cat(name!("term"), 0))),
        ),
    )
}

/// `Lake.DSL.externLibCommand`.
#[lean_obj::lean_export("Lake.DSL.externLibCommand", module = "Lake.DSL.Syntax")]
pub fn extern_lib_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.externLibCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::optional(pd::constant(name!("docComment"))),
                    pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                ),
                pd::symbol("extern_lib "),
            ),
            pd::node_aq(
                "externLibDeclSpec",
                name!("Lake.DSL.externLibDeclSpec"),
                pd::and_then(
                    pd::and_then(
                        ident_or_str(),
                        pd::optional(pd::and_then(
                            pd::constant(name!("ppSpace")),
                            simple_binder(),
                        )),
                    ),
                    pd::parser(name!("Lean.Parser.Command.declValSimple")),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.cacheServiceCommand` (v4.37).
#[lean_obj::lean_export("Lake.DSL.cacheServiceCommand", module = "Lake.DSL.Syntax")]
pub fn cache_service_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.cacheServiceCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::optional(pd::constant(name!("docComment"))),
                        pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                    ),
                    pd::symbol("cache_service "),
                ),
                pd::optional(ident_or_str()),
            ),
            pd::constant(name!("declVal")),
        ),
    )
}

/// `Lake.DSL.verLit`.
#[lean_obj::lean_export("Lake.DSL.verLit", module = "Lake.DSL.Syntax")]
pub fn ver_lit() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.verLit"),
        1024,
        pd::and_then(
            pd::and_then(pd::symbol("v!"), pd::constant(name!("noWs"))),
            pd::unary(name!("interpolatedStr"), pd::cat(name!("term"), 0)),
        ),
    )
}

/// `Lake.DSL.inputFileCommand`.
#[lean_obj::lean_export("Lake.DSL.inputFileCommand", module = "Lake.DSL.Syntax")]
pub fn input_file_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.inputFileCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::optional(pd::constant(name!("docComment"))),
                        pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                    ),
                    pd::symbol("input_file "),
                ),
                pd::optional(ident_or_str()),
            ),
            opt_config(),
        ),
    )
}

/// `Lake.DSL.fromSource`.
#[lean_obj::lean_export("Lake.DSL.fromSource", module = "Lake.DSL.Syntax")]
pub fn from_source() -> ParserDescr {
    pd::node_aq(
        "fromSource",
        name!("Lake.DSL.fromSource"),
        pd::or_else(
            pd::node_aq(
                "fromGit",
                name!("Lake.DSL.fromGit"),
                pd::and_then(
                    pd::and_then(
                        pd::and_then(
                            pd::non_reserved_symbol("git ", false),
                            pd::cat(name!("term"), 1024),
                        ),
                        pd::optional(pd::and_then(pd::symbol("@"), pd::cat(name!("term"), 1024))),
                    ),
                    pd::optional(pd::and_then(pd::symbol("/"), pd::cat(name!("term"), 0))),
                ),
            ),
            pd::node_aq(
                "fromPath",
                name!("Lake.DSL.fromPath"),
                pd::and_then(
                    pd::optional(pd::non_reserved_symbol("copy ", false)),
                    pd::cat(name!("term"), 0),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.fromPath`.
#[lean_obj::lean_export("Lake.DSL.fromPath", module = "Lake.DSL.Syntax")]
pub fn from_path() -> ParserDescr {
    pd::node_aq(
        "fromPath",
        name!("Lake.DSL.fromPath"),
        pd::and_then(
            pd::optional(pd::non_reserved_symbol("copy ", false)),
            pd::cat(name!("term"), 0),
        ),
    )
}

/// `Lake.DSL.moduleFacetDecl`.
#[lean_obj::lean_export("Lake.DSL.moduleFacetDecl", module = "Lake.DSL.Syntax")]
pub fn module_facet_decl() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.moduleFacetDecl"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::optional(pd::constant(name!("docComment"))),
                    pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                ),
                pd::symbol("module_facet "),
            ),
            pd::node_aq(
                "buildDeclSig",
                name!("Lake.DSL.buildDeclSig"),
                pd::and_then(
                    pd::and_then(
                        pd::and_then(
                            ident_or_str(),
                            pd::optional(pd::and_then(
                                pd::constant(name!("ppSpace")),
                                simple_binder(),
                            )),
                        ),
                        pd::parser(name!("Lean.Parser.Term.typeSpec")),
                    ),
                    pd::parser(name!("Lean.Parser.Command.declValSimple")),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.scriptDecl`.
#[lean_obj::lean_export("Lake.DSL.scriptDecl", module = "Lake.DSL.Syntax")]
pub fn script_decl() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.scriptDecl"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::optional(pd::constant(name!("docComment"))),
                    pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                ),
                pd::symbol("script "),
            ),
            pd::node_aq(
                "scriptDeclSpec",
                name!("Lake.DSL.scriptDeclSpec"),
                pd::and_then(
                    pd::and_then(
                        ident_or_str(),
                        pd::optional(pd::and_then(
                            pd::constant(name!("ppSpace")),
                            simple_binder(),
                        )),
                    ),
                    pd::or_else(
                        pd::parser(name!("Lean.Parser.Command.declValSimple")),
                        decl_val_do(),
                    ),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.leanLibCommand`.
#[lean_obj::lean_export("Lake.DSL.leanLibCommand", module = "Lake.DSL.Syntax")]
pub fn lean_lib_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.leanLibCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::optional(pd::constant(name!("docComment"))),
                        pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                    ),
                    pd::symbol("lean_lib "),
                ),
                pd::optional(ident_or_str()),
            ),
            opt_config(),
        ),
    )
}

/// `Lake.DSL.nameConst`.
#[lean_obj::lean_export("Lake.DSL.nameConst", module = "Lake.DSL.Syntax")]
pub fn name_const() -> ParserDescr {
    pd::node(name!("Lake.DSL.nameConst"), 1024, pd::symbol("__name__"))
}

/// `Lake.DSL.libraryFacetDecl`.
#[lean_obj::lean_export("Lake.DSL.libraryFacetDecl", module = "Lake.DSL.Syntax")]
pub fn library_facet_decl() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.libraryFacetDecl"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::optional(pd::constant(name!("docComment"))),
                    pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                ),
                pd::symbol("library_facet "),
            ),
            pd::node_aq(
                "buildDeclSig",
                name!("Lake.DSL.buildDeclSig"),
                pd::and_then(
                    pd::and_then(
                        pd::and_then(
                            ident_or_str(),
                            pd::optional(pd::and_then(
                                pd::constant(name!("ppSpace")),
                                simple_binder(),
                            )),
                        ),
                        pd::parser(name!("Lean.Parser.Term.typeSpec")),
                    ),
                    pd::parser(name!("Lean.Parser.Command.declValSimple")),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.externLibDeclSpec`.
#[lean_obj::lean_export("Lake.DSL.externLibDeclSpec", module = "Lake.DSL.Syntax")]
pub fn extern_lib_decl_spec() -> ParserDescr {
    pd::node_aq(
        "externLibDeclSpec",
        name!("Lake.DSL.externLibDeclSpec"),
        pd::and_then(
            pd::and_then(
                ident_or_str(),
                pd::optional(pd::and_then(
                    pd::constant(name!("ppSpace")),
                    simple_binder(),
                )),
            ),
            pd::parser(name!("Lean.Parser.Command.declValSimple")),
        ),
    )
}

/// `Lake.DSL.targetCommand`.
#[lean_obj::lean_export("Lake.DSL.targetCommand", module = "Lake.DSL.Syntax")]
pub fn target_command() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.targetCommand"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::optional(pd::constant(name!("docComment"))),
                    pd::optional(pd::parser(name!("Lean.Parser.Term.attributes"))),
                ),
                pd::symbol("target "),
            ),
            pd::node_aq(
                "buildDeclSig",
                name!("Lake.DSL.buildDeclSig"),
                pd::and_then(
                    pd::and_then(
                        pd::and_then(
                            ident_or_str(),
                            pd::optional(pd::and_then(
                                pd::constant(name!("ppSpace")),
                                simple_binder(),
                            )),
                        ),
                        pd::parser(name!("Lean.Parser.Term.typeSpec")),
                    ),
                    pd::parser(name!("Lean.Parser.Command.declValSimple")),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.depName`.
#[lean_obj::lean_export("Lake.DSL.depName", module = "Lake.DSL.Syntax")]
pub fn dep_name() -> ParserDescr {
    pd::node_aq(
        "depName",
        name!("Lake.DSL.depName"),
        pd::and_then(
            pd::optional(pd::unary(
                name!("atomic"),
                pd::and_then(pd::constant(name!("str")), pd::symbol(" / ")),
            )),
            ident_or_str(),
        ),
    )
}

/// `Lake.DSL.evalVer`.
#[lean_obj::lean_export("Lake.DSL.evalVer", module = "Lake.DSL.Syntax")]
pub fn eval_ver() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.evalVer"),
        1022,
        pd::and_then(pd::symbol("eval_ver%"), pd::cat(name!("term"), 0)),
    )
}

/// `Lake.DSL.buildDeclSig`.
#[lean_obj::lean_export("Lake.DSL.buildDeclSig", module = "Lake.DSL.Syntax")]
pub fn build_decl_sig() -> ParserDescr {
    pd::node_aq(
        "buildDeclSig",
        name!("Lake.DSL.buildDeclSig"),
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    ident_or_str(),
                    pd::optional(pd::and_then(
                        pd::constant(name!("ppSpace")),
                        simple_binder(),
                    )),
                ),
                pd::parser(name!("Lean.Parser.Term.typeSpec")),
            ),
            pd::parser(name!("Lean.Parser.Command.declValSimple")),
        ),
    )
}

/// `Lake.DSL.metaIf`.
#[lean_obj::lean_export("Lake.DSL.metaIf", module = "Lake.DSL.Syntax")]
pub fn meta_if() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.metaIf"),
        1022,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::and_then(
                        pd::and_then(pd::symbol("meta "), pd::symbol("if ")),
                        pd::cat(name!("term"), 0),
                    ),
                    pd::symbol(" then "),
                ),
                pd::node_aq(
                    "cmdDo",
                    name!("Lake.DSL.cmdDo"),
                    pd::or_else(
                        pd::unary(
                            name!("group"),
                            pd::and_then(
                                pd::symbol("do"),
                                pd::unary(name!("many1Indent"), pd::cat(name!("command"), 0)),
                            ),
                        ),
                        pd::cat(name!("command"), 0),
                    ),
                ),
            ),
            pd::optional(pd::and_then(
                pd::symbol(" else "),
                pd::node_aq(
                    "cmdDo",
                    name!("Lake.DSL.cmdDo"),
                    pd::or_else(
                        pd::unary(
                            name!("group"),
                            pd::and_then(
                                pd::symbol("do"),
                                pd::unary(name!("many1Indent"), pd::cat(name!("command"), 0)),
                            ),
                        ),
                        pd::cat(name!("command"), 0),
                    ),
                ),
            )),
        ),
    )
}

/// `Lake.DSL.dirConst`.
#[lean_obj::lean_export("Lake.DSL.dirConst", module = "Lake.DSL.Syntax")]
pub fn dir_const() -> ParserDescr {
    pd::node(name!("Lake.DSL.dirConst"), 1024, pd::symbol("__dir__"))
}

/// `Lake.DSL.withClause`.
#[lean_obj::lean_export("Lake.DSL.withClause", module = "Lake.DSL.Syntax")]
pub fn with_clause() -> ParserDescr {
    pd::node_aq(
        "withClause",
        name!("Lake.DSL.withClause"),
        pd::and_then(pd::symbol(" with "), pd::cat(name!("term"), 0)),
    )
}

/// `Lake.DSL.verClause`.
#[lean_obj::lean_export("Lake.DSL.verClause", module = "Lake.DSL.Syntax")]
pub fn ver_clause() -> ParserDescr {
    pd::node_aq(
        "verClause",
        name!("Lake.DSL.verClause"),
        pd::and_then(
            pd::symbol(" @ "),
            pd::node_aq(
                "verSpec",
                name!("Lake.DSL.verSpec"),
                pd::and_then(
                    pd::optional(pd::non_reserved_symbol("git ", false)),
                    pd::cat(name!("term"), 1024),
                ),
            ),
        ),
    )
}

/// `Lake.DSL.packageTargetKeyLit`.
#[lean_obj::lean_export("Lake.DSL.packageTargetKeyLit", module = "Lake.DSL.Syntax")]
pub fn package_target_key_lit() -> ParserDescr {
    pd::node(
        name!("Lake.DSL.packageTargetKeyLit"),
        1024,
        pd::and_then(
            pd::and_then(
                pd::and_then(
                    pd::symbol("`@"),
                    pd::optional(pd::and_then(
                        pd::constant(name!("noWs")),
                        pd::constant(name!("ident")),
                    )),
                ),
                pd::optional(pd::and_then(
                    pd::unary(
                        name!("atomic"),
                        pd::and_then(
                            pd::and_then(pd::constant(name!("noWs")), pd::symbol("/")),
                            pd::constant(name!("noWs")),
                        ),
                    ),
                    pd::node_aq(
                        "packageTargetLit",
                        name!("Lake.DSL.packageTargetLit"),
                        pd::and_then(
                            pd::optional(pd::unary(
                                name!("atomic"),
                                pd::and_then(pd::symbol("+"), pd::constant(name!("noWs"))),
                            )),
                            pd::constant(name!("ident")),
                        ),
                    ),
                )),
            ),
            pd::unary(
                name!("many"),
                pd::and_then(
                    pd::constant(name!("noWs")),
                    pd::node_aq(
                        "facetSuffix",
                        name!("Lake.DSL.facetSuffix"),
                        pd::and_then(
                            pd::unary(
                                name!("atomic"),
                                pd::and_then(pd::symbol(":"), pd::constant(name!("noWs"))),
                            ),
                            pd::constant(name!("ident")),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lake_dsl_instcoepackagecommandcommand_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_DSL_instCoePackageCommandCommand___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instCoeCacheServiceCommandCommand", module = "Lake.DSL.Syntax")] pub c_l_lake_dsl_instcoecacheservicecommandcommand "Lake.DSL.instCoeCacheServiceCommandCommand" = { c_l_lake_dsl_instcoepackagecommandcommand_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instCoeInputDirCommandCommand", module = "Lake.DSL.Syntax")] pub c_l_lake_dsl_instcoeinputdircommandcommand "Lake.DSL.instCoeInputDirCommandCommand" = { c_l_lake_dsl_instcoepackagecommandcommand_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instCoeInputFileCommandCommand", module = "Lake.DSL.Syntax")] pub c_l_lake_dsl_instcoeinputfilecommandcommand "Lake.DSL.instCoeInputFileCommandCommand" = { c_l_lake_dsl_instcoepackagecommandcommand_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instCoeLeanExeCommandCommand", module = "Lake.DSL.Syntax")] pub c_l_lake_dsl_instcoeleanexecommandcommand "Lake.DSL.instCoeLeanExeCommandCommand" = { c_l_lake_dsl_instcoepackagecommandcommand_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instCoeLeanLibCommandCommand", module = "Lake.DSL.Syntax")] pub c_l_lake_dsl_instcoeleanlibcommandcommand "Lake.DSL.instCoeLeanLibCommandCommand" = { c_l_lake_dsl_instcoepackagecommandcommand_closed_0() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instCoePackageCommandCommand", module = "Lake.DSL.Syntax")] pub c_l_lake_dsl_instcoepackagecommandcommand "Lake.DSL.instCoePackageCommandCommand" = { c_l_lake_dsl_instcoepackagecommandcommand_closed_0() } }
    lean_obj::lean_const! { pub(crate) c_l_lake_dsl_instcoepackagecommandcommand_closed_0 "Lake.DSL.instCoePackageCommandCommand._closed_0" = { obj(p_l_lake_dsl_instcoepackagecommandcommand_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.DSL.instCoeRequireDeclCommand", module = "Lake.DSL.Syntax")] pub c_l_lake_dsl_instcoerequiredeclcommand "Lake.DSL.instCoeRequireDeclCommand" = { c_l_lake_dsl_instcoepackagecommandcommand_closed_0() } }
}
