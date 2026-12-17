//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Config` (Lean/Elab/Tactic/Config.lean): the legacy
//! `declare_config_elab_legacy` and `declare_command_config_elab_legacy` macros and their
//! `mkConfigElaborator`, which expand to the three declarations of a configuration elaborator
//! (`evalUnsafe`, the `eval` it implements, and the elaborator). The quotations' trees are
//! transcribed node by node (the identifiers hygienic in the macro's scope, with the
//! declarations and namespaces Lean's quotation pre-resolved them to); `{ : $type }` is built at
//! the type's reference (`withRef type`) and shared by its three occurrences.

use crate::tactic::quote::{Q, decl, mk_c_ident};
use lean_obj::LArray;
use lean_types::init::prelude::{
    Exception as MacroException, ExceptionApi as _, Name, Preresolved, PreresolvedApi as _,
    SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _, TSyntax,
};
use lean_types::monad::MacroM;
use lean_types::prelude::*;

use crate::core::rt::names::name as n;

crate::name! {
    K_CONFIG_ELAB = "Lean.Elab.Tactic.configElab",
    K_COMMAND_CONFIG_ELAB = "Lean.Elab.Tactic.commandConfigElab",
    N_TACTIC_M = "Lean.Elab.Tactic.TacticM",
    N_ID = "id",
    N_COMMAND_ELAB_M = "Lean.Elab.Command.CommandElabM",
    N_LIFT_TERM_ELAB_M = "Lean.Elab.Command.liftTermElabM",
    N_TRUE = "Bool.true",
}

/// `mkConfigElaborator doc? elabName type monadName adapt recover`: the declarations
/// `unsafe def evalUnsafe`, `@[implemented_by evalUnsafe] opaque eval` and
/// `def $elabName (optConfig : Syntax) : $monadName $type := $adapt do …`.
pub fn mk_config_elaborator_core(
    ctx: &lean_types::init::prelude::Context,
    doc: Option<Syntax>,
    elab_name: Syntax,
    type_: Syntax,
    monad_name: Syntax,
    adapt: Syntax,
    recover: Syntax,
) -> Syntax {
    let q = Q::from_macro(ctx);
    let qt = q.at_ref(&type_);
    let s1001 = qt.atom("{");
    let s1002 = qt.null(vec![]);
    let s1003 = qt.null(vec![]);
    let s1004 = qt.node_of(
        &n(&["Lean", "Parser", "Term", "structInstFields"]),
        vec![s1003],
    );
    let s1005 = qt.null(vec![]);
    let s1006 = qt.node_of(&n(&["Lean", "Parser", "Term", "optEllipsis"]), vec![s1005]);
    let s1007 = qt.atom(":");
    let s1008 = qt.null(vec![s1007, type_.clone()]);
    let s1009 = qt.atom("}");
    let s1010 = qt.node_of(
        &n(&["Lean", "Parser", "Term", "structInst"]),
        vec![s1001, s1002, s1004, s1006, s1008, s1009],
    );
    let empty = s1010;
    let s1 = q.null(vec![]);
    let s2 = q.null(vec![]);
    let s3 = q.null(vec![]);
    let s4 = q.null(vec![]);
    let s5 = q.null(vec![]);
    let s6 = q.atom("unsafe");
    let s7 = q.node_of(&n(&["Lean", "Parser", "Command", "unsafe"]), vec![s6]);
    let s8 = q.null(vec![s7]);
    let s9 = q.null(vec![]);
    let s10 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declModifiers"]),
        vec![s1, s2, s3, s4, s5, s8, s9],
    );
    let s11 = q.atom("def");
    let s12 = q.ident("evalUnsafe", &n(&["evalUnsafe"]), vec![]);
    let s13 = q.null(vec![]);
    let s14 = q.node_of(&n(&["Lean", "Parser", "Command", "declId"]), vec![s12, s13]);
    let s15 = q.atom("(");
    let s16 = q.ident("e", &n(&["e"]), vec![]);
    let s17 = q.null(vec![s16]);
    let s18 = q.atom(":");
    let s19 = q.ident(
        "Expr",
        &n(&["Expr"]),
        vec![
            decl(&n(&["Lean", "Expr"])),
            Preresolved::namespace(n(&["Lean", "Expr"])),
        ],
    );
    let s20 = q.null(vec![s18, s19]);
    let s21 = q.null(vec![]);
    let s22 = q.atom(")");
    let s23 = q.node_of(
        &n(&["Lean", "Parser", "Term", "explicitBinder"]),
        vec![s15, s17, s20, s21, s22],
    );
    let s24 = q.null(vec![s23]);
    let s25 = q.atom(":");
    let s26 = q.ident(
        "TermElabM",
        &n(&["TermElabM"]),
        vec![decl(&n(&["Lean", "Elab", "Term", "TermElabM"]))],
    );
    let s27 = q.null(vec![type_.clone()]);
    let s28 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s26, s27]);
    let s29 = q.node_of(&n(&["Lean", "Parser", "Term", "typeSpec"]), vec![s25, s28]);
    let s30 = q.null(vec![s29]);
    let s31 = q.node_of(
        &n(&["Lean", "Parser", "Command", "optDeclSig"]),
        vec![s24, s30],
    );
    let s32 = q.atom(":=");
    let s33 = q.ident(
        "Meta.evalExpr'",
        &n(&["Meta", "evalExpr'"]),
        vec![decl(&n(&["Lean", "Meta", "evalExpr'"]))],
    );
    let s34 = q.atom("(");
    let s35 = q.ident("safety", &n(&["safety"]), vec![]);
    let s36 = q.atom(":=");
    let s37 = q.atom(".");
    let s38 = q.ident("unsafe", &n(&["unsafe"]), vec![]);
    let s39 = q.node_of(&n(&["Lean", "Parser", "Term", "dotIdent"]), vec![s37, s38]);
    let s40 = q.atom(")");
    let s41 = q.node_of(
        &n(&["Lean", "Parser", "Term", "namedArgument"]),
        vec![s34, s35, s36, s39, s40],
    );
    let s42 = q.atom("`");
    let s43 = q.atom("`");
    let s44 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doubleQuotedName"]),
        vec![s42, s43, type_.clone()],
    );
    let s45 = q.ident("e", &n(&["e"]), vec![]);
    let s46 = q.null(vec![s41, type_.clone(), s44, s45]);
    let s47 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s33, s46]);
    let s48 = q.null(vec![]);
    let s49 = q.null(vec![]);
    let s50 = q.node_of(
        &n(&["Lean", "Parser", "Termination", "suffix"]),
        vec![s48, s49],
    );
    let s51 = q.null(vec![]);
    let s52 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declValSimple"]),
        vec![s32, s47, s50, s51],
    );
    let s53 = q.null(vec![]);
    let s54 = q.node_of(
        &n(&["Lean", "Parser", "Command", "definition"]),
        vec![s11, s14, s31, s52, s53],
    );
    let s55 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declaration"]),
        vec![s10, s54],
    );
    let s56 = q.null(vec![]);
    let s57 = q.atom("@[");
    let s58 = q.null(vec![]);
    let s59 = q.node_of(&n(&["Lean", "Parser", "Term", "attrKind"]), vec![s58]);
    let s60 = q.ident("implemented_by", &n(&["implemented_by"]), vec![]);
    let s61 = q.ident("evalUnsafe", &n(&["evalUnsafe"]), vec![]);
    let s62 = q.null(vec![s61]);
    let s63 = q.node_of(&n(&["Lean", "Parser", "Attr", "simple"]), vec![s60, s62]);
    let s64 = q.node_of(
        &n(&["Lean", "Parser", "Term", "attrInstance"]),
        vec![s59, s63],
    );
    let s65 = q.null(vec![s64]);
    let s66 = q.atom("]");
    let s67 = q.node_of(
        &n(&["Lean", "Parser", "Term", "attributes"]),
        vec![s57, s65, s66],
    );
    let s68 = q.null(vec![s67]);
    let s69 = q.null(vec![]);
    let s70 = q.null(vec![]);
    let s71 = q.null(vec![]);
    let s72 = q.null(vec![]);
    let s73 = q.null(vec![]);
    let s74 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declModifiers"]),
        vec![s56, s68, s69, s70, s71, s72, s73],
    );
    let s75 = q.atom("opaque");
    let s76 = q.ident("eval", &n(&["eval"]), vec![]);
    let s77 = q.null(vec![]);
    let s78 = q.node_of(&n(&["Lean", "Parser", "Command", "declId"]), vec![s76, s77]);
    let s79 = q.atom("(");
    let s80 = q.ident("e", &n(&["e"]), vec![]);
    let s81 = q.null(vec![s80]);
    let s82 = q.atom(":");
    let s83 = q.ident(
        "Expr",
        &n(&["Expr"]),
        vec![
            decl(&n(&["Lean", "Expr"])),
            Preresolved::namespace(n(&["Lean", "Expr"])),
        ],
    );
    let s84 = q.null(vec![s82, s83]);
    let s85 = q.null(vec![]);
    let s86 = q.atom(")");
    let s87 = q.node_of(
        &n(&["Lean", "Parser", "Term", "explicitBinder"]),
        vec![s79, s81, s84, s85, s86],
    );
    let s88 = q.null(vec![s87]);
    let s89 = q.atom(":");
    let s90 = q.ident(
        "TermElabM",
        &n(&["TermElabM"]),
        vec![decl(&n(&["Lean", "Elab", "Term", "TermElabM"]))],
    );
    let s91 = q.null(vec![type_.clone()]);
    let s92 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s90, s91]);
    let s93 = q.node_of(&n(&["Lean", "Parser", "Term", "typeSpec"]), vec![s89, s92]);
    let s94 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declSig"]),
        vec![s88, s93],
    );
    let s95 = q.null(vec![]);
    let s96 = q.node_of(
        &n(&["Lean", "Parser", "Command", "opaque"]),
        vec![s75, s78, s94, s95],
    );
    let s97 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declaration"]),
        vec![s74, s96],
    );
    let s98 = q.null(doc.iter().cloned().collect());
    let s99 = q.null(vec![]);
    let s100 = q.null(vec![]);
    let s101 = q.null(vec![]);
    let s102 = q.null(vec![]);
    let s103 = q.null(vec![]);
    let s104 = q.null(vec![]);
    let s105 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declModifiers"]),
        vec![s98, s99, s100, s101, s102, s103, s104],
    );
    let s106 = q.atom("def");
    let s107 = Syntax::node(SourceInfo::none(), n(&["null"]), LArray::from_vec(vec![]));
    let s108 = Syntax::node(
        SourceInfo::none(),
        n(&["Lean", "Parser", "Command", "declId"]),
        LArray::from_vec(vec![elab_name.clone(), s107]),
    );
    let s109 = q.atom("(");
    let s110 = q.ident(
        "optConfig",
        &n(&["optConfig"]),
        vec![decl(&n(&["Lean", "Parser", "Tactic", "optConfig"]))],
    );
    let s111 = q.null(vec![s110]);
    let s112 = q.atom(":");
    let s113 = q.ident(
        "Syntax",
        &n(&["Syntax"]),
        vec![
            decl(&n(&["Lean", "Syntax"])),
            Preresolved::namespace(n(&["Lean", "Syntax"])),
        ],
    );
    let s114 = q.null(vec![s112, s113]);
    let s115 = q.null(vec![]);
    let s116 = q.atom(")");
    let s117 = q.node_of(
        &n(&["Lean", "Parser", "Term", "explicitBinder"]),
        vec![s109, s111, s114, s115, s116],
    );
    let s118 = q.null(vec![s117]);
    let s119 = q.atom(":");
    let s120 = q.null(vec![type_.clone()]);
    let s121 = q.node_of(
        &n(&["Lean", "Parser", "Term", "app"]),
        vec![monad_name.clone(), s120],
    );
    let s122 = q.node_of(
        &n(&["Lean", "Parser", "Term", "typeSpec"]),
        vec![s119, s121],
    );
    let s123 = q.null(vec![s122]);
    let s124 = q.node_of(
        &n(&["Lean", "Parser", "Command", "optDeclSig"]),
        vec![s118, s123],
    );
    let s125 = q.atom(":=");
    let s126 = q.atom("do");
    let s127 = q.atom("let");
    let s128 = q.null(vec![]);
    let s129 = q.null(vec![]);
    let s130 = q.node_of(&n(&["Lean", "Parser", "Term", "letConfig"]), vec![s129]);
    let s131 = q.ident("recover", &n(&["recover"]), vec![]);
    let s132 = q.node_of(&n(&["Lean", "Parser", "Term", "letId"]), vec![s131]);
    let s133 = q.null(vec![]);
    let s134 = q.null(vec![]);
    let s135 = q.atom(":=");
    let s136 = q.node_of(
        &n(&["Lean", "Parser", "Term", "letIdDecl"]),
        vec![s132, s133, s134, s135, recover.clone()],
    );
    let s137 = q.node_of(&n(&["Lean", "Parser", "Term", "letDecl"]), vec![s136]);
    let s138 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doLet"]),
        vec![s127, s128, s130, s137],
    );
    let s139 = q.null(vec![]);
    let s140 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s138, s139],
    );
    let s141 = q.atom("let");
    let s142 = q.null(vec![]);
    let s143 = q.null(vec![]);
    let s144 = q.node_of(&n(&["Lean", "Parser", "Term", "letConfig"]), vec![s143]);
    let s145 = q.ident("go", &n(&["go"]), vec![Preresolved::namespace(n(&["go"]))]);
    let s146 = q.node_of(&n(&["Lean", "Parser", "Term", "letId"]), vec![s145]);
    let s147 = q.null(vec![]);
    let s148 = q.atom(":");
    let s149 = q.ident(
        "TermElabM",
        &n(&["TermElabM"]),
        vec![decl(&n(&["Lean", "Elab", "Term", "TermElabM"]))],
    );
    let s150 = q.null(vec![type_.clone()]);
    let s151 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s149, s150]);
    let s152 = q.node_of(
        &n(&["Lean", "Parser", "Term", "typeSpec"]),
        vec![s148, s151],
    );
    let s153 = q.null(vec![s152]);
    let s154 = q.atom(":=");
    let s155 = q.ident(
        "withRef",
        &n(&["withRef"]),
        vec![decl(&n(&["Lean", "withRef"]))],
    );
    let s156 = q.ident(
        "optConfig",
        &n(&["optConfig"]),
        vec![decl(&n(&["Lean", "Parser", "Tactic", "optConfig"]))],
    );
    let s157 = q.atom("do");
    let s158 = q.atom("let");
    let s159 = q.null(vec![]);
    let s160 = q.null(vec![]);
    let s161 = q.node_of(&n(&["Lean", "Parser", "Term", "letConfig"]), vec![s160]);
    let s162 = q.ident("items", &n(&["items"]), vec![]);
    let s163 = q.node_of(&n(&["Lean", "Parser", "Term", "letId"]), vec![s162]);
    let s164 = q.null(vec![]);
    let s165 = q.null(vec![]);
    let s166 = q.atom(":=");
    let s167 = q.ident(
        "mkConfigItemViews",
        &n(&["mkConfigItemViews"]),
        vec![decl(&n(&["Lean", "Elab", "Tactic", "mkConfigItemViews"]))],
    );
    let s168 = q.atom("(");
    let s169 = q.ident(
        "",
        &n(&[]),
        vec![
            Preresolved::namespace(n(&["Lean", "Elab", "Tactic"])),
            Preresolved::namespace(n(&["Lean", "Meta", "Command"])),
            Preresolved::namespace(n(&["Lean", "Elab", "Command"])),
            Preresolved::namespace(n(&["Lean", "Parser", "Tactic"])),
            Preresolved::namespace(n(&["Lean", "Meta"])),
        ],
    );
    let s170 = q.node_of(&n(&["hygieneInfo"]), vec![s169]);
    let s171 = q.node_of(
        &n(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![s168, s170],
    );
    let s172 = q.ident(
        "getConfigItems",
        &n(&["getConfigItems"]),
        vec![decl(&n(&["Lean", "Parser", "Tactic", "getConfigItems"]))],
    );
    let s173 = q.ident(
        "optConfig",
        &n(&["optConfig"]),
        vec![decl(&n(&["Lean", "Parser", "Tactic", "optConfig"]))],
    );
    let s174 = q.null(vec![s173]);
    let s175 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s172, s174]);
    let s176 = q.atom(")");
    let s177 = q.node_of(
        &n(&["Lean", "Parser", "Term", "paren"]),
        vec![s171, s175, s176],
    );
    let s178 = q.null(vec![s177]);
    let s179 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s167, s178]);
    let s180 = q.node_of(
        &n(&["Lean", "Parser", "Term", "letIdDecl"]),
        vec![s163, s164, s165, s166, s179],
    );
    let s181 = q.node_of(&n(&["Lean", "Parser", "Term", "letDecl"]), vec![s180]);
    let s182 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doLet"]),
        vec![s158, s159, s161, s181],
    );
    let s183 = q.null(vec![]);
    let s184 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s182, s183],
    );
    let s185 = q.atom("if");
    let s186 = q.null(vec![]);
    let s187 = q.ident("items.isEmpty", &n(&["items", "isEmpty"]), vec![]);
    let s188 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIfProp"]),
        vec![s186, s187],
    );
    let s189 = q.atom("then");
    let s190 = q.atom("return");
    let s191 = q.null(vec![empty.clone()]);
    let s192 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doReturn"]),
        vec![s190, s191],
    );
    let s193 = q.null(vec![]);
    let s194 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s192, s193],
    );
    let s195 = q.null(vec![s194]);
    let s196 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s195]);
    let s197 = q.null(vec![]);
    let s198 = q.null(vec![]);
    let s199 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIf"]),
        vec![s185, s188, s189, s196, s197, s198],
    );
    let s200 = q.null(vec![]);
    let s201 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s199, s200],
    );
    let s202 = q.atom("unless");
    let s203 = q.atom("(");
    let s204 = q.ident(
        "",
        &n(&[]),
        vec![
            Preresolved::namespace(n(&["Lean", "Elab", "Tactic"])),
            Preresolved::namespace(n(&["Lean", "Meta", "Command"])),
            Preresolved::namespace(n(&["Lean", "Elab", "Command"])),
            Preresolved::namespace(n(&["Lean", "Parser", "Tactic"])),
            Preresolved::namespace(n(&["Lean", "Meta"])),
        ],
    );
    let s205 = q.node_of(&n(&["hygieneInfo"]), vec![s204]);
    let s206 = q.node_of(
        &n(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![s203, s205],
    );
    let s207 = q.atom("←");
    let s208 = q.ident(
        "getEnv",
        &n(&["getEnv"]),
        vec![decl(&n(&["Lean", "MonadEnv", "getEnv"]))],
    );
    let s209 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s208]);
    let s210 = q.node_of(
        &n(&["Lean", "Parser", "Term", "nestedAction"]),
        vec![s207, s209],
    );
    let s211 = q.atom(")");
    let s212 = q.node_of(
        &n(&["Lean", "Parser", "Term", "paren"]),
        vec![s206, s210, s211],
    );
    let s213 = q.atom(".");
    let s214 = q.ident("contains", &n(&["contains"]), vec![]);
    let s215 = q.node_of(
        &n(&["Lean", "Parser", "Term", "proj"]),
        vec![s212, s213, s214],
    );
    let s216 = q.atom("`");
    let s217 = q.atom("`");
    let s218 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doubleQuotedName"]),
        vec![s216, s217, type_.clone()],
    );
    let s219 = q.null(vec![s218]);
    let s220 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s215, s219]);
    let s221 = q.atom("do");
    let s222 = q.atom("throwError");
    let s223 = q.atom("m!");
    let s224 = q.atom("\"Error evaluating configuration: Environment does not yet contain type {");
    let s225 = q.node_of(&n(&["interpolatedStrLitKind"]), vec![s224]);
    let s226 = q.atom("`");
    let s227 = q.atom("`");
    let s228 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doubleQuotedName"]),
        vec![s226, s227, type_.clone()],
    );
    let s229 = q.atom("}\"");
    let s230 = q.node_of(&n(&["interpolatedStrLitKind"]), vec![s229]);
    let s231 = q.node_of(&n(&["interpolatedStrKind"]), vec![s225, s228, s230]);
    let s232 = q.node_of(&n(&["Lean", "termM!_"]), vec![s223, s231]);
    let s233 = q.node_of(&n(&["Lean", "termThrowError__"]), vec![s222, s232]);
    let s234 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s233]);
    let s235 = q.null(vec![]);
    let s236 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s234, s235],
    );
    let s237 = q.null(vec![s236]);
    let s238 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s237]);
    let s239 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doUnless"]),
        vec![s202, s220, s221, s238],
    );
    let s240 = q.null(vec![]);
    let s241 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s239, s240],
    );
    let s242 = q.ident(
        "recordExtraModUseFromDecl",
        &n(&["recordExtraModUseFromDecl"]),
        vec![
            decl(&n(&["Lean", "recordExtraModUseFromDecl"])),
            Preresolved::namespace(n(&["Lean", "recordExtraModUseFromDecl"])),
        ],
    );
    let s243 = q.atom("(");
    let s244 = q.ident("isMeta", &n(&["isMeta"]), vec![]);
    let s245 = q.atom(":=");
    let s246 = q.ident("true", &n(&["true"]), vec![decl(&n(&["Bool", "true"]))]);
    let s247 = q.atom(")");
    let s248 = q.node_of(
        &n(&["Lean", "Parser", "Term", "namedArgument"]),
        vec![s243, s244, s245, s246, s247],
    );
    let s249 = q.atom("`");
    let s250 = q.atom("`");
    let s251 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doubleQuotedName"]),
        vec![s249, s250, type_.clone()],
    );
    let s252 = q.null(vec![s248, s251]);
    let s253 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s242, s252]);
    let s254 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s253]);
    let s255 = q.null(vec![]);
    let s256 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s254, s255],
    );
    let s257 = q.atom("let");
    let s258 = q.null(vec![]);
    let s259 = q.null(vec![]);
    let s260 = q.node_of(&n(&["Lean", "Parser", "Term", "letConfig"]), vec![s259]);
    let s261 = q.ident("c", &n(&["c"]), vec![]);
    let s262 = q.null(vec![]);
    let s263 = q.atom("←");
    let s264 = q.ident(
        "elabConfig",
        &n(&["elabConfig"]),
        vec![
            decl(&n(&["Lean", "Elab", "Tactic", "elabConfig"])),
            Preresolved::namespace(n(&["Lean", "Elab", "Tactic", "elabConfig"])),
        ],
    );
    let s265 = q.ident("recover", &n(&["recover"]), vec![]);
    let s266 = q.atom("`");
    let s267 = q.atom("`");
    let s268 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doubleQuotedName"]),
        vec![s266, s267, type_.clone()],
    );
    let s269 = q.ident("items", &n(&["items"]), vec![]);
    let s270 = q.null(vec![s265, s268, s269]);
    let s271 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s264, s270]);
    let s272 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s271]);
    let s273 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIdDecl"]),
        vec![s261, s262, s263, s272],
    );
    let s274 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doLetArrow"]),
        vec![s257, s258, s260, s273],
    );
    let s275 = q.null(vec![]);
    let s276 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s274, s275],
    );
    let s277 = q.atom("if");
    let s278 = q.null(vec![]);
    let s279 = q.ident(
        "c.hasSyntheticSorry",
        &n(&["c", "hasSyntheticSorry"]),
        vec![],
    );
    let s280 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIfProp"]),
        vec![s278, s279],
    );
    let s281 = q.atom("then");
    let s282 = q.atom("return");
    let s283 = q.null(vec![empty.clone()]);
    let s284 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doReturn"]),
        vec![s282, s283],
    );
    let s285 = q.null(vec![]);
    let s286 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s284, s285],
    );
    let s287 = q.null(vec![s286]);
    let s288 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s287]);
    let s289 = q.null(vec![]);
    let s290 = q.null(vec![]);
    let s291 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIf"]),
        vec![s277, s280, s281, s288, s289, s290],
    );
    let s292 = q.null(vec![]);
    let s293 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s291, s292],
    );
    let s294 = q.atom("if");
    let s295 = q.null(vec![]);
    let s296 = q.ident("c.hasSorry", &n(&["c", "hasSorry"]), vec![]);
    let s297 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIfProp"]),
        vec![s295, s296],
    );
    let s298 = q.atom("then");
    let s299 = q.atom("throwError");
    let s300 = q.atom("m!");
    let s301 = q.atom("\"Configuration contains `sorry`\"");
    let s302 = q.node_of(&n(&["interpolatedStrLitKind"]), vec![s301]);
    let s303 = q.node_of(&n(&["interpolatedStrKind"]), vec![s302]);
    let s304 = q.node_of(&n(&["Lean", "termM!_"]), vec![s300, s303]);
    let s305 = q.node_of(&n(&["Lean", "termThrowError__"]), vec![s299, s304]);
    let s306 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s305]);
    let s307 = q.null(vec![]);
    let s308 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s306, s307],
    );
    let s309 = q.null(vec![s308]);
    let s310 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s309]);
    let s311 = q.null(vec![]);
    let s312 = q.null(vec![]);
    let s313 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIf"]),
        vec![s294, s297, s298, s310, s311, s312],
    );
    let s314 = q.null(vec![]);
    let s315 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s313, s314],
    );
    let s316 = q.atom("try");
    let s317 = q.atom("let");
    let s318 = q.null(vec![]);
    let s319 = q.null(vec![]);
    let s320 = q.node_of(&n(&["Lean", "Parser", "Term", "letConfig"]), vec![s319]);
    let s321 = q.ident("res", &n(&["res"]), vec![]);
    let s322 = q.null(vec![]);
    let s323 = q.atom("←");
    let s324 = q.ident("eval", &n(&["eval"]), vec![]);
    let s325 = q.ident("c", &n(&["c"]), vec![]);
    let s326 = q.null(vec![s325]);
    let s327 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s324, s326]);
    let s328 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s327]);
    let s329 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIdDecl"]),
        vec![s321, s322, s323, s328],
    );
    let s330 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doLetArrow"]),
        vec![s317, s318, s320, s329],
    );
    let s331 = q.null(vec![]);
    let s332 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s330, s331],
    );
    let s333 = q.atom("return");
    let s334 = q.ident("res", &n(&["res"]), vec![]);
    let s335 = q.null(vec![s334]);
    let s336 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doReturn"]),
        vec![s333, s335],
    );
    let s337 = q.null(vec![]);
    let s338 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s336, s337],
    );
    let s339 = q.null(vec![s332, s338]);
    let s340 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s339]);
    let s341 = q.atom("catch");
    let s342 = q.ident("ex", &n(&["ex"]), vec![]);
    let s343 = q.null(vec![]);
    let s344 = q.atom("=>");
    let s345 = q.atom("let");
    let s346 = q.null(vec![]);
    let s347 = q.null(vec![]);
    let s348 = q.node_of(&n(&["Lean", "Parser", "Term", "letConfig"]), vec![s347]);
    let s349 = q.ident("msg", &n(&["msg"]), vec![]);
    let s350 = q.node_of(&n(&["Lean", "Parser", "Term", "letId"]), vec![s349]);
    let s351 = q.null(vec![]);
    let s352 = q.null(vec![]);
    let s353 = q.atom(":=");
    let s354 = q.atom("m!");
    let s355 = q.atom("\"Error evaluating configuration\\n{");
    let s356 = q.node_of(&n(&["interpolatedStrLitKind"]), vec![s355]);
    let s357 = q.ident(
        "indentD",
        &n(&["indentD"]),
        vec![decl(&n(&["Lean", "indentD"]))],
    );
    let s358 = q.ident("c", &n(&["c"]), vec![]);
    let s359 = q.null(vec![s358]);
    let s360 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s357, s359]);
    let s361 = q.atom("}\\n\\nException: {");
    let s362 = q.node_of(&n(&["interpolatedStrLitKind"]), vec![s361]);
    let s363 = q.ident("ex.toMessageData", &n(&["ex", "toMessageData"]), vec![]);
    let s364 = q.atom("}\"");
    let s365 = q.node_of(&n(&["interpolatedStrLitKind"]), vec![s364]);
    let s366 = q.node_of(
        &n(&["interpolatedStrKind"]),
        vec![s356, s360, s362, s363, s365],
    );
    let s367 = q.node_of(&n(&["Lean", "termM!_"]), vec![s354, s366]);
    let s368 = q.node_of(
        &n(&["Lean", "Parser", "Term", "letIdDecl"]),
        vec![s350, s351, s352, s353, s367],
    );
    let s369 = q.node_of(&n(&["Lean", "Parser", "Term", "letDecl"]), vec![s368]);
    let s370 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doLet"]),
        vec![s345, s346, s348, s369],
    );
    let s371 = q.null(vec![]);
    let s372 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s370, s371],
    );
    let s373 = q.atom("if");
    let s374 = q.null(vec![]);
    let s375 = q.ident("false", &n(&["false"]), vec![decl(&n(&["Bool", "false"]))]);
    let s376 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIfProp"]),
        vec![s374, s375],
    );
    let s377 = q.atom("then");
    let s378 = q.ident(
        "logError",
        &n(&["logError"]),
        vec![decl(&n(&["Lean", "logError"]))],
    );
    let s379 = q.ident("msg", &n(&["msg"]), vec![]);
    let s380 = q.null(vec![s379]);
    let s381 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s378, s380]);
    let s382 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s381]);
    let s383 = q.null(vec![]);
    let s384 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s382, s383],
    );
    let s385 = q.atom("return");
    let s386 = q.null(vec![empty.clone()]);
    let s387 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doReturn"]),
        vec![s385, s386],
    );
    let s388 = q.null(vec![]);
    let s389 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s387, s388],
    );
    let s390 = q.null(vec![s384, s389]);
    let s391 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s390]);
    let s392 = q.null(vec![]);
    let s393 = q.atom("else");
    let s394 = q.atom("throwError");
    let s395 = q.ident("msg", &n(&["msg"]), vec![]);
    let s396 = q.node_of(&n(&["Lean", "termThrowError__"]), vec![s394, s395]);
    let s397 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s396]);
    let s398 = q.null(vec![]);
    let s399 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s397, s398],
    );
    let s400 = q.null(vec![s399]);
    let s401 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s400]);
    let s402 = q.null(vec![s393, s401]);
    let s403 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doIf"]),
        vec![s373, s376, s377, s391, s392, s402],
    );
    let s404 = q.null(vec![]);
    let s405 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s403, s404],
    );
    let s406 = q.null(vec![s372, s405]);
    let s407 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s406]);
    let s408 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doCatch"]),
        vec![s341, s342, s343, s344, s407],
    );
    let s409 = q.null(vec![s408]);
    let s410 = q.null(vec![]);
    let s411 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doTry"]),
        vec![s316, s340, s409, s410],
    );
    let s412 = q.null(vec![]);
    let s413 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s411, s412],
    );
    let s414 = q.null(vec![s184, s201, s241, s256, s276, s293, s315, s413]);
    let s415 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s414]);
    let s416 = q.node_of(&n(&["Lean", "Parser", "Term", "do"]), vec![s157, s415]);
    let s417 = q.null(vec![s156, s416]);
    let s418 = q.node_of(&n(&["Lean", "Parser", "Term", "app"]), vec![s155, s417]);
    let s419 = q.node_of(
        &n(&["Lean", "Parser", "Term", "letIdDecl"]),
        vec![s146, s147, s153, s154, s418],
    );
    let s420 = q.node_of(&n(&["Lean", "Parser", "Term", "letDecl"]), vec![s419]);
    let s421 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doLet"]),
        vec![s141, s142, s144, s420],
    );
    let s422 = q.null(vec![]);
    let s423 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s421, s422],
    );
    let s424 = q.ident("go", &n(&["go"]), vec![Preresolved::namespace(n(&["go"]))]);
    let s425 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s424]);
    let s426 = q.null(vec![]);
    let s427 = q.node_of(
        &n(&["Lean", "Parser", "Term", "doSeqItem"]),
        vec![s425, s426],
    );
    let s428 = q.null(vec![s140, s423, s427]);
    let s429 = q.node_of(&n(&["Lean", "Parser", "Term", "doSeqIndent"]), vec![s428]);
    let s430 = q.node_of(&n(&["Lean", "Parser", "Term", "do"]), vec![s126, s429]);
    let s431 = q.null(vec![s430]);
    let s432 = q.node_of(
        &n(&["Lean", "Parser", "Term", "app"]),
        vec![adapt.clone(), s431],
    );
    let s433 = q.null(vec![]);
    let s434 = q.null(vec![]);
    let s435 = q.node_of(
        &n(&["Lean", "Parser", "Termination", "suffix"]),
        vec![s433, s434],
    );
    let s436 = q.null(vec![]);
    let s437 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declValSimple"]),
        vec![s125, s432, s435, s436],
    );
    let s438 = q.null(vec![]);
    let s439 = q.node_of(
        &n(&["Lean", "Parser", "Command", "definition"]),
        vec![s106, s108, s124, s437, s438],
    );
    let s440 = q.node_of(
        &n(&["Lean", "Parser", "Command", "declaration"]),
        vec![s105, s439],
    );
    let s441 = q.null(vec![s55, s97, s440]);
    s441
}

/// `mkConfigElaborator` (`MacroM`, which it never fails in).
pub fn mk_config_elaborator(
    m: &mut MacroM<'_>,
    doc: lean_types::Option<TSyntax>,
    elab_name: TSyntax,
    type_: TSyntax,
    monad_name: TSyntax,
    adapt: TSyntax,
    recover: TSyntax,
) -> Result<TSyntax, MacroException> {
    let raw = |s: TSyntax| Syntax::from_obj(s.into_obj());
    let doc = doc.get().map(|d| Syntax::from_obj(d.clone().into_obj()));
    let r = mk_config_elaborator_core(
        m.ctx(),
        doc,
        raw(elab_name),
        raw(type_),
        raw(monad_name),
        raw(adapt),
        raw(recover),
    );
    Ok(TSyntax::from_obj(r.into_obj()))
}

/// `(← read).recover`, the tactic elaborator's recovery flag (`configElab`'s own quotation).
fn read_recover(q: &Q) -> Syntax {
    let s1 = q.atom("(");
    let s2 = q.ident(
        "",
        &n(&[]),
        vec![
            Preresolved::namespace(n(&["Lean", "Elab", "Tactic"])),
            Preresolved::namespace(n(&["Lean", "Meta", "Command"])),
            Preresolved::namespace(n(&["Lean", "Elab", "Command"])),
            Preresolved::namespace(n(&["Lean", "Parser", "Tactic"])),
            Preresolved::namespace(n(&["Lean", "Meta"])),
        ],
    );
    let s3 = q.node_of(&n(&["hygieneInfo"]), vec![s2]);
    let s4 = q.node_of(
        &n(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![s1, s3],
    );
    let s5 = q.atom("←");
    let s6 = q.ident(
        "read",
        &n(&["read"]),
        vec![decl(&n(&["MonadReader", "read"]))],
    );
    let s7 = q.node_of(&n(&["Lean", "Parser", "Term", "doExpr"]), vec![s6]);
    let s8 = q.node_of(
        &n(&["Lean", "Parser", "Term", "nestedAction"]),
        vec![s5, s7],
    );
    let s9 = q.atom(")");
    let s10 = q.node_of(&n(&["Lean", "Parser", "Term", "paren"]), vec![s4, s8, s9]);
    let s11 = q.atom(".");
    let s12 = q.ident("recover", &n(&["recover"]), vec![]);
    let s13 = q.node_of(&n(&["Lean", "Parser", "Term", "proj"]), vec![s10, s11, s12]);
    s13
}

/// The legacy macros' common part: `doc?`, `elabName` and `type` from the command, or
/// `Macro.Exception.unsupportedSyntax` for another kind.
fn legacy_parts(
    stx: &Syntax,
    kind: &Name,
) -> Result<(Option<Syntax>, Syntax, Syntax), MacroException> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), kind) {
        return Err(MacroException::unsupported_syntax());
    }
    let arg = |i: usize| {
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(i))
    };
    let doc = slean_init::core_data::init::prelude::syntax_get_optional_q(&arg(0))
        .get()
        .cloned();
    Ok((doc, arg(2), arg(3)))
}

/// `macro_rules` of `declare_config_elab_legacy elabName TypeName` (`configElab`): a
/// `TacticM` elaborator that responds to the recovery state.
pub fn config_elab_macro(m: &mut MacroM<'_>, stx: Syntax) -> Result<Syntax, MacroException> {
    let (doc, elab_name, type_) = legacy_parts(&stx, K_CONFIG_ELAB.get())?;
    let recover = read_recover(&Q::from_macro(m.ctx()));
    Ok(mk_config_elaborator_core(
        m.ctx(),
        doc,
        elab_name,
        type_,
        mk_c_ident(N_TACTIC_M.get()),
        mk_c_ident(N_ID.get()),
        recover,
    ))
}

/// `macro_rules` of `declare_command_config_elab_legacy elabName TypeName`
/// (`commandConfigElab`): a `CommandElabM` elaborator with error recovery enabled.
pub fn command_config_elab_macro(
    m: &mut MacroM<'_>,
    stx: Syntax,
) -> Result<Syntax, MacroException> {
    let (doc, elab_name, type_) = legacy_parts(&stx, K_COMMAND_CONFIG_ELAB.get())?;
    Ok(mk_config_elaborator_core(
        m.ctx(),
        doc,
        elab_name,
        type_,
        mk_c_ident(N_COMMAND_ELAB_M.get()),
        mk_c_ident(N_LIFT_TERM_ELAB_M.get()),
        mk_c_ident(N_TRUE.get()),
    ))
}

/// The compiled `MacroM` signatures (the context borrowed, the state owned, an
/// `EStateM.Result` back) over the functions above.
pub mod exports {
    use super::*;
    use lean_types::init::prelude::{Context, State};

    type R<T> = lean_types::init::prelude::Result<MacroException, State, T>;

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Config.0.Lean.Elab.Tactic.mkConfigElaborator",
        boxed
    )]
    pub fn mk_config_elaborator(
        doc: lean_types::Option<TSyntax>,
        elab_name: TSyntax,
        type_: TSyntax,
        monad_name: TSyntax,
        adapt: TSyntax,
        recover: TSyntax,
        ctx: &Context,
        st: State,
    ) -> R<TSyntax> {
        let mut m = MacroM::new(ctx, st);
        let r =
            super::mk_config_elaborator(&mut m, doc, elab_name, type_, monad_name, adapt, recover);
        R::from_obj(m.result(r))
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic._aux_Lean_Elab_Tactic_Config___macroRules_Lean_Elab_Tactic_configElab_1",
        boxed
    )]
    pub fn config_elab_macro(stx: Syntax, ctx: &Context, st: State) -> R<Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::config_elab_macro(&mut m, stx);
        R::from_obj(m.result(r))
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic._aux_Lean_Elab_Tactic_Config___macroRules_Lean_Elab_Tactic_commandConfigElab_1",
        boxed
    )]
    pub fn command_config_elab_macro(stx: Syntax, ctx: &Context, st: State) -> R<Syntax> {
        let mut m = MacroM::new(ctx, st);
        let r = super::command_config_elab_macro(&mut m, stx);
        R::from_obj(m.result(r))
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.commandConfigElab", module = "Lean.Elab.Tactic.Config")] pub c_l_lean_elab_tactic_commandconfigelab "Lean.Elab.Tactic.commandConfigElab" = {
        let v427_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v426_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v424_x_1 = s("declare_command_config_elab_legacy");
        let v425_x_1 = ctor(5, [v424_x_1.clone()], 0).finish();
        let v425_x_2 = c_l_lean_elab_tactic_configelab_closed_9();
        let v425_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v426_x_2 = ctor(2, [v425_x_3.clone(), v425_x_2.clone(), v425_x_1.clone()], 0).finish();
        let v426_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v427_x_2 = ctor(2, [v426_x_3.clone(), v426_x_2.clone(), v426_x_1.clone()], 0).finish();
        let v427_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v428_x_1 = ctor(2, [v427_x_3.clone(), v427_x_2.clone(), v427_x_1.clone()], 0).finish();
        let v428_x_2 = nat(1022);
        let v422_x_1 = s("commandConfigElab");
        let v422_x_2 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_2();
        let v422_x_3 = c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_elab_tactic_elabconfig_spec_4_lam_2_closed_8();
        let v422_x_4 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_0();
        let v428_x_3 = f_l_lean_name_mkstr4(v422_x_4.clone(), v422_x_3.clone(), v422_x_2.clone(), v422_x_1.clone());
        ctor(3, [v428_x_3.clone(), v428_x_2.clone(), v428_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Tactic.configElab", module = "Lean.Elab.Tactic.Config")] pub c_l_lean_elab_tactic_configelab "Lean.Elab.Tactic.configElab" = {
        let v435_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v434_x_1 = c_l_lean_elab_tactic_configelab_closed_13();
        let v432_x_1 = s("declare_config_elab_legacy");
        let v433_x_1 = ctor(5, [v432_x_1.clone()], 0).finish();
        let v433_x_2 = c_l_lean_elab_tactic_configelab_closed_9();
        let v433_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v434_x_2 = ctor(2, [v433_x_3.clone(), v433_x_2.clone(), v433_x_1.clone()], 0).finish();
        let v434_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v435_x_2 = ctor(2, [v434_x_3.clone(), v434_x_2.clone(), v434_x_1.clone()], 0).finish();
        let v435_x_3 = c_l_lean_elab_tactic_configelab_closed_3();
        let v436_x_1 = ctor(2, [v435_x_3.clone(), v435_x_2.clone(), v435_x_1.clone()], 0).finish();
        let v436_x_2 = nat(1022);
        let v430_x_1 = s("configElab");
        let v430_x_2 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_2();
        let v430_x_3 = c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_elab_tactic_elabconfig_spec_4_lam_2_closed_8();
        let v430_x_4 = c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_0();
        let v436_x_3 = f_l_lean_name_mkstr4(v430_x_4.clone(), v430_x_3.clone(), v430_x_2.clone(), v430_x_1.clone());
        ctor(3, [v436_x_3.clone(), v436_x_2.clone(), v436_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_configelab_closed_13 "Lean.Elab.Tactic.configElab._closed_13" = {
        let v1900_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v1900_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_configelab_closed_3 "Lean.Elab.Tactic.configElab._closed_3" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_tactic_configelab_closed_9 "Lean.Elab.Tactic.configElab._closed_9" = {
        let v441_x_1 = s("docComment");
        let v442_x_1 = f_l_lean_name_mkstr1(v441_x_1.clone());
        let x_1 = ctor(0, [v442_x_1.clone()], 0).finish();
        let v439_x_1 = s("optional");
        let x_2 = f_l_lean_name_mkstr1(v439_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_forin_x27unsafe_loop_at_00lean_elab_tactic_elabconfig_spec_4_lam_2_closed_8 "_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.Lean.Elab.Tactic.elabConfig.spec_4._lam_2._closed_8" = {
        s("Elab")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_0 "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Elab.Tactic.mkConfigItemViews.spec_0._closed_0" = {
        s("Lean")
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_elab_tactic_mkconfigitemviews_spec_0_closed_2 "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Elab.Tactic.mkConfigItemViews.spec_0._closed_2" = {
        s("Tactic")
    } }
}
