//! `Lean.Meta.Sym.Simp.RegisterCommand` (src/Lean/Meta/Sym/Simp/RegisterCommand.lean): the
//! `register_sym_simp_attr` macro's expander, its quotation the compiled one's tree (`namespace
//! Lean.Meta.Sym.Simp`), run in the macro's context: source information from its reference,
//! identifiers under its main module and macro scope. Ported by compiler-ir (kernel-perf's
//! link-check slice).

use lean_obj::{LArray, LString, Nat, Value as _};
use lean_types::init::prelude::{
    Context, ContextApi as _, Exception, ExceptionApi as _, Name, Preresolved, PreresolvedApi as _,
    Result as MacroResult, ResultApi as _, SourceInfo, SourceInfoApi as _, State, Syntax,
    SyntaxApi as _, SyntaxView, TSyntax,
};
use lean_types::prelude::*;

use crate::core::rt::names::{name as names, name_fresh};

/// A quotation's context in `MacroM`.
struct Quot {
    info: SourceInfo,
    main_module: Name,
    scp: Nat,
}

impl Quot {
    fn of(ctx: &Context) -> Self {
        Quot {
            info: slean_init::core_data::init::prelude::source_info_from_ref(ctx.r#ref(), false),
            main_module: ctx.quot_context().clone(),
            scp: ctx.curr_macro_scope().clone(),
        }
    }
    fn atom(&self, v: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(v))
    }
    fn node(&self, kind: Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), kind, LArray::from_vec(args))
    }
    fn null(&self, args: Vec<Syntax>) -> Syntax {
        self.node(names(&["null"]), args)
    }
    fn ident(&self, raw: &str, pre: Vec<Preresolved>) -> Syntax {
        Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(raw)),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.main_module.clone(),
                name_fresh(&[raw]),
                self.scp.clone(),
            ),
            lean_types::List::from_vec(pre),
        )
    }
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    }
}

/// `Syntax.getOptional?`: the argument of a one-argument null node.
fn get_optional(stx: &Syntax) -> Option<Syntax> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if *kind == names(&["null"]) && args.len() == 1 => {
            args.iter().next().cloned()
        }
        _ => None,
    }
}

/// `quote n` for a name (`Lean.instQuoteNameMkStr1`): the escaped name literal `` `a.b `` when
/// the name allows it, else its `Name.mkStr …` term (`quoteNameMk`); no source information.
fn quote_name(n: &Name) -> Syntax {
    match slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(
        lean_types::List::nil(),
        n.clone(),
    )
    .get()
    {
        Some(parts) => {
            let ss: Vec<String> = parts.iter().map(|s| s.as_str().to_string()).collect();
            let lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                LString::new(&format!("`{}", ss.join("."))),
                SourceInfo::none(),
            );
            Syntax::node(
                SourceInfo::none(),
                names(&["Lean", "Parser", "Term", "quotedName"]),
                LArray::from_vec(vec![Syntax::from_obj(lit.into_obj())]),
            )
        }
        None => Syntax::from_obj(
            slean_init::core_data::init::meta::defs::quote_name_mk(n.clone()).into_obj(),
        ),
    }
}

/// The `macro_rules` of `register_sym_simp_attr` (`_aux_…_macroRules_…registerSymSimpAttr_1`):
/// `` `($[$doc]? public meta initialize ext : SymSimpExtension ← registerSymSimpAttr
/// $(quote id.getId) $descr
///   $[$doc]? syntax (name := $idParser:ident) $(quote str):str : attr) ``, where `str` is
/// `id.getId.toString`, `idParser` is `mkIdentFrom id (`Parser.Attr ++ id.getId)` and `descr`
/// quotes the doc string, or `s!"Sym.simp set for {str}"`, without leading spaces.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp._aux_Lean_Meta_Sym_Simp_RegisterCommand___macroRules_Lean_Meta_Sym_Simp__root__Lean_Parser_Command_registerSymSimpAttr_1",
    boxed
)]
pub fn register_sym_simp_attr_macro(
    stx: Syntax,
    ctx: &Context,
    st: State,
) -> MacroResult<Exception, State, TSyntax> {
    let kind = names(&[
        "Lean",
        "Meta",
        "Sym",
        "Simp",
        "_root_",
        "Lean",
        "Parser",
        "Command",
        "registerSymSimpAttr",
    ]);
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), &kind) {
        return MacroResult::error(Exception::unsupported_syntax(), st);
    }
    let doc = get_optional(&arg(&stx, 0));
    let id = arg(&stx, 2);
    let id_name = slean_init::core_data::init::prelude::syntax_get_id(&id);
    let str_ =
        slean_init::core_data::init::data::to_string::name::name_to_string(id_name.clone(), true);
    let id_parser = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::mk_ident_from(
            &id,
            slean_init::core_data::init::prelude::name_append(
                names(&["Parser", "Attr"]),
                id_name.clone(),
            ),
            false,
        )
        .into_obj(),
    );
    let descr_str = match &doc {
        None => LString::new(&format!("Sym.simp set for {}", str_.as_str())),
        Some(d) => slean_init::core_data::init::meta::defs::tsyntax_get_doc_string(
            TSyntax::cast_ref(d.as_obj()),
        ),
    };
    let descr = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(
            slean_init::core_data::init::data::string::extra::string_remove_leading_spaces(
                descr_str,
            ),
            SourceInfo::none(),
        )
        .into_obj(),
    );
    let q = Quot::of(ctx);
    let cmd = |k: &str| name_fresh(&["Lean", "Parser", "Command", k]);
    let term = |k: &str| name_fresh(&["Lean", "Parser", "Term", k]);
    let docs = q.null(doc.into_iter().collect());
    let empty = || q.null(Vec::new());
    let mods = q.node(
        cmd("declModifiers"),
        vec![
            docs.clone(),
            empty(),
            q.null(vec![q.node(cmd("public"), vec![q.atom("public")])]),
            empty(),
            q.null(vec![q.node(cmd("meta"), vec![q.atom("meta")])]),
            empty(),
            empty(),
        ],
    );
    let init_kw = q.node(cmd("initializeKeyword"), vec![q.atom("initialize")]);
    let ext_ty = names(&["Lean", "Meta", "Sym", "Simp", "SymSimpExtension"]);
    let ty = q.ident(
        "SymSimpExtension",
        vec![
            Preresolved::decl(ext_ty.clone(), lean_types::List::nil()),
            Preresolved::namespace(ext_ty),
        ],
    );
    let colon = q.atom(":");
    let header = q.null(vec![
        q.ident("ext", Vec::new()),
        q.node(term("typeSpec"), vec![colon.clone(), ty]),
        q.atom("←"),
    ]);
    let register = q.ident(
        "registerSymSimpAttr",
        vec![Preresolved::decl(
            names(&["Lean", "Meta", "Sym", "Simp", "registerSymSimpAttr"]),
            lean_types::List::nil(),
        )],
    );
    let app = q.node(
        term("app"),
        vec![register, q.null(vec![quote_name(&id_name), descr])],
    );
    let seq = q.node(
        term("doSeqIndent"),
        vec![q.null(vec![q.node(
            term("doSeqItem"),
            vec![q.node(term("doExpr"), vec![app]), empty()],
        )])],
    );
    let init_cmd = q.node(cmd("initialize"), vec![mods, init_kw, header, seq]);
    let named = q.node(
        cmd("namedName"),
        vec![
            q.atom("("),
            q.atom("name"),
            q.atom(":="),
            id_parser,
            q.atom(")"),
        ],
    );
    let lit = Syntax::from_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_str_lit(str_, SourceInfo::none())
            .into_obj(),
    );
    let syntax_cmd = q.node(
        cmd("syntax"),
        vec![
            docs,
            empty(),
            q.node(term("attrKind"), vec![empty()]),
            q.atom("syntax"),
            empty(),
            q.null(vec![named]),
            empty(),
            q.null(vec![
                q.node(names(&["Lean", "Parser", "Syntax", "atom"]), vec![lit]),
            ]),
            colon,
            q.ident("attr", Vec::new()),
        ],
    );
    MacroResult::ok(
        TSyntax::from_obj(q.null(vec![init_cmd, syntax_cmd]).into_obj()),
        st,
    )
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_str_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_str___override";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.registerSymSimpAttr", module = "Lean.Meta.Sym.Simp.RegisterCommand")] pub c_l_lean_parser_command_registersymsimpattr "Lean.Parser.Command.registerSymSimpAttr" = {
        let v1399_x_1 = s("ident");
        let v1401_x_1 = f_l_lean_name_mkstr1(v1399_x_1.clone());
        let v1402_x_1 = ctor(0, [v1401_x_1.clone()], 0).finish();
        let v1396_x_1 = s("register_sym_simp_attr");
        let v1397_x_1 = ctor(5, [v1396_x_1.clone()], 0).finish();
        let v1392_x_1 = s("docComment");
        let v1393_x_1 = f_l_lean_name_mkstr1(v1392_x_1.clone());
        let v1394_x_1 = ctor(0, [v1393_x_1.clone()], 0).finish();
        let v1390_x_1 = s("optional");
        let v1394_x_2 = f_l_lean_name_mkstr1(v1390_x_1.clone());
        let v1397_x_2 = ctor(1, [v1394_x_2.clone(), v1394_x_1.clone()], 0).finish();
        let v1397_x_3 = c_l_lean_parser_command_registersymsimpattr_closed_18();
        let v1402_x_2 = ctor(2, [v1397_x_3.clone(), v1397_x_2.clone(), v1397_x_1.clone()], 0).finish();
        let v1402_x_3 = c_l_lean_parser_command_registersymsimpattr_closed_18();
        let v1403_x_1 = ctor(2, [v1402_x_3.clone(), v1402_x_2.clone(), v1402_x_1.clone()], 0).finish();
        let v1403_x_2 = nat(1022);
        let v1386_x_1 = s("registerSymSimpAttr");
        let v1384_x_1 = s("Command");
        let v1382_x_1 = s("Parser");
        let v1380_x_1 = c_l_lean_parser_command_registersymsimpattr_closed_0();
        let v1409_x_1 = s("_root_");
        let v1407_x_1 = s("Simp");
        let v1405_x_1 = s("Sym");
        let v1400_x_1 = s("Meta");
        let v1379_x_1 = c_l_lean_parser_command_registersymsimpattr_closed_0();
        let v1379_x_2 = boxed(0);
        let v1400_x_2 = f_l_lean_name_str_override(v1379_x_2.clone(), v1379_x_1.clone());
        let v1405_x_2 = f_l_lean_name_str_override(v1400_x_2.clone(), v1400_x_1.clone());
        let v1407_x_2 = f_l_lean_name_str_override(v1405_x_2.clone(), v1405_x_1.clone());
        let v1409_x_2 = f_l_lean_name_str_override(v1407_x_2.clone(), v1407_x_1.clone());
        let v1380_x_2 = f_l_lean_name_str_override(v1409_x_2.clone(), v1409_x_1.clone());
        let v1382_x_2 = f_l_lean_name_str_override(v1380_x_2.clone(), v1380_x_1.clone());
        let v1384_x_2 = f_l_lean_name_str_override(v1382_x_2.clone(), v1382_x_1.clone());
        let v1386_x_2 = f_l_lean_name_str_override(v1384_x_2.clone(), v1384_x_1.clone());
        let v1403_x_3 = f_l_lean_name_str_override(v1386_x_2.clone(), v1386_x_1.clone());
        ctor(3, [v1403_x_3.clone(), v1403_x_2.clone(), v1403_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_registersymsimpattr_closed_0 "Lean.Parser.Command.registerSymSimpAttr._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_registersymsimpattr_closed_18 "Lean.Parser.Command.registerSymSimpAttr._closed_18" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
