//! Port of Lean v4.37.0's `src/Lean/Linter/MissingDocs.lean` (Copyright Mario Carneiro, Apache
//! 2.0) on lean-obj's safe API: the missing documentation linter's lint messages, doc-status
//! checks and syntax handlers. The linter's `run` (a lambda), the handler registry
//! (`mkHandlerUnsafe`, `addHandler`, `getHandlers`) and the `in`/`mutual` handlers, which run
//! `set_option` elaboration and the linter itself, stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use crate::elab::linter::rt_helpers::log_lint;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax, SyntaxView};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::init::LinterOptions;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::CommandM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn cmd_kind(k: &str) -> Name {
    name(&["Lean", "Parser", "Command", k])
}

/// `getDocStringText stx` at `CommandElabM` (src/Lean/DocString/Extension.lean): the text of a
/// Markdown doc comment's body (`commentBody #[.atom _ text, _]`), else `throwErrorAt stx
/// "unexpected doc string{indentD stx}"`.
fn get_doc_string_text(m: &mut CommandM<'_>, stx: Syntax) -> Result<LString, Exception> {
    let body = slean_init::core_data::init::prelude::syntax_get_arg(&stx, &lean_obj::Nat::small(1));

    if let SyntaxView::Node { kind, args, .. } = body.view()
        && *kind == cmd_kind("commentBody")
        && args.len() == 2
        && let Some(SyntaxView::Atom { val, .. }) = args.get(0).map(|a| a.view())
    {
        return Ok(val.clone());
    }

    let msg = MessageData::compose(
        crate::data::vocab::message_format::string_to_message_data_port(LString::new(
            "unexpected doc string",
        )),
        crate::data::vocab::message::indent_d(crate::data::vocab::message_format::of_syntax(
            stx.clone(),
        )),
    );
    crate::elab::log::throw_error_at(m, &stx, msg)
}

lean_obj::global! {
    /// `linter.missingDocs : Lean.Option Bool`.
    pub static LINTER_MISSING_DOCS: Obj = "l_Lean_Linter_linter_missingDocs";
    /// `builtinHandlersRef : IO.Ref (NameMap Handler)`.
    pub static BUILTIN_HANDLERS_REF: Obj = "l_Lean_Linter_MissingDocs_builtinHandlersRef";
}

// ---------------------------------------------------------------------------------------------
// Syntax access

/// `stx[i]`: the `i`th argument of a node, else `missing`.
fn arg(stx: &Syntax, i: usize) -> Syntax {
    match stx.view() {
        SyntaxView::Node { args, .. } => {
            args.iter().nth(i).cloned().unwrap_or_else(Syntax::missing)
        }
        _ => Syntax::missing(),
    }
}

/// `stx.getArgs`.
fn args(stx: &Syntax) -> Vec<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `stx.getKind`.
fn kind(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_kind(stx.clone())
}

/// `stx.isNone`: an empty null node, or `missing`.
fn is_none(stx: &Syntax) -> bool {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } => {
            *kind
                == slean_init::lean_globals::init::prelude::NULL_KIND
                    .get()
                    .clone()
                && args.iter().next().is_none()
        }
        SyntaxView::Missing => true,
        _ => false,
    }
}

fn get_id(stx: &Syntax) -> Name {
    slean_init::core_data::init::prelude::syntax_get_id(stx)
}

fn name_str(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

fn text(s: &str) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(s)))
}

// ---------------------------------------------------------------------------------------------
// Options, handlers

/// `getLinterMissingDocs o`: `linter.missingDocs` (default `false`).
pub fn get_linter_missing_docs(o: &LinterOptions) -> bool {
    crate::elab::linter::init::get_linter_value(&name(&["linter", "missingDocs"]), false, o)
}

/// `SimpleHandler.toHandler h enabled stx`: `h stx` when the linter is enabled.
pub fn simple_handler_to_handler(
    m: &mut CommandM<'_>,
    h: Obj,
    enabled: bool,
    stx: Syntax,
) -> R<()> {
    if enabled {
        lean_obj::closure::Closure::from_obj(h)
            .call(m, vec![stx.into_obj()])
            .map_err(Exception::from_obj)?;
    }
    Ok(())
}

/// `addBuiltinHandler key h`.
pub fn add_builtin_handler(
    key: Name,
    h: Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    use slean_rt::containers::TreeMapExt;
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    match lean_obj::monad::LeanRef::<NameMap>::new(BUILTIN_HANDLERS_REF.get().clone()) {
        Some(r) => {
            r.modify(|m| m.insert(slean_rt::containers::name::quick_cmp, key, h));
            Ok(())
        }
        None => Err(slean_init::system::init::system::io_error::user_error(
            LString::new("builtinHandlersRef is not an IO.Ref"),
        )),
    }
}

// ---------------------------------------------------------------------------------------------
// Lint messages

/// `lint stx msg`: "missing doc string for {msg}".
pub fn lint(m: &mut CommandM<'_>, stx: Syntax, msg: &str) -> R<()> {
    let opt = LINTER_MISSING_DOCS.get().clone();
    let md = MessageData::compose(text("missing doc string for "), text(msg));
    log_lint(m, opt, stx, md).map(|_| ())
}

/// `lintEmpty stx msg`: "empty doc string for {msg}".
pub fn lint_empty(m: &mut CommandM<'_>, stx: Syntax, msg: &str) -> R<()> {
    let opt = LINTER_MISSING_DOCS.get().clone();
    let md = MessageData::compose(text("empty doc string for "), text(msg));
    log_lint(m, opt, stx, md).map(|_| ())
}

/// `lintNamed stx msg`.
pub fn lint_named(m: &mut CommandM<'_>, stx: Syntax, msg: &str) -> R<()> {
    let s = format!("{msg} {}", name_str(&get_id(&stx)));
    lint(m, stx, &s)
}

/// `lintEmptyNamed stx msg`.
pub fn lint_empty_named(m: &mut CommandM<'_>, stx: Syntax, msg: &str) -> R<()> {
    let s = format!("{msg} {}", name_str(&get_id(&stx)));
    lint_empty(m, stx, &s)
}

/// `lintField parent stx msg` (also `lintStructField`).
pub fn lint_field(m: &mut CommandM<'_>, parent: &Syntax, stx: Syntax, msg: &str) -> R<()> {
    let s = format!(
        "{msg} {}.{}",
        name_str(&get_id(parent)),
        name_str(&get_id(&stx))
    );
    lint(m, stx, &s)
}

/// `lintEmptyField parent stx msg`.
pub fn lint_empty_field(m: &mut CommandM<'_>, parent: &Syntax, stx: Syntax, msg: &str) -> R<()> {
    let s = format!(
        "{msg} {}.{}",
        name_str(&get_id(parent)),
        name_str(&get_id(&stx))
    );
    lint_empty(m, stx, &s)
}

fn lint_doc_status(m: &mut CommandM<'_>, is_empty: bool, stx: Syntax, msg: &str) -> R<()> {
    if is_empty {
        lint_empty(m, stx, msg)
    } else {
        lint(m, stx, msg)
    }
}

fn lint_doc_status_named(m: &mut CommandM<'_>, is_empty: bool, stx: Syntax, msg: &str) -> R<()> {
    if is_empty {
        lint_empty_named(m, stx, msg)
    } else {
        lint_named(m, stx, msg)
    }
}

fn lint_doc_status_field(
    m: &mut CommandM<'_>,
    is_empty: bool,
    parent: &Syntax,
    stx: Syntax,
    msg: &str,
) -> R<()> {
    if is_empty {
        lint_empty_field(m, parent, stx, msg)
    } else {
        lint_field(m, parent, stx, msg)
    }
}

// ---------------------------------------------------------------------------------------------
// Doc status

/// `isEmptyDocString docOpt`: a doc comment whose text is blank (an interpolating Verso comment is
/// never empty).
pub fn is_empty_doc_string(m: &mut CommandM<'_>, doc_opt: &Syntax) -> R<bool> {
    if is_none(doc_opt) {
        return Ok(false);
    }
    let doc = arg(doc_opt, 0);
    let body = arg(&doc, 1);
    if let SyntaxView::Node { kind: k, .. } = body.view() {
        if *k == cmd_kind("versoCommentBody")
            && !matches!(arg(&body, 0).view(), SyntaxView::Atom { .. })
        {
            return Ok(false);
        }
    }
    let t = get_doc_string_text(m, doc)?;
    Ok(t.as_str()
        .chars()
        .all(|c| c == ' ' || c == '\t' || c == '\r' || c == '\n'))
}

/// `isMissingDoc docOpt`.
pub fn is_missing_doc(m: &mut CommandM<'_>, doc_opt: &Syntax) -> R<bool> {
    let empty = is_empty_doc_string(m, doc_opt)?;
    Ok(is_none(doc_opt) || empty)
}

/// `attrs[0][1].getSepArgs`.
fn attr_instances(attrs: &Syntax) -> Vec<Syntax> {
    args(&arg(&arg(attrs, 0), 1))
        .into_iter()
        .step_by(2)
        .collect()
}

/// `hasInheritDoc attrs`.
pub fn has_inherit_doc(attrs: &Syntax) -> bool {
    let simple = name(&["Lean", "Parser", "Attr", "simple"]);
    let inherit = name(&["inherit_doc"]);
    attr_instances(attrs).iter().any(|attr| {
        let a = arg(attr, 1);
        kind(&a) == simple
            && slean_init::core_data::init::prelude::name_erase_macro_scopes(&get_id(&arg(&a, 0)))
                == inherit
    })
}

/// `Attribute.anySelfOrForwarded attr p` / `Attribute.marksDeprecated attr` (v4.38).
fn attr_marks_deprecated(attr: &lean_types::lean::elab::attributes::Attribute) -> bool {
    use lean_types::lean::elab::attributes::AttributeApi as _;
    attr.name() == &name(&["deprecated"]) || attr.forwarded().iter().any(attr_marks_deprecated)
}

/// `hasDeprecated attrs` (v4.38): whether `attrs` contains `@[deprecated]`, possibly forwarded.
fn has_deprecated(m: &mut CommandM<'_>, attrs: &Syntax) -> R<bool> {
    for inst in attr_instances(attrs) {
        if let Ok(a) = crate::elab::attributes::elab_attr(m, &inst) {
            if attr_marks_deprecated(&a) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// `hasTacticAlt attrs`.
pub fn has_tactic_alt(attrs: &Syntax) -> bool {
    let tactic_alt = name(&["Lean", "Parser", "Attr", "tactic_alt"]);
    attr_instances(attrs)
        .iter()
        .any(|attr| kind(&arg(attr, 1)) == tactic_alt)
}

/// `declModifiersDocStatus mods`: `some isEmpty` for a public declaration without a (nonempty)
/// doc string and without `@[inherit_doc]`.
pub fn decl_modifiers_doc_status(m: &mut CommandM<'_>, mods: &Syntax) -> R<Option<bool>> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::command::scope::ScopeApi as _;
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let env = m.with_state(|s| s.env().clone());
    let is_module = crate::env::environment::header(&env).is_module();
    let scope_public = m.with_state(|s| {
        s.scopes()
            .iter()
            .next()
            .map(|sc| sc.is_public())
            .unwrap_or(false)
    });
    let vis = kind(&arg(&arg(mods, 2), 0));
    let is_public = if is_module && !scope_public {
        vis == cmd_kind("public")
    } else {
        vis != cmd_kind("private")
    };
    if !is_public || has_inherit_doc(&arg(mods, 1)) || has_deprecated(m, &arg(mods, 1))? {
        return Ok(None);
    }
    if is_none(&arg(mods, 0)) {
        return Ok(Some(false));
    }
    if is_empty_doc_string(m, &arg(mods, 0))? {
        return Ok(Some(true));
    }
    Ok(None)
}

/// `declModifiersPubNoDoc mods`.
pub fn decl_modifiers_pub_no_doc(m: &mut CommandM<'_>, mods: &Syntax) -> R<bool> {
    Ok(decl_modifiers_doc_status(m, mods)?.is_some())
}

/// `lintDeclHead k id isEmpty`.
pub fn lint_decl_head(m: &mut CommandM<'_>, k: &Name, id: Syntax, is_empty: bool) -> R<()> {
    let what = [
        ("abbrev", "public abbrev"),
        ("definition", "public def"),
        ("opaque", "public opaque"),
        ("axiom", "public axiom"),
        ("inductive", "public inductive"),
        ("classInductive", "public inductive"),
        ("structure", "public structure"),
    ];
    for (kk, msg) in what {
        if *k == cmd_kind(kk) {
            return lint_doc_status_named(m, is_empty, id, msg);
        }
    }
    Ok(())
}

/// `docOptStatus docOpt attrs checkTacticAlt`.
fn doc_opt_status(
    m: &mut CommandM<'_>,
    doc_opt: &Syntax,
    attrs: &Syntax,
    check_tactic_alt: bool,
) -> R<Option<bool>> {
    if has_inherit_doc(attrs) || has_deprecated(m, attrs)? {
        return Ok(None);
    }
    if check_tactic_alt && has_tactic_alt(attrs) {
        return Ok(None);
    }
    if is_none(doc_opt) {
        return Ok(Some(false));
    }
    if is_empty_doc_string(m, doc_opt)? {
        return Ok(Some(true));
    }
    Ok(None)
}

// ---------------------------------------------------------------------------------------------
// Handlers

/// `checkDecl stx`: declarations, their constructors, computed fields and structure fields.
pub fn check_decl(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    let head = arg(stx, 0);
    let rest = arg(stx, 1);
    if kind(&arg(&arg(&head, 2), 0)) == cmd_kind("private") {
        return Ok(());
    }
    if has_deprecated(m, &arg(&head, 1))? {
        return Ok(());
    }
    let k = kind(&rest);
    if let Some(is_empty) = decl_modifiers_doc_status(m, &head)? {
        lint_decl_head(m, &k, arg(&arg(&rest, 1), 0), is_empty)?;
    }
    if k == cmd_kind("inductive") || k == cmd_kind("classInductive") {
        let decl_id = arg(&arg(&rest, 1), 0);
        for ctor in args(&arg(&rest, 4)) {
            let head = arg(&ctor, 2);
            let leading_empty = is_empty_doc_string(m, &arg(&ctor, 0))?;
            if !is_none(&arg(&ctor, 0)) && !leading_empty {
                // a non-empty leading doc comment
            } else if let Some(mods_empty) = decl_modifiers_doc_status(m, &head)? {
                lint_doc_status_field(
                    m,
                    leading_empty || mods_empty,
                    &decl_id,
                    arg(&ctor, 3),
                    "public constructor",
                )?;
            }
        }
        let computed = arg(&rest, 5);
        if !is_none(&computed) {
            for f in args(&arg(&arg(&computed, 0), 1)) {
                let head = arg(&f, 0);
                if let Some(is_empty) = decl_modifiers_doc_status(m, &head)? {
                    lint_doc_status_field(m, is_empty, &decl_id, arg(&f, 1), "computed field")?;
                }
            }
        }
    } else if kind(&rest) == cmd_kind("structure") {
        let fields = arg(&arg(&rest, 4), 2);
        if !is_none(&fields) {
            let redecls = field_redecl_starts(m);
            let parent = arg(&arg(&rest, 1), 0);
            let lint1 = |m: &mut CommandM<'_>, is_empty: bool, s: Syntax| -> R<()> {
                if let Some(start) = range_start(&s) {
                    if redecls.contains(&start) {
                        return Ok(());
                    }
                }
                lint_doc_status_field(m, is_empty, &parent, s, "public field")
            };
            for f in args(&arg(&fields, 0)) {
                let head = arg(&f, 0);
                if let Some(is_empty) = decl_modifiers_doc_status(m, &head)? {
                    if kind(&f) == cmd_kind("structSimpleBinder") {
                        lint1(m, is_empty, arg(&f, 1))?;
                    } else {
                        for s in args(&arg(&f, 2)) {
                            lint1(m, is_empty, s)?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// `stx.getRange?`'s start position.
fn range_start(stx: &Syntax) -> Option<usize> {
    use lean_types::init::prelude::PosRawApi;
    use lean_types::lean::syntax::RangeApi;
    let r = crate::data::vocab::syntax::get_range_q(stx, false);
    r.get().and_then(|r| r.start().byte_idx().to_small())
}

/// The start positions of the field redeclarations (`ofFieldRedeclInfo`) in the command's info
/// trees, as `InfoTree.foldInfo` visits them (only nodes under a context).
fn field_redecl_starts(m: &mut CommandM<'_>) -> std::collections::HashSet<usize> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::elab::info_tree::types::FieldRedeclInfoApi as _;
    use lean_types::lean::elab::info_tree::types::{
        ContextInfo, InfoState, InfoTree, InfoTreeView, InfoView,
    };
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let trees: Vec<InfoTree> = m.with_state(|s| {
        let st: &InfoState = s.info_state();
        use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
        st.trees().foldl(Vec::new(), |mut v, t| {
            v.push(t.clone());
            v
        })
    });
    fn go(t: &InfoTree, ctx: Option<ContextInfo>, out: &mut std::collections::HashSet<usize>) {
        match t.view() {
            InfoTreeView::Context { i, t } => {
                let c = crate::elab::info_tree::basic::merge_into_outer_q(
                    i.clone(),
                    match ctx {
                        Some(c) => lean_types::Option::some(c),
                        None => lean_types::Option::none(),
                    },
                );
                go(t, c.get().cloned(), out);
            }
            InfoTreeView::Node { i, children } => {
                if ctx.is_some() {
                    if let InfoView::OfFieldRedeclInfo { i: info } = i.view() {
                        if let Some(start) = range_start(info.stx()) {
                            out.insert(start);
                        }
                    }
                }
                let c2 = crate::elab::info_tree::basic::update_context_q(
                    match ctx {
                        Some(c) => lean_types::Option::some(c),
                        None => lean_types::Option::none(),
                    },
                    i,
                );
                let c2 = c2.get().cloned();
                children.foldl((), |(), c| go(c, c2.clone(), out));
            }
            _ => {}
        }
    }
    let mut out = std::collections::HashSet::new();
    for t in &trees {
        go(t, None, &mut out);
    }
    out
}

/// `checkInit stx`.
pub fn check_init(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if !is_none(&arg(stx, 2)) {
        if let Some(is_empty) = decl_modifiers_doc_status(m, &arg(stx, 0))? {
            lint_doc_status_named(m, is_empty, arg(&arg(stx, 2), 0), "initializer")?;
        }
    }
    Ok(())
}

fn is_local(stx: &Syntax) -> bool {
    kind(&arg(&arg(&arg(stx, 2), 0), 0)) == name(&["Lean", "Parser", "Term", "local"])
}

/// The handlers of `notation`, `syntax`, `macro` and `elab`: the doc status of `stx[0]` with the
/// attributes `stx[1]`, linted at the declaration name `stx[5][0][3]` if any, else at `stx[3]`.
fn check_notation_like(
    m: &mut CommandM<'_>,
    stx: &Syntax,
    check_tactic_alt: bool,
    what: &str,
) -> R<()> {
    if !is_local(stx) {
        if let Some(is_empty) = doc_opt_status(m, &arg(stx, 0), &arg(stx, 1), check_tactic_alt)? {
            if is_none(&arg(stx, 5)) {
                lint_doc_status(m, is_empty, arg(stx, 3), what)?;
            } else {
                lint_doc_status_named(m, is_empty, arg(&arg(&arg(stx, 5), 0), 3), what)?;
            }
        }
    }
    Ok(())
}

/// `checkNotation stx`.
pub fn check_notation(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    check_notation_like(m, stx, false, "notation")
}

/// `checkMixfix stx`.
pub fn check_mixfix(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if !is_local(stx) {
        if let Some(is_empty) = doc_opt_status(m, &arg(stx, 0), &arg(stx, 1), false)? {
            let atom = match arg(&arg(stx, 3), 0).view() {
                SyntaxView::Atom { val, .. } => val.as_str().to_string(),
                _ => String::new(),
            };
            if is_none(&arg(stx, 5)) {
                lint_doc_status(m, is_empty, arg(stx, 3), &atom)?;
            } else {
                lint_doc_status_named(m, is_empty, arg(&arg(&arg(stx, 5), 0), 3), &atom)?;
            }
        }
    }
    Ok(())
}

/// `checkSyntax stx`.
pub fn check_syntax(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    check_notation_like(m, stx, true, "syntax")
}

/// `mkSimpleHandler name declNameStxIdx stx`.
pub fn mk_simple_handler(
    m: &mut CommandM<'_>,
    what: &str,
    decl_name_stx_idx: usize,
    stx: &Syntax,
) -> R<()> {
    if is_missing_doc(m, &arg(stx, 0))? {
        if is_empty_doc_string(m, &arg(stx, 0))? {
            lint_empty_named(m, arg(stx, decl_name_stx_idx), what)?;
        } else {
            lint_named(m, arg(stx, decl_name_stx_idx), what)?;
        }
    }
    Ok(())
}

/// `checkMacro stx`.
pub fn check_macro(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    check_notation_like(m, stx, true, "macro")
}

/// `checkElab stx`.
pub fn check_elab(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    check_notation_like(m, stx, true, "elab")
}

/// `checkClassAbbrev stx`.
pub fn check_class_abbrev(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if let Some(is_empty) = decl_modifiers_doc_status(m, &arg(stx, 0))? {
        lint_doc_status_named(m, is_empty, arg(stx, 3), "class abbrev")?;
    }
    Ok(())
}

/// `checkRegisterOption stx`.
pub fn check_register_option(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    if let Some(is_empty) = decl_modifiers_doc_status(m, &arg(stx, 0))? {
        lint_doc_status_named(m, is_empty, arg(stx, 2), "option")?;
    }
    Ok(())
}

/// Port entries of the missing documentation linter.
pub mod entries {
    use super::*;

    fn string(s: &LString) -> &str {
        s.as_str()
    }

    /// `getLinterMissingDocs`.
    #[lean_obj::lean_export("Lean.Linter.getLinterMissingDocs", boxed)]
    pub fn get_linter_missing_docs(o: &LinterOptions) -> bool {
        super::get_linter_missing_docs(o)
    }
    /// `MissingDocs.SimpleHandler.toHandler`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.SimpleHandler.toHandler", boxed)]
    pub fn simple_handler_to_handler(
        m: &mut CommandM<'_>,
        h: Obj,
        enabled: bool,
        stx: Syntax,
    ) -> R<()> {
        super::simple_handler_to_handler(m, h, enabled, stx)
    }
    /// `MissingDocs.addBuiltinHandler`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.addBuiltinHandler", io, boxed)]
    pub fn add_builtin_handler(
        key: Name,
        h: Obj,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::add_builtin_handler(key, h)
    }
    /// `MissingDocs.lint`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lint", boxed)]
    pub fn lint(m: &mut CommandM<'_>, stx: Syntax, msg: LString) -> R<()> {
        super::lint(m, stx, string(&msg))
    }
    /// `MissingDocs.lintEmpty`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lintEmpty", boxed)]
    pub fn lint_empty(m: &mut CommandM<'_>, stx: Syntax, msg: LString) -> R<()> {
        super::lint_empty(m, stx, string(&msg))
    }
    /// `MissingDocs.lintNamed`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lintNamed", boxed)]
    pub fn lint_named(m: &mut CommandM<'_>, stx: Syntax, msg: LString) -> R<()> {
        super::lint_named(m, stx, string(&msg))
    }
    /// `MissingDocs.lintEmptyNamed`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lintEmptyNamed", boxed)]
    pub fn lint_empty_named(m: &mut CommandM<'_>, stx: Syntax, msg: LString) -> R<()> {
        super::lint_empty_named(m, stx, string(&msg))
    }
    /// `MissingDocs.lintField`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lintField", boxed)]
    pub fn lint_field(m: &mut CommandM<'_>, parent: &Syntax, stx: Syntax, msg: LString) -> R<()> {
        super::lint_field(m, parent, stx, string(&msg))
    }
    /// `MissingDocs.lintEmptyField`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lintEmptyField", boxed)]
    pub fn lint_empty_field(
        m: &mut CommandM<'_>,
        parent: &Syntax,
        stx: Syntax,
        msg: LString,
    ) -> R<()> {
        super::lint_empty_field(m, parent, stx, string(&msg))
    }
    /// `MissingDocs.lintStructField`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lintStructField", boxed)]
    pub fn lint_struct_field(
        m: &mut CommandM<'_>,
        parent: &Syntax,
        stx: Syntax,
        msg: LString,
    ) -> R<()> {
        super::lint_field(m, parent, stx, string(&msg))
    }
    /// `MissingDocs.isMissingDoc`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.isMissingDoc", boxed)]
    pub fn is_missing_doc(m: &mut CommandM<'_>, doc_opt: &Syntax) -> R<bool> {
        super::is_missing_doc(m, doc_opt)
    }
    /// `MissingDocs.hasInheritDoc`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.hasInheritDoc", boxed)]
    pub fn has_inherit_doc(attrs: &Syntax) -> bool {
        super::has_inherit_doc(attrs)
    }
    /// `MissingDocs.hasTacticAlt`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.hasTacticAlt", boxed)]
    pub fn has_tactic_alt(attrs: &Syntax) -> bool {
        super::has_tactic_alt(attrs)
    }
    /// `MissingDocs.declModifiersDocStatus`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.declModifiersDocStatus", boxed)]
    pub fn decl_modifiers_doc_status(
        m: &mut CommandM<'_>,
        mods: &Syntax,
    ) -> R<lean_types::Option<lean_types::Boxed<bool>>> {
        use lean_types::BoxedApi;
        Ok(match super::decl_modifiers_doc_status(m, mods)? {
            Some(b) => lean_types::Option::some(lean_types::Boxed::new(b)),
            None => lean_types::Option::none(),
        })
    }
    /// `MissingDocs.declModifiersPubNoDoc`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.declModifiersPubNoDoc", boxed)]
    pub fn decl_modifiers_pub_no_doc(m: &mut CommandM<'_>, mods: &Syntax) -> R<bool> {
        super::decl_modifiers_pub_no_doc(m, mods)
    }
    /// `MissingDocs.lintDeclHead`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.lintDeclHead", boxed)]
    pub fn lint_decl_head(m: &mut CommandM<'_>, k: &Name, id: Syntax, is_empty: bool) -> R<()> {
        super::lint_decl_head(m, k, id, is_empty)
    }
    /// `MissingDocs.checkDecl`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.declaration",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkDecl",
        lean_src = "Lean/Linter/MissingDocs.lean:196"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkDecl", boxed)]
    pub fn check_decl(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_decl(m, stx)
    }
    /// `MissingDocs.checkInit`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.initialize",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkInit",
        lean_src = "Lean/Linter/MissingDocs.lean:242"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkInit", boxed)]
    pub fn check_init(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_init(m, stx)
    }
    /// `MissingDocs.checkNotation`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.notation",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkNotation",
        lean_src = "Lean/Linter/MissingDocs.lean:248"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkNotation", boxed)]
    pub fn check_notation(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_notation(m, stx)
    }
    /// `MissingDocs.checkMixfix`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.mixfix",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkMixfix",
        lean_src = "Lean/Linter/MissingDocs.lean:255"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkMixfix", boxed)]
    pub fn check_mixfix(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_mixfix(m, stx)
    }
    /// `MissingDocs.checkSyntax`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.syntax",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkSyntax",
        lean_src = "Lean/Linter/MissingDocs.lean:262"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkSyntax", boxed)]
    pub fn check_syntax(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_syntax(m, stx)
    }
    /// `MissingDocs.mkSimpleHandler`.
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.mkSimpleHandler", boxed)]
    pub fn mk_simple_handler(
        m: &mut CommandM<'_>,
        what: LString,
        idx: &lean_obj::Nat,
        stx: &Syntax,
    ) -> R<()> {
        let i = idx.to_small().unwrap_or(usize::MAX);
        super::mk_simple_handler(m, string(&what), i, stx)
    }
    /// `MissingDocs.checkSyntaxAbbrev`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.syntaxAbbrev",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkSyntaxAbbrev",
        lean_src = "Lean/Linter/MissingDocs.lean:276"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkSyntaxAbbrev", boxed)]
    pub fn check_syntax_abbrev(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::mk_simple_handler(m, "syntax", 2, stx)
    }
    /// `MissingDocs.checkSyntaxCat`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.syntaxCat",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkSyntaxCat",
        lean_src = "Lean/Linter/MissingDocs.lean:279"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkSyntaxCat", boxed)]
    pub fn check_syntax_cat(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::mk_simple_handler(m, "syntax category", 2, stx)
    }
    /// `MissingDocs.checkMacro`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.macro",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkMacro",
        lean_src = "Lean/Linter/MissingDocs.lean:282"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkMacro", boxed)]
    pub fn check_macro(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_macro(m, stx)
    }
    /// `MissingDocs.checkElab`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.elab",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkElab",
        lean_src = "Lean/Linter/MissingDocs.lean:289"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkElab", boxed)]
    pub fn check_elab(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_elab(m, stx)
    }
    /// `MissingDocs.checkClassAbbrev`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.classAbbrev",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkClassAbbrev",
        lean_src = "Lean/Linter/MissingDocs.lean:296"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkClassAbbrev", boxed)]
    pub fn check_class_abbrev(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_class_abbrev(m, stx)
    }
    /// `MissingDocs.checkSimpLike`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Tactic.declareSimpLikeTactic",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkSimpLike",
        lean_src = "Lean/Linter/MissingDocs.lean:301"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkSimpLike", boxed)]
    pub fn check_simp_like(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::mk_simple_handler(m, "simp-like tactic", 2, stx)
    }
    /// `MissingDocs.checkRegisterBuiltinOption`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Option.registerBuiltinOption",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkRegisterBuiltinOption",
        lean_src = "Lean/Linter/MissingDocs.lean:304"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkRegisterBuiltinOption", boxed)]
    pub fn check_register_builtin_option(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::mk_simple_handler(m, "option", 3, stx)
    }
    /// `MissingDocs.checkRegisterOption`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Option.registerOption",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkRegisterOption",
        lean_src = "Lean/Linter/MissingDocs.lean:307"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkRegisterOption", boxed)]
    pub fn check_register_option(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::check_register_option(m, stx)
    }
    /// `MissingDocs.checkRegisterSimpAttr`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.registerSimpAttr",
        arity = "4",
        wrap = "Lean.Linter.MissingDocs.SimpleHandler.toHandler",
        wrap_arity = "6",
        decl = "Lean.Linter.MissingDocs.checkRegisterSimpAttr",
        lean_src = "Lean/Linter/MissingDocs.lean:312"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.checkRegisterSimpAttr", boxed)]
    pub fn check_register_simp_attr(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
        super::mk_simple_handler(m, "simp attr", 2, stx)
    }
}

// ---------------------------------------------------------------------------------------------
// The linter (`missingDocs._lam_0`, its `run`) and the `mutual` handler

mod run_imports {
    pub use crate::elab::linter::rt_helpers::get_linter_options;
    lean_obj::import! {
        /// `getHandlers env`.
        pub fn get_handlers(env: lean_types::lean::environment::LeanEnvironment) -> lean_obj::Obj =
            "l_Lean_Linter_MissingDocs_getHandlers";
    }
}

/// `missingDocs.run stx`: the handler registered for the command's kind, if any, run with
/// whether `linter.missingDocs` is on.
pub fn run(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    use slean_rt::containers::tree_map::TreeMapExt;
    type NameMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, Obj>;
    let env = m.with_state(|s| s.env().clone());
    let handlers = NameMap::from_obj(run_imports::get_handlers(env));
    let Some(h) = handlers
        .get(slean_rt::containers::name::quick_cmp, &kind(stx))
        .cloned()
    else {
        return Ok(());
    };
    let lo = run_imports::get_linter_options(m)?;
    let enabled = get_linter_missing_docs(&lo);
    lean_obj::closure::Closure::from_obj(h)
        .call(
            m,
            vec![Obj::boxed(enabled as usize), stx.clone().into_obj()],
        )
        .map_err(Exception::from_obj)?;
    Ok(())
}

/// `handleMutual _ stx`: the linter run on every command of a `mutual` block.
pub fn handle_mutual(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    for c in args(&arg(stx, 1)) {
        run(m, &c)?;
    }
    Ok(())
}

/// `handleIn _ stx`: the linter run on the command after `in`, under the options a `set_option …
/// in` sets (unlike `withSetOptionIn`, it descends into any `in`).
pub fn handle_in(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    let head = arg(stx, 0);
    let inner = arg(stx, 2);
    if kind(&head) == name(&["Lean", "Parser", "Command", "set_option"]) {
        crate::elab::linter::basic::with_set_option_scope(m, &head, |m| {
            run(m, &inner)?;
            Ok(Obj::boxed(0))
        })?;
        Ok(())
    } else {
        run(m, &inner)
    }
}

/// Port entries of the linter's `run` and the `mutual` handler.
pub mod run_entries {
    use super::*;

    /// `missingDocs._lam_0` (`run`).
    #[lean_obj::lean_export(
        "Lean.Linter.MissingDocs.missingDocs._lam_0",
        via = "Lean.Elab.Command.CommandElabM",
        boxed
    )]
    pub fn lam_0(m: &mut CommandM<'_>, stx: Obj) -> R<Obj> {
        run(m, &Syntax::from_obj(stx))?;
        Ok(Obj::boxed(0))
    }
    /// `MissingDocs.handleMutual`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.mutual",
        arity = "5",
        decl = "Lean.Linter.MissingDocs.handleMutual",
        lean_src = "Lean/Linter/MissingDocs.lean:328"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.handleMutual", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn handle_mutual(m: &mut CommandM<'_>, _enabled: bool, stx: &Syntax) -> R<()> {
        super::handle_mutual(m, stx)
    }
    /// `MissingDocs.handleIn`.
    #[lean_obj::builtin_registrar(
        "Lean.Linter.MissingDocs.addBuiltinHandler",
        names = "Lean.Parser.Command.in",
        arity = "5",
        decl = "Lean.Linter.MissingDocs.handleIn",
        lean_src = "Lean/Linter/MissingDocs.lean:315"
    )]
    #[lean_obj::lean_export("Lean.Linter.MissingDocs.handleIn", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn handle_in(m: &mut CommandM<'_>, _enabled: bool, stx: &Syntax) -> R<()> {
        super::handle_in(m, stx)
    }
}

lean_obj::global! {
    /// `missingDocsExt : PersistentEnvExtension (Name × Name) (Name × Name × Handler)
    /// (List (Name × Name) × NameMap Handler)` (registered at startup).
    pub static MISSING_DOCS_EXT: Obj = "l_Lean_Linter_MissingDocs_missingDocsExt";
}

lean_obj::import! {
    /// `PersistentEnvExtension.getState` (its type arguments erased).
    fn persistent_get_state(inst: Obj, ext: &Obj, env: lean_types::lean::environment::LeanEnvironment, async_mode: &Obj, async_decl: Obj, gen_recorded: u8) -> Obj =
        "l_Lean_PersistentEnvExtension_getState___redArg";
}

/// `getHandlers env` (src/Lean/Linter/MissingDocs.lean): `(missingDocsExt.getState env).2`, the
/// getter's defaults (`asyncMode := ext.toEnvExtension.asyncMode`, `asyncDecl := .anonymous`,
/// `genRecorded := false`).
#[lean_obj::lean_export("Lean.Linter.MissingDocs.getHandlers")]
pub fn get_handlers(env: lean_types::lean::environment::LeanEnvironment) -> Obj {
    // `Inhabited (List (Name × Name) × NameMap Handler)`: `([], {})`, for the getter's panic path
    persistent_state_snd(MISSING_DOCS_EXT.get(), env, Obj::boxed(1))
}

/// `(ext.getState env).2` for a persistent extension whose state is a pair, with the getter's
/// source defaults (`asyncMode := ext.toEnvExtension.asyncMode`, `asyncDecl := .anonymous`,
/// `genRecorded := false`); `snd_default` is the pair's second half in its `Inhabited` default
/// (the first is `[]`), for the getter's panic path.
pub(crate) fn persistent_state_snd(
    ext: &Obj,
    env: lean_types::lean::environment::LeanEnvironment,
    snd_default: Obj,
) -> Obj {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use lean_types::{Prod, ProdApi as _};
    let mode = PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(ext)
        .to_env_extension()
        .async_mode()
        .clone()
        .into_obj();
    let default = Prod::<Obj, Obj>::new(Obj::boxed(0), snd_default).into_obj();
    let st = persistent_get_state(default, ext, env, &mode, Obj::boxed(0), 0);
    Prod::<Obj, Obj>::from_obj(st).snd().clone()
}

lean_obj::import! {
    /// `SimpleHandler.toHandler h` (its handler arguments left), over its exported entry.
    pap fn simple_handler_to_handler_pap(h: Obj) -> lean_obj::closure::Closure = "l_Lean_Linter_MissingDocs_SimpleHandler_toHandler___boxed" / 6;
}

/// `mkHandlerUnsafe constName : ImportM Handler` (src/Lean/Linter/MissingDocs.lean): the
/// constant's value through `evalConst`, a `SimpleHandler` wrapped by `toHandler`; an unknown
/// constant or another type an `IO.userError`.
#[lean_obj::lean_export("Lean.Linter.MissingDocs.mkHandlerUnsafe", io, boxed)]
pub fn mk_handler_unsafe(
    const_name: Name,
    ctx: &lean_types::lean::environment::Context,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::init::system::io_error::{Error as IoError, ErrorApi as _};
    use lean_types::lean::environment::ContextApi as _;
    use lean_types::lean::expr::ExprView;
    let env = ctx.env().clone();
    let opts = ctx.opts().clone();
    let shown = slean_init::core_data::init::data::to_string::name::name_to_string(
        const_name.clone(),
        true,
    );
    let Some(info) = crate::env::environment::find_q(env.clone(), const_name.clone(), false)
        .get()
        .cloned()
    else {
        return Err(IoError::user_error(LString::new(&format!(
            "Unknown constant `{}`",
            shown.as_str()
        ))));
    };
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let simple = name(&["Lean", "Linter", "MissingDocs", "SimpleHandler"]);
    let handler = name(&["Lean", "Linter", "MissingDocs", "Handler"]);
    let eval = || -> Result<Obj, IoError> {
        let r = crate::env::environment::eval_const(&env, &opts, &const_name, true);
        match r.view() {
            ExceptView::Error { a0 } => Err(IoError::user_error(a0.clone())),
            ExceptView::Ok { a0 } => Ok(a0.clone()),
        }
    };
    match ty.view() {
        ExprView::Const { decl_name, .. } if *decl_name == simple => {
            let h = eval()?;
            Ok(simple_handler_to_handler_pap(h).into_obj())
        }
        ExprView::Const { decl_name, .. } if *decl_name == handler => eval(),
        _ => Err(IoError::user_error(LString::new(&format!(
            "unexpected missing docs handler at '{}', `MissingDocs.Handler` or `MissingDocs.SimpleHandler` expected",
            shown.as_str()
        )))),
    }
}

/// `addHandler env declName key h` (src/Lean/Linter/MissingDocs.lean): `missingDocsExt.addEntry
/// env (declName, key, h)` (the `addEntry` defaults: the extension's own `asyncMode`, no
/// `asyncDecl`, no write log).
#[lean_obj::lean_export("Lean.Linter.MissingDocs.addHandler")]
pub fn add_handler(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: lean_types::init::prelude::Name,
    key: lean_types::init::prelude::Name,
    h: Obj,
) -> lean_types::lean::environment::LeanEnvironment {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext = PersistentEnvExtension::<Obj, Obj, Obj>::from_obj(MISSING_DOCS_EXT.get().clone());
    let mode = ext.to_env_extension().async_mode().clone();
    let entry = lean_types::Prod::<lean_types::init::prelude::Name, Obj>::new(
        decl_name,
        lean_obj::Value::into_obj(
            lean_types::Prod::<lean_types::init::prelude::Name, Obj>::new(key, h),
        ),
    );
    crate::env::environment::add_entry(
        ext,
        env,
        lean_obj::Value::into_obj(entry),
        &mode,
        lean_types::init::prelude::Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}
