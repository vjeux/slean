//! The `getArgs` wrappers of `Lean.Elab.DocString.Builtin` and `.Keywords`' roles, code blocks and
//! commands: the definitions `genWrapper` (Lean/Elab/DocString.lean, Lean v4.35.0; Copyright Lean
//! FRO, LLC; Apache 2.0) elaborates for each `@[builtin_doc_*]` declaration. Each takes the
//! parameters from the argument list in order (`getPositional`, `getNamed`, `getMany`, `getFlag`),
//! checks that none is left (`done`) and runs the declaration on them and the content, in
//! `StateT (Array (TSyntax `doc_arg)) DocM`.

use super::keywords;
use crate::doc::elab::doc_string::constants as k;
use crate::doc::elab::doc_string::{self as ds, Blk, Inl};
use lean_obj::{LArray, LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, TSyntax};
use lean_types::lean::elab::doc_string::FromDocArg;
use lean_types::lean::exception::Exception;
use lean_types::monad::DocM;
use lean_types::{BoxedApi as _, Option as LOption, OptionApi, Prod, ProdApi};

type R<T> = core::result::Result<T, Exception>;
type Args = LArray<TSyntax>;

fn nm(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

fn erase<T: Value>(inst: FromDocArg<T>) -> FromDocArg<Obj> {
    FromDocArg::from_obj(inst.into_obj())
}

// The instances the wrappers were elaborated with (closed terms, built once).
static OPTION_STR_LIT: LeanLazy<FromDocArg<Obj>> = LeanLazy::new(|| {
    erase(k::inst_from_doc_arg_option(erase(
        k::inst_from_doc_arg_str_lit(),
    )))
});
static OPTION_IDENT: LeanLazy<FromDocArg<Obj>> = LeanLazy::new(|| {
    erase(k::inst_from_doc_arg_option(erase(
        k::inst_from_doc_arg_ident(),
    )))
});
static OPTION_SEVERITY: LeanLazy<FromDocArg<Obj>> = LeanLazy::new(|| {
    erase(k::inst_from_doc_arg_option(erase(
        k::inst_from_doc_arg_with_syntax(erase(k::inst_from_doc_arg_message_severity())),
    )))
});
static IDENT: LeanLazy<FromDocArg<Obj>> = LeanLazy::new(|| erase(k::inst_from_doc_arg_ident()));
static STRING: LeanLazy<FromDocArg<Obj>> = LeanLazy::new(|| erase(k::inst_from_doc_arg_string()));
static DATA_VALUE: LeanLazy<FromDocArg<Obj>> =
    LeanLazy::new(|| erase(k::inst_from_doc_arg_data_value()));

fn doc_scope_inst() -> FromDocArg<Obj> {
    erase(
        crate::lean_globals::lean::elab::doc_string::builtin::scopes::INST_FROM_DOC_ARG_DOC_SCOPE
            .get()
            .clone(),
    )
}

/// A positional argument.
fn positional(m: &mut DocM<'_>, inst: &FromDocArg<Obj>, name: &str, args: Args) -> R<(Obj, Args)> {
    let p = ds::get_positional(m, inst.clone(), nm(name), args)?;
    Ok((p.fst().clone(), p.snd().clone()))
}

/// A named argument with its default.
fn named(
    m: &mut DocM<'_>,
    inst: &FromDocArg<Obj>,
    name: &str,
    default: Obj,
    args: Args,
) -> R<(Obj, Args)> {
    let p = ds::get_named(m, inst.clone(), &nm(name), default, args)?;
    Ok((p.fst().clone(), p.snd().clone()))
}

/// A flag with its default.
fn flag(m: &mut DocM<'_>, name: &str, default: bool, args: Args) -> R<(u8, Args)> {
    let p = ds::get_flag(m, &nm(name), default, args)?;
    Ok((p.fst().get() as u8, p.snd().clone()))
}

/// `done`: no argument is left.
fn no_more(m: &mut DocM<'_>, args: Args) -> R<Args> {
    Ok(ds::done(m, args)?.snd().clone())
}

fn done<T: Value>(r: T, args: Args) -> R<Prod<T, Args>> {
    Ok(Prod::new(r, args))
}

/// `none : Option α`.
fn none() -> Obj {
    LOption::<Obj>::none().into_obj()
}

/// `DocScope.local`.
fn scope_local() -> Obj {
    use lean_types::lean::elab::doc_string::builtin::scopes::{DocScope, DocScopeApi as _};
    DocScope::local().into_obj()
}

/// `mkIdent .anonymous`.
fn anonymous_ident() -> Obj {
    slean_init::core_data::init::meta::defs::mk_ident(Name::anonymous()).into_obj()
}

/// Asserts that an equality holds.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.assert.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1281",
    doc,
    doc_end = "\n",
    range = "1281:2-1281:18",
    selection = "1281:2-1281:18"
)]
#[lean_obj::lean_export("Lean.Doc.assert.getArgs", boxed)]
pub fn assert_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::assert(m, xs)?, args)
}

/// Asserts that two terms are definitionally equal.
///
/// The terms are provided as two separate code elements, optionally followed by a third code element
/// that contains the type at which the terms are elaborated e.g.
/// `` {assert'}[`Nat.zero` `Nat.zero` `Nat`] ``.
///
/// Unlike `assert`, this role doesn't use the equality type, because it is needed in the prelude,
/// before the `=` notation is introduced.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.assert'.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1246",
    doc,
    doc_end = "\n",
    range = "1246:2-1246:18",
    selection = "1246:2-1246:18"
)]
#[lean_obj::lean_export("Lean.Doc.assert'.getArgs", boxed)]
pub fn assert_prime_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::assert_prime(m, xs)?, args)
}

/// A reference to an attribute or attribute-application syntax.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.attr.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:407",
    doc,
    doc_end = "\n",
    range = "407:2-407:18",
    selection = "407:2-407:18"
)]
#[lean_obj::lean_export("Lean.Doc.attr.getArgs", boxed)]
pub fn attr_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::attr(m, xs)?, args)
}

/// A reference to a conv tactic.
///
/// In `` {conv}`T` ``, `T` can be any of the following:
/// * The name of a conv tactic syntax kind (e.g. `Lean.Parser.Tactic.Conv.lhs`)
/// * Valid conv tactic syntax, potentially including antiquotations (e.g. `lhs`)
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.conv.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:383",
    doc,
    doc_end = "\n",
    range = "383:2-383:18",
    selection = "383:2-383:18"
)]
#[lean_obj::lean_export("Lean.Doc.conv.getArgs", boxed)]
pub fn conv_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::conv(m, xs)?, args)
}

/// An instance metavariable to be discussed in the remainder of the docstring.
///
/// This is similar to {given}, but the resulting variable is marked for instance synthesis
/// (with `BinderInfo.instImplicit`), and the name is optional.
///
/// There are two syntaxes that can be used:
///  * `` {givenInstance}`T` `` establishes an unnamed instance of type `T`.
///  * `` {givenInstance}`x : T` `` establishes a named instance `x` of type `T`.
///
/// Additionally, the contents of the code literal can be repeated, with comma separators.
///
/// If the `show` flag is `false` (default `true`), then the instance is not shown in the docstring.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.givenInstance.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:645",
    doc,
    doc_end = "\n",
    range = "645:2-645:18",
    selection = "645:2-645:18"
)]
#[lean_obj::lean_export("Lean.Doc.givenInstance.getArgs", boxed)]
pub fn given_instance_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (show, args) = flag(m, "show", true, args)?;
    let args = no_more(m, args)?;
    done(super::given_instance(m, show, xs)?, args)
}

/// A metavariable to be discussed in the remainder of the docstring.
///
/// There are four syntaxes that can be used:
/// * `` {given}`x` `` establishes `x`'s type as a metavariable.
/// * `` {given (type := "A")}`x` `` uses `A` as the type for metavariable `x`, but does not show that
///   to readers.
/// * `` {given}`x : A` `` uses `A` as the type for metavariable `x`.
/// * `` {given}`x = e` `` establishes `x` as an alias for the term `e`
///
/// Additionally, the contents of the code literal can be repeated, with comma separators.
///
/// If the `show` flag is `false` (default `true`), then the metavariable is not shown in the docstring.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.given.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:541",
    doc,
    doc_end = "\n",
    range = "541:2-541:18",
    selection = "541:2-541:18"
)]
#[lean_obj::lean_export("Lean.Doc.given.getArgs", boxed)]
pub fn given_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (ty, args) = named(m, OPTION_STR_LIT.get(), "type", none(), args)?;
    let (type_is_meta, args) = flag(m, "typeIsMeta", false, args)?;
    let (show, args) = flag(m, "show", true, args)?;
    let args = no_more(m, args)?;
    let ty = LOption::<TSyntax>::from_obj(ty);
    done(super::given(m, &ty, type_is_meta, show, xs)?, args)
}

/// Treats the provided term as Lean syntax in the documentation's scope.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.leanRole.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1107",
    doc,
    doc_end = "\n",
    range = "1107:2-1107:23",
    selection = "1107:2-1107:23"
)]
#[lean_obj::lean_export("Lean.Doc.leanRole.getArgs", boxed)]
pub fn lean_role_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (ty, args) = named(m, OPTION_STR_LIT.get(), "type", none(), args)?;
    let args = no_more(m, args)?;
    done(super::lean_role(m, LOption::from_obj(ty), xs)?, args)
}

/// Treats the provided term as Lean syntax in the documentation's scope.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.leanTerm.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1134",
    doc,
    doc_end = "\n",
    range = "1134:2-1134:24",
    selection = "1134:2-1134:24"
)]
#[lean_obj::lean_export("Lean.Doc.leanTerm.getArgs", boxed)]
pub fn lean_term_get_args(m: &mut DocM<'_>, code: &TSyntax, args: Args) -> R<Prod<Blk, Args>> {
    let args = no_more(m, args)?;
    done(super::lean_term(m, code)?, args)
}

/// Elaborates a sequence of Lean commands as examples.
///
/// To make examples self-contained, elaboration ignores the surrounding section scopes. Modifications
/// to the environment are preserved during a single documentation comment, and discarded afterwards.
///
/// The named argument `name` allows a name to be assigned to the code block; any messages created by
/// elaboration are saved under this name.
///
/// The flags `error` and `warning` indicate that an error or warning is expected in the code.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.lean.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:926",
    doc,
    doc_end = "\n",
    range = "926:2-926:24",
    selection = "926:2-926:24"
)]
#[lean_obj::lean_export("Lean.Doc.lean.getArgs", boxed)]
pub fn lean_get_args(m: &mut DocM<'_>, code: &TSyntax, args: Args) -> R<Prod<Blk, Args>> {
    let (name, args) = named(m, OPTION_IDENT.get(), "name", none(), args)?;
    let (error, args) = flag(m, "error", false, args)?;
    let (warning, args) = flag(m, "warning", false, args)?;
    let (show, args) = flag(m, "show", true, args)?;
    let args = no_more(m, args)?;
    done(
        super::lean_entry(m, LOption::from_obj(name), error, warning, show, code)?,
        args,
    )
}

/// Indicates that a code element is intended as just a literal string, with no further meaning.
///
/// This is equivalent to a bare code element, except suggestions will not be provided for it.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.lit.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1077",
    doc,
    doc_end = "\n",
    range = "1077:2-1077:18",
    selection = "1077:2-1077:18"
)]
#[lean_obj::lean_export("Lean.Doc.lit.getArgs", boxed)]
pub fn lit_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::lit(m, xs)?, args)
}

/// Constructs a link to the Lean language reference. Two positional arguments are expected:
/// * `domain` should be one of the valid domains, such as `section`.
/// * `name` should be the content's canonical name in the domain.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.manual.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1345",
    doc,
    doc_end = "\n",
    range = "1345:2-1345:18",
    selection = "1345:2-1345:18"
)]
#[lean_obj::lean_export("Lean.Doc.manual.getArgs", boxed)]
pub fn manual_get_args(m: &mut DocM<'_>, content: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (domain, args) = positional(m, IDENT.get(), "domain", args)?;
    let (name, args) = positional(m, STRING.get(), "name", args)?;
    let args = no_more(m, args)?;
    let name = LString::from_obj(name);
    done(
        super::manual(m, TSyntax::from_obj(domain), &name, content)?,
        args,
    )
}

/// Displays a name, without attempting to elaborate implicit arguments.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.module.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:255",
    doc,
    doc_end = "\n",
    range = "255:2-255:18",
    selection = "255:2-255:18"
)]
#[lean_obj::lean_export("Lean.Doc.module.getArgs", boxed)]
pub fn module_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (checked, args) = flag(m, "checked", true, args)?;
    let args = no_more(m, args)?;
    done(super::module(m, checked, xs)?, args)
}

/// Displays a name, without attempting to elaborate implicit arguments.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.name.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:167",
    doc,
    doc_end = "\n",
    range = "167:2-167:18",
    selection = "167:2-167:18"
)]
#[lean_obj::lean_export("Lean.Doc.name.getArgs", boxed)]
pub fn name_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    use lean_types::lean::elab::doc_string::builtin::scopes::DocScope;
    let (full, args) = named(m, OPTION_IDENT.get(), "full", none(), args)?;
    let (scope, args) = named(m, &doc_scope_inst(), "scope", scope_local(), args)?;
    let args = no_more(m, args)?;
    done(
        super::name(m, LOption::from_obj(full), DocScope::from_obj(scope), xs)?,
        args,
    )
}

/// Opens a namespace in the remainder of the documentation comment.
///
/// The `+scoped` flag causes scoped instances and attributes to be activated, but no identifiers are
/// brought into scope. The named argument `only`, which can be repeated, specifies a subset of names to
/// bring into scope from the namespace.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.open.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1306",
    doc,
    doc_end = "\n",
    range = "1306:2-1306:21",
    selection = "1306:2-1306:21"
)]
#[lean_obj::lean_export("Lean.Doc.open.getArgs", boxed)]
pub fn open_get_args(m: &mut DocM<'_>, args: Args) -> R<Prod<Blk, Args>> {
    let (n, args) = positional(m, IDENT.get(), "n", args)?;
    let (scoped, args) = flag(m, "scoped", false, args)?;
    let p = ds::get_many(m, IDENT.get().clone(), &nm("only"), args)?;
    let (only, args) = (p.fst().clone().into_obj(), p.snd().clone());
    let args = no_more(m, args)?;
    done(super::open(m, TSyntax::from_obj(n), scoped, &only)?, args)
}

/// A reference to an option.
///
/// In `` {option}`O` ``, `O` can be either:
/// * The name of an option (e.g. `pp.all`)
/// * Syntax to set an option to a particular value (e.g. `set_option pp.all true`)
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.option.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1161",
    doc,
    doc_end = "\n",
    range = "1161:2-1161:18",
    selection = "1161:2-1161:18"
)]
#[lean_obj::lean_export("Lean.Doc.option.getArgs", boxed)]
pub fn option_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::option(m, xs)?, args)
}

/// Displays output from a named Lean code block.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.output.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1034",
    doc,
    doc_end = "\n",
    range = "1034:2-1034:24",
    selection = "1034:2-1034:24"
)]
#[lean_obj::lean_export("Lean.Doc.output.getArgs", boxed)]
pub fn output_get_args(m: &mut DocM<'_>, code: TSyntax, args: Args) -> R<Prod<Blk, Args>> {
    let (name, args) = positional(m, IDENT.get(), "name", args)?;
    let (severity, args) = named(m, OPTION_SEVERITY.get(), "severity", none(), args)?;
    let args = no_more(m, args)?;
    done(
        super::output(
            m,
            TSyntax::from_obj(name),
            LOption::from_obj(severity),
            code,
        )?,
        args,
    )
}

/// Sets the specified option to the specified value for the remainder of the comment.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.set_option.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:1329",
    doc,
    doc_end = "\n",
    range = "1329:2-1329:21",
    selection = "1329:2-1329:21"
)]
#[lean_obj::lean_export("Lean.Doc.set_option.getArgs", boxed)]
pub fn set_option_get_args(m: &mut DocM<'_>, args: Args) -> R<Prod<Blk, Args>> {
    use lean_types::lean::data::kv_map::DataValue;
    let (option, args) = positional(m, IDENT.get(), "option", args)?;
    let (value, args) = positional(m, DATA_VALUE.get(), "value", args)?;
    let args = no_more(m, args)?;
    done(
        super::set_option(m, TSyntax::from_obj(option), DataValue::from_obj(value))?,
        args,
    )
}

/// A reference to a syntax category.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.syntaxCat.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:481",
    doc,
    doc_end = "\n",
    range = "481:2-481:18",
    selection = "481:2-481:18"
)]
#[lean_obj::lean_export("Lean.Doc.syntaxCat.getArgs", boxed)]
pub fn syntax_cat_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::syntax_cat(m, xs)?, args)
}

/// A description of syntax in the provided category.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.syntax.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:507",
    doc,
    doc_end = "\n",
    range = "507:2-507:18",
    selection = "507:2-507:18"
)]
#[lean_obj::lean_export("Lean.Doc.syntax.getArgs", boxed)]
pub fn syntax_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (cat, args) = positional(m, IDENT.get(), "cat", args)?;
    let args = no_more(m, args)?;
    done(super::syntax(m, TSyntax::from_obj(cat), xs)?, args)
}

/// A reference to a tactic.
///
/// In `` {tactic}`T` ``, `T` can be any of the following:
/// * The name of a tactic syntax kind (e.g. `Lean.Parser.Tactic.induction`)
/// * The first token of a tactic (e.g. `induction`)
/// * Valid tactic syntax, potentially including antiquotations (e.g. `intro $x*`)
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.tactic.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin.lean:318",
    doc,
    doc_end = "\n",
    range = "318:2-318:18",
    selection = "318:2-318:18"
)]
#[lean_obj::lean_export("Lean.Doc.tactic.getArgs", boxed)]
pub fn tactic_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (checked, args) = flag(m, "checked", true, args)?;
    let args = no_more(m, args)?;
    done(super::tactic(m, checked, xs)?, args)
}

/// A reference to a particular syntax kind, via one of its atoms.
///
/// It is an error if the syntax kind can't be automatically determined to contain the atom, or if
/// multiple syntax kinds contain it. If the parser for the syntax kind is sufficiently complex,
/// detection may fail.
///
/// Specifying the category or kind using the named arguments `cat` and `of` can narrow down the
/// process.
///
/// Use `kw?` to receive a suggestion of a specific kind, and `kw!` to disable the check.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.kw.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin/Keywords.lean:431",
    doc,
    doc_end = "\n",
    range = "431:2-431:18",
    selection = "431:2-431:18"
)]
#[lean_obj::lean_export("Lean.Doc.kw.getArgs", boxed)]
pub fn kw_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (cat, args) = named(m, IDENT.get(), "cat", anonymous_ident(), args)?;
    let (of, args) = named(m, IDENT.get(), "of", anonymous_ident(), args)?;
    let args = no_more(m, args)?;
    done(
        keywords::kw(m, &TSyntax::from_obj(cat), TSyntax::from_obj(of), xs)?,
        args,
    )
}

/// A reference to a particular syntax kind, via one of its atoms.
///
/// It is an error if the syntax kind can't be automatically determined to contain the atom, or if
/// multiple syntax kinds contain it. If the parser for the syntax kind is sufficiently complex,
/// detection may fail.
///
/// Specifying the category or kind using the named arguments `cat` and `of` can narrow down the
/// process.
///
/// Use `kw?` to receive a suggestion of a specific kind, and `kw!` to disable the check.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.kw?.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin/Keywords.lean:437",
    doc,
    doc_end = "\n",
    range = "437:18-437:34",
    selection = "437:18-437:34"
)]
#[lean_obj::lean_export("Lean.Doc.kw?.getArgs", boxed)]
pub fn kw_q_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (cat, args) = named(m, IDENT.get(), "cat", anonymous_ident(), args)?;
    let (of, args) = named(m, IDENT.get(), "of", anonymous_ident(), args)?;
    let args = no_more(m, args)?;
    done(
        keywords::kw_q(m, &TSyntax::from_obj(cat), TSyntax::from_obj(of), xs)?,
        args,
    )
}

/// A reference to a particular syntax kind, via one of its atoms.
///
/// It is an error if the syntax kind can't be automatically determined to contain the atom, or if
/// multiple syntax kinds contain it. If the parser for the syntax kind is sufficiently complex,
/// detection may fail.
///
/// Specifying the category or kind using the named arguments `cat` and `of` can narrow down the
/// process.
///
/// Use `kw?` to receive a suggestion of a specific kind, and `kw!` to disable the check.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.kw!.getArgs",
    lean_src = "Lean/Elab/DocString/Builtin/Keywords.lean:461",
    doc,
    doc_end = "\n",
    range = "461:18-461:34",
    selection = "461:18-461:34"
)]
#[lean_obj::lean_export("Lean.Doc.kw!.getArgs", boxed)]
pub fn kw_bang_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    use lean_types::lean::elab::doc_string::builtin::scopes::DocScope;
    let (of, args) = named(m, OPTION_IDENT.get(), "of", none(), args)?;
    let (scope, args) = named(m, &doc_scope_inst(), "scope", scope_local(), args)?;
    let args = no_more(m, args)?;
    done(
        keywords::kw_bang(m, LOption::from_obj(of), DocScope::from_obj(scope), xs)?,
        args,
    )
}
