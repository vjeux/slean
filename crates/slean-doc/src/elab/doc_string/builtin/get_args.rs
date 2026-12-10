//! The `getArgs` wrappers of `Lean.Elab.DocString.Builtin` and `.Keywords`' roles, code blocks and
//! commands: the definitions `genWrapper` (Lean/Elab/DocString.lean, Lean v4.36.0; Copyright Lean
//! FRO, LLC; Apache 2.0) elaborates for each `@[builtin_doc_*]` declaration. Each takes the
//! parameters from the argument list in order (`takePositional`, `takeNamed`, `takeMany`,
//! `takeFlag`), checks that none is left (`noMoreArgs`) and runs the declaration on them and the
//! content, in `StateT (Array (TSyntax `arg)) DocM`.

use super::keywords;
use crate::elab::doc_string::constants as k;
use crate::elab::doc_string::{self as ds, Blk, Inl};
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
        lean_calls::lean::elab::doc_string::builtin::scopes::INST_FROM_DOC_ARG_DOC_SCOPE
            .get()
            .clone(),
    )
}

/// A positional argument.
fn positional(m: &mut DocM<'_>, inst: &FromDocArg<Obj>, name: &str, args: Args) -> R<(Obj, Args)> {
    let p = ds::take_positional(m, inst.clone(), nm(name), args)?;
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
    let p = ds::take_named(m, inst.clone(), &nm(name), default, args)?;
    Ok((p.fst().clone(), p.snd().clone()))
}

/// A flag with its default.
fn flag(m: &mut DocM<'_>, name: &str, default: bool, args: Args) -> R<(u8, Args)> {
    let p = ds::take_flag(m, &nm(name), default, args)?;
    Ok((p.fst().get() as u8, p.snd().clone()))
}

/// `noMoreArgs`.
fn no_more(m: &mut DocM<'_>, args: Args) -> R<Args> {
    Ok(ds::no_more_args(m, args)?.snd().clone())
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
    lean_calls::init::meta::defs::lean_mk_ident(Name::anonymous()).into_obj()
}

/// `assert.getArgs`.
pub fn assert_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::assert(m, xs)?, args)
}

/// `assert'.getArgs`.
pub fn assert_prime_get_args(m: &mut DocM<'_>, xs: &Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::assert_prime(m, xs)?, args)
}

/// `attr.getArgs`.
pub fn attr_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::attr(m, xs)?, args)
}

/// `conv.getArgs`.
pub fn conv_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::conv(m, xs)?, args)
}

/// `givenInstance.getArgs`: `show` (a flag, on).
pub fn given_instance_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (show, args) = flag(m, "show", true, args)?;
    let args = no_more(m, args)?;
    done(super::given_instance(m, show, xs)?, args)
}

/// `given.getArgs`: `type` (named, `none`), `typeIsMeta` (a flag, off), `show` (a flag, on).
pub fn given_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (ty, args) = named(m, OPTION_STR_LIT.get(), "type", none(), args)?;
    let (type_is_meta, args) = flag(m, "typeIsMeta", false, args)?;
    let (show, args) = flag(m, "show", true, args)?;
    let args = no_more(m, args)?;
    let ty = LOption::<TSyntax>::from_obj(ty);
    done(super::given(m, &ty, type_is_meta, show, xs)?, args)
}

/// `leanRole.getArgs`: `type` (named, `none`).
pub fn lean_role_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (ty, args) = named(m, OPTION_STR_LIT.get(), "type", none(), args)?;
    let args = no_more(m, args)?;
    done(super::lean_role(m, LOption::from_obj(ty), xs)?, args)
}

/// `leanTerm.getArgs`.
pub fn lean_term_get_args(m: &mut DocM<'_>, code: &TSyntax, args: Args) -> R<Prod<Blk, Args>> {
    let args = no_more(m, args)?;
    done(super::lean_term(m, code)?, args)
}

/// `lean.getArgs`: `name` (named, `none`), `error` and `warning` (flags, off), `show` (a flag,
/// on).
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

/// `lit.getArgs`.
pub fn lit_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::lit(m, xs)?, args)
}

/// `manual.getArgs`: `domain` and `name` (positional).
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

/// `module.getArgs`: `checked` (a flag, on).
pub fn module_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (checked, args) = flag(m, "checked", true, args)?;
    let args = no_more(m, args)?;
    done(super::module(m, checked, xs)?, args)
}

/// `name.getArgs`: `full` (named, `none`), `scope` (named, `.local`).
pub fn name_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    use lean_types::lean::elab::doc_string::builtin::scopes::DocScope;
    let (full, args) = named(m, OPTION_IDENT.get(), "full", none(), args)?;
    let (scope, args) = named(m, &doc_scope_inst(), "scope", scope_local(), args)?;
    let args = no_more(m, args)?;
    done(
        super::name(m, LOption::from_obj(full), DocScope::from_obj(scope), xs)?,
        args,
    )
}

/// `open.getArgs`: `n` (positional), `scoped` (a flag, off), `only` (many).
pub fn open_get_args(m: &mut DocM<'_>, args: Args) -> R<Prod<Blk, Args>> {
    let (n, args) = positional(m, IDENT.get(), "n", args)?;
    let (scoped, args) = flag(m, "scoped", false, args)?;
    let p = ds::take_many(m, IDENT.get().clone(), &nm("only"), args)?;
    let (only, args) = (p.fst().clone().into_obj(), p.snd().clone());
    let args = no_more(m, args)?;
    done(super::open(m, TSyntax::from_obj(n), scoped, &only)?, args)
}

/// `option.getArgs`.
pub fn option_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::option(m, xs)?, args)
}

/// `output.getArgs`: `name` (positional), `severity` (named, `none`).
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

/// `set_option.getArgs`: `option` and `value` (positional).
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

/// `syntaxCat.getArgs`.
pub fn syntax_cat_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let args = no_more(m, args)?;
    done(super::syntax_cat(m, xs)?, args)
}

/// `syntax.getArgs`: `cat` (positional).
pub fn syntax_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (cat, args) = positional(m, IDENT.get(), "cat", args)?;
    let args = no_more(m, args)?;
    done(super::syntax(m, TSyntax::from_obj(cat), xs)?, args)
}

/// `tactic.getArgs`: `checked` (a flag, on).
pub fn tactic_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (checked, args) = flag(m, "checked", true, args)?;
    let args = no_more(m, args)?;
    done(super::tactic(m, checked, xs)?, args)
}

/// `kw.getArgs`: `cat` and `of` (named, `mkIdent .anonymous`).
pub fn kw_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (cat, args) = named(m, IDENT.get(), "cat", anonymous_ident(), args)?;
    let (of, args) = named(m, IDENT.get(), "of", anonymous_ident(), args)?;
    let args = no_more(m, args)?;
    done(
        keywords::kw(m, &TSyntax::from_obj(cat), TSyntax::from_obj(of), xs)?,
        args,
    )
}

/// `kw?.getArgs`: `cat` and `of` (named, `mkIdent .anonymous`).
pub fn kw_q_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    let (cat, args) = named(m, IDENT.get(), "cat", anonymous_ident(), args)?;
    let (of, args) = named(m, IDENT.get(), "of", anonymous_ident(), args)?;
    let args = no_more(m, args)?;
    done(
        keywords::kw_q(m, &TSyntax::from_obj(cat), TSyntax::from_obj(of), xs)?,
        args,
    )
}

/// `kw!.getArgs`: `of` (named, `none`), `scope` (named, `.local`).
pub fn kw_bang_get_args(m: &mut DocM<'_>, xs: Obj, args: Args) -> R<Prod<Inl, Args>> {
    use lean_types::lean::elab::doc_string::builtin::scopes::DocScope;
    let (of, args) = named(m, OPTION_IDENT.get(), "of", none(), args)?;
    let (scope, args) = named(m, &doc_scope_inst(), "scope", scope_local(), args)?;
    let args = no_more(m, args)?;
    done(
        keywords::kw_bang(m, LOption::from_obj(of), DocScope::from_obj(scope), xs)?,
        args,
    )
}
