//! Port of Lean v4.36.0's `src/Lean/Elab/DefView.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): definition kinds and the `DefView`s of `def`, `abbrev`, `theorem` and `example`
//! (`instance` and `opaque` views, which build syntax with quotations, stay compiled for now).

use crate::decl_util::{expand_decl_sig, expand_opt_decl_sig};
use crate::options::name_of;
use lean_calls::init::prelude::{get_arg, mk_null_node};
use lean_obj::{HashEq, LArray, LeanLazy, Nat, Value};
use lean_types::init::prelude::{Name, Syntax, TSyntaxApi};
use lean_types::lean::attributes::AttributeKind;
use lean_types::lean::elab::attributes::{Attribute, AttributeApi};
use lean_types::lean::elab::decl_modifiers::{ComputeKind, Modifiers, ModifiersApi};
use lean_types::lean::elab::def_view::{DefKind, DefView, DefViewApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::CommandM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type CommandResult<T> = Result<T, Exception>;

fn arg(stx: &Syntax, i: u64) -> Syntax {
    get_arg(stx, &Nat::from_u64(i))
}

fn name_beq(a: &Name, b: &Name) -> bool {
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(a.as_obj(), b.as_obj())
}

static INSTANCE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["instance"]));
static DEFEQ: LeanLazy<Name> = LeanLazy::new(|| name_of(&["defeq"]));
static INLINE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["inline"]));
static REDUCIBLE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["reducible"]));
static EXAMPLE_NAME: LeanLazy<Name> = LeanLazy::new(|| name_of(&["_example"]));
static DECL_ID: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declId"]));
static ABBREV: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "abbrev"]));
static DEFINITION: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "definition"]));
static THEOREM: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "theorem"]));
static OPAQUE: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "opaque"]));
static INSTANCE_CMD: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "instance"]));
static EXAMPLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "example"]));

/// `{ name := n }`: an attribute with the default kind and syntax.
fn attr(n: &Name) -> Attribute {
    Attribute::mk(AttributeKind::Global, n.clone(), Syntax::missing())
}

/// `DefKind.isTheorem`.
pub fn def_kind_is_theorem(k: DefKind) -> bool {
    k == DefKind::Theorem
}

/// `DefKind.isExample`.
pub fn def_kind_is_example(k: DefKind) -> bool {
    k == DefKind::Example
}

/// `DefView.isInstance`: whether the view carries the `instance` attribute.
pub fn def_view_is_instance(view: &DefView) -> bool {
    view.modifiers()
        .attrs()
        .iter()
        .any(|a| name_beq(a.name(), INSTANCE.get()))
}

/// `DefView.markDefEq`: the `defeq` attribute first, without other `defeq` attributes.
pub fn def_view_mark_def_eq(view: DefView) -> DefView {
    let modifiers = view.modifiers().clone();
    let attrs: Vec<Attribute> = modifiers
        .attrs()
        .iter()
        .filter(|a| !name_beq(a.name(), DEFEQ.get()))
        .cloned()
        .collect();
    let modifiers = modifiers.with_attrs(LArray::from_vec(attrs));
    let modifiers = crate::decl_modifiers::modifiers_add_first_attr(modifiers, attr(DEFEQ.get()));
    view.with_modifiers(modifiers)
}

/// `mkNullNode stx.getArgs[*...n]`: the first `n` arguments as a null node.
fn header_ref(stx: &Syntax, n: usize) -> Syntax {
    let args = lean_calls::init::prelude::get_args(stx);
    let v: Vec<Syntax> = args.iter().take(n).cloned().collect();
    mk_null_node(LArray::from_vec(v))
}

fn doc_string_q(modifiers: &Modifiers) -> LOption<lean_types::init::prelude::TSyntax> {
    modifiers.doc_string_q().clone()
}

#[allow(clippy::too_many_arguments)]
fn def_view(
    kind: DefKind,
    stx: &Syntax,
    header_args: usize,
    modifiers: Modifiers,
    decl_id: Syntax,
    binders: Syntax,
    type_q: LOption<Syntax>,
    value: Syntax,
    deriving_q: LOption<LArray<Syntax>>,
) -> DefView {
    let doc = doc_string_q(&modifiers);
    DefView::mk(
        kind,
        stx.clone(),
        header_ref(stx, header_args),
        modifiers,
        decl_id,
        binders,
        type_q,
        value,
        doc,
        LOption::none(),
        deriving_q,
    )
}

/// `mkDefViewOfAbbrev modifiers stx`: `abbrev` is an inline, reducible definition.
pub fn mk_def_view_of_abbrev(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_opt_decl_sig(&arg(stx, 2));
    let modifiers = crate::decl_modifiers::modifiers_add_attr(modifiers, attr(INLINE.get()));
    let modifiers = crate::decl_modifiers::modifiers_add_attr(modifiers, attr(REDUCIBLE.get()));
    def_view(
        DefKind::Abbrev,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        sig.snd().clone(),
        arg(stx, 3),
        LOption::none(),
    )
}

/// `mkDefViewOfDef modifiers stx`.
pub fn mk_def_view_of_def(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_opt_decl_sig(&arg(stx, 2));
    let d = arg(stx, 4);
    let deriving_q = if lean_calls::init::meta::defs::is_none(&d) {
        LOption::none()
    } else {
        LOption::some(lean_calls::init::meta::defs::get_sep_args(&arg(&d, 1)))
    };
    def_view(
        DefKind::Def,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        sig.snd().clone(),
        arg(stx, 3),
        deriving_q,
    )
}

/// `mkDefViewOfTheorem modifiers stx`.
pub fn mk_def_view_of_theorem(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_decl_sig(&arg(stx, 2));
    def_view(
        DefKind::Theorem,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        LOption::some(sig.snd().clone()),
        arg(stx, 3),
        LOption::none(),
    )
}

/// `mkDefViewOfExample modifiers stx`: named `_example`.
pub fn mk_def_view_of_example(modifiers: Modifiers, stx: Syntax) -> DefView {
    let stx = &stx;
    let sig = expand_opt_decl_sig(&arg(stx, 1));
    let id =
        lean_calls::init::meta::defs::mk_ident_from(&arg(stx, 0), EXAMPLE_NAME.get().clone(), true)
            .raw()
            .clone();
    let decl_id = lean_calls::init::prelude::mk_node(
        DECL_ID.get().clone(),
        LArray::from_vec(vec![id, mk_null_node(LArray::new())]),
    )
    .raw()
    .clone();
    def_view(
        DefKind::Example,
        stx,
        2,
        modifiers,
        decl_id,
        sig.fst().clone(),
        sig.snd().clone(),
        arg(stx, 2),
        LOption::none(),
    )
}

/// `isDefLike stx`: whether `stx` is a definition-like command.
pub fn is_def_like(stx: Syntax) -> bool {
    let stx = &stx;
    let k = lean_calls::init::prelude::get_kind(stx.clone());
    [
        &ABBREV,
        &DEFINITION,
        &THEOREM,
        &OPAQUE,
        &INSTANCE_CMD,
        &EXAMPLE,
    ]
    .iter()
    .any(|n| name_beq(&k, n.get()))
}

/// `mkDefView modifiers stx`: the view of a definition-like command (in a `meta` section,
/// definitions are `meta`).
pub fn mk_def_view(
    m: &mut CommandM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> CommandResult<DefView> {
    use lean_types::lean::elab::command::scope::ScopeApi;
    let k = lean_calls::init::prelude::get_kind(stx.clone());
    let is_meta_scope = crate::command::get_scope(m)?.is_meta();
    let modifiers = if modifiers.compute_kind() == ComputeKind::Regular
        && is_meta_scope
        && !name_beq(&k, THEOREM.get())
        && !name_beq(&k, EXAMPLE.get())
    {
        modifiers.with_compute_kind(ComputeKind::Meta)
    } else {
        modifiers
    };
    if name_beq(&k, ABBREV.get()) {
        Ok(mk_def_view_of_abbrev(modifiers, stx))
    } else if name_beq(&k, DEFINITION.get()) {
        Ok(mk_def_view_of_def(modifiers, stx))
    } else if name_beq(&k, THEOREM.get()) {
        Ok(mk_def_view_of_theorem(modifiers, stx))
    } else if name_beq(&k, OPAQUE.get()) {
        lean_calls::lean::elab::def_view::mk_def_view_of_opaque(m, modifiers, stx)
    } else if name_beq(&k, INSTANCE_CMD.get()) {
        lean_calls::lean::elab::def_view::mk_def_view_of_instance(m, modifiers, stx)
    } else if name_beq(&k, EXAMPLE.get()) {
        Ok(mk_def_view_of_example(modifiers, stx))
    } else {
        let msg = lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
            "unexpected kind of definition",
        ));
        lean_calls::lean::elab::command::command_throw_error(m, msg)
            .map(|_| unreachable!("throwError returns no value"))
    }
}

static DECL_VAL_SIMPLE: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Command", "declValSimple"]));
static TERMINATION_SUFFIX: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Termination", "suffix"]));
static DEFAULT_OR_OF_NONEMPTY: LeanLazy<Name> =
    LeanLazy::new(|| name_of(&["Lean", "Parser", "Term", "defaultOrOfNonempty"]));
static NULL_KIND: LeanLazy<Name> = LeanLazy::new(|| name_of(&["null"]));

/// `mkDefViewOfOpaque modifiers stx`: an `opaque` declaration, its value `default_or_ofNonempty%`
/// (`unsafe` for an unsafe one) when absent.
pub fn mk_def_view_of_opaque(
    m: &mut CommandM<'_>,
    modifiers: Modifiers,
    stx: Syntax,
) -> Result<DefView, Exception> {
    use lean_types::init::prelude::SyntaxApi as _;
    let stx = &stx;
    let sig = expand_decl_sig(&arg(stx, 2));
    let val = match lean_calls::init::prelude::get_optional_q(&arg(stx, 3))
        .get()
        .cloned()
    {
        Some(val) => val,
        None => {
            let node =
                |info: &lean_types::init::prelude::SourceInfo, k: &Name, args: Vec<Syntax>| {
                    Syntax::node(info.clone(), k.clone(), LArray::from_vec(args))
                };
            let atom = |info: &lean_types::init::prelude::SourceInfo, s: &str| {
                Syntax::atom(info.clone(), lean_obj::LString::new(s))
            };
            // `(default_or_ofNonempty%)` or `(default_or_ofNonempty% unsafe)`
            let r = crate::command::get_ref(m)?;
            let info = lean_calls::init::prelude::from_ref(&r, false);
            let opt = if modifiers.is_unsafe() {
                node(&info, NULL_KIND.get(), vec![atom(&info, "unsafe")])
            } else {
                node(&info, NULL_KIND.get(), vec![])
            };
            let val = node(
                &info,
                DEFAULT_OR_OF_NONEMPTY.get(),
                vec![atom(&info, "default_or_ofNonempty%"), opt],
            );
            // `(Parser.Command.declValSimple| := $val)`
            let r = crate::command::get_ref(m)?;
            let info = lean_calls::init::prelude::from_ref(&r, false);
            let empty = node(&info, NULL_KIND.get(), vec![]);
            let suffix = node(
                &info,
                TERMINATION_SUFFIX.get(),
                vec![empty.clone(), empty.clone()],
            );
            node(
                &info,
                DECL_VAL_SIMPLE.get(),
                vec![atom(&info, ":="), val, suffix, empty],
            )
        }
    };
    Ok(def_view(
        DefKind::Opaque,
        stx,
        3,
        modifiers,
        arg(stx, 1),
        sig.fst().clone(),
        LOption::some(sig.snd().clone()),
        val,
        LOption::none(),
    ))
}
