//! Port of Lean v4.36.0's `src/Lean/Elab/Do/Switch.lean` (Copyright (c) 2025 Lean FRO LLC,
//! Apache 2.0; author Sebastian Graf): the `do` and nested-action elaborators, choosing the new
//! or the legacy implementation by `backward.do.legacy`, and the `toDoElem` macros (their
//! quotations built through [`crate::elab_decl::quote`]).

use crate::elab_decl::dm::R;
use lean_types::Option as LOption;
use lean_types::init::prelude::Syntax;
use lean_types::lean::expr::Expr;
use lean_types::monad::TermM;

/// `backward.do.legacy.get (← getOptions)`.
fn legacy(m: &TermM<'_>) -> bool {
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::elab::r#do::switch::LEGACY.get(),
    );
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let opts = m.inner().inner().ctx().to_cold().options();
    crate::core::rt::options::get_bool(opts, &name, default)
}

/// `elabDo`: the `do` term elaborator.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.do",
    decl = "Lean.Elab.Term.elabDo",
    lean_src = "Lean/Elab/Do/Switch.lean:39"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabDo", boxed)]
pub fn elab_do(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> R<Expr> {
    if legacy(m) {
        crate::elab_decl::do_::legacy::elab_do(m, stx, expected_type_q)
    } else {
        crate::elab_decl::do_::basic::elab_do(m, stx, expected_type_q)
    }
}

/// `elabTermNestedAction`: the nested action `(← e)` elaborator.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.nestedAction",
    decl = "Lean.Elab.Term.elabTermNestedAction",
    lean_src = "Lean/Elab/Do/Switch.lean:45"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabTermNestedAction", boxed, red_arg(x0, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn elab_term_nested_action(m: &mut TermM<'_>, stx: Syntax, ty: &LOption<Expr>) -> R<Expr> {
    if legacy(m) {
        crate::elab_decl::do_::legacy::elab_nested_action(m, &stx, ty)
    } else {
        crate::elab_decl::do_::basic::elab_nested_action(m, stx, ty)
    }
}

type MacroResult = lean_types::init::prelude::Result<
    lean_types::init::prelude::Exception,
    lean_types::init::prelude::State,
    Syntax,
>;

static K_TERM_DO: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| crate::elab_decl::dm::name_of(&["Lean", "Parser", "Term", "do"]));
static K_DO_SEQ_INDENT: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        crate::elab_decl::dm::name_of(&["Lean", "Parser", "Term", "doSeqIndent"])
    });
static K_DO_SEQ_ITEM: lean_obj::LeanLazy<lean_types::init::prelude::Name> =
    lean_obj::LeanLazy::new(|| {
        crate::elab_decl::dm::name_of(&["Lean", "Parser", "Term", "doSeqItem"])
    });

/// `toDoElem newKind` (private): the term `stx` re-kinded as the `do` element `newKind`, in a
/// `do` block.
#[lean_obj::lean_export("_private.Lean.Elab.Do.Switch.0.Lean.Elab.Term.toDoElem", boxed)]
pub fn to_do_elem(
    new_kind: lean_types::init::prelude::Name,
    stx: Syntax,
    ctx: &lean_types::init::prelude::Context,
    st: lean_types::init::prelude::State,
) -> MacroResult {
    use lean_types::init::prelude::{ContextApi as _, ResultApi};
    let stx = slean_init::core_data::init::prelude::syntax_set_kind(stx, new_kind);
    // `withRef stx `(do $(⟨stx⟩):doElem)`
    let r = slean_init::core_data::init::prelude::replace_ref(&stx, ctx.r#ref());
    let c2 = ctx.clone().with_ref(r);
    let q = crate::elab_decl::quote::Q::of_macro(&c2);
    let seq = q.node(
        K_DO_SEQ_INDENT.get(),
        vec![q.null(vec![q.node(K_DO_SEQ_ITEM.get(), vec![stx, q.null(vec![])])])],
    );
    MacroResult::ok(q.node(K_TERM_DO.get(), vec![q.atom("do"), seq]), st)
}

macro_rules! to_do_elem_macro {
    // each entry's attributes (its doc comment, spec 002 FR19's registration) pass through
    ($($(#[$a:meta])* $f:ident = $k:literal;)*) => {
        $(
            $(#[$a])*
            pub fn $f(
                stx: Syntax,
                ctx: &lean_types::init::prelude::Context,
                st: lean_types::init::prelude::State,
            ) -> MacroResult {
                to_do_elem(crate::elab_decl::dm::name_of(&["Lean", "Parser", "Term", $k]), stx, ctx, st)
            }
        )*
    };
}

to_do_elem_macro! {
    /// `expandTermFor`: a term-level `for` is the `doFor` element of a `do` block.
    #[lean_obj::builtin_macro(
        "Lean.Parser.Term.termFor",
        decl = "Lean.Elab.Term.expandTermFor",
        lean_src = "Lean/Elab/Do/Switch.lean:1805",
        range = "1805:0-1805:57",
        selection = "1805:4-1805:17"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.expandTermFor", boxed)] expand_term_for = "doFor";
    /// `expandTermTry`: a term-level `try` is the `doTry` element of a `do` block.
    #[lean_obj::builtin_macro(
        "Lean.Parser.Term.termTry",
        decl = "Lean.Elab.Term.expandTermTry",
        lean_src = "Lean/Elab/Do/Switch.lean:1808",
        range = "1808:0-1808:57",
        selection = "1808:4-1808:17"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.expandTermTry", boxed)] expand_term_try = "doTry";
    /// `expandTermUnless`: a term-level `unless` is the `doUnless` element of a `do` block.
    #[lean_obj::builtin_macro(
        "Lean.Parser.Term.termUnless",
        decl = "Lean.Elab.Term.expandTermUnless",
        lean_src = "Lean/Elab/Do/Switch.lean:1811",
        range = "1811:0-1811:63",
        selection = "1811:4-1811:20"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.expandTermUnless", boxed)] expand_term_unless = "doUnless";
    /// `expandTermReturn`: a term-level `return` is the `doReturn` element of a `do` block.
    #[lean_obj::builtin_macro(
        "Lean.Parser.Term.termReturn",
        decl = "Lean.Elab.Term.expandTermReturn",
        lean_src = "Lean/Elab/Do/Switch.lean:1814",
        range = "1814:0-1814:63",
        selection = "1814:4-1814:20"
    )]
    #[lean_obj::lean_export("Lean.Elab.Term.expandTermReturn", boxed)] expand_term_return = "doReturn";
}
