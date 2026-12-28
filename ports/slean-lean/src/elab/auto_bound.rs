//! Port of Lean v4.35.0's `src/Lean/Elab/AutoBound.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): which names may be auto-bound as implicits, and the auto-bound context. The options and
//! the context's `Inhabited`/`EmptyCollection` instances are the module's (initializer) constants.

use lean_obj::{LString, LeanLazy, Value};
use lean_types::Boxed;
use lean_types::init::prelude::Except;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::auto_bound::{AutoBoundImplicitContext, AutoBoundImplicitContextApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;
use slean_base::chars::is_sub_script_alnum;

/// `isValidAutoBoundSuffix s`: every character after the first is a digit, a subscript letter or
/// digit, `_` or `'`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.AutoBound.0.Lean.Elab.isValidAutoBoundSuffix",
    boxed
)]
pub fn is_valid_auto_bound_suffix(s: LString) -> bool {
    s.as_str()
        .chars()
        .skip(1)
        .all(|c| c.is_ascii_digit() || is_sub_script_alnum(c) || c == '_' || c == '\'')
}

fn msg(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

static NOT_POSSIBLE: LeanLazy<MessageData> = LeanLazy::new(|| msg("It is not possible to treat `"));
static AUTO_IMPLICIT_FALSE: LeanLazy<MessageData> = LeanLazy::new(|| {
    msg("` as an implicitly bound variable here because the `autoImplicit` option is set to `")
});
static RELAXED_FALSE: LeanLazy<MessageData> = LeanLazy::new(|| {
    msg(
        "` as an implicitly bound variable here because it has multiple characters while the \
         `relaxedAutoImplicit` option is set to `",
    )
});
static BOOL_FALSE: LeanLazy<Name> = LeanLazy::new(|| {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Bool")),
        LString::new("false"),
    )
});
static DOT: LeanLazy<MessageData> = LeanLazy::new(|| msg("`."));

/// The note explaining why `n` is not auto-bound, `because` naming the option.
fn not_auto_bound(n: Name, because: &MessageData) -> MessageData {
    let m = MessageData::compose(
        NOT_POSSIBLE.get().clone(),
        crate::data::vocab::message_format::of_const_name_port(n, false),
    );
    let m = MessageData::compose(m, because.clone());
    let m = MessageData::compose(
        m,
        crate::data::vocab::message_format::of_const_name_port(BOOL_FALSE.get().clone(), false),
    );
    crate::data::vocab::message::message_note(MessageData::compose(m, DOT.get().clone()))
}

/// `checkValidAutoBoundImplicitName n allowed relaxed`: whether `n` may be auto-bound, or the note
/// explaining why not.
#[lean_obj::lean_export("Lean.Elab.checkValidAutoBoundImplicitName", boxed)]
pub fn check_valid_auto_bound_implicit_name(
    n: Name,
    allowed: bool,
    relaxed: bool,
) -> Except<MessageData, Boxed<bool>> {
    let s = match n.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => str.clone(),
        _ => return Except::ok(Boxed::new(false)),
    };
    if s.as_str().is_empty() {
        Except::ok(Boxed::new(false))
    } else if allowed && (relaxed || is_valid_auto_bound_suffix(s)) {
        Except::ok(Boxed::new(true))
    } else if !allowed {
        Except::error(not_auto_bound(n, AUTO_IMPLICIT_FALSE.get()))
    } else {
        Except::error(not_auto_bound(n, RELAXED_FALSE.get()))
    }
}

/// `isValidAutoBoundLevelName n relaxed`: a nonempty atomic name, and in strict mode a lowercase
/// first letter followed by a valid suffix.
#[lean_obj::lean_export("Lean.Elab.isValidAutoBoundLevelName", boxed)]
pub fn is_valid_auto_bound_level_name(n: Name, relaxed: bool) -> bool {
    match n.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            let s = str.as_str();
            !s.is_empty()
                && (relaxed || {
                    let front = s.chars().next().unwrap_or('A');
                    front.is_ascii_lowercase() && is_valid_auto_bound_suffix(str.clone())
                })
        }
        _ => false,
    }
}

/// `AutoBoundImplicitContext.push ctx x := { ctx with boundVariables := ctx.boundVariables.push x }`
#[lean_obj::lean_export("Lean.Elab.AutoBoundImplicitContext.push")]
pub fn push(ctx: AutoBoundImplicitContext, x: Expr) -> AutoBoundImplicitContext {
    let vars = PersistentArray::<Expr>::cast_ref(ctx.bound_variables()).clone();
    let vars = crate::data::data::persistent_array::push(vars, x);
    ctx.with_bound_variables(vars.into_obj())
}

/// `instEmptyCollectionAutoBoundImplicitContext`: `{}` is auto-implicits disabled and no bound
/// variables.
#[lean_obj::lean_export(
    "Lean.Elab.instEmptyCollectionAutoBoundImplicitContext",
    module = "Lean.Elab.AutoBound"
)]
pub fn inst_empty_collection_auto_bound_implicit_context()
-> lean_types::lean::elab::auto_bound::AutoBoundImplicitContext {
    use lean_types::lean::elab::auto_bound::{
        AutoBoundImplicitContext, AutoBoundImplicitContextApi as _,
    };
    AutoBoundImplicitContext::mk(
        false,
        crate::data::data::persistent_array::empty().into_obj(),
    )
}
