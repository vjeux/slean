//! Port of Lean v4.36.0's `src/Lean/Elab/WhereFinally.lean` (Copyright Lean FRO, Apache 2.0):
//! the `where ... finally` view.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::lean::elab::where_finally::WhereFinallyView;
use lean_types::lean::exception::MonadError;
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;
use slean_init::core_data::init::prelude::syntax_is_missing as is_missing;

/// `WhereFinallyView.none := { ref := .missing, tactic := ⟨.missing⟩ }`
#[lean_obj::lean_export("Lean.Elab.WhereFinallyView.none", module = "Lean.Elab.WhereFinally")]
pub fn none() -> WhereFinallyView {
    WhereFinallyView::mk(Syntax::missing(), TSyntax::mk(Syntax::missing()))
}

/// `WhereFinallyView.isNone o := o.ref.isMissing && o.tactic.raw.isMissing`
#[lean_obj::lean_export("Lean.Elab.WhereFinallyView.isNone", boxed)]
pub fn is_none(o: &WhereFinallyView) -> bool {
    slean_init::core_data::init::prelude::syntax_is_missing(o.r#ref())
        && slean_init::core_data::init::prelude::syntax_is_missing(o.tactic().raw())
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

/// The error for a named sub-section (the module's closed term).
static NAMED_SUB_SECTIONS: lean_obj::LeanLazy<MessageData> = lean_obj::LeanLazy::new(|| {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
        "`where ... finally` does not currently support any named sub-sections `| sectionName => ...`",
    ))
});

/// `pure { ref := whereFinally, tactic := ⟨whereFinally[1]⟩ }` (the action's last step).
fn pure_view(to_pure: &Obj, where_finally: &Syntax) -> Obj {
    let view = WhereFinallyView::mk(where_finally.clone(), TSyntax::mk(arg(where_finally, 1)));
    Closure::from_obj(to_pure.clone()).apply(vec![Obj::boxed(0), view.into_obj()])
}

/// `mkWhereFinallyView stx` at any monad (`[Monad m] [MonadError m]`): the view of the `finally`
/// section of a `whereDecls` (missing when there is none), failing on named sub-sections; the
/// binds compiled Lean runs (`throwErrorAt stx msg >>= fun _ => pure view` then).
#[lean_obj::lean_export("Lean.Elab.mkWhereFinallyView", erased = [0], red_arg(x1, x2, x3))]
pub fn mk_where_finally_view(
    monad: lean_types::init::prelude::Monad<Obj>,
    error: MonadError<Obj>,
    stx: TSyntax,
) -> Obj {
    let stx = Syntax::from_obj(stx.into_obj());
    let to_pure = monad.to_applicative().to_pure().pure().clone();
    let where_finally = arg(&arg(&stx, 2), 0);
    if slean_init::core_data::init::prelude::syntax_is_missing(&where_finally) {
        let view = WhereFinallyView::mk(stx, TSyntax::mk(Syntax::missing()));
        return Closure::from_obj(to_pure).apply(vec![Obj::boxed(0), view.into_obj()]);
    }
    if slean_init::core_data::init::prelude::syntax_is_missing(&arg(&arg(&where_finally, 2), 0)) {
        return pure_view(&to_pure, &where_finally);
    }
    let to_bind = monad.to_bind().bind().clone();
    let thrown =
        crate::env::exception::throw_error_at(monad, error, stx, NAMED_SUB_SECTIONS.get().clone());
    let k = Closure::from_fn_with(vec![to_pure, where_finally.into_obj()], 1, |c, _| {
        pure_view(&c[0], Syntax::cast_ref(&c[1]))
    });
    Closure::from_obj(to_bind).apply(vec![Obj::boxed(0), Obj::boxed(0), thrown, k.into_obj()])
}
