//! Port of Lean v4.36.0's `src/Lean/Elab/Attributes.lean` (Copyright (c) 2019 Microsoft
//! Corporation, Apache 2.0; author Leonardo de Moura): attribute syntax to `Attribute`.

use lean_obj::Obj;
use lean_types::init::prelude::{Context, State, Syntax};
use lean_types::{BoxedApi as _, OptionApi as _};

type MacroResult<T> =
    lean_types::init::prelude::Result<lean_types::init::prelude::Exception, State, T>;

/// `instToFormatAttribute`'s `format attr` (its `_lam_0`): `@[kind name stx]`.
pub fn inst_to_format_attribute_format(attr: Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::elab::attributes::{Attribute, AttributeApi as _};
    let attr = Attribute::from_obj(attr);
    let kind = match attr.kind() as u8 {
        0 => "",
        1 => "local ",
        _ => "scoped ",
    };
    let name = lean_calls::init::data::to_string::name::to_string(attr.name().clone(), true);
    let stx = lean_calls::init::data::format::basic::pretty(
        lean_calls::init::data::format::syntax::format_stx(
            attr.stx().clone(),
            lean_types::Option::none(),
            false,
        ),
        lean_calls::init::data::format::basic::DEF_WIDTH.get(),
        lean_obj::Nat::from_u64(0),
        lean_obj::Nat::from_u64(0),
    );
    let inner = Format::append(
        Format::append(
            Format::text(lean_obj::LString::new(kind)),
            Format::text(name),
        ),
        Format::text(stx),
    );
    lean_calls::init::data::format::basic::bracket(
        lean_obj::LString::new("@["),
        inner,
        lean_obj::LString::new("]"),
    )
    .into_obj()
}

/// `toAttributeKind attrKindStx`: global without a kind, `scoped` (inside a namespace only) or
/// `local`.
pub fn to_attribute_kind(
    attr_kind_stx: &Syntax,
    ctx: &Context,
    st: State,
) -> MacroResult<lean_types::Boxed<lean_types::lean::attributes::AttributeKind>> {
    use lean_types::init::prelude::{
        ContextApi as _, ExceptionApi as _, ResultApi as _, ResultView,
    };
    use lean_types::lean::attributes::AttributeKind;
    let kind = |k: AttributeKind| lean_types::Boxed::new(k);
    let k0 = crate::quot::arg(attr_kind_stx, 0);
    if lean_calls::init::meta::defs::is_none(&k0) {
        return MacroResult::ok(kind(AttributeKind::Global), st);
    }
    let scoped = crate::quot::name(&["Lean", "Parser", "Term", "scoped"]);
    if !crate::quot::is_of_kind(&crate::quot::arg(&k0, 0), &scoped) {
        return MacroResult::ok(kind(AttributeKind::Local), st);
    }
    let r = lean_calls::init::prelude::get_curr_namespace(ctx, st);
    match r.view() {
        ResultView::Ok { a0: ns, a1: st } => {
            if matches!(ns.view(), lean_types::init::prelude::NameView::Anonymous) {
                let ex = lean_types::init::prelude::Exception::error(
                    ctx.r#ref().clone(),
                    lean_obj::LString::new("Scoped attributes must be used inside namespaces"),
                );
                MacroResult::error(ex, st.clone())
            } else {
                MacroResult::ok(kind(AttributeKind::Scoped), st.clone())
            }
        }
        ResultView::Error { a0: ex, a1: st } => MacroResult::error(ex.clone(), st.clone()),
        #[allow(unreachable_patterns)]
        _ => unreachable!("EStateM.Result has two constructors"),
    }
}
