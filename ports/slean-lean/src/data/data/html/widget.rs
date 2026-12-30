//! Lean/Data/Html/Widget.lean (Lean v4.37.0, Apache 2.0): the widget that renders an HTML string
//! (`htmlWidget`, a builtin widget module) and the `MessageData` of an `Html` value showing it.

use lean_obj::Obj;
use lean_types::lean::data::html::basic::Html;
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

/// `@[builtin_widget_module] htmlWidget` (Widget.lean:21): registered under its own name; the
/// module's value is the declaration's global.
#[lean_obj::builtin_registrar(
    "Lean.Widget.addBuiltinModule",
    names = "Lean.Html.htmlWidget",
    arity = "0",
    decl = "Lean.Html.htmlWidget",
    lean_src = "Lean/Data/Html/Widget.lean:21"
)]
pub fn html_widget_registration() {}

/// `toMessageData h`: the widget instance of `htmlWidget` whose props are
/// `json% { html: $(h.render) }`, falling back to the rendered HTML as plain text.
#[lean_obj::lean_export("Lean.Html.toMessageData")]
pub fn to_message_data(h: Html) -> MessageData {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    let s = crate::data::data::html::render(h);
    let json = crate::data::data::json::mk_obj(&lean_types::List::from_vec(vec![
        crate::meta::hint::json_field("html", Json::str(s.clone())),
    ]));
    crate::meta::hint::widget_message(
        crate::data::names::name_fresh(&["Lean", "Html", "htmlWidget"]),
        &lean_consts::c_l_lean_html_htmlwidget(),
        json,
        crate::parser::safe::extension::msg_of_string(s),
    )
}

/// `toMessageData`'s props, `return json` in `StateM Server.RpcObjectStore`: `(json, s)`.
#[lean_obj::lean_export("Lean.Html.toMessageData._lam_0")]
pub fn to_message_data_lam_0(json: Obj, s: Obj) -> Obj {
    lean_types::Prod::new(json, s).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.htmlWidget", module = "Lean.Data.Html.Widget")] pub c_l_lean_html_htmlwidget "Lean.Html.htmlWidget" = {
        let x_1 = 2168272943588374120u64;
        let x_2 = s("\nimport { createElement } from 'react'\n\nexport default function ({ html }) {\n  return createElement('span', {\n    style: { display: 'contents' },\n    dangerouslySetInnerHTML: { __html: html }\n  })\n}");
        ctor(0, [x_2.clone()], 8).u64(0, x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Html.instToMessageData", module = "Lean.Data.Html.Widget")] pub c_l_lean_html_insttomessagedata "Lean.Html.instToMessageData" = {
        lean_obj::Value::into_obj(lean_obj::closure::Closure::from_fn(1, |mut args| {
            let h = args.pop().expect("the Html value");
            lean_obj::Value::into_obj(super::to_message_data(lean_obj::Value::from_obj(h)))
        }))
    } }
}
