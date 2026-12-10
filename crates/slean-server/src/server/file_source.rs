//! Port of `Lean.Server.FileSource` (`src/Lean/Server/FileSource.lean`): which document a request
//! is about. The `FileSource` instances (constants) stay compiled.

use lean_calls::lean::data::json::basic as json_calls;
use lean_calls::lean::data::json::from_to_json::basic as fj;
use lean_calls::lean::data::json::printer as printer_calls;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::{Json, JsonView};
use lean_types::lean::data::lsp::language_features::CompletionItem;
use lean_types::prelude::*;

/// `Lean.Lsp.CompletionItem.getFileSource! item`: the document URI in the item's `data?` (an
/// object's `uri` field, or an array's first element); panics without one.
pub fn completion_item_get_file_source_bang(item: CompletionItem) -> LString {
    let r: Result<LString, LString> = (|| {
        let Some(data) = item.data_q().get() else {
            return Err(LString::new(&format!(
                "no data param on completion item {}",
                item.label().as_str()
            )));
        };
        match data.view() {
            JsonView::Obj { .. } => {
                // `data.getObjValAs? DocumentUri "uri"`.
                let v = json_calls::get_obj_val_d(data.clone(), &LString::new("uri"));
                match json_calls::get_str_q(v).view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => Err(a0.clone()),
                    _ => unreachable!(),
                }
            }
            JsonView::Arr { .. } => {
                let v = match json_calls::get_arr_val_q(data.clone(), Nat::small(0)).view() {
                    ExceptView::Ok { a0 } => a0.clone(),
                    ExceptView::Error { a0 } => return Err(a0.clone()),
                    _ => unreachable!(),
                };
                match json_calls::get_str_q(v).view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => Err(a0.clone()),
                    _ => unreachable!(),
                }
            }
            _ => {
                // `s!"unexpected completion item data: {data}"` (`toString` is `Json.pretty`).
                let s = printer_calls::pretty(data.clone(), &Nat::small(80));
                Err(LString::new(&format!(
                    "unexpected completion item data: {}",
                    s.as_str()
                )))
            }
        }
    })();
    match r {
        Ok(uri) => uri,
        Err(e) => {
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.FileSource"),
                &LString::new("Lean.Lsp.CompletionItem.getFileSource!"),
                Nat::small(144),
                Nat::small(22),
                &e,
            );
            lean_calls::init::prelude::panic_core::<LString>(
                &lean_types::init::prelude::Inhabited::from_obj(LString::new("").into_obj()),
                msg,
            )
        }
    }
}

#[allow(dead_code)]
fn _unused(_: Obj, _: Json) {
    let _ = &fj::INST_FROM_JSON_JSON;
}
