//! Port of Lean v4.37.0's `src/Lean/Data/Lsp/LanguageFeatures.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): its explicit code, the hand-written
//! JSON instances' functions included (the derived ones are lean-derive's).

use lean_obj::Nat;
use lean_types::lean::data::lsp::language_features::{SemanticTokenModifier, SemanticTokenType};

/// `Lean.Lsp.SemanticTokenType.toNat tokenType`: `tokenType.ctorIdx`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenType.toNat", boxed, repr(x0 = u8))]
pub fn semantic_token_type_to_nat(token_type: SemanticTokenType) -> Nat {
    Nat::small(token_type as usize)
}

/// `Lean.Lsp.SemanticTokenModifier.toNat modifier`: `modifier.ctorIdx`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifier.toNat", boxed, repr(x0 = u8))]
pub fn semantic_token_modifier_to_nat(modifier: SemanticTokenModifier) -> Nat {
    Nat::small(modifier as usize)
}

// ## The explicit JSON instances' functions (raw objects: the compiler's lambdas)

use lean_obj::{Int, LArray, LString, Obj, Value};
use lean_types::init::prelude::{Except, Name};
use lean_types::lean::data::json::basic::{
    Json, JsonApi as _, JsonNumber, JsonNumberApi as _, JsonView,
};
use lean_types::lean::data::lsp::language_features as lf;
use lean_types::prelude::*;

/// `(n : Json)`: `Json.num ⟨n, 0⟩`.
fn json_nat(n: u64) -> Json {
    Json::num(JsonNumber::mk(Int::from_i64(n as i64), Nat::small(0)))
}

/// The natural number a JSON literal pattern `| k =>` matches: `Json.num ⟨k, 0⟩` with `k ≥ 0`.
fn json_nat_lit(j: &Json) -> Option<Nat> {
    match j.view() {
        JsonView::Num { n } if n.exponent().is_zero() && !int_is_neg(n.mantissa()) => {
            Some(n.mantissa().nat_abs())
        }
        _ => None,
    }
}

fn ok(v: impl Value) -> Obj {
    Except::<LString, Obj>::ok(v.into_obj()).into_obj()
}

fn err(s: &str) -> Obj {
    Except::<LString, Obj>::error(LString::new(s)).into_obj()
}

/// `toString j` (`Json.pretty` at width 80).
fn json_to_string(j: &Json) -> String {
    crate::data::data::json::pretty(j.clone(), &Nat::small(80))
        .as_str()
        .to_string()
}

/// `fromJson? v : Except String Nat` (`Json.getNat?`).
fn nat_from_json(v: Json) -> Result<Nat, Obj> {
    use lean_types::init::prelude::ExceptView;
    match crate::data::data::json::get_nat_q(v).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(Except::<LString, Obj>::error(a0.clone()).into_obj()),
        _ => unreachable!(),
    }
}

/// `Lean.Lsp.instToJsonCompletionItemKind._lam_0`: `toJson (a.ctorIdx + 1)`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonCompletionItemKind._lam_0", boxed)]
pub fn to_json_completion_item_kind(a: u8) -> Obj {
    json_nat(a as u64 + 1).into_obj()
}

/// `Lean.Lsp.instFromJsonCompletionItemKind._lam_0`: `CompletionItemKind.ofNat (i - 1)`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonCompletionItemKind._lam_0")]
pub fn from_json_completion_item_kind(v: Obj) -> Obj {
    match nat_from_json(Json::from_obj(v)) {
        Ok(i) => {
            let k = crate::derived::lean_lsp_completion_item_kind_of_nat(&i.sub(&Nat::small(1)));
            Except::<LString, Obj>::ok(Obj::boxed(k as usize)).into_obj()
        }
        Err(e) => e,
    }
}

/// `Lean.Lsp.instToJsonCompletionItemTag._lam_0`: `toJson (t.ctorIdx + 1)`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonCompletionItemTag._lam_0")]
pub fn to_json_completion_item_tag(t: Obj) -> Obj {
    json_nat(t.unbox().unwrap_or(0) as u64 + 1).into_obj()
}

/// `Lean.Lsp.instFromJsonCompletionItemTag._lam_0`: `CompletionItemTag.ofNat (i - 1)`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonCompletionItemTag._lam_0")]
pub fn from_json_completion_item_tag(v: Obj) -> Obj {
    match nat_from_json(Json::from_obj(v)) {
        Ok(i) => ok(crate::derived::lean_lsp_completion_item_tag_of_nat(
            &i.sub(&Nat::small(1)),
        )),
        Err(e) => e,
    }
}

/// `Lean.Lsp.instToJsonCompletionIdentifier._lam_0`: `"c<declName>"` or `"f<fvar name>"`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonCompletionIdentifier._lam_0")]
pub fn to_json_completion_identifier(id: Obj) -> Obj {
    let id = lf::CompletionIdentifier::from_obj(id);
    let s = match id.view() {
        lf::CompletionIdentifierView::Const { decl_name } => {
            format!(
                "c{}",
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    decl_name.clone(),
                    true
                )
                .as_str()
            )
        }
        lf::CompletionIdentifierView::Fvar { id } => {
            use lean_types::lean::expr::FVarIdApi as _;
            format!(
                "f{}",
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    id.name().clone(),
                    true
                )
                .as_str()
            )
        }
        _ => unreachable!(),
    };
    Json::str(LString::new(&s)).into_obj()
}

/// `Lean.Lsp.instFromJsonCompletionIdentifier._lam_0`: the inverse, by the string's prefix.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonCompletionIdentifier._lam_0")]
pub fn from_json_completion_identifier(j: Obj) -> Obj {
    use lean_types::lean::data::lsp::language_features::CompletionIdentifierApi as _;
    let j = Json::from_obj(j);
    match j.view() {
        JsonView::Str { s } => {
            // `s.front` (`'A'`, the default, for the empty string), then `s.extract ⟨1⟩ s.rawEndPos |>.toName`.
            let c = s.as_str().chars().next().unwrap_or('A');
            let rest = || {
                slean_init::core_data::init::meta::defs::string_to_name(LString::new(
                    s.as_str().get(1..).unwrap_or(""),
                ))
            };
            if c == 'c' {
                ok(lf::CompletionIdentifier::r#const(rest()))
            } else if c == 'f' {
                use lean_types::lean::expr::FVarIdApi as _;
                ok(lf::CompletionIdentifier::fvar(
                    lean_types::lean::expr::FVarId::mk(rest()),
                ))
            } else {
                err(
                    "Expected string with prefix `c` or `f` in `FromJson` instance of `CompletionIdentifier`.",
                )
            }
        }
        _ => err("Expected string in `FromJson` instance of `CompletionIdentifier`."),
    }
}

/// `Lean.Lsp.instToJsonResolvableCompletionItemData._lam_0`: `[uri, line, character, cPos?, id?]`,
/// the options only when present.
#[lean_obj::lean_export("Lean.Lsp.instToJsonResolvableCompletionItemData._lam_0")]
pub fn to_json_resolvable_completion_item_data(d: Obj) -> Obj {
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    use lean_types::lean::data::lsp::language_features::ResolvableCompletionItemDataApi as _;
    let d = lf::ResolvableCompletionItemData::from_obj(d);
    let mut arr = vec![
        Json::str(d.uri().clone()),
        Json::num(JsonNumber::mk(Int::of_nat(d.pos().line()), Nat::small(0))),
        Json::num(JsonNumber::mk(
            Int::of_nat(d.pos().character()),
            Nat::small(0),
        )),
    ];
    if let Some(c_pos) = d.c_pos_q().get() {
        arr.push(Json::num(JsonNumber::mk(Int::of_nat(c_pos), Nat::small(0))));
    }
    if let Some(id) = d.id_q().get() {
        arr.push(Json::from_obj(to_json_completion_identifier(
            id.clone().into_obj(),
        )));
    }
    Json::arr(LArray::from_vec(arr)).into_obj()
}

/// `Lean.Lsp.instFromJsonResolvableCompletionItemData._lam_0` (its first argument is
/// `Inhabited Json`'s default, for `elems[i]!`): the inverse; the fourth and fifth elements are
/// each tried as `cPos?` and as `id?`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonResolvableCompletionItemData._lam_0", boxed)]
pub fn from_json_resolvable_completion_item_data(_inhabited: &Obj, j: Obj) -> Obj {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::data::lsp::basic_aux::PositionApi as _;
    use lean_types::lean::data::lsp::language_features::ResolvableCompletionItemDataApi as _;
    let j = Json::from_obj(j);
    let JsonView::Arr { elems } = j.view() else {
        return err("Expected array in `FromJson` instance of `ResolvableCompletionItemData`");
    };
    if elems.len() < 3 {
        return err(
            "Expected array of size 3 in `FromJson` instance of `ResolvableCompletionItemData",
        );
    }
    let uri = match crate::data::data::json::get_str_q(elems.get(0).unwrap().clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::<LString, Obj>::error(a0.clone()).into_obj(),
        _ => unreachable!(),
    };
    let line = match nat_from_json(elems.get(1).unwrap().clone()) {
        Ok(n) => n,
        Err(e) => return e,
    };
    let character = match nat_from_json(elems.get(2).unwrap().clone()) {
        Ok(n) => n,
        Err(e) => return e,
    };
    let (mut c_pos_q, mut id_q) = (
        lean_types::Option::<Nat>::none(),
        lean_types::Option::<lf::CompletionIdentifier>::none(),
    );
    for i in [3usize, 4] {
        if let Some(e) = elems.get(i) {
            if let Ok(c_pos) = nat_from_json(e.clone()) {
                c_pos_q = lean_types::Option::some(c_pos);
            }
            if let ExceptView::Ok { a0 } = Except::<LString, Obj>::from_obj(
                from_json_completion_identifier(e.clone().into_obj()),
            )
            .view()
            {
                id_q = lean_types::Option::some(lf::CompletionIdentifier::from_obj(a0.clone()));
            }
        }
    }
    let pos = lean_types::lean::data::lsp::basic_aux::Position::mk(line, character);
    ok(lf::ResolvableCompletionItemData::mk(
        uri, pos, c_pos_q, id_q,
    ))
}

/// `toJson` of the numbered enumerations (`1`, `2`, ...).
fn enum_to_json(a: u8) -> Obj {
    json_nat(a as u64 + 1).into_obj()
}

/// `Lean.Lsp.instToJsonDocumentHighlightKind._lam_0`: `1`, `2`, `3`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentHighlightKind._lam_0", boxed)]
pub fn to_json_document_highlight_kind(a: u8) -> Obj {
    enum_to_json(a)
}

/// `Lean.Lsp.instToJsonSymbolKind._lam_0`: `1` to `26`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonSymbolKind._lam_0", boxed)]
pub fn to_json_symbol_kind(a: u8) -> Obj {
    enum_to_json(a)
}

/// `Lean.Lsp.instFromJsonSymbolKind._lam_0`: `1` to `26`, else `invalid symbol kind <j>`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonSymbolKind._lam_0")]
pub fn from_json_symbol_kind(j: Obj) -> Obj {
    let j = Json::from_obj(j);
    match json_nat_lit(&j).and_then(|k| k.to_u64()) {
        Some(k @ 1..=26) => Except::<LString, Obj>::ok(Obj::boxed((k - 1) as usize)).into_obj(),
        _ => err(&format!("invalid symbol kind {}", json_to_string(&j))),
    }
}

/// `Lean.Lsp.instToJsonSymbolTag._lam_0`: `1`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonSymbolTag._lam_0")]
pub fn to_json_symbol_tag(_t: Obj) -> Obj {
    json_nat(1).into_obj()
}

/// `Lean.Lsp.instFromJsonSymbolTag._lam_0`: `1`, else `unknown symbol tag <j>`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonSymbolTag._lam_0")]
pub fn from_json_symbol_tag(j: Obj) -> Obj {
    let j = Json::from_obj(j);
    match json_nat_lit(&j).and_then(|k| k.to_u64()) {
        Some(1) => Except::<LString, Obj>::ok(Obj::boxed(0)).into_obj(),
        _ => err(&format!("unknown symbol tag {}", json_to_string(&j))),
    }
}

/// `Lean.Lsp.instToJsonDocumentSymbol.go`: the symbol's `DocumentSymbolAux` with `go` as the
/// children's instance.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentSymbol.go")]
pub fn to_json_document_symbol_go(sym: lf::DocumentSymbol) -> Json {
    lean_obj::import! {
        pap fn go_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDocumentSymbol_go" / 1;
    }
    // `DocumentSymbol.mk sym`: one field.
    let aux = lean_types::lean::data::lsp::language_features::DocumentSymbolAux::<Obj>::from_obj(
        sym.sym().clone().into_obj(),
    );
    // The derived `instToJsonDocumentSymbolAux.toJson` (lean-types' `#[derive(LeanToJson)]`).
    Json::from_obj(
        ::lean_types::lean::data::lsp::language_features::lean_lsp_inst_to_json_document_symbol_aux_to_json::<
            crate::data::derive_rt::Rt,
            _,
            _,
        >(
            lean_types::lean::data::json::from_to_json::basic::ToJson::<Obj>::from_obj(
                go_pap().into_obj(),
            ),
            aux,
        )
        .into_obj(),
    )
}

/// `Lean.Lsp.instToJsonDocumentSymbolResult._lam_0 inst dsr`: `toJson dsr.syms` (`DocumentSymbolResult`
/// has one field), `inst` the symbols' instance.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentSymbolResult._lam_0")]
pub fn to_json_document_symbol_result(inst: Obj, dsr: Obj) -> Obj {
    crate::data::data::json_from_to::array_to_json(Value::from_obj(inst), LArray::from_obj(dsr))
        .into_obj()
}

/// `Lean.Lsp.instToJsonFoldingRangeKind._lam_0`: `"comment"`, `"imports"`, `"region"`, `"proof"`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonFoldingRangeKind._lam_0", boxed)]
pub fn to_json_folding_range_kind(a: u8) -> Obj {
    Json::str(LString::new(
        ["comment", "imports", "region", "proof"][a as usize],
    ))
    .into_obj()
}

/// `Lean.Lsp.instFromJsonInlayHintTooltip._lam_0`: a string as plain text, an object as markdown.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonInlayHintTooltip._lam_0")]
pub fn from_json_inlay_hint_tooltip(j: Obj) -> Obj {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::data::lsp::language_features::InlayHintTooltipApi as _;
    let j = Json::from_obj(j);
    match j.view() {
        JsonView::Str { s } => ok(lf::InlayHintTooltip::plaintext(s.clone())),
        JsonView::Obj { .. } => {
            let inst = crate::lean_globals::lean::data::lsp::basic::INST_FROM_JSON_MARKUP_CONTENT
                .get()
                .clone();
            let r = Except::<LString, Obj>::from_obj(
                lean_obj::closure::Closure::from_obj(inst.into_obj())
                    .into_apply1(j.clone().into_obj()),
            );
            match r.view() {
                ExceptView::Ok { a0 } => {
                    ok(lf::InlayHintTooltip::markdown(Value::from_obj(a0.clone())))
                }
                _ => r.into_obj(),
            }
        }
        _ => err(&format!(
            "invalid inlay hint tooltip {}",
            json_to_string(&j)
        )),
    }
}

/// `Lean.Lsp.instToJsonInlayHintTooltip._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonInlayHintTooltip._lam_0")]
pub fn to_json_inlay_hint_tooltip(t: Obj) -> Obj {
    match lf::InlayHintTooltip::from_obj(t).view() {
        lf::InlayHintTooltipView::Plaintext { text } => Json::str(text.clone()).into_obj(),
        lf::InlayHintTooltipView::Markdown { markup } => {
            let inst = crate::lean_globals::lean::data::lsp::basic::INST_TO_JSON_MARKUP_CONTENT
                .get()
                .clone();
            lean_obj::closure::Closure::from_obj(inst.into_obj())
                .into_apply1(markup.clone().into_obj())
        }
        _ => unreachable!(),
    }
}

/// `Lean.Lsp.instFromJsonInlayHintLabel._lam_0 inst j`: a string as a name, an array as parts
/// (`inst` the parts' instance).
#[lean_obj::lean_export("Lean.Lsp.instFromJsonInlayHintLabel._lam_0")]
pub fn from_json_inlay_hint_label(inst: Obj, j: Obj) -> Obj {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::data::lsp::language_features::InlayHintLabelApi as _;
    let j = Json::from_obj(j);
    match j.view() {
        JsonView::Str { s } => ok(lf::InlayHintLabel::name(s.clone())),
        JsonView::Arr { .. } => {
            let r = crate::data::data::json_from_to::array_from_json_q(
                Value::from_obj(inst),
                j.clone(),
            );
            match r.view() {
                ExceptView::Ok { a0 } => ok(lf::InlayHintLabel::parts(Value::from_obj(
                    a0.clone().into_obj(),
                ))),
                _ => r.into_obj(),
            }
        }
        _ => err(&format!("invalid inlay hint label {}", json_to_string(&j))),
    }
}

/// `Lean.Lsp.instToJsonInlayHintLabel._lam_0 inst l`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonInlayHintLabel._lam_0")]
pub fn to_json_inlay_hint_label(inst: Obj, l: Obj) -> Obj {
    match lf::InlayHintLabel::from_obj(l).view() {
        lf::InlayHintLabelView::Name { n } => Json::str(n.clone()).into_obj(),
        lf::InlayHintLabelView::Parts { p } => crate::data::data::json_from_to::array_to_json(
            Value::from_obj(inst),
            LArray::from_obj(p.clone().into_obj()),
        )
        .into_obj(),
        _ => unreachable!(),
    }
}

/// `Lean.Lsp.instFromJsonInlayHintKind._lam_0`: `1`, `2`, else `unknown inlay hint kind <j>`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonInlayHintKind._lam_0")]
pub fn from_json_inlay_hint_kind(j: Obj) -> Obj {
    let j = Json::from_obj(j);
    match json_nat_lit(&j).and_then(|k| k.to_u64()) {
        Some(k @ 1..=2) => Except::<LString, Obj>::ok(Obj::boxed((k - 1) as usize)).into_obj(),
        _ => err(&format!("unknown inlay hint kind {}", json_to_string(&j))),
    }
}

/// `Lean.Lsp.instToJsonInlayHintKind._lam_0`: `1`, `2`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonInlayHintKind._lam_0", boxed)]
pub fn to_json_inlay_hint_kind(a: u8) -> Obj {
    enum_to_json(a)
}

/// `Lean.Lsp.instFromJsonParameterInformationLabel._lam_0`: a string as a name, a pair of
/// natural numbers as a UTF-16 range.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonParameterInformationLabel._lam_0")]
pub fn from_json_parameter_information_label(j: Obj) -> Obj {
    use lean_types::lean::data::lsp::language_features::ParameterInformationLabelApi as _;
    let j = Json::from_obj(j);
    match j.view() {
        JsonView::Str { s } => ok(lf::ParameterInformationLabel::name(s.clone())),
        JsonView::Arr { elems } if elems.len() == 2 => {
            let start = match nat_from_json(elems.get(0).unwrap().clone()) {
                Ok(n) => n,
                Err(e) => return e,
            };
            let end = match nat_from_json(elems.get(1).unwrap().clone()) {
                Ok(n) => n,
                Err(e) => return e,
            };
            ok(lf::ParameterInformationLabel::range(start, end))
        }
        _ => err("unexpected JSON for `ParameterInformationLabel`"),
    }
}

/// `Lean.Lsp.instToJsonParameterInformationLabel._lam_0`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonParameterInformationLabel._lam_0")]
pub fn to_json_parameter_information_label(l: Obj) -> Obj {
    match lf::ParameterInformationLabel::from_obj(l).view() {
        lf::ParameterInformationLabelView::Name { name } => Json::str(name.clone()).into_obj(),
        lf::ParameterInformationLabelView::Range {
            start_utf16_offset,
            end_utf16_offset,
        } => Json::arr(LArray::from_vec(vec![
            Json::num(JsonNumber::mk(
                Int::of_nat(start_utf16_offset),
                Nat::small(0),
            )),
            Json::num(JsonNumber::mk(Int::of_nat(end_utf16_offset), Nat::small(0))),
        ]))
        .into_obj(),
        _ => unreachable!(),
    }
}

/// `Lean.Lsp.instFromJsonSignatureHelpTriggerKind._lam_0`: `1` to `3`.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonSignatureHelpTriggerKind._lam_0", boxed)]
pub fn from_json_signature_help_trigger_kind(j: &Obj) -> Obj {
    match json_nat_lit(Json::cast_ref(j)).and_then(|k| k.to_u64()) {
        Some(k @ 1..=3) => Except::<LString, Obj>::ok(Obj::boxed((k - 1) as usize)).into_obj(),
        _ => err("Unexpected JSON in `SignatureHelpTriggerKind`"),
    }
}

/// `Lean.Lsp.instToJsonSignatureHelpTriggerKind._lam_0`: `1` to `3`.
#[lean_obj::lean_export("Lean.Lsp.instToJsonSignatureHelpTriggerKind._lam_0", boxed)]
pub fn to_json_signature_help_trigger_kind(a: u8) -> Obj {
    enum_to_json(a)
}

#[allow(dead_code)]
fn _unused(_: Name) {}

/// `m < 0`.
fn int_is_neg(m: &Int) -> bool {
    match m.to_i64() {
        Some(v) => v < 0,
        None => m.parts().is_some_and(|(neg, _)| neg),
    }
}

// ### The instance constants whose value is their function's closure (spec 002 FR16): built here, so
// nothing is copied from the compiled original.

lean_obj::import! {
    pap fn inst_from_json_completion_identifier_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonCompletionIdentifier___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonCompletionIdentifier`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonCompletionIdentifier",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_completion_identifier() -> lean_obj::Obj {
    inst_from_json_completion_identifier_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_completion_item_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonCompletionItemKind___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonCompletionItemKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonCompletionItemKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_completion_item_kind() -> lean_obj::Obj {
    inst_from_json_completion_item_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_completion_item_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonCompletionItemTag___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonCompletionItemTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonCompletionItemTag",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_completion_item_tag() -> lean_obj::Obj {
    inst_from_json_completion_item_tag_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_inlay_hint_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonInlayHintKind___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonInlayHintKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonInlayHintKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_inlay_hint_kind() -> lean_obj::Obj {
    inst_from_json_inlay_hint_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_inlay_hint_tooltip_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonInlayHintTooltip___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonInlayHintTooltip`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonInlayHintTooltip",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_inlay_hint_tooltip() -> lean_obj::Obj {
    inst_from_json_inlay_hint_tooltip_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_parameter_information_label_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonParameterInformationLabel___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonParameterInformationLabel`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonParameterInformationLabel",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_parameter_information_label() -> lean_obj::Obj {
    inst_from_json_parameter_information_label_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_signature_help_trigger_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonSignatureHelpTriggerKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instFromJsonSignatureHelpTriggerKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonSignatureHelpTriggerKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_signature_help_trigger_kind() -> lean_obj::Obj {
    inst_from_json_signature_help_trigger_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_symbol_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonSymbolKind___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonSymbolKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonSymbolKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_symbol_kind() -> lean_obj::Obj {
    inst_from_json_symbol_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_from_json_symbol_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonSymbolTag___lam__0" / 1;
}
/// `Lean.Lsp.instFromJsonSymbolTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonSymbolTag",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_symbol_tag() -> lean_obj::Obj {
    inst_from_json_symbol_tag_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_completion_identifier_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonCompletionIdentifier___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonCompletionIdentifier`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonCompletionIdentifier",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_completion_identifier() -> lean_obj::Obj {
    inst_to_json_completion_identifier_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_completion_item_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonCompletionItemKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonCompletionItemKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonCompletionItemKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_completion_item_kind() -> lean_obj::Obj {
    inst_to_json_completion_item_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_completion_item_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonCompletionItemTag___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonCompletionItemTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonCompletionItemTag",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_completion_item_tag() -> lean_obj::Obj {
    inst_to_json_completion_item_tag_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_document_highlight_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDocumentHighlightKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonDocumentHighlightKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDocumentHighlightKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_document_highlight_kind() -> lean_obj::Obj {
    inst_to_json_document_highlight_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_folding_range_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonFoldingRangeKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonFoldingRangeKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonFoldingRangeKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_folding_range_kind() -> lean_obj::Obj {
    inst_to_json_folding_range_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_inlay_hint_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonInlayHintKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonInlayHintKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonInlayHintKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_inlay_hint_kind() -> lean_obj::Obj {
    inst_to_json_inlay_hint_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_inlay_hint_tooltip_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonInlayHintTooltip___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonInlayHintTooltip`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonInlayHintTooltip",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_inlay_hint_tooltip() -> lean_obj::Obj {
    inst_to_json_inlay_hint_tooltip_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_parameter_information_label_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonParameterInformationLabel___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonParameterInformationLabel`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonParameterInformationLabel",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_parameter_information_label() -> lean_obj::Obj {
    inst_to_json_parameter_information_label_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_resolvable_completion_item_data_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonResolvableCompletionItemData___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonResolvableCompletionItemData`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonResolvableCompletionItemData",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_resolvable_completion_item_data() -> lean_obj::Obj {
    inst_to_json_resolvable_completion_item_data_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_signature_help_trigger_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonSignatureHelpTriggerKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonSignatureHelpTriggerKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonSignatureHelpTriggerKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_signature_help_trigger_kind() -> lean_obj::Obj {
    inst_to_json_signature_help_trigger_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_symbol_kind_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonSymbolKind___lam__0___boxed" / 1;
}
/// `Lean.Lsp.instToJsonSymbolKind`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonSymbolKind",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_symbol_kind() -> lean_obj::Obj {
    inst_to_json_symbol_kind_pap().into_obj()
}

lean_obj::import! {
    pap fn inst_to_json_symbol_tag_pap() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonSymbolTag___lam__0" / 1;
}
/// `Lean.Lsp.instToJsonSymbolTag`: its function's closure.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonSymbolTag",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_symbol_tag() -> lean_obj::Obj {
    inst_to_json_symbol_tag_pap().into_obj()
}

// ### Instance constants closed over other values, and the token name arrays.

fn closure1(f: impl Fn(Obj) -> Obj + Send + Sync + 'static) -> Obj {
    crate::data::data::lsp::closure_fn(1, move |a| f(a[0].clone())).into_obj()
}

/// `Lean.Lsp.instFromJsonResolvableCompletionItemData`: its function's closure (the `Inhabited
/// Json` default it is closed over is only for `xs[i]!`).
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonResolvableCompletionItemData",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_resolvable_completion_item_data() -> Obj {
    closure1(|j| from_json_resolvable_completion_item_data(&Json::null().into_obj(), j))
}

/// `Lean.Lsp.instToJsonDocumentSymbol`: `⟨go⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDocumentSymbol",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_document_symbol() -> Obj {
    closure1(|s| to_json_document_symbol_go(Value::from_obj(s)).into_obj())
}

/// `Lean.Lsp.instToJsonDocumentSymbolResult`: its function closed over `ToJson DocumentSymbol`.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDocumentSymbolResult",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_document_symbol_result() -> Obj {
    let inst = lean_obj::Shared::new(inst_to_json_document_symbol());
    closure1(move |dsr| to_json_document_symbol_result(inst.get().clone(), dsr))
}

/// `Lean.Lsp.instFromJsonInlayHintLabel`: its function closed over `FromJson InlayHintLabelPart`.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonInlayHintLabel",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_from_json_inlay_hint_label() -> Obj {
    let inst = crate::lean_globals::lean::data::lsp::language_features::INST_FROM_JSON_INLAY_HINT_LABEL_PART
        .get()
        .clone()
        .into_obj();
    let inst = lean_obj::Shared::new(inst);
    closure1(move |j| from_json_inlay_hint_label(inst.get().clone(), j))
}

/// `Lean.Lsp.instToJsonInlayHintLabel`: its function closed over `ToJson InlayHintLabelPart`.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonInlayHintLabel",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn inst_to_json_inlay_hint_label() -> Obj {
    let inst =
        crate::lean_globals::lean::data::lsp::language_features::INST_TO_JSON_INLAY_HINT_LABEL_PART
            .get()
            .clone()
            .into_obj();
    let inst = lean_obj::Shared::new(inst);
    closure1(move |l| to_json_inlay_hint_label(inst.get().clone(), l))
}

/// `Lean.Lsp.SemanticTokenType.names`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenType.names",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_type_names() -> LArray<LString> {
    LArray::from_vec(
        [
            "keyword",
            "variable",
            "property",
            "function",
            "namespace",
            "type",
            "class",
            "enum",
            "interface",
            "struct",
            "typeParameter",
            "parameter",
            "enumMember",
            "event",
            "method",
            "macro",
            "modifier",
            "comment",
            "string",
            "number",
            "regexp",
            "operator",
            "decorator",
            "leanSorryLike",
            "markupText",
            "markupHeading",
            "markupQuote",
            "markupList",
            "markupInlineCode",
            "markupCodeBlock",
            "markupUrl",
            "markupCrossReference",
        ]
        .iter()
        .map(|s| LString::new(s))
        .collect(),
    )
}

/// `Lean.Lsp.SemanticTokenModifier.names`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifier.names",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifier_names() -> LArray<LString> {
    LArray::from_vec(
        [
            "declaration",
            "definition",
            "readonly",
            "static",
            "deprecated",
            "abstract",
            "async",
            "modification",
            "documentation",
            "defaultLibrary",
            "markupBold",
            "markupItalic",
            "markupSyntax",
        ]
        .iter()
        .map(|s| LString::new(s))
        .collect(),
    )
}

// ## `SemanticTokenModifiers`: a set of semantic token modifiers as LSP encodes it, the bit
// `m.toNat` set for each modifier `m` in the set.

use lf::SemanticTokenModifiers;

fn modifiers(bits: Nat) -> SemanticTokenModifiers {
    SemanticTokenModifiers::mk(bits)
}

/// `m ∈ s`: `s.toBits.testBit m.toNat`.
pub fn modifiers_contain(s: &SemanticTokenModifiers, m: SemanticTokenModifier) -> bool {
    !s.to_bits()
        .shiftr(&Nat::small(m as usize))
        .land(&Nat::small(1))
        .is_zero()
}

/// `{m₁, …, mₙ}`.
pub fn modifiers_of(ms: &[SemanticTokenModifier]) -> SemanticTokenModifiers {
    ms.iter().fold(semantic_token_modifiers_empty(), |s, m| {
        semantic_token_modifiers_union(&s, &semantic_token_modifiers_singleton(*m))
    })
}

/// `Lean.Lsp.SemanticTokenModifier.all`: every modifier, in the order of `names`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifier.all",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifier_all() -> LArray<Obj> {
    LArray::from_vec(
        (0..semantic_token_modifier_names().len())
            .map(Obj::boxed)
            .collect(),
    )
}

/// `Lean.Lsp.SemanticTokenModifiers.empty`: the empty set.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.empty",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_empty() -> SemanticTokenModifiers {
    modifiers(Nat::small(0))
}

/// `Lean.Lsp.SemanticTokenModifiers.singleton m`: `⟨1 <<< m.toNat⟩`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.singleton", boxed, repr(x0 = u8))]
pub fn semantic_token_modifiers_singleton(m: SemanticTokenModifier) -> SemanticTokenModifiers {
    modifiers(Nat::small(1).shiftl(&Nat::small(m as usize)))
}

/// `Lean.Lsp.SemanticTokenModifiers.union s t`: `⟨s.toBits ||| t.toBits⟩`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.union", boxed)]
pub fn semantic_token_modifiers_union(
    s: &SemanticTokenModifiers,
    t: &SemanticTokenModifiers,
) -> SemanticTokenModifiers {
    modifiers(s.to_bits().lor(t.to_bits()))
}

/// `Lean.Lsp.SemanticTokenModifiers.inter s t`: `⟨s.toBits &&& t.toBits⟩`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.inter", boxed)]
pub fn semantic_token_modifiers_inter(
    s: &SemanticTokenModifiers,
    t: &SemanticTokenModifiers,
) -> SemanticTokenModifiers {
    modifiers(s.to_bits().land(t.to_bits()))
}

/// `Lean.Lsp.SemanticTokenModifiers.sdiff s t`: `⟨s.toBits ^^^ (s.toBits &&& t.toBits)⟩`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.sdiff", boxed)]
pub fn semantic_token_modifiers_sdiff(
    s: &SemanticTokenModifiers,
    t: &SemanticTokenModifiers,
) -> SemanticTokenModifiers {
    modifiers(s.to_bits().lxor(&s.to_bits().land(t.to_bits())))
}

/// `Lean.Lsp.SemanticTokenModifiers.ofBits bits`: the set LSP encodes as `bits`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.ofBits", boxed)]
pub fn semantic_token_modifiers_of_bits(bits: &Nat) -> SemanticTokenModifiers {
    modifiers(bits.clone())
}

/// `Lean.Lsp.SemanticTokenModifiers.toArray s`: the modifiers in `s`, in the order of `all`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.toArray", boxed)]
pub fn semantic_token_modifiers_to_array(s: &SemanticTokenModifiers) -> LArray<Obj> {
    LArray::from_vec(
        (0..semantic_token_modifier_names().len())
            .filter(|&i| modifiers_contain(s, SemanticTokenModifier::from_repr(i as u8)))
            .map(Obj::boxed)
            .collect(),
    )
}

/// `Lean.Lsp.SemanticTokenModifiers.instDecidableMemSemanticTokenModifier m s`: `m ∈ s`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instDecidableMemSemanticTokenModifier",
    boxed,
    repr(x0 = u8)
)]
pub fn semantic_token_modifiers_dec_mem(
    m: SemanticTokenModifier,
    s: &SemanticTokenModifiers,
) -> bool {
    modifiers_contain(s, m)
}

/// `Lean.Lsp.SemanticTokenModifiers.instInsertSemanticTokenModifier._lam_0 m s`:
/// `s ∪ singleton m`, `m` passed as `insert`'s element, the modifier's representation.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instInsertSemanticTokenModifier._lam_0",
    boxed
)]
pub fn semantic_token_modifiers_insert(
    m: u8,
    s: &SemanticTokenModifiers,
) -> SemanticTokenModifiers {
    semantic_token_modifiers_union(
        s,
        &semantic_token_modifiers_singleton(SemanticTokenModifier::from_repr(m)),
    )
}

/// `Lean.Lsp.SemanticTokenModifiers.instToJson._lam_0 s`: `toJson s.toBits`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.instToJson._lam_0")]
pub fn semantic_token_modifiers_to_json(s: SemanticTokenModifiers) -> Json {
    Json::num(crate::data::data::json::from_nat(s.to_bits().clone()))
}

/// `Lean.Lsp.SemanticTokenModifiers.instFromJson._lam_0 j`: `ofBits <$> fromJson? j`.
#[lean_obj::lean_export("Lean.Lsp.SemanticTokenModifiers.instFromJson._lam_0")]
pub fn semantic_token_modifiers_from_json(j: Json) -> Except<LString, SemanticTokenModifiers> {
    use lean_types::init::prelude::{ExceptApi as _, ExceptView};
    match crate::data::data::json::get_nat_q(j).view() {
        ExceptView::Ok { a0 } => Except::ok(modifiers(a0.clone())),
        ExceptView::Error { a0 } => Except::error(a0.clone()),
        _ => unreachable!(),
    }
}

lean_obj::import! {
    pap fn semantic_token_modifiers_union_pap() -> lean_obj::closure::Closure =
        "l_Lean_Lsp_SemanticTokenModifiers_union___boxed" / 2;
    pap fn semantic_token_modifiers_inter_pap() -> lean_obj::closure::Closure =
        "l_Lean_Lsp_SemanticTokenModifiers_inter___boxed" / 2;
    pap fn semantic_token_modifiers_sdiff_pap() -> lean_obj::closure::Closure =
        "l_Lean_Lsp_SemanticTokenModifiers_sdiff___boxed" / 2;
    pap fn semantic_token_modifiers_singleton_pap() -> lean_obj::closure::Closure =
        "l_Lean_Lsp_SemanticTokenModifiers_singleton___boxed" / 1;
    pap fn semantic_token_modifiers_insert_pap() -> lean_obj::closure::Closure =
        "l_Lean_Lsp_SemanticTokenModifiers_instInsertSemanticTokenModifier___lam__0___boxed" / 2;
    pap fn semantic_token_modifiers_to_json_pap() -> lean_obj::closure::Closure =
        "l_Lean_Lsp_SemanticTokenModifiers_instToJson___lam__0" / 1;
    pap fn semantic_token_modifiers_from_json_pap() -> lean_obj::closure::Closure =
        "l_Lean_Lsp_SemanticTokenModifiers_instFromJson___lam__0" / 1;
}

/// `Lean.Lsp.SemanticTokenModifiers.instEmptyCollection`: `⟨empty⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instEmptyCollection",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_empty_collection() -> SemanticTokenModifiers {
    semantic_token_modifiers_empty()
}
/// `Lean.Lsp.SemanticTokenModifiers.instMembershipSemanticTokenModifier`: its membership is a
/// proposition, so the instance holds nothing.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instMembershipSemanticTokenModifier",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_membership() -> Obj {
    Obj::boxed(0)
}
/// `Lean.Lsp.SemanticTokenModifiers.instUnion`: `⟨union⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instUnion",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_union() -> Obj {
    semantic_token_modifiers_union_pap().into_obj()
}
/// `Lean.Lsp.SemanticTokenModifiers.instInter`: `⟨inter⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instInter",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_inter() -> Obj {
    semantic_token_modifiers_inter_pap().into_obj()
}
/// `Lean.Lsp.SemanticTokenModifiers.instSDiff`: `⟨sdiff⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instSDiff",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_sdiff() -> Obj {
    semantic_token_modifiers_sdiff_pap().into_obj()
}
/// `Lean.Lsp.SemanticTokenModifiers.instSingletonSemanticTokenModifier`: `⟨singleton⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instSingletonSemanticTokenModifier",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_singleton() -> Obj {
    semantic_token_modifiers_singleton_pap().into_obj()
}
/// `Lean.Lsp.SemanticTokenModifiers.instInsertSemanticTokenModifier`: `⟨fun m s => s ∪ singleton m⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instInsertSemanticTokenModifier",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_insert() -> Obj {
    semantic_token_modifiers_insert_pap().into_obj()
}
/// `Lean.Lsp.SemanticTokenModifiers.instToJson`: `⟨fun s => toJson s.toBits⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instToJson",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_to_json() -> Obj {
    semantic_token_modifiers_to_json_pap().into_obj()
}
/// `Lean.Lsp.SemanticTokenModifiers.instFromJson`: `⟨fun j => ofBits <$> fromJson? j⟩`.
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instFromJson",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_from_json() -> Obj {
    semantic_token_modifiers_from_json_pap().into_obj()
}

/// `reprPrec s _` of `SemanticTokenModifiers`: the set in set notation, each modifier as its
/// derived `Repr` writes it (`{}`, `{Lean.Lsp.SemanticTokenModifier.markupBold, …}`).
pub fn semantic_token_modifiers_repr(
    s: &SemanticTokenModifiers,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use slean_init::core_data::init::data::format::basic::{bracket, nest_d};
    let names = semantic_token_modifier_names();
    // `.joinSep (s.toArray.toList.map repr) ("," ++ .line)`: `as.foldl (· ++ sep ++ format ·) a`.
    let sep = || Format::append(Format::text(LString::new(",")), Format::line());
    let mut body: Option<Format> = None;
    for i in 0..names.len() {
        if !modifiers_contain(s, SemanticTokenModifier::from_repr(i as u8)) {
            continue;
        }
        let item = Format::text(LString::new(&format!(
            "Lean.Lsp.SemanticTokenModifier.{}",
            names.get(i).unwrap().as_str()
        )));
        body = Some(match body {
            None => item,
            Some(acc) => Format::append(Format::append(acc, sep()), item),
        });
    }
    nest_d(bracket(
        LString::new("{"),
        body.unwrap_or_else(Format::nil),
        LString::new("}"),
    ))
}

/// `Lean.Lsp.SemanticTokenModifiers.instRepr`: [`semantic_token_modifiers_repr`].
#[lean_obj::lean_export(
    "Lean.Lsp.SemanticTokenModifiers.instRepr",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn semantic_token_modifiers_inst_repr() -> Obj {
    crate::server::support::closure_fn(2, |a| {
        semantic_token_modifiers_repr(&SemanticTokenModifiers::from_obj(a[0].clone())).into_obj()
    })
    .into_obj()
}
