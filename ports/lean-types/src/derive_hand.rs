//! lean-types' base impls of the derive traits for types whose Lean instances are hand-written
//! (spec 002 FR17): derived instances of other types call them for their fields. Each follows its
//! Lean instance, named in its comment; lean-abi-gen's `HAND_BASE` lists them for the derives.

use crate::derive::{BEq, FromJson, Hashable, JsonRt, Repr, ReprRt, ToJson, app, text};
use crate::init::data::format::basic::Format;
use crate::init::prelude::{Name, PosRaw, PosRawApi};
use crate::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi, JsonView};
use crate::lean::expr::{Expr, ExprApi, FVarId, FVarIdApi};
use crate::lean::level::{Level, LevelApi};
use lean_obj::{Int, LString, Nat};

/// `instance : BEq Expr where beq := Expr.eqv` (Lean/Expr.lean): the extern structural equality.
impl BEq for Expr {
    fn beq(&self, other: &Self) -> bool {
        // the same object first (the extern's own first test, without the call)
        self.obj().ptr_eq(other.obj())
            || lean_glue::instances::lean_expr_eqv(self.obj(), other.obj())
    }
}
/// `instance : Hashable Expr := ⟨Expr.hash⟩` (Lean/Expr.lean): `e.data.hash`, the low 32 bits of
/// the cached data.
impl Hashable for Expr {
    fn hash(&self) -> u64 {
        self.data() as u32 as u64
    }
}
/// `instance : BEq Level := ⟨Level.beq⟩` (Lean/Level.lean): the extern `lean_level_eq`.
impl BEq for Level {
    fn beq(&self, other: &Self) -> bool {
        lean_glue::instances::lean_level_eq(self.obj(), other.obj())
    }
}
/// `instance : Hashable Level := ⟨Level.hash⟩` (Lean/Level.lean): `u.data.hash`.
impl Hashable for Level {
    fn hash(&self) -> u64 {
        self.data() as u32 as u64
    }
}
/// `instance : Repr FVarId where reprPrec n p := reprPrec n.name p` (Lean/Expr.lean).
impl Repr for FVarId {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        <Name as Repr>::repr_prec::<R>(self.name(), prec)
    }
}
/// `instance : DecidableEq String.Pos.Raw` (Init/Prelude.lean) as `BEq`: equal byte indices.
impl BEq for PosRaw {
    fn beq(&self, other: &Self) -> bool {
        self.byte_idx() == other.byte_idx()
    }
}
/// `instance : Repr String.Pos.Raw where reprPrec p _ := "{ byteIdx := " ++ repr p.byteIdx ++ " }"`
/// (Init/Data/Repr.lean).
impl Repr for PosRaw {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        app(
            app(text("{ byteIdx := "), self.byte_idx().repr_prec::<R>(0)),
            text(" }"),
        )
    }
}

/// `(n : Nat)` as a pattern on `Json` (`Json.num ⟨Int.ofNat n, 0⟩`), and `Json.getNat?`.
fn json_nat(j: &Json) -> Option<u64> {
    let m = crate::derive::integral(j)?;
    (m.cmp(&Int::from_i64(0)) != std::cmp::Ordering::Less)
        .then(|| m.to_nat().to_u64().unwrap_or(u64::MAX))
}
/// `toJson (n : Nat)`, the literal `(n : Json)`.
fn nat_json(n: u64) -> Json {
    Json::num(JsonNumber::mk(Int::from_i64(n as i64), Nat::small(0)))
}
fn err<T>(s: String) -> Result<T, LString> {
    Err(LString::new(&s))
}

/// An enumeration whose `ToJson` is its constructor index plus `base` as a number, and whose
/// `FromJson` (when Lean has one) reads that number back: `$from` is the error for anything else.
macro_rules! lsp_enum_json {
    ($t:ty, $n:expr, $base:expr) => {
        impl ToJson for $t {
            fn to_json<R: JsonRt>(&self) -> Json {
                nat_json(*self as u64 + $base)
            }
        }
    };
    ($t:ty, $n:expr, $base:expr, |$j:ident| $from:expr) => {
        lsp_enum_json!($t, $n, $base);
        impl FromJson for $t {
            fn from_json<R: JsonRt>($j: &Json) -> Result<Self, LString> {
                match json_nat($j) {
                    Some(k) if ($base..$base + $n).contains(&k) => {
                        Ok(<$t>::from_repr((k - $base) as u8))
                    }
                    _ => err($from),
                }
            }
        }
    };
}
use crate::lean::data::lsp::window::MessageType;
// Lean/Data/Lsp/Window.lean: `| (1 : Nat) => .ok .error` … `| _ => .error "Unknown MessageType ID"`.
lsp_enum_json!(MessageType, 4, 1, |_j| "Unknown MessageType ID".to_owned());
use crate::lean::data::lsp::language_features::SymbolKind;
// Lean/Data/Lsp/LanguageFeatures.lean: `| 1 => .ok .file` … `| j => .error s!"invalid symbol kind {j}"`.
lsp_enum_json!(SymbolKind, 26, 1, |j| format!(
    "invalid symbol kind {}",
    R::to_string(j)
));
use crate::lean::data::lsp::language_features::{SymbolTag, SymbolTagApi};
/// `| .deprecated => 1` (a one-constructor enumeration is the boxed unit).
impl ToJson for SymbolTag {
    fn to_json<R: JsonRt>(&self) -> Json {
        nat_json(1)
    }
}
/// `| 1 => .ok .deprecated` `| j => .error s!"unknown symbol tag {j}"`.
impl FromJson for SymbolTag {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match json_nat(j) {
            Some(1) => Ok(SymbolTag::deprecated()),
            _ => err(format!("unknown symbol tag {}", R::to_string(j))),
        }
    }
}
use crate::lean::data::lsp::text_sync::TextDocumentSyncKind;
// Lean/Data/Lsp/TextSync.lean: `match j.getNat? with | Except.ok 0 => …` `| _ => throw "unknown TextDocumentSyncKind"`.
lsp_enum_json!(TextDocumentSyncKind, 3, 0, |_j| {
    "unknown TextDocumentSyncKind".to_owned()
});
use crate::lean::data::lsp::language_features::SignatureHelpTriggerKind;
// `| (1 : Nat) => .ok .invoked` … `| _ => .error "Unexpected JSON in `SignatureHelpTriggerKind`"`.
lsp_enum_json!(SignatureHelpTriggerKind, 3, 1, |_j| {
    "Unexpected JSON in `SignatureHelpTriggerKind`".to_owned()
});
use crate::lean::data::lsp::extra::LeanFileProgressKind;
// Lean/Data/Lsp/Extra.lean: `match j.getNat? with | Except.ok 1 => …` `| _ => throw s!"unknown LeanFileProgressKind '{j}'"`.
lsp_enum_json!(LeanFileProgressKind, 2, 1, |j| format!(
    "unknown LeanFileProgressKind '{}'",
    R::to_string(j)
));
use crate::lean::data::lsp::diagnostics::DiagnosticSeverity;
// Lean/Data/Lsp/Diagnostics.lean: `match j.getNat? with | Except.ok 1 => …` `| _ => throw s!"unknown DiagnosticSeverity '{j}'"`.
lsp_enum_json!(DiagnosticSeverity, 4, 1, |j| format!(
    "unknown DiagnosticSeverity '{}'",
    R::to_string(j)
));
use crate::lean::data::lsp::diagnostics::DiagnosticTag;
// `match j.getNat? with | Except.ok 1 => …` `| _ => throw "unknown DiagnosticTag"`.
lsp_enum_json!(DiagnosticTag, 2, 1, |_j| "unknown DiagnosticTag".to_owned());
use crate::lean::data::lsp::language_features::DocumentHighlightKind;
// `| DocumentHighlightKind.text => 1` … (no `FromJson`).
lsp_enum_json!(DocumentHighlightKind, 3, 1);

use crate::lean::data::lsp::workspace::FileChangeType;
/// Lean/Data/Lsp/Workspace.lean: `toJson 1` … for `Created`, `Changed`, `Deleted`.
impl ToJson for FileChangeType {
    fn to_json<R: JsonRt>(&self) -> Json {
        nat_json(*self as u64 + 1)
    }
}
/// `match (← fromJson? j : Nat) with | 1 => … | _ => throw s!"expected 1, 2, or 3, got {j}"`.
impl FromJson for FileChangeType {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match json_nat(j) {
            None => err("Natural number expected".to_owned()),
            Some(k @ 1..=3) => Ok(FileChangeType::from_repr((k - 1) as u8)),
            Some(_) => err(format!("expected 1, 2, or 3, got {}", R::to_string(j))),
        }
    }
}

use crate::lean::data::lsp::code_actions::CodeActionTriggerKind;
/// Lean/Data/Lsp/CodeActions.lean: `| .invoked => 1 | .automatic => 2`.
impl ToJson for CodeActionTriggerKind {
    fn to_json<R: JsonRt>(&self) -> Json {
        nat_json(*self as u64 + 1)
    }
}
/// `let n ← j.getNat?; match n with | 1 => … | n => throw s!"Unexpected CodeActionTriggerKind {n}"`.
impl FromJson for CodeActionTriggerKind {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Num { n }
                if n.exponent().to_u64() == Some(0)
                    && n.mantissa().cmp(&Int::from_i64(0)) != std::cmp::Ordering::Less =>
            {
                let k = n.mantissa().to_nat();
                match k.to_u64() {
                    Some(k @ 1..=2) => Ok(CodeActionTriggerKind::from_repr((k - 1) as u8)),
                    _ => err(format!("Unexpected CodeActionTriggerKind {k}")),
                }
            }
            _ => err("Natural number expected".to_owned()),
        }
    }
}

/// `toJson (a.ctorIdx + 1)` and `do let i : Nat ← fromJson? v; return T.ofNat (i-1)`
/// (Lean/Data/Lsp/LanguageFeatures.lean): `ofNat` gives the last constructor past the end.
macro_rules! ctor_idx_json {
    ($t:ty, $n:expr) => {
        impl ToJson for $t {
            fn to_json<R: JsonRt>(&self) -> Json {
                nat_json(*self as u64 + 1)
            }
        }
        impl FromJson for $t {
            fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
                let i = <Nat as FromJson>::from_json::<R>(j)?;
                let k = i.to_u64().unwrap_or(u64::MAX).saturating_sub(1);
                Ok(<$t>::from_repr(k.min($n - 1) as u8))
            }
        }
    };
}
use crate::lean::data::lsp::language_features::{
    CompletionItemKind, CompletionItemTag, CompletionItemTagApi,
};
ctor_idx_json!(CompletionItemKind, 25);
/// `toJson (t.ctorIdx + 1)`: always 1 (one constructor, the boxed unit).
impl ToJson for CompletionItemTag {
    fn to_json<R: JsonRt>(&self) -> Json {
        nat_json(1)
    }
}
/// `do let i : Nat ← fromJson? v; return CompletionItemTag.ofNat (i-1)`: `.deprecated` for any
/// natural number.
impl FromJson for CompletionItemTag {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        <Nat as FromJson>::from_json::<R>(j)?;
        Ok(CompletionItemTag::deprecated())
    }
}

/// `Trace.hasToJson` (Lean/Data/Lsp/InitShutdown.lean): `"off"`, `"messages"`, `"verbose"`.
use crate::lean::data::lsp::init_shutdown::Trace;
impl ToJson for Trace {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(LString::new(match self {
            Trace::Off => "off",
            Trace::Messages => "messages",
            Trace::Verbose => "verbose",
        }))
    }
}

/// `ToJson`/`FromJson ResolvableCompletionItemData` (Lean/Data/Lsp/LanguageFeatures.lean,
/// hand-written: an array `[uri, line, character, cPos?, id?]`), the runtime's port.
use crate::lean::data::lsp::language_features::ResolvableCompletionItemData;
impl ToJson for ResolvableCompletionItemData {
    fn to_json<R: JsonRt>(&self) -> Json {
        R::resolvable_completion_item_data_to_json(lean_obj::Value::as_obj(self))
    }
}
impl FromJson for ResolvableCompletionItemData {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        R::resolvable_completion_item_data_from_json(j).map(lean_obj::Value::from_obj)
    }
}

/// Lean/Data/Lsp/Basic.lean: `| MarkupKind.plaintext => str "plaintext" | MarkupKind.markdown => str "markdown"`.
use crate::lean::data::lsp::basic::MarkupKind;
impl ToJson for MarkupKind {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(LString::new(match self {
            MarkupKind::Plaintext => "plaintext",
            MarkupKind::Markdown => "markdown",
        }))
    }
}
/// `| str "plaintext" => … | str "markdown" => … | _ => throw "unknown MarkupKind"`.
impl FromJson for MarkupKind {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } if s.as_str() == "plaintext" => Ok(MarkupKind::Plaintext),
            JsonView::Str { s } if s.as_str() == "markdown" => Ok(MarkupKind::Markdown),
            _ => err("unknown MarkupKind".to_owned()),
        }
    }
}
/// Lean/Data/Lsp/LanguageFeatures.lean: `"comment"`, `"imports"`, `"region"` (no `FromJson`).
use crate::lean::data::lsp::language_features::FoldingRangeKind;
impl ToJson for FoldingRangeKind {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::str(LString::new(match self {
            FoldingRangeKind::Comment => "comment",
            FoldingRangeKind::Imports => "imports",
            FoldingRangeKind::Region => "region",
            // v4.37's `proof` (the value of a declaration whose type is a proposition); before
            // v4.37 every kind is matched above.
            #[allow(unreachable_patterns)]
            _ => "proof",
        }))
    }
}

use crate::init::prelude::{
    Preresolved, SubstringRaw, SubstringRawApi, Syntax, SyntaxView, TSyntax, TSyntaxApi,
};

/// A `String.Pos.Raw`'s byte index, saturated (an index past any string is invalid anyway).
fn byte_idx(p: &PosRaw) -> usize {
    p.byte_idx().to_u64().map_or(usize::MAX, |n| n as usize)
}
/// `Substring.Raw.repair` (Init/Data/String/Substring.lean): an endpoint that is not a valid
/// position of the string (`Pos.Raw.isValid`) becomes its end.
fn repaired(ss: &SubstringRaw) -> (&str, usize, usize) {
    let s = ss.str().as_str();
    let fix = |p: usize| {
        if p <= s.len() && s.is_char_boundary(p) {
            p
        } else {
            s.len()
        }
    };
    (
        s,
        fix(byte_idx(ss.start_pos())),
        fix(byte_idx(ss.stop_pos())),
    )
}
/// `instance hasBeq : BEq Substring.Raw := ⟨beq⟩` (Init/Data/String/Substring.lean): both repaired,
/// then equal byte sizes and `Pos.Raw.substrEq`, which from valid positions compares the bytes.
impl BEq for SubstringRaw {
    fn beq(&self, other: &Self) -> bool {
        let (s1, b1, e1) = repaired(self);
        let (s2, b2, e2) = repaired(other);
        let n = e1.saturating_sub(b1);
        n == e2.saturating_sub(b2)
            && b1 + n <= s1.len()
            && b2 + n <= s2.len()
            && s1.as_bytes()[b1..b1 + n] == s2.as_bytes()[b2..b2 + n]
    }
}
/// `String.Pos.Raw.extract s b e` (Init/Data/String/Basic.lean, C's `lean_string_utf8_extract`):
/// empty unless `b < e` and `b` starts a character; an `e` that is not a position is the end.
fn raw_extract(s: &str, b: usize, e: usize) -> &str {
    if b >= e || b >= s.len() || !s.is_char_boundary(b) {
        return "";
    }
    if e <= s.len() && s.is_char_boundary(e) {
        &s[b..e]
    } else {
        &s[b..]
    }
}
/// `instance : Repr Substring.Raw where reprPrec s _ := Format.text <| String.quote
/// (Substring.Raw.Internal.toString s) ++ ".toRawSubstring"` (Init/Data/Repr.lean).
impl Repr for SubstringRaw {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        let s = raw_extract(
            self.str().as_str(),
            byte_idx(self.start_pos()),
            byte_idx(self.stop_pos()),
        );
        text(&format!(
            "{}.toRawSubstring",
            crate::derive::string_quote(s)
        ))
    }
}
/// `Syntax.structEq` (Init/Meta/Defs.lean), `instance : BEq Lean.Syntax := ⟨structEq⟩`: syntax
/// trees equal modulo source info.
fn struct_eq(a: &Syntax, b: &Syntax) -> bool {
    match (a.view(), b.view()) {
        (SyntaxView::Missing, SyntaxView::Missing) => true,
        (
            SyntaxView::Node {
                kind: k1, args: a1, ..
            },
            SyntaxView::Node {
                kind: k2, args: a2, ..
            },
        ) => {
            <Name as BEq>::beq(k1, k2)
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x, y)| struct_eq(x, y))
        }
        (SyntaxView::Atom { val: v1, .. }, SyntaxView::Atom { val: v2, .. }) => {
            v1.as_str() == v2.as_str()
        }
        (
            SyntaxView::Ident {
                raw_val: r1,
                val: n1,
                preresolved: p1,
                ..
            },
            SyntaxView::Ident {
                raw_val: r2,
                val: n2,
                preresolved: p2,
                ..
            },
        ) => {
            r1.beq(r2)
                && <Name as BEq>::beq(n1, n2)
                && <crate::List<Preresolved> as BEq>::beq(p1, p2)
        }
        _ => false,
    }
}
impl BEq for Syntax {
    fn beq(&self, other: &Self) -> bool {
        struct_eq(self, other)
    }
}
/// `instance : BEq (Lean.TSyntax k) := ⟨(·.raw == ·.raw)⟩` (Init/Meta/Defs.lean).
impl BEq for TSyntax {
    fn beq(&self, other: &Self) -> bool {
        struct_eq(self.raw(), other.raw())
    }
}

use crate::lean::expr::{MVarId, MVarIdApi};
/// `instance : Repr MVarId where reprPrec n p := reprPrec n.name p` (Lean/Expr.lean).
impl Repr for MVarId {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        <Name as Repr>::repr_prec::<R>(self.name(), prec)
    }
}

/// A natural number from its decimal digits.
fn nat_of_decimal(digits: &str) -> Nat {
    let mut n = Nat::small(0);
    for chunk in digits.as_bytes().chunks(18) {
        let s = std::str::from_utf8(chunk).unwrap_or("0");
        let v: u64 = s.parse().unwrap_or(0);
        n = n
            .mul(&Nat::from_u64(10u64.pow(chunk.len() as u32)))
            .add(&Nat::from_u64(v));
    }
    n
}
/// `Float.toJson` (Lean/Data/Json/FromToJson/Basic.lean) through `JsonNumber.fromFloat?`
/// (Lean/Data/Json/Basic.lean): NaN and the infinities are strings, zero is `0` (never `-0`),
/// and any other number is what `toString x` spells (`lean_float_to_string`, C's `std::to_string`:
/// six decimals) read back by `decodeScientificLitVal?`: its digits as the mantissa, 6 as the
/// exponent, negated for a negative number.
impl ToJson for f64 {
    fn to_json<R: JsonRt>(&self) -> Json {
        let x = *self;
        if x.is_nan() {
            return Json::str(LString::new("NaN"));
        }
        if x.is_infinite() {
            return Json::str(LString::new(if x > 0.0 { "Infinity" } else { "-Infinity" }));
        }
        if x == 0.0 {
            return nat_json(0);
        }
        let s = format!("{:.6}", x.abs());
        let digits: String = s.chars().filter(|c| *c != '.').collect();
        let m = Int::of_nat(&nat_of_decimal(&digits));
        let m = if x < 0.0 { m.neg() } else { m };
        Json::num(JsonNumber::mk(m, Nat::small(6)))
    }
}

/// `Float.fromJson?` (Lean/Data/Json/FromToJson/Basic.lean): the strings `"Infinity"`,
/// `"-Infinity"` and `"NaN"` (`1.0 / 0.0`, `-1.0 / 0.0`, `0.0 / 0.0`), a number through
/// `JsonNumber.toFloat` (Lean/Data/Json/Basic.lean): its sign times
/// `OfScientific.ofScientific |m| true e`.
impl FromJson for f64 {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        let expected = "Expected a number or a string 'Infinity', '-Infinity', 'NaN'.";
        match j.view() {
            JsonView::Str { s } => match s.as_str() {
                "Infinity" => Ok(f64::INFINITY),
                "-Infinity" => Ok(f64::NEG_INFINITY),
                // At run time, as Lean's `0.0 / 0.0`: the platform's default NaN.
                "NaN" => Ok(std::hint::black_box(0.0f64) / std::hint::black_box(0.0f64)),
                _ => Err(LString::new(expected)),
            },
            JsonView::Num { n } => {
                let m = n.mantissa();
                let neg = m.cmp(&Int::from_i64(0)) == std::cmp::Ordering::Less;
                let abs = if neg { m.neg().to_nat() } else { m.to_nat() };
                let x = float_of_scientific(&abs, n.exponent());
                Ok(if neg { -1.0 * x } else { 1.0 * x })
            }
            _ => Err(LString::new(expected)),
        }
    }
}

/// `Float.ofScientific m true e` (Init/Data/OfScientific.lean), `m·10^-e`: when `m < 2^53` and
/// `e ≤ 22`, `m` divided by the exactly representable `10^e`; otherwise the model's value,
/// `m·10^-e` correctly rounded (to nearest, ties to even), which is what Rust's decimal parsing
/// computes.
fn float_of_scientific(m: &Nat, e: &Nat) -> f64 {
    const POW10: [f64; 23] = [
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
        1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
    ];
    if let (Some(mv), Some(ev)) = (m.to_u64(), e.to_u64())
        && mv < 1 << 53
        && ev <= 22
    {
        return mv as f64 / POW10[ev as usize];
    }
    format!("{m}e-{e}").parse::<f64>().unwrap_or(0.0)
}

use crate::lean_std::data::d_tree_map::basic::DTreeMapApi;
use crate::lean_std::data::d_tree_map::internal::def::{Impl, ImplApi, ImplView};
use crate::lean_std::data::tree_map::basic::{TreeMap, TreeMapApi};
/// `Impl.map (fun _ => toJson)` (Std/Data/DTreeMap/Internal/Operations.lean): the same tree, its
/// values converted.
fn map_to_json<R: JsonRt, T: ToJson + lean_obj::Value>(
    t: &Impl<LString, lean_obj::Obj>,
) -> Impl<LString, lean_obj::Obj> {
    match t.view() {
        ImplView::Inner { size, k, v, l, r } => Impl::inner(
            size.clone(),
            k.clone(),
            lean_obj::Value::into_obj(<T as lean_obj::Value>::cast_ref(v).to_json::<R>()),
            map_to_json::<R, T>(l),
            map_to_json::<R, T>(r),
        ),
        _ => Impl::leaf(),
    }
}
/// `instance [ToJson α] : ToJson (Std.TreeMap String α compare)` (Lean/Data/Json/FromToJson/
/// Extra.lean): `Json.obj` over the map's own tree with its values converted (`TreeMap.map`).
impl<T: ToJson + lean_obj::Value> ToJson for TreeMap<LString, T> {
    fn to_json<R: JsonRt>(&self) -> Json {
        let tree = map_to_json::<R, T>(self.inner().inner());
        <Json as JsonApi>::obj_(lean_obj::Value::from_obj(lean_obj::Value::into_obj(tree)))
    }
}

use crate::init::system::file_path::{FilePath, FilePathApi};
/// `instance : Repr FilePath where reprPrec p := Repr.addAppParen ("FilePath.mk " ++ repr
/// p.toString)` (Init/System/FilePath.lean).
impl Repr for FilePath {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        crate::derive::add_app_paren(
            app(text("FilePath.mk "), self.to_string().repr_prec::<R>(0)),
            prec,
        )
    }
}

use crate::lean::data::json_rpc::{RequestID, RequestIDApi, RequestIDView};
/// `instance : ToJson RequestID` (Lean/Data/JsonRpc.lean): a string, a number or `null`.
impl ToJson for RequestID {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.view() {
            RequestIDView::Str { s } => <Json as JsonApi>::str(s.clone()),
            RequestIDView::Num { n } => <Json as JsonApi>::num(n.clone()),
            RequestIDView::Null => <Json as JsonApi>::null(),
        }
    }
}
/// `instance : FromJson RequestID` (Lean/Data/JsonRpc.lean).
impl FromJson for RequestID {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => Ok(<RequestID as RequestIDApi>::str(s.clone())),
            JsonView::Num { n } => Ok(<RequestID as RequestIDApi>::num(n.clone())),
            _ => Err(LString::new(
                "a request id needs to be a number or a string",
            )),
        }
    }
}

use crate::lean::level::{LevelMVarId, LevelMVarIdApi};
/// `instance : Repr LMVarId where reprPrec n p := reprPrec n.name p` (Lean/Level.lean). It comes
/// after the derived `instReprLevelMVarId`, so every derived field of the type gets it (`Level`'s
/// `mvar`).
impl Repr for LevelMVarId {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        <Name as Repr>::repr_prec::<R>(self.name(), prec)
    }
}
/// `Lean.instReprLevelMVarId`, the derived instance itself (`deriving Repr` on `structure
/// LevelMVarId`): `{ name := … }`, as lean-derive writes a structure's.
pub fn level_mvar_id_derived_repr<R: ReprRt>(x: &LevelMVarId, _prec: u64) -> Format {
    use crate::init::data::format::basic::FormatApi;
    let fields = app(
        app(
            app(<Format as FormatApi>::nil(), text("name")),
            text(" := "),
        ),
        crate::derive::group(crate::derive::nest(
            8,
            crate::derive::repr_prec::<R, _>(x.name(), 0),
        )),
    );
    crate::derive::bracket("{ ", fields, " }")
}

/// `Lean.Lsp.RpcRef`'s JSON (Lean/Server/Test/Runner.lean's test-only instances, the only ones):
/// `{"__rpcref": p}`. An `RpcRef` is its `USize` in Rust, so fields read through this wrapper
/// (`via`).
pub struct RpcRefJson(pub usize);
impl ToJson for RpcRefJson {
    fn to_json<R: JsonRt>(&self) -> Json {
        R::mk_obj(vec![(LString::new("__rpcref"), self.0.to_json::<R>())])
    }
}
impl FromJson for RpcRefJson {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        crate::derive::get_obj_val_as::<R, usize>(j, "__rpcref").map(RpcRefJson)
    }
}

use crate::lean::data::lsp::diagnostics::{DiagnosticCode, DiagnosticCodeApi, DiagnosticCodeView};
/// `instance : ToJson DiagnosticCode` (Lean/Data/Lsp/Diagnostics.lean): the integer or the
/// string.
impl ToJson for DiagnosticCode {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.view() {
            DiagnosticCodeView::Int { i } => i.to_json::<R>(),
            DiagnosticCodeView::String { s } => <Json as JsonApi>::str(s.clone()),
            DiagnosticCodeView::_Phantom(n, _) => match n {},
        }
    }
}
/// `instance : FromJson DiagnosticCode`: `num (i : Int)` matches a number with exponent 0
/// (`JsonNumber.fromInt` is a match pattern), `str s` a string.
impl FromJson for DiagnosticCode {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Num { n } if n.exponent().is_zero() => Ok(
                <DiagnosticCode as DiagnosticCodeApi>::int(n.mantissa().clone()),
            ),
            JsonView::Str { s } => Ok(<DiagnosticCode as DiagnosticCodeApi>::string(s.clone())),
            _ => Err(LString::new(&format!(
                "expected string or integer diagnostic code, got '{}'",
                R::to_string(j)
            ))),
        }
    }
}
use crate::lean::data::lsp::diagnostics::LeanDiagnosticTag;
// Lean/Data/Lsp/Diagnostics.lean: `| .ok 1 => return .unsolvedGoals` … `| _ => throw "unknown
// LeanDiagnosticTag"`.
lsp_enum_json!(LeanDiagnosticTag, 2, 1, |_j| "unknown LeanDiagnosticTag"
    .to_owned());

/// A `Lean.Lsp.RpcRef` inside an object (an argument of a generic type: `StrictOrLazy … RpcRef`):
/// its boxed `USize`, with the RpcRef's JSON (`RpcRefJson`). Derived code reads such a value as
/// this type (lean-derive's `cast`).
pub type RpcRefBoxed = lean_obj::Lean<kinds::RpcRefBoxed>;
pub mod kinds {
    /// The kind of [`super::RpcRefBoxed`].
    pub struct RpcRefBoxed;
}
impl lean_obj::Kind for kinds::RpcRefBoxed {
    type View<'a> = usize;
    fn view(o: &lean_obj::Obj) -> usize {
        use crate::BoxedApi;
        <crate::Boxed<usize> as lean_obj::Value>::cast_ref(o).get()
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        <crate::containers::kinds::Boxed<usize> as lean_obj::Kind>::matches(o)
    }
}
impl ToJson for RpcRefBoxed {
    fn to_json<R: JsonRt>(&self) -> Json {
        RpcRefJson(self.view()).to_json::<R>()
    }
}
impl FromJson for RpcRefBoxed {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        use crate::BoxedApi;
        RpcRefJson::from_json::<R>(j).map(|w| {
            <Self as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(
                <crate::Boxed<usize> as BoxedApi<usize>>::new(w.0),
            ))
        })
    }
}

use crate::lean::data::lsp::language_features::{
    InlayHintLabel, InlayHintLabelApi, InlayHintLabelView, InlayHintTooltip, InlayHintTooltipApi,
    InlayHintTooltipView, ParameterInformationLabel, ParameterInformationLabelApi,
    ParameterInformationLabelView,
};
/// `instance : ToJson ParameterInformationLabel` (Lean/Data/Lsp/LanguageFeatures.lean): the name,
/// or the two UTF-16 offsets as an array.
impl ToJson for ParameterInformationLabel {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.view() {
            ParameterInformationLabelView::Name { name } => <Json as JsonApi>::str(name.clone()),
            ParameterInformationLabelView::Range {
                start_utf16_offset,
                end_utf16_offset,
            } => <Json as JsonApi>::arr(lean_obj::LArray::from_vec(vec![
                start_utf16_offset.to_json::<R>(),
                end_utf16_offset.to_json::<R>(),
            ])),
            ParameterInformationLabelView::_Phantom(n, _) => match n {},
        }
    }
}
use crate::lean_std::data::hash_set::basic::HashSet;
/// The local `ToJson (Std.HashSet α)` of Lean/Data/Lsp/InitShutdown.lean, `.arr (s.toArray.map
/// toJson)`, at `String` (its only use: LogConfig's method filters).
impl ToJson for HashSet<LString> {
    fn to_json<R: JsonRt>(&self) -> Json {
        Json::arr(lean_obj::LArray::from_vec(
            R::string_hash_set_to_array(lean_obj::Value::as_obj(self))
                .iter()
                .map(|x| x.to_json::<R>())
                .collect(),
        ))
    }
}
/// The local `FromJson (Std.HashSet α)` of Lean/Data/Lsp/InitShutdown.lean: an array's elements
/// (`a.mapM fromJson?`) into `Std.HashSet.ofArray`.
impl FromJson for HashSet<LString> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Arr { elems } => {
                let xs = elems
                    .iter()
                    .map(|x| LString::from_json::<R>(x))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(lean_obj::Value::from_obj(R::string_hash_set_of_array(xs)))
            }
            _ => Err(LString::new(
                "Expected array when converting JSON to Std.HashSet",
            )),
        }
    }
}
use crate::lean::doc_string::extension::{ElabBlock, ElabBlockView, ElabInline, ElabInlineView};
/// `instance : Repr ElabInline`/`ElabBlock` (Lean/DocString/Extension.lean), the precedence
/// unread: `.custom val` as `"<T>.custom" ++ .line ++ "(.mk " ++ repr val.typeName ++ " _)"`
/// (a `Dynamic`'s type name, the first of its pair: Init/Dynamic.lean), `.deferred index` as
/// `"<T>.deferred" ++ .line ++ repr index`, each grouped.
fn repr_elab<R: ReprRt>(
    ty: &str,
    custom: Option<&lean_obj::Obj>,
    deferred: Option<&Nat>,
) -> Format {
    use crate::derive::group;
    use crate::init::data::format::basic::FormatApi as _;
    match (custom, deferred) {
        (Some(val), _) => {
            let name = <crate::Prod<Name, lean_obj::Obj> as lean_obj::Value>::cast_ref(val)
                .fst()
                .clone();
            group(app(
                app(
                    app(
                        app(text(&format!("{ty}.custom")), Format::line()),
                        text("(.mk "),
                    ),
                    name.repr_prec::<R>(0),
                ),
                text(" _)"),
            ))
        }
        (None, Some(index)) => group(app(
            app(text(&format!("{ty}.deferred")), Format::line()),
            index.repr_prec::<R>(0),
        )),
        (None, None) => unreachable!("a constructor"),
    }
}
impl Repr for ElabInline {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        match self.view() {
            ElabInlineView::Custom { val } => repr_elab::<R>("ElabInline", Some(&val), None),
            ElabInlineView::Deferred { index } => repr_elab::<R>("ElabInline", None, Some(&index)),
        }
    }
}
impl Repr for ElabBlock {
    fn repr_prec<R: ReprRt>(&self, _: u64) -> Format {
        match self.view() {
            ElabBlockView::Custom { val } => repr_elab::<R>("ElabBlock", Some(&val), None),
            ElabBlockView::Deferred { index } => repr_elab::<R>("ElabBlock", None, Some(&index)),
        }
    }
}
use crate::lean::data::lsp::internal::{ImportInfo, ImportInfoApi};
/// `instance : ToJson ImportInfo` (Lean/Data/Lsp/Internal.lean): the array
/// `#[module, isPrivate, isAll, isMeta]`.
impl ToJson for ImportInfo {
    fn to_json<R: JsonRt>(&self) -> Json {
        <Json as JsonApi>::arr(lean_obj::LArray::from_vec(vec![
            self.module().to_json::<R>(),
            self.is_private().to_json::<R>(),
            self.is_all().to_json::<R>(),
            self.is_meta().to_json::<R>(),
        ]))
    }
}
/// `instance : FromJson ImportInfo`: an array of exactly those four, each read in order (the first
/// failure's error); anything else, `"Expected array, got other JSON type"`.
impl FromJson for ImportInfo {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Arr { elems } if elems.len() == 4 => {
                let e = |i: usize| elems.get(i).expect("four elements");
                let module = LString::from_json::<R>(e(0))?;
                let is_private = bool::from_json::<R>(e(1))?;
                let is_all = bool::from_json::<R>(e(2))?;
                let is_meta = bool::from_json::<R>(e(3))?;
                Ok(<Self as ImportInfoApi>::mk(
                    module, is_private, is_all, is_meta,
                ))
            }
            _ => Err(LString::new("Expected array, got other JSON type")),
        }
    }
}
/// `instance : FromJson ParameterInformationLabel`: a string, or an array of exactly two offsets.
impl FromJson for ParameterInformationLabel {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => Ok(<Self as ParameterInformationLabelApi>::name(s.clone())),
            JsonView::Arr { elems } if elems.len() == 2 => {
                let (Some(x), Some(y)) = (elems.get(0), elems.get(1)) else {
                    unreachable!("two elements")
                };
                let a = Nat::from_json::<R>(x)?;
                let b = Nat::from_json::<R>(y)?;
                Ok(<Self as ParameterInformationLabelApi>::range(a, b))
            }
            _ => Err(LString::new(
                "unexpected JSON for `ParameterInformationLabel`",
            )),
        }
    }
}
/// `instance : ToJson InlayHintTooltip`: the text, or the markup's object.
impl ToJson for InlayHintTooltip {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.view() {
            InlayHintTooltipView::Plaintext { text } => <Json as JsonApi>::str(text.clone()),
            InlayHintTooltipView::Markdown { markup } => markup.to_json::<R>(),
            InlayHintTooltipView::_Phantom(n, _) => match n {},
        }
    }
}
/// `instance : FromJson InlayHintTooltip`: a string is plain text, an object markup.
impl FromJson for InlayHintTooltip {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => Ok(<Self as InlayHintTooltipApi>::plaintext(s.clone())),
            JsonView::Obj { .. } => Ok(<Self as InlayHintTooltipApi>::markdown(
                FromJson::from_json::<R>(j)?,
            )),
            _ => Err(LString::new(&format!(
                "invalid inlay hint tooltip {}",
                R::to_string(j)
            ))),
        }
    }
}
/// `instance : ToJson InlayHintLabel`: the name, or the parts' array.
impl ToJson for InlayHintLabel {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.view() {
            InlayHintLabelView::Name { n } => <Json as JsonApi>::str(n.clone()),
            InlayHintLabelView::Parts { p } => p.to_json::<R>(),
            InlayHintLabelView::_Phantom(n, _) => match n {},
        }
    }
}
/// `instance : FromJson InlayHintLabel`: a string is a name, an array the parts.
impl FromJson for InlayHintLabel {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => Ok(<Self as InlayHintLabelApi>::name(s.clone())),
            JsonView::Arr { .. } => Ok(<Self as InlayHintLabelApi>::parts(
                FromJson::from_json::<R>(j)?,
            )),
            _ => Err(LString::new(&format!(
                "invalid inlay hint label {}",
                R::to_string(j)
            ))),
        }
    }
}
use crate::lean::data::lsp::language_features::InlayHintKind;
// Lean/Data/Lsp/LanguageFeatures.lean: `| 1 => .ok .type` `| 2 => .ok .parameter` `| j => .error
// s!"unknown inlay hint kind {j}"`.
lsp_enum_json!(InlayHintKind, 2, 1, |j| format!(
    "unknown inlay hint kind {}",
    R::to_string(j)
));

use crate::lean_std::data::d_tree_map::raw::basic::RawApi as _;
use crate::lean_std::data::tree_map::raw::basic::RawApi as _;
/// A `Json` object's pairs (`Std.TreeMap.Raw String Json compare`): its tree.
fn json_obj_tree(
    o: &crate::lean_std::data::tree_map::raw::basic::Raw<LString, Json>,
) -> &Impl<LString, lean_obj::Obj> {
    o.inner().inner()
}
/// `kvPairs.foldl`: the pairs in key order.
fn tree_each<'a>(t: &'a Impl<LString, lean_obj::Obj>, f: &mut dyn FnMut(&'a LString, &'a Json)) {
    if let ImplView::Inner { k, v, l, r, .. } = t.view() {
        tree_each(l, f);
        f(k, <Json as lean_obj::Value>::cast_ref(v));
        tree_each(r, f);
    }
}
/// `b.get? field` (`compare` on strings: their UTF-8 bytes in order).
fn tree_get<'a>(t: &'a Impl<LString, lean_obj::Obj>, key: &str) -> Option<&'a Json> {
    match t.view() {
        ImplView::Inner { k, v, l, r, .. } => match key.cmp(k.as_str()) {
            std::cmp::Ordering::Less => tree_get(l, key),
            std::cmp::Ordering::Greater => tree_get(r, key),
            std::cmp::Ordering::Equal => Some(<Json as lean_obj::Value>::cast_ref(v)),
        },
        _ => None,
    }
}
/// `instance : BEq JsonNumber` (`instBEqOfDecidableEq` over the derived `DecidableEq`).
impl BEq for JsonNumber {
    fn beq(&self, other: &Self) -> bool {
        crate::derive::DecEq::dec_eq(self, other)
    }
}
/// `instance : BEq Json where beq := beq'` (Lean/Data/Json/Basic.lean): structural, objects by
/// their sizes and each field's value whatever the order.
impl BEq for Json {
    fn beq(&self, other: &Self) -> bool {
        match (self.view(), other.view()) {
            (JsonView::Null, JsonView::Null) => true,
            (JsonView::Bool { b: x }, JsonView::Bool { b: y }) => x == y,
            (JsonView::Num { n: x }, JsonView::Num { n: y }) => BEq::beq(x, y),
            (JsonView::Str { s: x }, JsonView::Str { s: y }) => x.as_str() == y.as_str(),
            (JsonView::Arr { elems: x }, JsonView::Arr { elems: y }) => {
                x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| BEq::beq(p, q))
            }
            (JsonView::Obj { kv_pairs: x }, JsonView::Obj { kv_pairs: y }) => {
                let (tx, ty) = (json_obj_tree(x), json_obj_tree(y));
                let (mut sx, mut sy) = (0usize, 0usize);
                tree_each(tx, &mut |_, _| sx += 1);
                tree_each(ty, &mut |_, _| sy += 1);
                let mut all = true;
                tree_each(tx, &mut |k, fa| {
                    all = all && tree_get(ty, k.as_str()).is_some_and(|fb| BEq::beq(fa, fb));
                });
                sx == sy && all
            }
            _ => false,
        }
    }
}
/// `instance : Hashable Json where hash := hash'` (Lean/Data/Json/Basic.lean).
impl Hashable for Json {
    fn hash(&self) -> u64 {
        use crate::derive::mix_hash;
        match self.view() {
            JsonView::Null => 11,
            JsonView::Bool { b } => mix_hash(13, Hashable::hash(&b)),
            JsonView::Num { n } => mix_hash(17, Hashable::hash(n)),
            JsonView::Str { s } => mix_hash(19, Hashable::hash(s)),
            JsonView::Arr { elems } => mix_hash(
                23,
                elems.iter().fold(7, |r, a| mix_hash(r, Hashable::hash(a))),
            ),
            JsonView::Obj { kv_pairs } => {
                let mut r = 7u64;
                tree_each(json_obj_tree(kv_pairs), &mut |k, v| {
                    r = mix_hash(r, mix_hash(Hashable::hash(k), Hashable::hash(v)));
                });
                mix_hash(29, r)
            }
            JsonView::_Phantom(n, _) => match n {},
        }
    }
}

/// `instance {cmp} [FromJson α] : FromJson (Std.TreeMap String α cmp)` (Lean/Data/Json/FromToJson/
/// Extra.lean, `TreeMap.fromJson?`): `j.getObj?` (else "object expected"), then each value
/// converted in key order and inserted into `∅`; the first failure is the result.
impl<T: FromJson + lean_obj::Value> FromJson for TreeMap<LString, T> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        let JsonView::Obj { kv_pairs } = j.view() else {
            return Err(LString::new("object expected"));
        };
        let mut pairs = Vec::new();
        let mut err = None;
        tree_each(json_obj_tree(kv_pairs), &mut |k, v| {
            if err.is_none() {
                match T::from_json::<R>(v) {
                    Ok(x) => pairs.push((k.clone(), lean_obj::Value::into_obj(x))),
                    Err(e) => err = Some(e),
                }
            }
        });
        match err {
            Some(e) => Err(e),
            None => Ok(lean_obj::Value::from_obj(R::str_map_of_pairs(pairs))),
        }
    }
}

use crate::lean::data::lsp::basic::{DocumentChange, DocumentChangeApi, DocumentChangeView};
/// `instance : ToJson DocumentChange` (Lean/Data/Lsp/Basic.lean): a file operation's own JSON
/// with its `kind` set (`Json.setObjVal!`), an edit's own JSON.
impl ToJson for DocumentChange {
    fn to_json<R: JsonRt>(&self) -> Json {
        let kind =
            |j: Json, k: &str| R::set_obj_val(j, "kind", <Json as JsonApi>::str(LString::new(k)));
        match self.view() {
            DocumentChangeView::Create { a0 } => kind(a0.to_json::<R>(), "create"),
            DocumentChangeView::Rename { a0 } => kind(a0.to_json::<R>(), "rename"),
            DocumentChangeView::Delete { a0 } => kind(a0.to_json::<R>(), "delete"),
            DocumentChangeView::Edit { a0 } => a0.to_json::<R>(),
            DocumentChangeView::_Phantom(n, _) => match n {},
        }
    }
}
/// `instance : FromJson DocumentChange`: by its `kind` (`"create"`, `"rename"`, `"delete"`), any
/// failure of that (no `kind`, another one, the operation's own fields) falling back to an edit
/// (`<|> (DocumentChange.edit <$> fromJson? j)`), whose result is the result.
impl FromJson for DocumentChange {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        let op = || -> Result<Self, LString> {
            let JsonView::Obj { kv_pairs } = j.view() else {
                return Err(LString::new("object expected"));
            };
            let kind = tree_get(json_obj_tree(kv_pairs), "kind")
                .ok_or_else(|| LString::new("property not found: kind"))?;
            match kind.view() {
                JsonView::Str { s } if s.as_str() == "create" => Ok(
                    <Self as DocumentChangeApi>::create(FromJson::from_json::<R>(j)?),
                ),
                JsonView::Str { s } if s.as_str() == "rename" => Ok(
                    <Self as DocumentChangeApi>::rename(FromJson::from_json::<R>(j)?),
                ),
                JsonView::Str { s } if s.as_str() == "delete" => Ok(
                    <Self as DocumentChangeApi>::delete(FromJson::from_json::<R>(j)?),
                ),
                _ => Err(LString::new("Unrecognized kind")),
            }
        };
        op().or_else(|_| FromJson::from_json::<R>(j).map(<Self as DocumentChangeApi>::edit))
    }
}

use crate::init::core::{Sum, SumView};
/// `instance [Repr α] [Repr β] : Repr (Sum α β) where reprPrec := Sum.repr` (Init/Data/Repr.lean):
/// `Sum.inl a`/`Sum.inr b`, the argument at `max_prec`, parenthesized past application.
impl<A: Repr + lean_obj::Value, B: Repr + lean_obj::Value> Repr for Sum<A, B> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        match self.view() {
            SumView::Inl { val } => crate::derive::add_app_paren(
                app(
                    text("Sum.inl "),
                    val.repr_prec::<R>(crate::derive::MAX_PREC),
                ),
                prec,
            ),
            SumView::Inr { val } => crate::derive::add_app_paren(
                app(
                    text("Sum.inr "),
                    val.repr_prec::<R>(crate::derive::MAX_PREC),
                ),
                prec,
            ),
            SumView::_Phantom(n, _) => match n {},
        }
    }
}

use crate::lean::metavar_context::{LocalInstance, LocalInstanceApi as _};
/// `instance : BEq LocalInstance where beq i₁ i₂ := i₁.fvar == i₂.fvar` (Lean/MetavarContext.lean).
impl BEq for LocalInstance {
    fn beq(&self, other: &Self) -> bool {
        BEq::beq(self.fvar(), other.fvar())
    }
}
/// `instance : Hashable LocalInstance where hash i := hash i.fvar` (Lean/MetavarContext.lean).
impl Hashable for LocalInstance {
    fn hash(&self) -> u64 {
        Hashable::hash(self.fvar())
    }
}

use crate::lean_std::data::d_hash_map::basic::DHashMapApi as _;
use crate::lean_std::data::d_hash_map::internal::assoc_list::basic::{AssocList, AssocListView};
use crate::lean_std::data::d_hash_map::raw_def::RawApi as _;
use crate::lean_std::data::hash_map::basic::{HashMap, HashMapApi as _};
use crate::{List, ListApi as _, Prod, ProdApi as _};
/// `instance [BEq α] [Hashable α] [Repr α] [Repr β] : Repr (HashMap α β)` (Std/Data/HashMap/
/// Basic.lean): `Std.HashMap.ofList` of `m.toList`, its argument at `max_prec`. `toList` is
/// `foldRev` consing each mapping: the buckets in order, each bucket's list in order.
impl<K: Repr + lean_obj::Value, V: Repr + lean_obj::Value> Repr for HashMap<K, V> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        let mut pairs: Vec<Prod<K, V>> = Vec::new();
        for bucket in self.inner().inner().buckets().iter() {
            let mut l: &AssocList<K, lean_obj::Obj> = bucket;
            while let AssocListView::Cons { key, value, tail } = l.view() {
                pairs.push(Prod::new(
                    key.clone(),
                    <V as lean_obj::Value>::cast_ref(value).clone(),
                ));
                l = tail;
            }
        }
        crate::derive::add_app_paren(
            app(
                text("Std.HashMap.ofList "),
                List::from_vec(pairs).repr_prec::<R>(crate::derive::MAX_PREC),
            ),
            prec,
        )
    }
}

use crate::lean_std::data::tree_set::basic::{TreeSet, TreeSetApi as _};
/// `instance [Repr α] : Repr (TreeSet α cmp)` (Std/Data/TreeSet/Basic.lean): `Std.TreeSet.ofList`
/// of `repr m.toList` (at precedence 0), the elements in order.
impl<T: Repr + lean_obj::Value> Repr for TreeSet<T> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        fn keys<T: lean_obj::Value>(t: &Impl<T, lean_obj::Obj>, out: &mut Vec<T>) {
            if let ImplView::Inner { k, l, r, .. } = t.view() {
                keys(l, out);
                out.push(k.clone());
                keys(r, out);
            }
        }
        let mut ks = Vec::new();
        keys(self.inner().inner().inner(), &mut ks);
        crate::derive::add_app_paren(
            app(
                text("Std.TreeSet.ofList "),
                List::from_vec(ks).repr_prec::<R>(0),
            ),
            prec,
        )
    }
}

use crate::lean::data::persistent_hash_map::{
    EntryView, Node, NodeView, PersistentHashMap, PersistentHashMapApi as _,
};
use crate::lean::data::s_map::{SMap, SMapApi as _};
/// `instance [Repr α] [Repr β] : Repr (SMap α β)` (Lean/Data/SMap.lean): `reprArg v.toList ++
/// ".toSMap"`, parenthesized past application. `toList` conses each mapping `fold` visits (stage
/// 1's hash map, buckets and lists in order, then stage 2's persistent map, entries in order with
/// a node's in place and a collision node's keys in order): the reverse of that order.
impl<K: Repr + lean_obj::Value, V: Repr + lean_obj::Value> Repr for SMap<K, V> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        fn node<K: lean_obj::Value, V: lean_obj::Value>(n: &Node<K, V>, out: &mut Vec<Prod<K, V>>) {
            match n.view() {
                NodeView::Entries { es } => {
                    for e in es.iter() {
                        match e.view() {
                            EntryView::Entry { key, val } => {
                                out.push(Prod::new(key.clone(), val.clone()))
                            }
                            EntryView::Ref { node: n } => node(n, out),
                            _ => {}
                        }
                    }
                }
                NodeView::Collision { ks, vs, .. } => {
                    for (k, v) in ks.iter().zip(vs.iter()) {
                        out.push(Prod::new(k.clone(), v.clone()));
                    }
                }
                NodeView::_Phantom(n, _) => match n {},
            }
        }
        let mut pairs: Vec<Prod<K, V>> = Vec::new();
        for bucket in self.map1().inner().inner().buckets().iter() {
            let mut l: &AssocList<K, lean_obj::Obj> = bucket;
            while let AssocListView::Cons { key, value, tail } = l.view() {
                pairs.push(Prod::new(
                    key.clone(),
                    <V as lean_obj::Value>::cast_ref(value).clone(),
                ));
                l = tail;
            }
        }
        node(
            <PersistentHashMap<K, V> as lean_obj::Value>::cast_ref(self.map2()).root(),
            &mut pairs,
        );
        pairs.reverse();
        crate::derive::add_app_paren(
            app(
                List::from_vec(pairs).repr_prec::<R>(crate::derive::MAX_PREC),
                text(".toSMap"),
            ),
            prec,
        )
    }
}

/// `instance [Repr α] [Repr β] : Repr (TreeMap α β cmp)` (Std/Data/TreeMap/Basic.lean):
/// `Std.TreeMap.ofList` of `repr m.toList` (at precedence 0), the entries in order. `NameMap`'s
/// is this one (`inferInstanceAs`), which derived code reads a `NameMap` field through.
impl<K: Repr + lean_obj::Value, V: Repr + lean_obj::Value> Repr for TreeMap<K, V> {
    fn repr_prec<R: ReprRt>(&self, prec: u64) -> Format {
        fn entries<K: lean_obj::Value, V: lean_obj::Value>(
            t: &Impl<K, lean_obj::Obj>,
            out: &mut Vec<Prod<K, V>>,
        ) {
            if let ImplView::Inner { k, v, l, r, .. } = t.view() {
                entries(l, out);
                out.push(Prod::new(
                    k.clone(),
                    <V as lean_obj::Value>::cast_ref(v).clone(),
                ));
                entries(r, out);
            }
        }
        let mut es: Vec<Prod<K, V>> = Vec::new();
        entries(self.inner().inner(), &mut es);
        crate::derive::add_app_paren(
            app(
                text("Std.TreeMap.ofList "),
                List::from_vec(es).repr_prec::<R>(0),
            ),
            prec,
        )
    }
}

/// `instance : Hashable Literal := ⟨Literal.hash⟩` (Lean/Expr.lean): a number's is `Literal.natHash`
/// (`lean_nat_hash`): a small number's value, else a hash of all its bits (`lean_nat_big_hash`), not
/// `Nat`'s `hash`, which is the value modulo 2^64.
impl Hashable for crate::lean::expr::Literal {
    fn hash(&self) -> u64 {
        use crate::lean::expr::LiteralView;
        match self.view() {
            LiteralView::NatVal { val } => match val.limbs() {
                None => Hashable::hash(val),
                Some(_) => lean_glue::instances::lean_nat_big_hash(lean_obj::Value::as_obj(val)),
            },
            LiteralView::StrVal { val } => Hashable::hash(val),
            LiteralView::ByteArrayVal { val } => Hashable::hash(val),
            LiteralView::_Phantom(n, _) => match n {},
        }
    }
}

/// `instance : Hashable Key := ⟨Key.hash⟩` (Lean/Meta/DiscrTree/Types.lean).
impl Hashable for crate::lean::meta::discr_tree::types::Key {
    fn hash(&self) -> u64 {
        use crate::hash_eq::mix_hash;
        use crate::lean::meta::discr_tree::types::KeyView;
        match self.view() {
            KeyView::Const { a0, a1 } => {
                mix_hash(5237, mix_hash(Hashable::hash(a0), Hashable::hash(a1)))
            }
            KeyView::Fvar { a0, a1 } => {
                mix_hash(3541, mix_hash(Hashable::hash(a0), Hashable::hash(a1)))
            }
            KeyView::Lit { a0 } => mix_hash(1879, Hashable::hash(a0)),
            KeyView::Star => 7883,
            KeyView::Other => 2411,
            KeyView::Arrow => 17,
            KeyView::Proj { a0, a1, a2 } => mix_hash(
                Hashable::hash(a2),
                mix_hash(Hashable::hash(a0), Hashable::hash(a1)),
            ),
            KeyView::_Phantom(n, _) => match n {},
        }
    }
}

/// `instance : BEq Theorem` (Lean/Meta/Sym/Simp/Theorems.lean): the proofs' `Expr`s are equal.
impl BEq for crate::lean::meta::sym::simp::theorems::Theorem {
    fn beq(&self, other: &Self) -> bool {
        use crate::lean::meta::sym::simp::theorems::TheoremApi as _;
        BEq::beq(self.expr(), other.expr())
    }
}

/// Each entry of a tree map's tree, in order.
fn tree_each_k<'a, K: lean_obj::Value>(
    t: &'a Impl<K, lean_obj::Obj>,
    f: &mut dyn FnMut(&'a K, &'a lean_obj::Obj),
) {
    if let ImplView::Inner { k, v, l, r, .. } = t.view() {
        tree_each_k(l, f);
        f(k, v);
        tree_each_k(r, f);
    }
}

/// `NameMap.toJson` (Lean/Data/Json/FromToJson/Basic.lean): an object of each name's `toString`
/// and its value's JSON, inserted in the map's order.
impl<V: ToJson + lean_obj::Value> ToJson for TreeMap<Name, V> {
    fn to_json<R: JsonRt>(&self) -> Json {
        let mut pairs = Vec::new();
        tree_each_k(self.inner().inner(), &mut |k, v| {
            pairs.push((
                R::name_to_string(k),
                <V as lean_obj::Value>::cast_ref(v).to_json::<R>(),
            ));
        });
        R::mk_obj(pairs)
    }
}

/// `NameMap.fromJson?` (Lean/Data/Json/FromToJson/Basic.lean): an object's properties in order,
/// `"[anonymous]"` the anonymous name and any other key its `String.toName`.
impl<V: FromJson + lean_obj::Value> FromJson for TreeMap<Name, V> {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        let JsonView::Obj { kv_pairs } = j.view() else {
            return Err(LString::new(&format!(
                "expected a `NameMap`, got '{}'",
                R::to_string(j)
            )));
        };
        let mut pairs = Vec::new();
        let mut err = None;
        tree_each(json_obj_tree(kv_pairs), &mut |k, v| {
            if err.is_some() {
                return;
            }
            let n = if k.as_str() == "[anonymous]" {
                <Name as crate::init::prelude::NameApi>::anonymous()
            } else {
                let n = R::string_to_name(k);
                if matches!(n.view(), crate::init::prelude::NameView::Anonymous) {
                    err = Some(LString::new(&format!(
                        "expected a `Name`, got '{}'",
                        k.as_str()
                    )));
                    return;
                }
                n
            };
            match V::from_json::<R>(v) {
                Ok(x) => pairs.push((n, lean_obj::Value::into_obj(x))),
                Err(e) => err = Some(e),
            }
        });
        match err {
            Some(e) => Err(e),
            None => Ok(lean_obj::Value::from_obj(R::name_map_of_pairs(pairs))),
        }
    }
}

use crate::lean::util::lean_options::{
    LeanOptionValue, LeanOptionValueApi, LeanOptionValueView, LeanOptions, LeanOptionsApi,
};
/// `instance : ToJson LeanOptionValue` (Lean/Util/LeanOptions.lean): the string, Boolean or
/// number itself.
impl ToJson for LeanOptionValue {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.view() {
            LeanOptionValueView::OfString { s } => <Json as JsonApi>::str(s.clone()),
            LeanOptionValueView::OfBool { b } => <Json as JsonApi>::bool(b),
            LeanOptionValueView::OfNat { n } => n.to_json::<R>(),
            LeanOptionValueView::_Phantom(n, _) => match n {},
        }
    }
}
/// `instance : FromJson LeanOptionValue` (Lean/Util/LeanOptions.lean): a string, a Boolean, or
/// a natural number (`Json.num ⟨Int.ofNat n, 0⟩`).
impl FromJson for LeanOptionValue {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => Ok(LeanOptionValue::of_string(s.clone())),
            JsonView::Bool { b } => Ok(LeanOptionValue::of_bool(b)),
            JsonView::Num { n }
                if n.exponent().to_u64() == Some(0) && !int_is_neg(n.mantissa()) =>
            {
                Ok(LeanOptionValue::of_nat(n.mantissa().nat_abs()))
            }
            _ => Err(LString::new("invalid LeanOptionValue type")),
        }
    }
}
/// `instance : ToJson LeanOptions := ⟨fun options => toJson options.values⟩`.
impl ToJson for LeanOptions {
    fn to_json<R: JsonRt>(&self) -> Json {
        <TreeMap<Name, LeanOptionValue> as lean_obj::Value>::cast_ref(self.values()).to_json::<R>()
    }
}
/// `instance : FromJson LeanOptions := ⟨fun j => LeanOptions.mk <$> fromJson? j⟩`.
impl FromJson for LeanOptions {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        TreeMap::<Name, LeanOptionValue>::from_json::<R>(j)
            .map(|m| LeanOptions::mk(lean_obj::Value::into_obj(m)))
    }
}

use crate::lean::setup::{ImportArtifacts, ImportArtifactsApi, Plugin, PluginApi};
/// `instance : ToJson ImportArtifacts := ⟨(toJson ·.toArrays)⟩` (Lean/Setup.lean).
impl ToJson for ImportArtifacts {
    fn to_json<R: JsonRt>(&self) -> Json {
        self.to_arrays().to_json::<R>()
    }
}
/// `instance : FromJson ImportArtifacts := ⟨(.ofArrays <$> fromJson? ·)⟩` (Lean/Setup.lean).
impl FromJson for ImportArtifacts {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        lean_obj::LArray::<lean_obj::LArray<FilePath>>::from_json::<R>(j).map(ImportArtifacts::mk)
    }
}
/// `Plugin.fromJson?` (Lean/Setup.lean): a path alone, or an object's `path` and `initFn`.
impl FromJson for Plugin {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => Ok(Plugin::mk(
                FilePath::mk(s.clone()),
                <crate::Option<LString> as crate::OptionApi<LString>>::none(),
            )),
            JsonView::Obj { .. } => {
                let path = crate::derive::get_obj_val_as::<R, FilePath>(j, "path")?;
                let init = crate::derive::get_obj_val_as::<R, crate::Option<LString>>(j, "initFn")?;
                Ok(Plugin::mk(path, init))
            }
            _ => Err(LString::new("expected string or object")),
        }
    }
}

/// Whether an integer is negative (`Int.negSucc`).
fn int_is_neg(i: &lean_obj::Int) -> bool {
    match i.to_small() {
        Some(v) => v < 0,
        None => i.parts().is_some_and(|(neg, _)| neg),
    }
}

use crate::lean_std::time::date_time::DateTime;
/// `local instance : ToJson Std.Time.DateTime := ⟨(·.toISO8601String)⟩` (Lean/Server/Logging.lean).
impl ToJson for DateTime {
    fn to_json<R: JsonRt>(&self) -> Json {
        <Json as JsonApi>::str(R::date_time_to_iso8601(lean_obj::Value::into_obj(
            self.clone(),
        )))
    }
}
/// `local instance : FromJson Std.Time.DateTime` (Lean/Server/Logging.lean): a string through
/// `DateTime.fromISO8601String`.
impl FromJson for DateTime {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        match j.view() {
            JsonView::Str { s } => {
                R::date_time_of_iso8601(s.clone()).map(lean_obj::Value::from_obj)
            }
            _ => Err(LString::new(
                "Expected string when converting JSON to Std.Time.DateTime",
            )),
        }
    }
}

/// `instance : ToJson JsonRpc.Message` (Lean/Data/JsonRpc.lean): the request, notification,
/// response or error object with its `jsonrpc` field.
impl ToJson for crate::lean::data::json_rpc::Message {
    fn to_json<R: JsonRt>(&self) -> Json {
        R::json_rpc_message_to_json(lean_obj::Value::into_obj(self.clone()))
    }
}
/// `instance : FromJson JsonRpc.Message` (Lean/Data/JsonRpc.lean).
impl FromJson for crate::lean::data::json_rpc::Message {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        R::json_rpc_message_from_json(j).map(lean_obj::Value::from_obj)
    }
}

/// `instance : BEq ExprConfigCacheKey` (Lean/Meta/Basic.lean): `Expr.equal a.expr b.expr &&
/// a.configKey == b.configKey` (`Expr.equal` compares binder names and annotations too; the same
/// object is equal to itself).
impl BEq for crate::lean::meta::basic::ExprConfigCacheKey {
    fn beq(&self, other: &Self) -> bool {
        use crate::lean::meta::basic::ExprConfigCacheKeyApi as _;
        self.config_key() == other.config_key()
            && (self.expr().obj().ptr_eq(other.expr().obj())
                || lean_glue::instances::lean_expr_equal(self.expr().obj(), other.expr().obj()))
    }
}
/// `instance : Hashable ExprConfigCacheKey` (Lean/Meta/Basic.lean):
/// `mixHash (hash expr) (hash configKey)`.
impl Hashable for crate::lean::meta::basic::ExprConfigCacheKey {
    fn hash(&self) -> u64 {
        use crate::lean::meta::basic::ExprConfigCacheKeyApi as _;
        crate::derive::mix_hash(Hashable::hash(self.expr()), self.config_key())
    }
}
/// `instance : Hashable InfoCacheKey` (Lean/Meta/Basic.lean):
/// `mixHash (hash configKey) <| mixHash (hash expr) (hash nargs?)`.
impl Hashable for crate::lean::meta::basic::InfoCacheKey {
    fn hash(&self) -> u64 {
        use crate::derive::mix_hash;
        use crate::lean::meta::basic::InfoCacheKeyApi as _;
        mix_hash(
            self.config_key(),
            mix_hash(Hashable::hash(self.expr()), Hashable::hash(self.nargs_q())),
        )
    }
}
/// `instance : Hashable DefEqCacheKey` (Lean/Meta/Basic.lean):
/// `mixHash (hash lhs) <| mixHash (hash rhs) (hash configKey)`.
impl Hashable for crate::lean::meta::basic::DefEqCacheKey {
    fn hash(&self) -> u64 {
        use crate::derive::mix_hash;
        use crate::lean::meta::basic::DefEqCacheKeyApi as _;
        mix_hash(
            Hashable::hash(self.lhs()),
            mix_hash(Hashable::hash(self.rhs()), self.config_key()),
        )
    }
}
/// `Origin.key` (Lean/Meta/Tactic/Simp/SimpTheorems.lean).
fn origin_key(o: &crate::lean::meta::tactic::simp::simp_theorems::Origin) -> &Name {
    use crate::lean::expr::FVarIdApi as _;
    use crate::lean::meta::tactic::simp::simp_theorems::OriginView;
    match o.view() {
        OriginView::Decl { decl_name, .. } => decl_name,
        OriginView::Fvar { fvar_id } => fvar_id.name(),
        OriginView::Stx { id, .. } => id,
        OriginView::Other { name } => name,
        OriginView::_Phantom(n, _) => match n {},
    }
}
/// `instance : BEq Origin` (Lean/Meta/Tactic/Simp/SimpTheorems.lean): declarations by name and
/// direction (`thm` is not `← thm`), never equal to another kind; the others by `key`.
impl BEq for crate::lean::meta::tactic::simp::simp_theorems::Origin {
    fn beq(&self, other: &Self) -> bool {
        use crate::lean::meta::tactic::simp::simp_theorems::OriginView;
        match (self.view(), other.view()) {
            (
                OriginView::Decl {
                    decl_name: n1,
                    inv: i1,
                    ..
                },
                OriginView::Decl {
                    decl_name: n2,
                    inv: i2,
                    ..
                },
            ) => BEq::beq(n1, n2) && i1 == i2,
            (OriginView::Decl { .. }, _) | (_, OriginView::Decl { .. }) => false,
            _ => BEq::beq(origin_key(self), origin_key(other)),
        }
    }
}
/// `instance : Hashable Origin` (Lean/Meta/Tactic/Simp/SimpTheorems.lean).
impl Hashable for crate::lean::meta::tactic::simp::simp_theorems::Origin {
    fn hash(&self) -> u64 {
        use crate::derive::mix_hash;
        use crate::lean::meta::tactic::simp::simp_theorems::OriginView;
        match self.view() {
            OriginView::Decl {
                decl_name,
                inv: true,
                ..
            } => mix_hash(Hashable::hash(decl_name), 11),
            OriginView::Decl { decl_name, .. } => mix_hash(Hashable::hash(decl_name), 13),
            _ => Hashable::hash(origin_key(self)),
        }
    }
}

/// spec 002 FR17: Lean's derived `BEq` of `Option α` (Init/Core.lean's `deriving instance BEq for
/// Option`; Lean/Elab/Deriving/BEq.lean: the same constructor and equal fields), its `some` values
/// compared through `inst`, the `BEq α` instance its compiled method takes (a one-field class: its
/// `beq` closure). lean-derive's `BEq` of `Option<T>` needs `T: BEq`; this one takes the instance
/// object, as `instBEqOption.beq` does.
pub fn option_beq_by_inst(
    inst: &crate::init::prelude::BEq<lean_obj::Obj>,
    a: &crate::Option<lean_obj::Obj>,
    b: &crate::Option<lean_obj::Obj>,
) -> bool {
    use crate::OptionApi as _;
    use crate::init::prelude::BEqApi as _;
    use lean_obj::Value as _;
    match (a.get(), b.get()) {
        (None, None) => true,
        (Some(x), Some(y)) => {
            lean_obj::closure::Closure::cast_ref(inst.beq())
                .apply2(x.clone(), y.clone())
                .unbox()
                == Some(1)
        }
        _ => false,
    }
}

/// spec 002 FR17: Lean's derived `Hashable` of `Std.Sat.AIG.Decl α` (Std/Sat/AIG/Basic.lean's
/// `deriving Hashable`; Lean/Elab/Deriving/Hashable.lean: the constructor's index, each field's
/// hash mixed in, in order), an atom's index hashed through `inst`, the `Hashable α` instance its
/// compiled method takes (a one-field class: its `hash` closure), a gate's inputs by `Fanin`'s
/// derived hash (`mixHash 0 (hash val)`). lean-derive's `Hashable` of `Decl<T>` needs
/// `T: Hashable`; this one takes the instance object, as `instHashableDecl.hash` does.
pub fn aig_decl_hash_by_inst(
    inst: &crate::init::prelude::Hashable<lean_obj::Obj>,
    d: &crate::lean_std::internal::sat::aig::basic::Decl<lean_obj::Obj>,
) -> u64 {
    use crate::hash_eq::mix_hash;
    use crate::init::prelude::HashableApi as _;
    use crate::lean_std::internal::sat::aig::basic::{DeclView, Fanin};
    use lean_obj::Value as _;
    use lean_obj::ffi::FromBoxed as _;
    let fanin = |f: &Fanin| mix_hash(0, <Nat as Hashable>::hash(f.view()));
    match d.view() {
        DeclView::False => 0,
        DeclView::Atom { idx } => mix_hash(
            1,
            u64::from_boxed(lean_obj::closure::Closure::cast_ref(inst.hash()).apply1(idx.clone())),
        ),
        DeclView::Gate { l, r } => mix_hash(mix_hash(2, fanin(l)), fanin(r)),
        DeclView::_Phantom(never, _) => match never {},
    }
}

/// spec 002 FR17: Lean's derived `DecidableEq` of `Std.Sat.AIG.Decl α` (Std/Sat/AIG/Basic.lean's
/// `deriving DecidableEq`; Lean/Elab/Deriving/DecEq.lean: the same constructor and equal fields),
/// two atoms' indices decided through `inst`, the `DecidableEq α` instance its compiled method
/// takes (a closure of two arguments), two gates' inputs equal as numbers (`Fanin`'s derived
/// equality of `val`).
pub fn aig_decl_dec_eq_by_inst(
    inst: &lean_obj::Obj,
    a: &crate::lean_std::internal::sat::aig::basic::Decl<lean_obj::Obj>,
    b: &crate::lean_std::internal::sat::aig::basic::Decl<lean_obj::Obj>,
) -> bool {
    use crate::lean_std::internal::sat::aig::basic::DeclView;
    use lean_obj::Value as _;
    let same = |x: &Nat, y: &Nat| x.cmp(y) == std::cmp::Ordering::Equal;
    match (a.view(), b.view()) {
        (DeclView::False, DeclView::False) => true,
        (DeclView::Atom { idx: x }, DeclView::Atom { idx: y }) => {
            lean_obj::closure::Closure::cast_ref(inst)
                .apply2(x.clone(), y.clone())
                .unbox()
                == Some(1)
        }
        (DeclView::Gate { l: l1, r: r1 }, DeclView::Gate { l: l2, r: r2 }) => {
            same(l1.view(), l2.view()) && same(r1.view(), r2.view())
        }
        _ => false,
    }
}

/// `BitVec.hash (bv : BitVec n)` (Init/Data/BitVec/Basic.lean): the value's low 64 bits when
/// `n ≤ 64`, else those mixed with the hash of the value shifted right by 64 at width `n - 64`.
fn bit_vec_hash(n: &Nat, v: &Nat) -> u64 {
    let w64 = Nat::small(64);
    if n.cmp(&w64) != std::cmp::Ordering::Greater {
        return <Nat as Hashable>::hash(v);
    }
    crate::hash_eq::mix_hash(
        <Nat as Hashable>::hash(v),
        bit_vec_hash(&n.sub(&w64), &v.shiftr(&w64)),
    )
}

fn nat_eq(a: &Nat, b: &Nat) -> bool {
    a.cmp(b) == std::cmp::Ordering::Equal
}

/// spec 002 FR17: Lean's derived `Hashable` of `Std.Tactic.BVDecide.BVBit` (Bitblast/BVExpr/
/// Basic.lean's `deriving Hashable`; Lean/Elab/Deriving/Hashable.lean: the constructor's index,
/// each field's hash mixed in, in order): `var`, `w` and `idx` (a `Fin w`: its value). lean-derive
/// does not derive it (`idx`'s type depends on `w`).
pub fn bv_bit_hash(b: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit) -> u64 {
    use crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBitApi as _;
    use lean_obj::Value as _;
    let mix = crate::hash_eq::mix_hash;
    let idx = Nat::cast_ref(b.idx().as_obj());
    mix(
        mix(
            mix(0, <Nat as Hashable>::hash(b.var())),
            <Nat as Hashable>::hash(b.w()),
        ),
        <Nat as Hashable>::hash(idx),
    )
}

/// spec 002 FR17: Lean's derived `DecidableEq` of `Std.Tactic.BVDecide.BVBit` (Lean/Elab/
/// Deriving/DecEq.lean: equal fields): `var`, `w` and `idx`.
pub fn bv_bit_dec_eq(
    a: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    b: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
) -> bool {
    use crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBitApi as _;
    use lean_obj::Value as _;
    nat_eq(a.var(), b.var())
        && nat_eq(a.w(), b.w())
        && nat_eq(
            Nat::cast_ref(a.idx().as_obj()),
            Nat::cast_ref(b.idx().as_obj()),
        )
}

/// spec 002 FR17: Lean's derived `Hashable` of `Std.Tactic.BVDecide.BVExpr.PackedBitVec`
/// (Basic.lean's `deriving Hashable`): the constructor's index, then `w` and `bv` (`BitVec.hash`
/// at width `w`) mixed in. lean-derive does not derive it (`bv`'s type depends on `w`).
pub fn packed_bit_vec_hash(
    p: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
) -> u64 {
    use crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVecApi as _;
    use lean_obj::Value as _;
    let mix = crate::hash_eq::mix_hash;
    let bv = Nat::cast_ref(p.bv().as_obj());
    mix(
        mix(0, <Nat as Hashable>::hash(p.w())),
        bit_vec_hash(p.w(), bv),
    )
}

/// spec 002 FR17: Lean's derived `DecidableEq` of `Std.Tactic.BVDecide.BVExpr.PackedBitVec`:
/// equal widths, then equal values.
pub fn packed_bit_vec_dec_eq(
    a: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
    b: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVec,
) -> bool {
    use crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::PackedBitVecApi as _;
    use lean_obj::Value as _;
    nat_eq(a.w(), b.w())
        && nat_eq(
            Nat::cast_ref(a.bv().as_obj()),
            Nat::cast_ref(b.bv().as_obj()),
        )
}

/// spec 002 FR17: Lean's derived `Hashable` of `Std.Tactic.BVDecide.BVPred` (Lean/Elab/Deriving/
/// Hashable.lean; Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean): the constructor's index, then
/// each field mixed in, in order: the width `w`, an operand's computed `hashCode` (`instance :
/// Hashable (BVExpr w)`), `BVBinPred`'s derived hash (its index), the other operand, or
/// `getLsbD`'s `idx`.
pub fn bv_pred_hash(
    p: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVPred,
) -> u64 {
    use lean_obj::Value as _;
    let mix = crate::hash_eq::mix_hash;
    let c = p.as_obj().ctor().expect("a BVPred constructor");
    // A `BVExpr`'s computed `hashCode`: the word at scalar offset 0 of its constructor object.
    let hash_code = |e: &lean_obj::Obj| e.ctor().expect("a BVExpr constructor").u64(0);
    let w = <Nat as Hashable>::hash(Nat::cast_ref(c.field(0)));
    if c.tag() == 0 {
        // `bin {w} lhs op rhs`: `op`, an enumeration, is the constructor's one scalar.
        mix(
            mix(mix(mix(0, w), hash_code(c.field(1))), u64::from(c.u8(0))),
            hash_code(c.field(2)),
        )
    } else {
        // `getLsbD {w} expr idx`.
        mix(
            mix(mix(1, w), hash_code(c.field(1))),
            <Nat as Hashable>::hash(Nat::cast_ref(c.field(2))),
        )
    }
}

/// spec 002 FR17: Lean's derived `Repr` of `Std.Tactic.BVDecide.BVBit` (Lean/Elab/Deriving/Repr.lean,
/// `mkBodyForStruct`): `{ var := …, w := …, idx := … }`, each field `name := ` then its value's
/// `repr` nested by the length of both, the fields separated by `,` and a line break, in
/// `Format.bracket "{ " … " }"`; a `Nat`'s and a `Fin`'s `repr` is its decimal text, whatever
/// the precedence.
pub fn bv_bit_repr(
    x: &crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBit,
    _prec: &Nat,
) -> Format {
    use crate::init::data::format::basic::FormatApi;
    use crate::lean_std::tactic::bv_decide::bitblast::bv_expr::basic::BVBitApi as _;
    use lean_obj::Value as _;
    let field = |f: Format, name: &str, value: &Nat| {
        app(
            app(app(f, text(name)), text(" := ")),
            crate::derive::group(crate::derive::nest(
                (name.chars().count() + " := ".len()) as i64,
                text(&value.to_string()),
            )),
        )
    };
    let comma = |f: Format| app(app(f, text(",")), <Format as FormatApi>::line());
    let f = field(<Format as FormatApi>::nil(), "var", x.var());
    let f = field(comma(f), "w", x.w());
    let f = field(comma(f), "idx", Nat::cast_ref(x.idx().as_obj()));
    crate::derive::bracket("{ ", f, " }")
}

/// spec 002 FR17: `deriving instance BEq for FloatArray` (Init/Data/FloatArray/Basic.lean):
/// `a.data == b.data`, `Array Float`'s `==` (`Array.isEqv`: the same size, and `Float.beq`, IEEE
/// `==`, at each index), over the arrays' floats.
pub fn float_array_beq(a: &crate::FloatArray, b: &crate::FloatArray) -> bool {
    use lean_obj::Value as _;
    let a = lean_obj::LFloatArray::cast_ref(a.as_obj()).as_slice();
    let b = lean_obj::LFloatArray::cast_ref(b.as_obj()).as_slice();
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x == y)
}

/// `Origin.key` (Lean/Meta/Tactic/Grind/Theorems.lean): the name that identifies a grind
/// origin.
fn grind_origin_key(o: &crate::lean::meta::tactic::grind::theorems::Origin) -> Name {
    use crate::lean::meta::tactic::grind::theorems::OriginView;
    match o.view() {
        OriginView::Decl { decl_name } => decl_name.clone(),
        OriginView::Fvar { fvar_id } => fvar_id.name().clone(),
        OriginView::Stx { id, .. } => id.clone(),
        OriginView::Local { id } => id.clone(),
    }
}
/// `instance : BEq Origin` (Grind's): `a.key == b.key`.
impl BEq for crate::lean::meta::tactic::grind::theorems::Origin {
    fn beq(&self, other: &Self) -> bool {
        grind_origin_key(self).beq(&grind_origin_key(other))
    }
}
/// `instance : Hashable Origin` (Grind's): `hash a.key`.
impl Hashable for crate::lean::meta::tactic::grind::theorems::Origin {
    fn hash(&self) -> u64 {
        grind_origin_key(self).hash()
    }
}

use crate::lean::data::lsp::text_sync::{
    TextDocumentContentChangeEvent, TextDocumentContentChangeEventApi as _,
    TextDocumentContentChangeEventView,
};
/// `TextDocumentContentChangeEvent.hasToJson` (Lean/Data/Lsp/TextSync.lean): `{range, text}` or
/// `{text}`.
impl ToJson for TextDocumentContentChangeEvent {
    fn to_json<R: JsonRt>(&self) -> Json {
        match self.view() {
            TextDocumentContentChangeEventView::RangeChange { range, text } => R::mk_obj(vec![
                (LString::new("range"), range.to_json::<R>()),
                (LString::new("text"), text.to_json::<R>()),
            ]),
            TextDocumentContentChangeEventView::FullChange { text } => {
                R::mk_obj(vec![(LString::new("text"), text.to_json::<R>())])
            }
        }
    }
}
/// `instance : FromJson TextDocumentContentChangeEvent`: a `rangeChange` from `range` and `text`,
/// `<|>` a `fullChange` from `text` (the second's error when both fail).
impl FromJson for TextDocumentContentChangeEvent {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        let range_change = || -> Result<Self, LString> {
            let range = crate::derive::get_obj_val_as::<R, _>(j, "range")?;
            let text = crate::derive::get_obj_val_as::<R, LString>(j, "text")?;
            Ok(Self::range_change(range, text))
        };
        range_change().or_else(|_| {
            crate::derive::get_obj_val_as::<R, LString>(j, "text").map(Self::full_change)
        })
    }
}

#[cfg(test)]
mod float_json_tests {
    use super::float_of_scientific;
    use lean_obj::Nat;

    /// spec 016: `Float.fromJson?`'s numbers are `Float.ofScientific`'s: an exact division in
    /// the fast case, the correctly rounded value otherwise (subnormals and underflow included).
    #[test]
    fn a_float_from_json_is_lean_s_of_scientific() {
        let f = |m: u64, e: u64| float_of_scientific(&Nat::from_u64(m), &Nat::from_u64(e));
        assert_eq!(f(15, 1), 1.5);
        assert_eq!(f(1, 22), 1e-22);
        assert_eq!(f(1, 23), 1e-23);
        assert_eq!(f(1 << 60, 0), (1u64 << 60) as f64);
        assert_eq!(f(123_456_789_012_345_678, 5), 1_234_567_890_123.456_78);
        assert_eq!(f(4_940_656_458_412_465, 339), 5e-324);
        assert_eq!(f(4_940_656_458_412_465, 340), 0.0);
        assert_eq!(f(1, 400), 0.0);
        assert_eq!(f(0, 0), 0.0);
    }
}

#[cfg(feature = "lake")]
impl ToJson for crate::lake::cli::check::ExternalKernel {
    fn to_json<R: JsonRt>(&self) -> Json {
        use crate::lake::cli::check::ExternalKernelApi as _;
        if self.comparer() {
            R::mk_obj(vec![
                (LString::new("command"), self.command().to_json::<R>()),
                (LString::new("comparer"), true.to_json::<R>()),
            ])
        } else {
            self.command().to_json::<R>()
        }
    }
}

#[cfg(feature = "lake")]
impl FromJson for crate::lake::cli::check::ExternalKernel {
    fn from_json<R: JsonRt>(j: &Json) -> Result<Self, LString> {
        use crate::lake::cli::check::{ExternalKernel, ExternalKernelApi as _};
        use crate::{BoxedApi as _, OptionApi as _};
        if matches!(j.view(), JsonView::Arr { .. }) {
            let cmd = lean_obj::LArray::<LString>::from_json::<R>(j)?;
            return Ok(ExternalKernel::mk(cmd, false));
        }
        let cmd: lean_obj::LArray<LString> = crate::derive::get_obj_val_as::<R, _>(j, "command")?;
        let comparer = match crate::derive::get_obj_val_as::<R, crate::Option<crate::Boxed<bool>>>(
            j, "comparer",
        ) {
            Ok(opt) => opt.get().is_some_and(|b| b.get()),
            Err(_) => false,
        };
        Ok(ExternalKernel::mk(cmd, comparer))
    }
}

#[cfg(test)]
mod literal_hash_tests {
    use crate::derive::Hashable;
    use crate::hash_eq::mix_hash;
    use crate::lean::expr::{Literal, LiteralApi};
    use lean_obj::Nat;

    /// spec 036 FR3: a number literal hashes as v4.37's `Literal.natHash` (`lean_nat_hash`): a
    /// small number's value; a big one, all of its bits (`lean_nat_big_hash`: its lowest word, each
    /// higher word mixed in). `Nat`'s own `hash` (the value modulo 2^64) is the wrong one there.
    #[test]
    fn a_number_literal_hashes_all_its_bits() {
        let lit = |n: Nat| Hashable::hash(&<Literal as LiteralApi>::nat_val(n));
        assert_eq!(lit(Nat::from_u64(42)), 42);
        assert_eq!(lit(Nat::from_u64(u64::MAX)), u64::MAX);
        let big = Nat::from_limbs(&[1, 1]);
        assert_eq!(lit(big.clone()), mix_hash(1, 1));
        assert_ne!(lit(big.clone()), Hashable::hash(&big));
    }
}
