//! Port of Lake's `Lake.Config.OutFormat` (`src/lake/Lake/Config/OutFormat.lean`): output
//! formatting helpers. The query classes' instances and `formatQuery` are the original's. Lake
//! code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::List;
use lean_types::containers::ListApi;
use lean_types::lean::setup::{Import, ImportApi, ModuleHeader, ModuleHeaderApi};

/// `Lake.nullFormat fmt _`: nothing for text, `null` for JSON (`OutFormat`: 0 `text`, 1 `json`).
#[lean_obj::lean_export("Lake.nullFormat", erased = [0], boxed, red_arg(x1), red_arg_boxed)]
pub fn null_format(fmt: u8, _a: &Obj) -> LString {
    LString::new(if fmt == 0 { "" } else { "null" })
}

/// `listToLines`/`arrayToLines`: each item's `f` and a newline, without the last newline.
fn to_lines<'a>(items: impl Iterator<Item = &'a Obj>, f: Obj) -> LString {
    let f = Closure::from_obj(f);
    let mut s = String::new();
    for a in items {
        let line = LString::from_obj(f.clone().into_apply1(a.clone()));
        s.push_str(line.as_str());
        s.push('\n');
    }
    s.pop();
    LString::new(&s)
}

/// `Lake.arrayToLines as f`.
#[lean_obj::lean_export("Lake.arrayToLines", erased = [0])]
pub fn array_to_lines(items: LArray<Obj>, f: Obj) -> LString {
    to_lines(items.iter(), f)
}

/// `Lake.listToLines as f`.
#[lean_obj::lean_export("Lake.listToLines", erased = [0])]
pub fn list_to_lines(items: List<Obj>, f: Obj) -> LString {
    to_lines(items.iter(), f)
}

fn import_string(imp: &Import, is_module: bool, init: &str) -> String {
    let mut s = init.to_string();
    if is_module && imp.is_exported() {
        s.push_str("public ");
    }
    if imp.is_meta() {
        s.push_str("meta ");
    }
    s.push_str("import ");
    if imp.import_all() {
        s.push_str("all ");
    }
    let name = slean_init::core_data::init::data::to_string::name::name_to_string(
        imp.module().clone(),
        true,
    );
    s.push_str(name.as_str());
    s
}

/// `Lake.ppImport imp isModule init`: `init`, then `public `, `meta `, `import `, `all ` as they
/// apply, then the module's name.
#[lean_obj::lean_export("Lake.ppImport", boxed)]
pub fn pp_import(imp: Import, is_module: bool, init: LString) -> LString {
    LString::new(&import_string(&imp, is_module, init.as_str()))
}

/// `Lake.ppModuleHeader header`: `module prelude` or `prelude`, then each import on its own line.
#[lean_obj::lean_export("Lake.ppModuleHeader", boxed)]
pub fn pp_module_header(header: &ModuleHeader) -> LString {
    let is_module = header.is_module();
    let mut s = String::from(if is_module {
        "module prelude"
    } else {
        "prelude"
    });
    for imp in header.imports().iter() {
        s.push('\n');
        s = import_string(imp, is_module, &s);
    }
    LString::new(&s)
}

/// `Lake.arrayToLines._redArg`: [`array_to_lines`] on untyped objects.
#[lean_obj::lean_export("Lake.arrayToLines._redArg")]
pub fn array_to_lines_red_arg(items: Obj, f: Obj) -> Obj {
    array_to_lines(LArray::from_obj(items), f).into_obj()
}

/// `Lake.listToLines._redArg`: [`list_to_lines`] on untyped objects.
#[lean_obj::lean_export("Lake.listToLines._redArg")]
pub fn list_to_lines_red_arg(items: Obj, f: Obj) -> Obj {
    list_to_lines(List::from_obj(items), f).into_obj()
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn query_json_unit_pap() -> lean_obj::closure::Closure = "l_Lake_instQueryJsonUnit___lam__0" / 1;
    pap fn query_text_unit_pap() -> lean_obj::closure::Closure = "l_Lake_instQueryTextUnit___lam__0" / 1;
    pap fn json_compress_pap() -> lean_obj::closure::Closure = "l_Lean_Json_compress" / 1;
}

/// `Lake.instQueryJsonUnit`: `⟨fun _ => .null⟩`.
#[lean_obj::lean_export("Lake.instQueryJsonUnit", module = "Lake.Config.OutFormat")]
pub fn inst_query_json_unit() -> Obj {
    query_json_unit_pap().into_obj()
}

/// `Lake.instQueryTextUnit`: `⟨fun _ => ""⟩`.
#[lean_obj::lean_export("Lake.instQueryTextUnit", module = "Lake.Config.OutFormat")]
pub fn inst_query_text_unit() -> Obj {
    query_text_unit_pap().into_obj()
}

/// `Lake.instToTextJson`: `⟨Json.compress⟩`.
#[lean_obj::lean_export("Lake.instToTextJson", module = "Lake.Config.OutFormat")]
pub fn inst_to_text_json() -> Obj {
    json_compress_pap().into_obj()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.instQueryJsonUnit._lam_0`: `fun _ => .null`.
#[lean_obj::lean_export("Lake.instQueryJsonUnit._lam_0")]
pub fn inst_query_json_unit_lam_0(_u: Obj) -> Obj {
    Obj::boxed(0)
}

/// `Lake.instQueryTextUnit._lam_0`: `fun _ => ""`.
#[lean_obj::lean_export("Lake.instQueryTextUnit._lam_0")]
pub fn inst_query_text_unit_lam_0(_u: Obj) -> Obj {
    LString::new("").into_obj()
}

// ----- The `ToText`/`QueryText`/`QueryJson`/`FormatQuery` instances and `formatQuery`

lean_obj::import! {
    pap fn line_step_pap(f: Obj) -> Closure = "l_Lake_instToTextList___redArg___lam__0" / 3;
    pap fn text_list_pap(step: Obj) -> Closure = "l_Lake_instToTextList___redArg___lam__1" / 2;
    pap fn text_array_pap(step: Obj) -> Closure = "l_Lake_instToTextArray___redArg___lam__1" / 2;
    pap fn json_apply_pap(f: Obj) -> Closure = "l_Lake_instQueryJsonList___redArg___lam__0" / 2;
    pap fn json_list_pap(f: Obj) -> Closure = "l_Lake_instQueryJsonList___redArg___lam__1" / 2;
    pap fn json_array_pap(f: Obj) -> Closure = "l_Lake_instQueryJsonArray___redArg___lam__1" / 2;
    pap fn query_text_none_pap() -> Closure = "l_Lake_instQueryText___redArg___lam__0___boxed" / 1;
    pap fn query_json_none_pap() -> Closure = "l_Lake_instQueryJson___redArg___lam__0___boxed" / 1;
    pap fn pp_module_header_pap() -> Closure = "l_Lake_ppModuleHeader___boxed" / 1;
}

/// The string without its last character (`dropEnd 1`).
fn drop_last(s: LString) -> LString {
    let mut t = s.as_str().to_string();
    t.pop();
    LString::new(&t)
}

/// `Lake.instToTextList._redArg._lam_0` (also `listToLines`'): `s!"{acc}{f a}\n"`.
#[lean_obj::lean_export("Lake.instToTextList._redArg._lam_0")]
pub fn line_step(f: Obj, acc: Obj, a: Obj) -> Obj {
    let line = Closure::from_obj(f).into_apply1(a);
    let s = format!(
        "{}{}\n",
        LString::cast_ref(&acc).as_str(),
        LString::cast_ref(&line).as_str()
    );
    LString::new(&s).into_obj()
}

/// `Lake.instToTextList._redArg._lam_1`: the list's lines (`step` folded), without the last
/// newline.
#[lean_obj::lean_export("Lake.instToTextList._redArg._lam_1")]
pub fn text_list(step: Obj, items: Obj) -> Obj {
    let step = Closure::from_obj(step);
    let items = List::<Obj>::from_obj(items);
    let acc = items.iter().fold(LString::new("").into_obj(), |acc, a| {
        step.clone().into_apply2(acc, a.clone())
    });
    drop_last(LString::from_obj(acc)).into_obj()
}

/// `Lake.instToTextArray._redArg._lam_1`: the array's lines, without the last newline.
#[lean_obj::lean_export("Lake.instToTextArray._redArg._lam_1")]
pub fn text_array(step: Obj, items: Obj) -> Obj {
    let step = Closure::from_obj(step);
    let items = LArray::<Obj>::from_obj(items);
    let acc = items.iter().fold(LString::new("").into_obj(), |acc, a| {
        step.clone().into_apply2(acc, a.clone())
    });
    drop_last(LString::from_obj(acc)).into_obj()
}

/// `Lake.instQueryJsonList._redArg._lam_0`: `queryJson a`.
#[lean_obj::lean_export("Lake.instQueryJsonList._redArg._lam_0")]
pub fn json_apply(f: Obj, a: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(a)
}

/// `Json.arr` of the mapped items.
fn json_arr(f: &Obj, items: impl Iterator<Item = Obj>) -> Obj {
    let f = Closure::cast_ref(f);
    let arr: Vec<Obj> = items.map(|a| f.apply1(a)).collect();
    Obj::new_ctor(4, [LArray::from_vec(arr).into_obj()], 0).finish()
}

/// `Lake.instQueryJsonList._redArg._lam_1`: `Json.arr (as.toArray.map queryJson)`.
#[lean_obj::lean_export("Lake.instQueryJsonList._redArg._lam_1")]
pub fn json_list(f: Obj, items: Obj) -> Obj {
    let items = List::<Obj>::from_obj(items);
    json_arr(&f, items.iter().cloned())
}

/// `Lake.instQueryJsonArray._redArg._lam_1`: `Json.arr (as.map queryJson)`.
#[lean_obj::lean_export("Lake.instQueryJsonArray._redArg._lam_1")]
pub fn json_array(f: Obj, items: Obj) -> Obj {
    let items = LArray::<Obj>::from_obj(items);
    json_arr(&f, items.iter().cloned())
}

/// `Lake.instQueryText._redArg._lam_0`: `fun _ => ""`.
#[lean_obj::lean_export("Lake.instQueryText._redArg._lam_0", boxed)]
pub fn query_text_none(_a: &Obj) -> Obj {
    LString::new("").into_obj()
}

/// `Lake.instQueryJson._redArg._lam_0`: `fun _ => .null`.
#[lean_obj::lean_export("Lake.instQueryJson._redArg._lam_0", boxed)]
pub fn query_json_none(_a: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `instance [ToText α] : ToText (List α)`.
#[lean_obj::lean_export("Lake.instToTextList", erased = [0], red_arg(x1))]
pub fn inst_to_text_list(to_text: Obj) -> Obj {
    text_list_pap(line_step_pap(to_text).into_obj()).into_obj()
}

/// `instance [ToText α] : ToText (Array α)`.
#[lean_obj::lean_export("Lake.instToTextArray", erased = [0], red_arg(x1))]
pub fn inst_to_text_array(to_text: Obj) -> Obj {
    text_array_pap(line_step_pap(to_text).into_obj()).into_obj()
}

/// `instance [QueryText α] : QueryText (List α)`.
#[lean_obj::lean_export("Lake.instQueryTextList", erased = [0], red_arg(x1))]
pub fn inst_query_text_list(query_text: Obj) -> Obj {
    inst_to_text_list(query_text)
}

/// `instance [QueryText α] : QueryText (Array α)`.
#[lean_obj::lean_export("Lake.instQueryTextArray", erased = [0], red_arg(x1))]
pub fn inst_query_text_array(query_text: Obj) -> Obj {
    inst_to_text_array(query_text)
}

/// `instance [QueryJson α] : QueryJson (List α)`.
#[lean_obj::lean_export("Lake.instQueryJsonList", erased = [0], red_arg(x1))]
pub fn inst_query_json_list(query_json: Obj) -> Obj {
    json_list_pap(json_apply_pap(query_json).into_obj()).into_obj()
}

/// `instance [QueryJson α] : QueryJson (Array α)`.
#[lean_obj::lean_export("Lake.instQueryJsonArray", erased = [0], red_arg(x1))]
pub fn inst_query_json_array(query_json: Obj) -> Obj {
    json_array_pap(json_apply_pap(query_json).into_obj()).into_obj()
}

/// `instance [ToString α] : ToText α := ⟨toString⟩` (the same function).
#[lean_obj::lean_export("Lake.instToTextOfToString", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn inst_to_text_of_to_string(
    inst: &lean_types::init::data::to_string::basic::ToString<Obj>,
) -> Obj {
    inst.as_obj().clone()
}

/// `instance [ToText α] : QueryText α := ⟨toText⟩`.
#[lean_obj::lean_export("Lake.instQueryTextOfToText", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn inst_query_text_of_to_text(inst: &Obj) -> Obj {
    inst.clone()
}

/// `instance [ToJson α] : QueryJson α := ⟨toJson⟩`.
#[lean_obj::lean_export("Lake.instQueryJsonOfToJson", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn inst_query_json_of_to_json(
    inst: &lean_types::lean::data::json::from_to_json::basic::ToJson<Obj>,
) -> Obj {
    inst.as_obj().clone()
}

/// `instance : QueryText α := ⟨fun _ => ""⟩`.
#[lean_obj::lean_export("Lake.instQueryText", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_query_text() -> Obj {
    query_text_none_pap().into_obj()
}

/// `instance : QueryJson α := ⟨fun _ => .null⟩`.
#[lean_obj::lean_export("Lake.instQueryJson", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_query_json() -> Obj {
    query_json_none_pap().into_obj()
}

/// `instance [QueryText α] [QueryJson α] : FormatQuery α`.
#[lean_obj::lean_export("Lake.instFormatQueryOfQueryTextOfQueryJson", erased = [0], red_arg(x1, x2))]
pub fn inst_format_query(query_text: Obj, query_json: Obj) -> Obj {
    Obj::new_ctor(0, [query_text, query_json], 0).finish()
}

/// `Lake.formatQuery fmt a`: `queryText a`, or `(queryJson a).compress`.
#[lean_obj::lean_export("Lake.formatQuery", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
pub fn format_query(inst: Obj, fmt: u8, a: Obj) -> LString {
    let c = inst.ctor().expect("a FormatQuery");
    if fmt == 0 {
        LString::from_obj(Closure::cast_ref(c.field(0)).apply1(a))
    } else {
        let j = Closure::cast_ref(c.field(1)).apply1(a);
        slean_lean::data::data::json::compress(Value::from_obj(j))
    }
}

/// `instance : QueryText ModuleHeader := ⟨ppModuleHeader⟩` (private).
#[lean_obj::lean_export(
    "_private.Lake.Config.OutFormat.0.Lake.instQueryTextModuleHeader",
    module = "Lake.Config.OutFormat"
)]
pub fn inst_query_text_module_header() -> Obj {
    pp_module_header_pap().into_obj()
}

/// `Lake.listToLines._redArg._lam_0`: `s!"{acc}{f a}\n"` (as `instToTextList`'s).
#[lean_obj::lean_export("Lake.listToLines._redArg._lam_0")]
pub fn list_to_lines_lam_0(f: Obj, acc: Obj, a: Obj) -> Obj {
    line_step(f, acc, a)
}
