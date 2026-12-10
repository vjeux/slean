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
pub fn null_format(fmt: u8, _a: &Obj) -> LString {
    LString::new(if fmt == 0 { "" } else { "null" })
}

/// `listToLines`/`arrayToLines`: each item's `f` and a newline, without the last newline.
fn to_lines<'a>(items: impl Iterator<Item = &'a Obj>, f: Obj) -> LString {
    let f = Closure::from_obj(f);
    let mut s = String::new();
    for a in items {
        let line = LString::from_obj(f.apply1(a.clone()));
        s.push_str(line.as_str());
        s.push('\n');
    }
    s.pop();
    LString::new(&s)
}

/// `Lake.arrayToLines as f`.
pub fn array_to_lines(items: LArray<Obj>, f: Obj) -> LString {
    to_lines(items.iter(), f)
}

/// `Lake.listToLines as f`.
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
    let name = lean_calls::init::data::to_string::name::to_string(imp.module().clone(), true);
    s.push_str(name.as_str());
    s
}

/// `Lake.ppImport imp isModule init`: `init`, then `public `, `meta `, `import `, `all ` as they
/// apply, then the module's name.
pub fn pp_import(imp: Import, is_module: bool, init: LString) -> LString {
    LString::new(&import_string(&imp, is_module, init.as_str()))
}

/// `Lake.ppModuleHeader header`: `module prelude` or `prelude`, then each import on its own line.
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
pub fn array_to_lines_red_arg(items: Obj, f: Obj) -> Obj {
    array_to_lines(LArray::from_obj(items), f).into_obj()
}

/// `Lake.listToLines._redArg`: [`list_to_lines`] on untyped objects.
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
pub fn inst_query_json_unit() -> Obj {
    query_json_unit_pap().into_obj()
}

/// `Lake.instQueryTextUnit`: `⟨fun _ => ""⟩`.
pub fn inst_query_text_unit() -> Obj {
    query_text_unit_pap().into_obj()
}

/// `Lake.instToTextJson`: `⟨Json.compress⟩`.
pub fn inst_to_text_json() -> Obj {
    json_compress_pap().into_obj()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.instQueryJsonUnit._lam_0`: `fun _ => .null`.
pub fn inst_query_json_unit_lam_0(_u: Obj) -> Obj {
    Obj::boxed(0)
}

/// `Lake.instQueryTextUnit._lam_0`: `fun _ => ""`.
pub fn inst_query_text_unit_lam_0(_u: Obj) -> Obj {
    LString::new("").into_obj()
}
