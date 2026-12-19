//! The facet configurations' `formatQuery` (`src/lake/Lake/Config/OutFormat.lean`, Copyright (c)
//! 2024 Mac Malone, Apache 2.0) at each facet's output type, as the compiled specializations
//! inline `QueryText`/`QueryJson`: text (`fmt` 0) or compressed JSON (`fmt` 1). Each is a closure
//! of `fmt` (a boxed `OutFormat`) and the value.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::FilePath;
use lean_types::lean::data::json::basic::Json;

fn closure(f: fn(u8, Obj) -> LString) -> Closure {
    Closure::from_fn_with(vec![], 2, move |_, mut args| {
        let a = args.pop().expect("the value");
        let fmt = args.pop().and_then(|f| f.unbox()).expect("an OutFormat") as u8;
        f(fmt, a).into_obj()
    })
}

fn compress(j: Obj) -> LString {
    slean_lean::data::data::json::compress(Json::from_obj(j))
}

/// `Json.str s`.
fn jstr(s: LString) -> Obj {
    Obj::new_ctor(3, [s.into_obj()], 0).finish()
}

/// `Json.arr xs`.
fn jarr(xs: Vec<Obj>) -> Obj {
    Obj::new_ctor(4, [LArray::from_vec(xs).into_obj()], 0).finish()
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Name.toString n escape`.
fn name_str(n: &Obj, escape: bool) -> LString {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::cast_ref(n).clone(),
        escape,
    )
}

/// `arrayToLines as f`: each line and a newline, the last newline dropped.
fn lines(a: &Obj, f: impl Fn(&Obj) -> String) -> LString {
    let mut s = String::new();
    for x in LArray::<Obj>::cast_ref(a).iter() {
        s.push_str(&f(x));
        s.push('\n');
    }
    s.pop();
    LString::new(&s)
}

/// At `FilePath`: the path, or its relative-path string.
pub(crate) fn file_path() -> Closure {
    closure(|fmt, a| {
        if fmt == 0 {
            LString::from_obj(a)
        } else {
            compress(jstr(crate::util::file_path::mk_rel_path_string(
                FilePath::from_obj(a),
            )))
        }
    })
}

/// At `Dynlib`: its path.
pub(crate) fn dynlib() -> Closure {
    closure(|fmt, a| {
        let path = LString::cast_ref(field(&a, 0)).clone();
        if fmt == 0 { path } else { compress(jstr(path)) }
    })
}

/// At `Bool`.
pub(crate) fn bool_q() -> Closure {
    closure(|fmt, a| {
        let b = a.unbox() == Some(1);
        if fmt == 0 {
            LString::new(if b { "true" } else { "false" })
        } else {
            compress(Obj::new_ctor(1, [], 1).u8(0, u8::from(b)).finish())
        }
    })
}

/// At `Hash`: its lower-case hexadecimal (`lowerHexUInt64`), as text or a JSON string.
pub(crate) fn hash() -> Closure {
    closure(|fmt, a| {
        use lean_types::BoxedApi as _;
        let h = lean_types::Boxed::<u64>::from_obj(a).get();
        let s = crate::util::string::lower_hex_uint64(h);
        if fmt == 0 { s } else { compress(jstr(s)) }
    })
}

/// At `Array Module`: the module names, one per line, or a JSON array of them.
pub(crate) fn modules() -> Closure {
    closure(|fmt, a| {
        if fmt == 0 {
            lines(&a, |m| name_str(field(m, 1), true).as_str().to_string())
        } else {
            let xs = LArray::<Obj>::cast_ref(&a)
                .iter()
                .map(|m| jstr(name_str(field(m, 1), true)))
                .collect();
            compress(jarr(xs))
        }
    })
}

/// At `Array Package`: the pretty names (`baseName`, unescaped), or the key names in JSON.
pub(crate) fn deps() -> Closure {
    closure(|fmt, a| {
        if fmt == 0 {
            lines(&a, |p| name_str(field(p, 1), false).as_str().to_string())
        } else {
            let xs = LArray::<Obj>::cast_ref(&a)
                .iter()
                .map(|p| jstr(name_str(field(p, 2), true)))
                .collect();
            compress(jarr(xs))
        }
    })
}

/// At `Array FilePath`: the paths, or their relative-path strings in JSON.
pub(crate) fn input_dir() -> Closure {
    closure(|fmt, a| {
        if fmt == 0 {
            lines(&a, |p| LString::cast_ref(p).as_str().to_string())
        } else {
            let xs = LArray::<Obj>::cast_ref(&a)
                .iter()
                .map(|p| {
                    jstr(crate::util::file_path::mk_rel_path_string(
                        FilePath::cast_ref(p).clone(),
                    ))
                })
                .collect();
            compress(jarr(xs))
        }
    })
}

/// At `ModuleHeader`: no text (its `QueryText` is private to OutFormat), its JSON.
pub(crate) fn header() -> Closure {
    closure(|fmt, a| {
        if fmt == 0 {
            LString::new("")
        } else {
            compress(
                ::lean_types::lean::setup::lean_inst_to_json_module_header_to_json::<
                    ::slean_lean::data::derive_rt::Rt,
                >(Value::from_obj(a))
                .into_obj(),
            )
        }
    })
}

/// At `ModuleSetup`: no text, its JSON.
pub(crate) fn setup() -> Closure {
    closure(|fmt, a| {
        if fmt == 0 {
            LString::new("")
        } else {
            compress(
                ::lean_types::lean::setup::lean_inst_to_json_module_setup_to_json::<
                    ::slean_lean::data::derive_rt::Rt,
                >(Value::from_obj(a))
                .into_obj(),
            )
        }
    })
}

/// At the import artifacts (`Array (Array String)`): no text, nested JSON string arrays.
pub(crate) fn import_arts() -> Closure {
    closure(|fmt, a| {
        if fmt == 0 {
            LString::new("")
        } else {
            let xs = LArray::<Obj>::cast_ref(&a)
                .iter()
                .map(|inner| {
                    jarr(
                        LArray::<Obj>::cast_ref(inner)
                            .iter()
                            .map(|s| jstr(LString::cast_ref(s).clone()))
                            .collect(),
                    )
                })
                .collect();
            compress(jarr(xs))
        }
    })
}
