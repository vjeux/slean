//! The JSON runtime of lean-derive's derived instances (spec 002 FR17): `lean_types::derive::JsonRt`
//! over this crate's ports of Lean.Data.Json, so a derived `ToJson`/`FromJson` calls the same
//! `Json.mkObj`, `getObjValD`, `getTag?`, `parseCtorFields` and `Json.pretty` as Lean's.

use crate::data::data::json::{get_obj_val_d, mk_obj, pretty, to_float};
use crate::data::data::json_from_to::{
    get_tag_q, name_from_json_q, parse_ctor_fields, uint64_from_json_q, usize_from_json_q,
};
use lean_obj::{LArray, LString, Nat, Value as _};
use lean_types::derive::JsonRt;
use lean_types::init::prelude::{ExceptView, Name, NameApi};
use lean_types::lean::data::json::basic::{Json, JsonNumber};
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;

/// slean-data's JSON operations, for derived instances.
pub struct Rt;

impl JsonRt for Rt {
    fn mk_obj(pairs: Vec<(LString, Json)>) -> Json {
        mk_obj(&List::from_vec(
            pairs.into_iter().map(|(k, v)| Prod::new(k, v)).collect(),
        ))
    }
    fn get_obj_val_d(j: &Json, k: &str) -> Json {
        get_obj_val_d(j.clone(), &LString::new(k))
    }
    fn get_tag_q(j: &Json) -> Option<LString> {
        get_tag_q(j.clone()).get().cloned()
    }
    fn parse_ctor_fields(
        j: &Json,
        tag: &str,
        n_fields: usize,
        field_names: Option<&[&str]>,
    ) -> Result<Vec<Json>, LString> {
        let names = field_names.map(|ns| {
            LArray::from_vec(
                ns.iter()
                    .map(|s| Name::str(Name::anonymous(), LString::new(s)))
                    .collect(),
            )
        });
        let r = parse_ctor_fields(
            j.clone(),
            &LString::new(tag),
            Nat::from_u64(n_fields as u64),
            LOption::from_option(names),
        );
        match r.view() {
            ExceptView::Ok { a0 } => Ok(a0.iter().cloned().collect()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn to_string(j: &Json) -> String {
        pretty(j.clone(), &Nat::small(80)).as_str().to_owned()
    }
    fn name_to_string(n: &Name) -> LString {
        slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
    }
    fn number_to_float(n: &JsonNumber) -> f64 {
        to_float(n.clone())
    }
    fn name_from_json(j: &Json) -> Result<Name, LString> {
        match name_from_json_q(j.clone()).view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn u64_from_json(j: &Json) -> Result<u64, LString> {
        match uint64_from_json_q(j.clone()).view() {
            ExceptView::Ok { a0 } => Ok(a0.get()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn usize_from_json(j: &Json) -> Result<usize, LString> {
        match usize_from_json_q(j.clone()).view() {
            ExceptView::Ok { a0 } => Ok(a0.get()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn str_map_of_pairs(pairs: Vec<(LString, lean_obj::Obj)>) -> lean_obj::Obj {
        crate::data::data::json::str_map_of_pairs(pairs)
    }
    fn set_obj_val(j: Json, k: &str, v: Json) -> Json {
        crate::data::data::json::set_obj_val_bang(j, LString::new(k), v)
    }
    fn string_to_name(s: &LString) -> lean_types::init::prelude::Name {
        slean_init::core_data::init::meta::defs::string_to_name(s.clone())
    }
    fn pos_to_string(p: &lean_obj::Nat) -> LString {
        crate::data::vocab::sub_expr::to_string(p)
    }
    fn pos_from_string(s: &LString) -> Result<lean_obj::Nat, LString> {
        let r = crate::data::vocab::sub_expr::from_string_q(s.clone());
        match lean_types::init::prelude::Except::<LString, lean_obj::Nat>::from_obj(r.into_obj())
            .view()
        {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn name_map_of_pairs(
        pairs: Vec<(lean_types::init::prelude::Name, lean_obj::Obj)>,
    ) -> lean_obj::Obj {
        crate::data::data::json::name_map_of_pairs(pairs)
    }
    fn date_time_to_iso8601(dt: lean_obj::Obj) -> LString {
        date_time_to_iso(dt)
    }
    fn string_hash_set_to_array(s: &lean_obj::Obj) -> Vec<LString> {
        slean_rt::containers::hash_map::raw::fold(s, Vec::new(), |mut acc, k, _| {
            acc.push(LString::cast_ref(k).clone());
            acc
        })
    }
    fn string_hash_set_of_array(xs: Vec<LString>) -> lean_obj::Obj {
        // `HashSet.ofArray`: `xs.foldl (·.insert ·) ∅`, `insert` keeping the element present.
        xs.into_iter()
            .fold(slean_rt::containers::hash_map::raw::empty(8), |m, x| {
                slean_rt::containers::hash_map::raw::insert(
                    &StrOps,
                    m,
                    x.into_obj(),
                    lean_obj::Obj::boxed(0),
                    false,
                )
            })
    }
    fn resolvable_completion_item_data_to_json(d: &lean_obj::Obj) -> Json {
        Json::from_obj(
            crate::data::data::lsp_language_features::to_json_resolvable_completion_item_data(
                d.clone(),
            ),
        )
    }
    fn resolvable_completion_item_data_from_json(j: &Json) -> Result<lean_obj::Obj, LString> {
        // Its first argument (`Inhabited Json`'s default, for `elems[i]!`) goes unread.
        let r = crate::data::data::lsp_language_features::from_json_resolvable_completion_item_data(
            &lean_obj::Obj::boxed(0),
            j.clone().into_obj(),
        );
        match lean_types::init::prelude::Except::<LString, lean_obj::Obj>::from_obj(r).view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!("an Except"),
        }
    }
    fn module_refs_to_json(m: &lean_obj::Obj) -> Json {
        crate::data::data::lsp::ilean_json::module_refs_to_json(m)
    }
    fn module_refs_from_json(j: &Json) -> Result<lean_obj::Obj, LString> {
        crate::data::data::lsp::ilean_json::module_refs_from_json(j.clone())
    }
    fn decls_to_json(m: &lean_obj::Obj) -> Json {
        crate::data::data::lsp::ilean_json::decls_to_json(m)
    }
    fn decls_from_json(j: &Json) -> Result<lean_obj::Obj, LString> {
        crate::data::data::lsp::ilean_json::decls_from_json(j.clone())
    }
    fn json_rpc_message_to_json(m: lean_obj::Obj) -> Json {
        crate::data::data::json_rpc::message_to_json(&lean_obj::Value::from_obj(m))
    }
    fn json_rpc_message_from_json(j: &Json) -> Result<lean_obj::Obj, LString> {
        crate::data::data::json_rpc::message_from_json(j).map(lean_obj::Value::into_obj)
    }
    fn date_time_of_iso8601(s: LString) -> Result<lean_obj::Obj, LString> {
        // `Except String DateTime`: `error` (tag 0) or `ok` (tag 1)
        let r = date_time_of_iso(s);
        let c = r.ctor().expect("an `Except`");
        let v = c.field(0).clone();
        if c.tag() == 0 {
            Err(<LString as lean_obj::Value>::from_obj(v))
        } else {
            Ok(v)
        }
    }
}

lean_obj::import! {
    /// `Std.Time.DateTime.toISO8601String dt` (Std's compiled code).
    fn date_time_to_iso(dt: lean_obj::Obj) -> LString = "l_Std_Time_DateTime_toISO8601String";
    /// `Std.Time.DateTime.fromISO8601String s` (an `Except String DateTime`).
    fn date_time_of_iso(s: LString) -> lean_obj::Obj = "l_Std_Time_DateTime_fromISO8601String";
}

/// A derived `fromJson?`'s result as Lean's `Except String α`.
pub fn except<T: lean_obj::Value>(
    r: Result<T, LString>,
) -> lean_types::init::prelude::Except<LString, T> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match r {
        Ok(x) => Except::ok(x),
        Err(e) => Except::error(e),
    }
}

impl lean_types::derive::ReprRt for Rt {
    fn name_repr(n: &Name, prec: u64) -> lean_types::init::data::format::basic::Format {
        slean_init::core_data::init::meta::defs::name_repr_prec(n.clone(), &Nat::from_u64(prec))
    }
    fn inst(decl: lean_types::derive::ReprInst) -> lean_obj::Obj {
        slean_init::derive_rt::repr_inst(decl)
    }
}

/// A `Std.HashSet String`'s keys: `String.hash` and `==`.
struct StrOps;

impl slean_rt::containers::key::KeyOps for StrOps {
    fn hash(&self, k: &lean_obj::Obj) -> u64 {
        lean_types::derive::Hashable::hash(LString::cast_ref(k))
    }
    fn eq(&self, a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        LString::cast_ref(a).as_bytes() == LString::cast_ref(b).as_bytes()
    }
}
