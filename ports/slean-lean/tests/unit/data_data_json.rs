//! Unit tests of `slean_lean::data::data::json`, the operations of `Json`.

use lean_obj::{LString, Obj, Value};
use lean_types::lean::data::json::basic::Json;
use slean_lean::data::data::json::{compress, jstr, merge_obj, set_obj_val_bang};
use slean_lean::data::data::json_parse::parse;

fn of(text: &str) -> Json {
    let read = parse(LString::new(text));
    Json::from_obj(read.as_obj().ctor().expect("a value").field(0).clone())
}

fn shown(j: Json) -> String {
    compress(j).as_str().to_owned()
}

/// Where the object `j` stands, its tree and that tree's nodes from the first key on.
fn places(j: &Json) -> Vec<usize> {
    fn walk(t: &Obj, to: &mut Vec<usize>) {
        if let Some(n) = t.ctor() {
            walk(n.field(3), to);
            to.push(t.addr());
            walk(n.field(4), to);
        }
    }
    let mut to = vec![j.as_obj().addr()];
    walk(j.as_obj().ctor().expect("an object").field(0), &mut to);
    to
}

/// spec 002 FR34: a field goes into the object that it's put into, where nobody else holds that; else into another one, which
/// has the nodes beside the way to it.
#[test]
fn a_field_goes_into_the_object_itself() {
    let text = r#"{"a": 1, "b": 2, "c": 3, "d": 4, "e": 5, "f": 6, "g": 7}"#;
    let j = of(text);
    let was = places(&j);
    assert_eq!(was.len(), 8);
    let j = set_obj_val_bang(j, LString::new("c"), jstr("x"));
    assert_eq!(places(&j), was, "another value");
    let j = merge_obj(j, of(r#"{"a": "y", "g": "z"}"#));
    assert_eq!(places(&j), was, "another object's values");
    let mut j = j;
    for i in 0..100 {
        j = set_obj_val_bang(j, LString::new(&format!("h{i}")), jstr("new"));
    }
    let now = places(&j);
    assert_eq!(now.len(), was.len() + 100);
    assert!(was.iter().all(|p| now.contains(p)), "the nodes that it had");

    let (kept, was) = (j.clone(), now);
    let said = shown(kept.clone());
    let j = set_obj_val_bang(j, LString::new("a"), jstr("w"));
    let now = places(&j);
    assert_eq!(places(&kept), was);
    assert_eq!(shown(kept), said);
    let new = now.iter().filter(|p| !was.contains(p)).count();
    assert!((2..12).contains(&new), "{new} of {} are new", now.len());
    let one = set_obj_val_bang(of("{}"), LString::new("a"), jstr("b"));
    assert_eq!(shown(one).as_str(), r#"{"a":"b"}"#);
}
