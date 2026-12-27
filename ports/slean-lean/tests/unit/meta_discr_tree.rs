//! spec 023 FR40: what a discrimination tree is made of (`meta::discr_tree::basic`).

use lean_obj::graph::{Node, node};
use lean_obj::{LArray, Nat, Obj, Value as _};
use lean_types::lean::meta::discr_tree::types::{Key, KeyApi as _};
use slean_lean::meta::discr_tree::basic::{insert_key_value_with, no_entries};

/// The addresses of the arrays without elements that `o` is made of.
fn arrays_without_elements(o: &Obj, found: &mut std::collections::BTreeSet<usize>) {
    let parts = match node(o) {
        Node::Ctor { fields, .. } => fields,
        Node::Array(elements) => elements,
        _ => return,
    };
    if parts.is_empty() {
        found.insert(o.addr());
    }
    parts.iter().for_each(|p| arrays_without_elements(p, found));
}

/// spec 023 FR40: the nodes of a tree have one array without elements between them, as those that Lean's compiled code makes, and it stays without:
/// also where a later value ends at a node inside, and where a node gets more children.
#[test]
fn the_nodes_of_a_tree_share_the_array_without_elements() {
    let key = |n: &str| Key::r#const(lean_types::names::printed(n), Nat::small(2));
    let mut tree = no_entries();
    let paths = [
        vec![key("f"), key("g"), Key::star(), key("a")],
        vec![key("f"), key("g"), Key::star(), key("b")],
        vec![key("f"), key("g")],
        vec![key("f"), Key::star(), key("g"), key("a")],
    ];
    for (n, keys) in paths.into_iter().enumerate() {
        let same = |a: &Obj, b: &Obj| a.ptr_eq(b);
        tree = insert_key_value_with(&same, tree, &LArray::from_vec(keys), Obj::boxed(n));
    }
    let mut found = std::collections::BTreeSet::new();
    arrays_without_elements(tree.as_obj(), &mut found);
    assert_eq!(found.len(), 1);
}
