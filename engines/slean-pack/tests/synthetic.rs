//! The stock adapter on module files built here, object by object (slean-olean's compactor).

use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::adapter;
use slean_pack::raw::Pack;
use std::path::PathBuf;

#[derive(Default)]
struct Graph(Vec<GNode>);

enum GNode {
    Ctor(u8, Vec<Child<usize>>, Vec<u8>),
    Array(Vec<Child<usize>>),
    Str(String),
}

impl ObjGraph for Graph {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
        Ok(match &self.0[id] {
            GNode::Ctor(tag, fields, scalars) => Node::Ctor {
                tag: *tag,
                fields: fields.clone(),
                scalars,
            },
            GNode::Array(xs) => Node::Array(xs.clone()),
            GNode::Str(s) => Node::String(s.as_bytes(), s.chars().count() as u64),
        })
    }
}

impl Graph {
    fn add(&mut self, n: GNode) -> Child<usize> {
        self.0.push(n);
        Child::Obj(self.0.len() - 1)
    }

    /// A `ModuleData` (Lean v4.36: imports, constNames, constants, extraConstNames, entries, then
    /// `isModule`) with no constants and one extension whose one entry is `entry`.
    fn module(&mut self, entry: Child<usize>) -> Child<usize> {
        let empty = self.add(GNode::Array(vec![]));
        let ext_text = self.add(GNode::Str("ext".into()));
        let ext = self.add(GNode::Ctor(
            1,
            vec![Child::Scalar(1), ext_text],
            7u64.to_le_bytes().into(),
        ));
        let entries = self.add(GNode::Array(vec![entry]));
        let pair = self.add(GNode::Ctor(0, vec![ext, entries], vec![]));
        let all = self.add(GNode::Array(vec![pair]));
        let anon = Child::Scalar(1);
        let tree = self.add(GNode::Ctor(1, vec![anon, empty], vec![]));
        let some = self.add(GNode::Ctor(1, vec![tree], vec![]));
        self.add(GNode::Ctor(
            0,
            vec![empty, empty, empty, empty, all, some, some],
            vec![0; 8],
        ))
    }

    fn image(&self, root: Child<usize>) -> Image {
        let bytes = Compactor::new(0x1000_0000)
            .write_part(
                self,
                root,
                slean_base::lean_release::VERSION,
                slean_base::lean_release::GITHASH,
                slean_olean::header::FLAG_GMP,
                4,
            )
            .unwrap();
        Image::from_parts(vec![
            Part::from_vec(PathBuf::from("M.olean"), bytes).unwrap(),
        ])
        .unwrap()
    }
}

/// spec 017 FR50: an object of the entries shaped like an expression that Lean's `Expr.mkData`
/// could not have stored (a bound variable past `2^20 - 1`, as a term of Mathlib.Tactic.Finiteness
/// and Aesop.BuiltinRules.Assumption holds: `mkData` only asserts the range, then shifts it into
/// the data word) is not typed as an expression: it stays generic value rows, and its module's
/// files come back byte for byte.
#[test]
fn an_expression_lean_could_not_make_stays_a_value() {
    let mut g = Graph::default();
    let idx: u64 = 1 << 21;
    let data = (idx + 1).wrapping_shl(44) | 0x1234_5678;
    let bvar = g.add(GNode::Ctor(
        0,
        vec![Child::Scalar(idx << 1 | 1)],
        data.to_le_bytes().into(),
    ));
    let root = g.module(bvar);
    let img = g.image(root);
    let pack = adapter::module_pack("M", &img, None, Vec::new()).unwrap();
    let p = Pack::of_bytes(pack).unwrap();
    let back = adapter::module_files(&p).unwrap();
    let want = slean_olean::writer::recompact_with(&img, true).unwrap();
    assert_eq!(back.len(), 1);
    assert!(back[0].1 == want[0], "the module's file does not come back");
    assert_eq!(adapter::module_identity(&p).unwrap().0, "M");
}
