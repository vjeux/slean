//! The stock adapter on module files built here, object by object (slean-olean's compactor).

use slean_base::name;
use slean_base::names::{self, Part as NamePart, hash};
use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::adapter;
use slean_pack::format::Ref;
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use std::path::PathBuf;

#[derive(Default)]
struct Graph(Vec<GNode>);

enum GNode {
    Ctor(u8, Vec<Child<usize>>, Vec<u8>),
    Array(Vec<Child<usize>>),
    Str(String),
    Mpz(bool, Vec<u64>),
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
            GNode::Mpz(below_0, limbs) => Node::Mpz(*below_0, limbs.clone()),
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
    let p = pack_of(&g.image(root));
    assert_eq!(adapter::module_identity(&p).unwrap().0, name!("M").into());
}

/// The pack of the module `M` in `img`, which gives its file back byte for byte.
fn pack_of(img: &Image) -> Pack {
    let pack = adapter::module_pack(&name!("M").into(), img, None, Vec::new()).unwrap();
    let pack = Pack::of_bytes(pack).unwrap();
    let back = adapter::module_files(&pack).unwrap();
    let want = slean_olean::writer::recompact_with(img, true).unwrap();
    assert_eq!(back.len(), 1);
    assert!(back[0].1 == want[0], "the module's file does not come back");
    pack
}

/// spec 017 FR50: a name among the entries is a name to whoever reads the pack, with a number of any size in it. What Lean
/// makes no name of stays an object: one with a number below 0, with a small number that isn't in its word, or with the
/// hash of another.
#[test]
fn a_name_s_number_has_any_size_in_the_entries() {
    let own = |n: u64| hash(names::ANONYMOUS_HASH, NamePart::Num(n));
    let long = hash(names::ANONYMOUS_HASH, NamePart::Big("18446744073709551621"));
    let limbs = |limbs: &[u64]| GNode::Mpz(false, limbs.to_vec());
    let (last, first) = ((1 << 63) - 1, 1 << 63);
    for (number, stored, name) in [
        (Err(5), own(5), Some("5")),
        (Err(last), own(last), Some("9223372036854775807")),
        (Ok(limbs(&[first])), own(first), Some("9223372036854775808")),
        (
            Ok(limbs(&[u64::MAX])),
            own(u64::MAX),
            Some("18446744073709551615"),
        ),
        (Ok(limbs(&[5, 1])), long, Some("18446744073709551621")),
        (Ok(limbs(&[5, 1])), own(5), None),
        (Ok(limbs(&[first])), long, None),
        (Ok(limbs(&[5])), own(5), None),
        (Ok(GNode::Mpz(true, vec![5, 1])), long, None),
    ] {
        let mut g = Graph::default();
        let number = match number {
            Ok(object) => g.add(object),
            Err(word) => Child::Scalar(word << 1 | 1),
        };
        let fields = vec![Child::Scalar(1), number];
        let entry = g.add(GNode::Ctor(2, fields, stored.to_le_bytes().into()));
        let root = g.module(entry);
        let pack = pack_of(&g.image(root));
        let (values, terms) = (pack.values().unwrap(), TermTables::of(&pack).unwrap());
        let field = |v, i| values.get(v).unwrap().field(i).unwrap();
        // (the entries of the part, its one extension's, and the one of these)
        let Ref::Value(pair) = field(adapter::part_infos(&pack).unwrap()[0].entries, 0) else {
            panic!("an extension's entries");
        };
        let Ref::Value(its) = field(pair, 1) else {
            panic!("its entries");
        };
        let found = match field(its, 0) {
            Ref::Name(n) => Some(terms.kept_name(n).unwrap().to_string()),
            _ => None,
        };
        assert_eq!(found.as_deref(), name, "{stored}");
    }
}
