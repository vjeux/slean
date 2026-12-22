//! spec 017 FR73: the core image of a pack with every kind of row.

use slean_olean::decode::{
    ConstantInfo, ConstantVal, DefinitionSafety, QuotKind, RecursorRule, ReducibilityHints,
};
use slean_olean::encode::{EncNode, Encoder, Hid, Objects as _};
use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::adapter;
use slean_pack::core_image::{CoreImage, chain_files, digest};
use slean_pack::raw::Pack;
use slean_term::{
    BinderInfo, Builder, DataValue, ExprId, FVarId, KVMap, NameId, NameView, NatValue, Preresolved,
    SourceInfo, Store, Substring, SyntaxNode, Terms as _, TermsMut as _,
};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

/// An object of the encoder's, or one of a kind it has none of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Id {
    Enc(u32),
    More(usize),
}

struct Graph<'a> {
    enc: Encoder<'a, Builder<'a>>,
    more: Vec<Node<'static, Id>>,
}

fn lift(c: Child<Hid>) -> Child<Id> {
    match c {
        Child::Scalar(w) => Child::Scalar(w),
        Child::Obj(Hid::Enc(i)) => Child::Obj(Id::Enc(i)),
        Child::Obj(Hid::Src(_)) => unreachable!("an encoder without an image"),
    }
}

impl Graph<'_> {
    fn add(&mut self, node: Node<'static, Id>) -> Child<Id> {
        self.more.push(node);
        Child::Obj(Id::More(self.more.len() - 1))
    }

    fn array(&mut self, items: Vec<Child<Id>>) -> Child<Id> {
        self.add(Node::Array(items))
    }

    fn ctor(&mut self, tag: u8, fields: Vec<Child<Id>>, scalars: &'static [u8]) -> Child<Id> {
        self.add(Node::Ctor {
            tag,
            fields,
            scalars,
        })
    }

    /// A `ModuleData` with the constants `infos` and one extension's `entries`.
    fn module(
        &mut self,
        infos: &[ConstantInfo<NameId, ExprId>],
        extra: &[NameId],
        extension: NameId,
        entries: Vec<Child<Id>>,
    ) -> Child<Id> {
        let init = lift(self.enc.name(extension).unwrap());
        // (`Import`: the module, then `importAll`, `isExported`, `isMeta`)
        let import = self.ctor(0, vec![init], &[1, 1, 0, 0, 0, 0, 0, 0]);
        let imports = self.array(vec![import]);
        let (mut names, mut constants) = (Vec::new(), Vec::new());
        for info in infos {
            names.push(lift(self.enc.name(info.cv().name).unwrap()));
            constants.push(lift(self.enc.constant(info).unwrap()));
        }
        let extra = extra.iter().map(|&n| lift(self.enc.name(n).unwrap()));
        let extra = extra.collect();
        let fields = [names, constants, extra].map(|items| self.array(items));
        let entries = self.array(entries);
        let pair = self.ctor(0, vec![init, entries], &[]);
        let entries = self.array(vec![pair]);
        let [names, constants, extra] = fields;
        let fields = vec![imports, names, constants, extra, entries];
        self.ctor(0, fields, &[1, 0, 0, 0, 0, 0, 0, 0])
    }
}

impl ObjGraph for Graph<'_> {
    type Id = Id;
    fn node(&self, id: Id) -> slean_olean::Result<Node<'_, Id>> {
        let lifted = |cs: &[Child<Hid>]| cs.iter().map(|&c| lift(c)).collect::<Vec<_>>();
        Ok(match id {
            Id::Enc(i) => match &self.enc.nodes[i as usize] {
                EncNode::Ctor {
                    tag,
                    fields,
                    scalars,
                } => Node::Ctor {
                    tag: *tag,
                    fields: lifted(fields),
                    scalars,
                },
                EncNode::Array(cs) => Node::Array(lifted(cs)),
                EncNode::String(s) => Node::String(s.as_bytes(), s.chars().count() as u64),
                EncNode::Mpz(neg, limbs) => Node::Mpz(*neg, limbs.clone()),
            },
            Id::More(i) => match &self.more[i] {
                Node::Ctor {
                    tag,
                    fields,
                    scalars,
                } => Node::Ctor {
                    tag: *tag,
                    fields: fields.clone(),
                    scalars,
                },
                Node::Array(cs) => Node::Array(cs.clone()),
                Node::ScalarArray(size, data) => Node::ScalarArray(*size, data),
                Node::Mpz(neg, limbs) => Node::Mpz(*neg, limbs.clone()),
                Node::Thunk(c) => Node::Thunk(*c),
                Node::Task(c) => Node::Task(*c),
                _ => unreachable!("no other kind is added"),
            },
        })
    }
}

/// An expression with a node of every kind, over levels, metadata and syntax of every kind.
fn every_expression(b: &mut Builder<'_>) -> ExprId {
    let (u, x) = (b.mk_name_from_dotted("u"), b.mk_name_from_dotted("x.y"));
    let c = b.mk_name_from_dotted("Nat.succ");
    let numbered = b.intern_name(NameView::Num(x, 7));
    let huge = b.intern_name(NameView::Num(x, u64::MAX));
    let zero = b.mk_level_zero();
    let (pu, mu) = (b.mk_param(u), b.mk_level_mvar(x));
    let su = b.mk_succ(pu);
    let max = b.mk_max(su, mu);
    let imax = b.mk_imax(max, zero);
    let sort = b.mk_sort(imax);
    let levels = b.intern_levels(&[pu, su, zero]);
    let none = b.intern_levels(&[]);
    let (k, k0) = (b.mk_const(c, levels), b.mk_const(huge, none));
    let (v0, v1) = (b.mk_bvar(0), b.mk_bvar(1));
    let (fvar, mvar) = (b.mk_fvar(FVarId(numbered.0)), b.mk_mvar(numbered));
    let mut e = b.mk_app(k, v0);
    for (i, bi) in [
        BinderInfo::Default,
        BinderInfo::Implicit,
        BinderInfo::StrictImplicit,
        BinderInfo::InstImplicit,
    ]
    .into_iter()
    .enumerate()
    {
        let name = if i % 2 == 0 {
            numbered
        } else {
            NameId::ANONYMOUS
        };
        e = b.mk_lam(name, sort, e, bi);
        e = b.mk_app(e, v1);
        e = b.mk_pi(x, k0, e, bi);
    }
    let (s, wide) = (b.intern_str("héllo ∀"), b.intern_str(""));
    let big = b.mk_nat_from_limbs(&[1, 2, 3]);
    let slean_term::ExprView::NatBig(big_nat) = b.expr_view(big) else {
        panic!("a number of three digits is a big one");
    };
    let sub = |str, start, stop| Substring { str, start, stop };
    let original = SourceInfo::Original {
        leading: sub(s, 0, 1),
        pos: 1,
        trailing: sub(wide, 0, 0),
        end_pos: 1 << 40,
    };
    let synthetic = SourceInfo::Synthetic {
        pos: 3,
        end_pos: 4,
        canonical: true,
    };
    let missing = b.intern_syntax(SyntaxNode::Missing);
    let atom = b.intern_syntax(SyntaxNode::Atom {
        info: original,
        val: s,
    });
    let ident = b.intern_syntax(SyntaxNode::Ident {
        info: synthetic,
        raw_val: sub(s, 0, 7),
        val: x,
        preresolved: vec![
            Preresolved::Namespace(u),
            Preresolved::Decl(c, vec![s, wide]),
        ],
    });
    let node = b.intern_syntax(SyntaxNode::Node {
        info: SourceInfo::None,
        kind: c,
        args: vec![missing, atom, ident, atom],
    });
    let int = |neg, mag| DataValue::Int { neg, mag };
    let values = [
        DataValue::String(s),
        DataValue::Bool(true),
        DataValue::Name(huge),
        DataValue::Nat(NatValue::Small(5)),
        DataValue::Nat(NatValue::Big(big_nat)),
        int(true, NatValue::Small(1)),
        int(false, NatValue::Small(1 << 31)),
        int(true, NatValue::Big(big_nat)),
        DataValue::Syntax(node),
    ];
    let mdata = b.intern_mdata(KVMap(values.map(|v| (x, v)).to_vec()));
    let empty = b.intern_mdata(KVMap(Vec::new()));
    let leaves = [
        fvar,
        mvar,
        big,
        b.mk_nat_small(42),
        b.mk_nat_small(u64::MAX),
        b.mk_str_lit("a string"),
    ];
    for leaf in leaves {
        e = b.mk_app(e, leaf);
    }
    e = b.mk_let(x, sort, big, e, true);
    e = b.mk_let(u, k0, e, v0, false);
    e = b.mk_mdata(mdata, e);
    e = b.mk_mdata(empty, e);
    b.mk_proj(c, 1, e)
}

/// Constants of every kind over `ty` and `value`.
fn every_constant(
    b: &mut Builder<'_>,
    ty: ExprId,
    value: ExprId,
) -> Vec<ConstantInfo<NameId, ExprId>> {
    let u = b.mk_name_from_dotted("u");
    let mut named = |name: &str| ConstantVal {
        name: b.mk_name_from_dotted(name),
        level_params: vec![u],
        ty,
    };
    let mut all = Vec::new();
    all.push(ConstantInfo::Axiom {
        cv: named("Ax"),
        is_unsafe: false,
    });
    for (i, (hints, safety)) in [
        (ReducibilityHints::Opaque, DefinitionSafety::Unsafe),
        (ReducibilityHints::Abbrev, DefinitionSafety::Safe),
        (ReducibilityHints::Regular(9), DefinitionSafety::Partial),
    ]
    .into_iter()
    .enumerate()
    {
        let cv = named(&format!("Def.{i}"));
        all.push(ConstantInfo::Defn {
            all: vec![cv.name, u],
            cv,
            value,
            hints,
            safety,
        });
    }
    let thm = named("Thm");
    all.push(ConstantInfo::Thm {
        all: vec![thm.name],
        cv: thm,
        value,
    });
    all.push(ConstantInfo::Opaque {
        cv: named("Opq"),
        value,
        is_unsafe: true,
        all: Vec::new(),
    });
    for (i, kind) in [
        QuotKind::Type,
        QuotKind::Ctor,
        QuotKind::Lift,
        QuotKind::Ind,
    ]
    .into_iter()
    .enumerate()
    {
        all.push(ConstantInfo::Quot {
            cv: named(&format!("Quot.{i}")),
            kind,
        });
    }
    let (ind, ctor) = (named("Ind"), named("Ind.mk"));
    all.push(ConstantInfo::Induct {
        num_params: 1,
        num_indices: 2,
        all: vec![ind.name],
        ctors: vec![ctor.name],
        num_nested: 0,
        is_rec: true,
        is_unsafe: false,
        is_reflexive: true,
        cv: ind.clone(),
    });
    all.push(ConstantInfo::Ctor {
        induct: ind.name,
        cidx: 0,
        num_params: 1,
        num_fields: 3,
        is_unsafe: false,
        cv: ctor.clone(),
    });
    all.push(ConstantInfo::Rec {
        cv: named("Ind.rec"),
        all: vec![ind.name],
        num_params: 1,
        num_indices: 2,
        num_motives: 1,
        num_minors: 1,
        rules: vec![RecursorRule {
            ctor: ctor.name,
            nfields: 3,
            rhs: value,
        }],
        k: true,
        is_unsafe: false,
    });
    all
}

/// Every module file of a module with every kind of object, by chain: its data parts and its IR parts.
fn files() -> [Vec<Vec<u8>>; 2] {
    let store = Store::new();
    let mut b = store.builder();
    let value = every_expression(&mut b);
    let sort = b.mk_sort_zero();
    let constants = every_constant(&mut b, sort, value);
    let extension = b.mk_name_from_dotted("anExtension");
    let more = b.mk_name_from_dotted("anotherExtension");
    let mut g = Graph {
        enc: Encoder::new(&b),
        more: Vec::new(),
    };
    let term = lift(g.enc.expr(value).unwrap().0);
    let string = lift(g.enc.nat_small(3).unwrap());
    let entries = vec![
        term,
        string,
        g.add(Node::ScalarArray(1, b"bytes")),
        g.add(Node::ScalarArray(4, &[1, 0, 0, 0, 2, 0, 0, 0])),
        g.add(Node::ScalarArray(8, &[1; 24])),
        g.add(Node::Mpz(true, vec![7, 8])),
        g.add(Node::Mpz(false, vec![1 << 63])),
        g.add(Node::Thunk(term)),
        g.add(Node::Task(term)),
        g.ctor(
            3,
            vec![term, Child::Scalar(1 << 41 | 1)],
            &[9, 0, 0, 0, 0, 0, 0, 0],
        ),
        g.array(vec![]),
    ];
    let nested = g.array(entries.clone());
    let parts = [
        g.module(&constants[..4], &[extension], extension, entries.clone()),
        g.module(&constants[..4], &[], more, vec![nested]),
        g.module(&constants, &[more], more, vec![nested, nested]),
    ];
    let ir = [
        g.module(&[], &[], extension, vec![nested]),
        g.module(&[], &[extension], more, entries),
    ];
    let write = |parts: &[Child<Id>], base: u64| {
        let mut c = Compactor::new(base);
        let file = |&root: &Child<Id>| c.write_part(&g, root, "4.36.0", &"0".repeat(40), 1, 2);
        parts.iter().map(file).collect::<slean_olean::Result<_>>()
    };
    [
        write(&parts, 0x10_0000).unwrap(),
        write(&ir, 0x20_0000).unwrap(),
    ]
}

fn image_of(files: &[Vec<u8>]) -> Image {
    let part = |b: &Vec<u8>| Part::from_vec(PathBuf::from("M"), b.clone());
    let parts = files.iter().map(part).collect::<slean_olean::Result<_>>();
    Image::from_parts(parts.unwrap()).unwrap()
}

/// The core image of `pack`.
fn written(pack: &Pack) -> Vec<u8> {
    let image = CoreImage::of(pack).unwrap();
    let file = Mutex::new(vec![0; image.len() as usize]);
    let put = |at: u64, bytes: &[u8]| {
        let at = at as usize;
        file.lock().unwrap()[at..at + bytes.len()].copy_from_slice(bytes);
        Ok(())
    };
    image.write(put).unwrap();
    file.into_inner().unwrap()
}

/// spec 017 FR73: the files made from a pack's image are the module's own, and the image is the same,
/// byte for byte, wherever it is made: a release's digest is taken on one machine, and every user's
/// machine writes the file it stands for.
#[test]
fn an_image_holds_every_object_and_is_the_same_on_every_machine() {
    let [data, ir] = files();
    let pack = adapter::module_pack("M", &image_of(&data), Some(&image_of(&ir)), vec![]);
    let pack = Pack::open(Arc::new(pack.unwrap())).unwrap();
    let file = written(&pack);
    let infos = adapter::part_infos(&pack).unwrap();
    assert_eq!(infos.len(), 5);
    let img = Image::from_parts(vec![Part::from_vec("image".into(), file.clone()).unwrap()]);
    let img = img.unwrap();
    let from_pack = adapter::module_files(&pack).unwrap();
    let from_pack: Vec<Vec<u8>> = from_pack.into_iter().map(|(_, b)| b).collect();
    let mut from_image = chain_files(&img, &infos, 0..3).unwrap();
    from_image.extend(chain_files(&img, &infos, 3..5).unwrap());
    assert!(from_image == from_pack, "the image's files are the pack's");
    assert!(from_image == [data, ir].concat(), "and the module's own");
    let digest: String = digest(&file).iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!((file.len(), digest.as_str()), (0, ""));
}
