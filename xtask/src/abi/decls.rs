//! The declarations of a toolchain's library closure, for the ABI generator ([`super::types::TypeDb`]):
//! every constant of every module decoded from its `.olean` parts into one term store
//! (slean-olean's decoder), with the records the generator scans (name, kind, type, value,
//! module). It replaced slean-db's database, which went with spec 017 DEC-9.

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use slean_olean::closure::ClosureModule;
use slean_olean::decode::{ConstantInfo, Decoder, DefinitionSafety, ReducibilityHints};
use slean_olean::term::TermsSink;
use slean_pack::format::const_kind as kind;
use slean_term::{ExprId, Frozen, NameId, Store};

/// A constant decoded from a module's `.olean` parts.
pub type CI = ConstantInfo<NameId, ExprId>;

/// One constant's record: what the generator scans without decoding the constant again.
#[derive(Clone, Copy, Debug)]
pub struct Rec {
    /// Its name (`NameId`).
    pub name: u32,
    /// Its kind (`Lean.ConstantInfo`'s constructor index: slean-pack's `const_kind`).
    pub kind: u8,
    /// Its type (`ExprId`).
    pub ty: u32,
    /// A definition's or an opaque constant's value (`ExprId`; else `ExprId::NONE`).
    pub value: u32,
    /// The index of its module in the closure.
    pub module: u32,
    /// A definition's safety (0 unsafe, 1 safe, 2 partial) | its hints' kind << 2 (0 opaque,
    /// 1 abbrev, 2 regular).
    pub misc: u8,
}

/// The constants of a closure, in its module order (each module's in its `constants` order).
pub struct Decls {
    store: Frozen,
    infos: Vec<CI>,
    recs: Vec<Rec>,
    modules: Vec<String>,
    by_name: FxHashMap<NameId, Vec<u32>>,
    names: FxHashMap<String, NameId>,
}

impl Decls {
    /// Decodes every constant of `closure` (theorems' proofs left out: the generator reads none).
    pub fn decode(closure: &[ClosureModule]) -> Result<Decls, String> {
        let store = Store::new();
        let decoded: Vec<Vec<CI>> = closure
            .par_iter()
            .map_init(
                || store.builder(),
                |b, m| -> Result<Vec<CI>, String> {
                    let mut sink = TermsSink(b);
                    let mut dec = Decoder::new(&m.image, &mut sink);
                    m.data
                        .constants
                        .iter()
                        .map(|&c| {
                            dec.constant_opts(c, false)
                                .map(|(ci, _)| ci)
                                .map_err(|e| format!("{}: {e}", m.path.display()))
                        })
                        .collect()
                },
            )
            .collect::<Result<_, _>>()?;
        let store = store.freeze();
        let modules: Vec<String> = closure
            .iter()
            .map(|m| slean_olean::closure::mod_name_string(&m.name))
            .collect();
        let mut infos = Vec::new();
        let mut recs = Vec::new();
        let mut by_name: FxHashMap<NameId, Vec<u32>> = FxHashMap::default();
        for (mi, cs) in decoded.into_iter().enumerate() {
            for ci in cs {
                let r = record(&ci, mi as u32);
                by_name
                    .entry(NameId(r.name))
                    .or_default()
                    .push(recs.len() as u32);
                recs.push(r);
                infos.push(ci);
            }
        }
        let names = by_name.keys().map(|&n| (dotted(&store, n), n)).collect();
        Ok(Decls {
            store,
            infos,
            recs,
            modules,
            by_name,
            names,
        })
    }

    /// The terms of every constant.
    pub fn terms(&self) -> &Frozen {
        &self.store
    }

    /// Every constant's record, in closure order.
    pub fn consts(&self) -> &[Rec] {
        &self.recs
    }

    /// Constant `i`, decoded.
    pub fn constant(&self, i: u32) -> Result<CI, String> {
        self.infos
            .get(i as usize)
            .cloned()
            .ok_or_else(|| format!("no constant {i}"))
    }

    /// The dotted name of module `m` (its index in the closure).
    pub fn module_name(&self, m: u32) -> String {
        self.modules.get(m as usize).cloned().unwrap_or_default()
    }

    /// The name of a constant of the closure, by its dotted text.
    pub fn name_id(&self, dotted: &str) -> Option<NameId> {
        self.names.get(dotted).copied()
    }

    /// The records of the constants named `n`, in closure order.
    pub fn records_named(&self, n: NameId) -> &[u32] {
        self.by_name.get(&n).map_or(&[], Vec::as_slice)
    }
}

fn record(ci: &CI, module: u32) -> Rec {
    let cv = ci.cv();
    let (kind, value, misc) = match ci {
        ConstantInfo::Axiom { .. } => (kind::AXIOM, ExprId::NONE, 0),
        ConstantInfo::Defn {
            value,
            hints,
            safety,
            ..
        } => {
            let s = match safety {
                DefinitionSafety::Unsafe => 0,
                DefinitionSafety::Safe => 1,
                DefinitionSafety::Partial => 2,
            };
            let h = match hints {
                ReducibilityHints::Opaque => 0,
                ReducibilityHints::Abbrev => 1,
                ReducibilityHints::Regular(_) => 2,
            };
            (kind::DEFN, *value, s | h << 2)
        }
        ConstantInfo::Thm { .. } => (kind::THM, ExprId::NONE, 0),
        ConstantInfo::Opaque { value, .. } => (kind::OPAQUE, *value, 0),
        ConstantInfo::Quot { .. } => (kind::QUOT, ExprId::NONE, 0),
        ConstantInfo::Induct { .. } => (kind::INDUCT, ExprId::NONE, 0),
        ConstantInfo::Ctor { .. } => (kind::CTOR, ExprId::NONE, 0),
        ConstantInfo::Rec { .. } => (kind::REC, ExprId::NONE, 0),
    };
    Rec {
        name: cv.name.0,
        kind,
        ty: cv.ty.0,
        value: value.0,
        module,
        misc,
    }
}

fn dotted(t: &Frozen, n: NameId) -> String {
    use slean_term::{NameView, Terms};
    let mut v = Vec::new();
    let mut n = n;
    loop {
        match t.name_view(n) {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                v.push(t.str(s).to_string());
                n = p;
            }
            NameView::Num(p, i) => {
                v.push(i.to_string());
                n = p;
            }
        }
    }
    v.reverse();
    v.join(".")
}
